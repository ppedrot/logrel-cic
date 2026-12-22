(* Semantic judgements, and the rules for products. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes LR Subst Valid.
Import Pred (cv, cv_sym, cv_trans).

(** * Valid environments *)
Record Cd G := mkCd { cV : forall D, D ⊑ G -> Type; cc : bcode G cV }.
Record Pt G := mkPt { pV0 : forall D, D ⊑ G -> Type; pc0 : bcode G pV0; pv0 : pV0 G hid }.
Arguments mkCd {G cV}. Arguments cV {G}. Arguments cc {G}. Arguments mkPt {G pV0}. Arguments pV0 {G}. Arguments pc0 {G}. Arguments pv0 {G}.
Fixpoint ctxr (Γ : context) {G} (r : env G) : Prop := match Γ with
| nil => True | Datatypes.cons d Γ => ctxr Γ (fun n => r (S n)) /\ LR (decl_sort d) G (fun n => r (S n)) (decl_type d) _ (ec (r 0)) end.
Definition VE (Γ : context) {G} (r : env G) : Prop := okenv r /\ ctxr Γ r.
Notation Ex b c w v := (@Ent _ b (fun X y => cV c X (y ∘ w)) (rc w (cc c)) v).
Lemma VE_tl Γ s A G (r : env G) : VE (Γ ,, A @ s) r -> VE Γ (fun n => r (S n)).
Proof. intros [Hr [H _]]; split; [intros n; exact (Hr (S n))|exact H]. Qed.
Lemma VE_ext Γ s A G (r : env G) D (w : D ⊑ G) V (c : bcode G V) b v : VE Γ r -> LR s G r A _ c -> okE (@Ent _ b (fun X y => V X (y ∘ w)) (rc w c) v) ->
  VE (Γ ,, A @ s) (cons (@Ent _ b (fun X y => V X (y ∘ w)) (rc w c) v) (rste w r)).
Proof.
intros Hr HA He; assert (K : forall Γ (r : env G), okenv r -> ctxr Γ r -> ctxr Γ (rste w r)).
{ clear; induction Γ as [|d Γ IH]; intros r Hr H; [exact I|]; destruct H as [H1 H2]; assert (Hr' : okenv (fun n => r (S n))) by (intros n; exact (Hr (S n))).
  split; [exact (IH _ Hr' H1)|exact (LR_rst _ _ _ _ _ _ _ w Hr' H2)]. }
split; [apply sim_cons; [exact He|exact (sim_rst _ _ w _ _ (proj1 Hr))]|split; [exact (K _ _ (proj1 Hr) (proj2 Hr))|exact (LR_rst _ _ _ _ _ _ _ w (proj1 Hr) HA)]].
Qed.
Lemma VE_cons Γ s A G (r : env G) V (c : bcode G V) b v : VE Γ r -> LR s G r A _ c -> okE (Ent b c v) -> VE (Γ ,, A @ s) (cons (Ent b c v) r).
Proof. intros Hr HA He; split; [apply sim_cons; [exact He|exact (proj1 Hr)]|split; [exact (proj2 Hr)|exact HA]]. Qed.
Lemma VE_sim Γ G (r r' : env G) : VE Γ r -> sim r r' -> VE Γ r'.
Proof.
intros [Hr H] Hs; split; [exact (sim_r _ _ _ Hs)|]; revert r r' Hr H Hs; induction Γ as [|d Γ IH]; intros r r' Hr H Hs; [exact I|]; destruct H as [H1 H2].
assert (Hs' : sim (fun n => r (S n)) (fun n => r' (S n))) by (intros n; exact (Hs (S n))); assert (Hr' : okenv (fun n => r (S n))) by (intros n; exact (Hr (S n))).
split; [exact (IH _ _ Hr' H1 Hs')|exact (LR_Q _ _ _ _ _ _ _ _ (sim_r _ _ _ Hs') (LR_sim _ _ _ _ _ _ _ Hs' H2) (proj1 (Hs 0)))].
Qed.
Lemma VE_rst Γ G (r : env G) D (w : D ⊑ G) : VE Γ r -> VE Γ (rste w r).
Proof.
intros [Hr H]; split; [exact (sim_rst _ _ w _ _ Hr)|]; revert r Hr H; induction Γ as [|d Γ IH]; intros r Hr H; [exact I|]; destruct H as [H1 H2].
assert (Hr' : okenv (fun n => r (S n))) by (intros n; exact (Hr (S n))); split; [exact (IH _ Hr' H1)|exact (LR_rst _ _ _ _ _ _ _ w Hr' H2)].
Qed.
Lemma VE_var : forall Γ n A s, in_ctx Γ n A s -> forall G (r : env G), VE Γ r -> LR s G r A _ (ec (r n)).
Proof.
assert (T : forall Γ s A G (r : env G) B s' V (c : bcode G V), VE (Γ ,, A @ s) r -> LR s' G (fun n => r (S n)) B _ c -> LR s' G r (shf B) _ c).
{ intros Δ s0 A0 G r B s' V c Hr H; assert (Hx : REN hid shift (fun n => r (S n)) r) by (intros n; exact (rstE_id _ _ (proj1 Hr (S n)))).
  exact (proj1 renaming _ _ _ _ _ _ H _ hid shift _ _ _ (proj1 (VE_tl _ _ _ _ _ Hr)) (proj1 Hr) Hx (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H))). }
induction 1 as [Δ d s0|Δ d s0 [d' s'] n Hn IH]; intros G r Hr.
- exact (T _ _ _ _ _ _ _ _ _ Hr (proj2 (proj2 Hr))).
- exact (T _ _ _ _ _ _ _ _ _ Hr (IH _ _ (VE_tl _ _ _ _ _ Hr))).
Qed.

(** * Semantic conversion: total families, whose values are valid in valid environments *)
Definition cfam := forall G, env G -> Cd G.
Definition LRf Γ s A (c : cfam) : Prop := forall G (r : env G), VE Γ r -> LR s G r A _ (cc (c G r)).
Record ETy Γ s A B := { tyc : cfam; ty_ok : forall G (r : env G), VE Γ r -> LR s G r A _ (cc (tyc G r)) /\ LR s G r B _ (cc (tyc G r)) /\ cv (inst r A) (inst r B) }.
Definition tfam := forall G, env G -> Pt G.
Record ETm Γ s t u A := { tmc : tfam; tm_ok : forall G (r : env G), VE Γ r -> LR s G r A _ (pc0 (tmc G r)) /\ V2 r t u (pc0 (tmc G r)) (pv0 (tmc G r)) }.
Arguments tyc {Γ s A B}. Arguments ty_ok {Γ s A B}. Arguments tmc {Γ s t u A}. Arguments tm_ok {Γ s t u A}.
Lemma fam_Q Γ s A (c : cfam) G (r : env G) D (w : D ⊑ G) r' : LRf Γ s A c -> VE Γ r -> VE Γ r' -> sim (rste w r) r' -> Q (rc w (cc (c G r))) (cc (c D r')).
Proof. intros H Hr Hr' Hs; exact (irr_sim _ _ _ _ _ _ _ _ _ Hs (LR_rst _ _ _ _ _ _ _ w (proj1 Hr) (H _ _ Hr)) (H _ _ Hr')). Qed.

(** * Products *)
Lemma sim_step X D G (u : X ⊑ D) (w : D ⊑ G) (r : env G) r' : okenv r -> sim (rste w r) r' -> sim (rste (u ∘ w) r) (rste u r').
Proof. intros Hr H n; exact (eqE_trans _ _ _ _ (eqE_sym _ _ _ (rstE_comp _ _ _ u w _ (Hr n))) (eqE_rst _ _ u _ _ (H n))). Qed.
Lemma beta_inst G (r : env G) D (w : D ⊑ G) A s t e : [tApp (Rh w (inst r (tLambda A s t))) (et e) s ⤳* inst (cons e (rste w r)) t].
Proof.
rewrite <- inst_rst; replace (inst (cons e (rste w r)) t) with ((subst_term (up_term_term (sub (rste w r))) t)[(et e)..]).
- apply redalg_one_step; constructor.
- unfold inst; rewrite substSubst_term; apply ext_term; intros [|n]; [reflexivity|].
  change ((shf (sub (rste w r) n))[(et e)..] = sub (rste w r) n); apply Pred.shf_one.
Qed.
Definition gnat {G G0} (w0 : G ⊑ G0) (so : sort) {Va} (a : bcode G0 Va) {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w), bcode D (Vf D w b v)) t (g : forall X (u : X ⊑ G) b (v : Va X (u ∘ w0)), Vf X (u ∘ w0) b v X hid) : Prop :=
  forall X (u : X ⊑ G) b v Y (y : Y ⊑ X), okE (Ent b (rc (u ∘ w0) a) v) ->
  E (rl U_leaf (f X (u ∘ w0) b v) _ _ (f Y (y ∘ u ∘ w0) (Rh y b) (rv U_leaf a X (u ∘ w0) Y y v))) Y y hid
    (Rh y (tApp (Rh u t) b so)) (rv U_leaf (f X (u ∘ w0) b v) X hid Y y (g X u b v)) (Rh y (tApp (Rh u t) b so)) (g Y (y ∘ u) (Rh y b) (rv U_leaf a X (u ∘ w0) Y y v)).
Section Intro.
Context {G G0 : context} (w0 : G ⊑ G0) (so : sort) {Va} (a : bcode G0 Va) {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w), bcode D (Vf D w b v)).
Context {G0' : context} (w0' : G ⊑ G0') {Va'} (a' : bcode G0' Va') {Vf' : forall D (w : D ⊑ G0') (b : term) (v : Va' D w) X, X ⊑ D -> Type}
  (f' : forall D (w : D ⊑ G0') b (v : Va' D w), bcode D (Vf' D w b v)).
Notation P := (cPi G G0 w0 so a f). Notation P' := (cPi G G0' w0' so a' f').
Lemma pi_T_nat t g t' g' : Q P P' -> gnat w0 so a f t g -> gnat w0' so a' f' t' g' ->
  (forall X (u : X ⊑ G) b v b' v', T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' ->
     T (f X (u ∘ w0) b v) (f' X (u ∘ w0') b' v') (tApp (Rh u t) b so) (g X u b v) (tApp (Rh u t') b' so) (g' X u b' v')) -> T P P' t g t' g'.
Proof.
intros HQ Hg Hg' H X u b v b' v' Hb Y y; cbv zeta.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u (proj1 (proj2 HQ))) as Hu.
assert (O : okE (Ent b (rc (u ∘ w0) a) v)) by (split; [apply (Q_i a a); exact (q_l _ _ _ Hu)|apply (T_i a a); exact (e_l _ _ _ Hu Hb)]).
assert (O' : okE (Ent b' (rc (u ∘ w0') a') v')) by (split; [apply (Q_i a' a'); exact (q_r _ _ _ Hu)|apply (T_i a' a'); exact (e_r _ _ _ Hu Hb)]).
pose proof (pi_fnat _ _ _ _ (q_l _ _ _ HQ) _ _ _ _ O Y y) as N; pose proof (pi_fnat _ _ _ _ (q_r _ _ _ HQ) _ _ _ _ O' Y y) as N'.
pose proof (Hg _ _ _ _ _ y O) as K; pose proof (Hg' _ _ _ _ _ y O') as K'; pose proof (T_i a a' (w := u ∘ w0) (w' := u ∘ w0') Hb) as Hb'.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y (pi_Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ Hb')) as M.
pose proof (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ (pi_Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ Hb') (H X u _ _ _ _ Hb')) as L.
split; [exact L|split; [exact (e_trans _ _ _ _ M N' L K')|split; [exact (e_trans _ _ _ _ (q_sym _ _ _ N) M (e_sym _ _ _ N K) L)|]]].
exact (e_trans _ _ _ _ (q_sym _ _ _ N) (q_trans _ _ _ _ M N') (e_sym _ _ _ N K) (e_trans _ _ _ _ M N' L K')).
Qed.
End Intro.

Section Pi.
Context (Γ : context) (sA s' : sort) (ca cb : cfam).
Definition bnd {G} (r : env G) D (w : D ⊑ G) b (v : cV (ca G r) D w) : env D := cons (Ex b (ca G r) w v) (rste w r).
Definition Pi {G} (r : env G) := cPi G G hid sA (cc (ca G r)) (fun D w b v => cc (cb D (bnd r D w b v))).
Context (A B : term) (HA : LRf Γ sA A ca) (HB : LRf (Γ ,, A @ sA) s' B cb).
Lemma bnd_VE G (r : env G) D (w : D ⊑ G) b v : VE Γ r -> okE (Ex b (ca G r) w v) -> VE (Γ ,, A @ sA) (bnd r D w b v).
Proof. intros Hr He; exact (VE_ext _ _ _ _ _ _ w _ _ b v Hr (HA _ _ Hr) He). Qed.
Lemma Pi_ok G (r : env G) : VE Γ r -> wf (Pi r) /\ LR s' G r (tProd A sA B) _ (pc s' (Pi r)).
Proof.
intros Hr; apply (lrPi_free s' G r A sA B G hid _ (cc (ca G r)) _ (fun D w b v => cc (cb D (bnd r D w b v)))); [exact (proj1 Hr)| |].
- exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (HA _ _ Hr) (q_sym _ _ _ (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HA _ _ Hr))))).
- intros D w b v He; exact (HB _ _ (bnd_VE _ _ _ w b v Hr He)).
Qed.
Lemma bnd_sim G (r : env G) D (w : D ⊑ G) r' X (u : X ⊑ D) b v b' v' : VE Γ r -> VE Γ r' -> sim (rste w r) r' ->
  T (rc (u ∘ w) (cc (ca G r))) (rc u (cc (ca D r'))) b v b' v' -> eqE (Ex b (ca G r) (u ∘ w) v) (Ex b' (ca D r') u v') /\ sim (bnd r X (u ∘ w) b v) (bnd r' X u b' v').
Proof.
intros Hr Hr' Hs Hb; pose proof (fam_Q _ _ _ _ _ _ _ w _ HA Hr Hr' Hs) as Ha; pose proof (Q_e (cc (ca G r)) (cc (ca D r')) (w := w) (w' := hid)) as K.
assert (Ha' : Q (rc (u ∘ w) (cc (ca G r))) (rc u (cc (ca D r')))).
{ refine (Q_i _ _ (Eq_rst _ _ _ _ _ _ _ _ _ u (K _))); exact (q_trans _ _ _ _ Ha (q_sym _ _ _ (Q_hid _ _ _ (q_r _ _ _ Ha)))). }
assert (He : eqE (Ex b (ca G r) (u ∘ w) v) (Ex b' (ca D r') u v')) by exact (conj Ha' Hb).
split; [exact He|]; apply sim_cons; [exact He|exact (sim_step _ _ _ u w _ _ (proj1 Hr) Hs)].
Qed.
(* the code of the product is natural in the environment *)
Lemma Pi_Q G (r : env G) D (w : D ⊑ G) r' : VE Γ r -> VE Γ r' -> sim (rste w r) r' -> Q (rc w (Pi r)) (Pi r').
Proof.
intros Hr Hr' Hs; pose proof (proj1 (Pi_ok _ _ Hr)) as H1; pose proof (proj1 (Pi_ok _ _ Hr')) as H2.
pose proof (fam_Q _ _ _ _ _ _ _ w _ HA Hr Hr' Hs) as Ha.
apply (pi_Q_intro w sA (cc (ca G r)) (fun D w b v => cc (cb D (bnd r D w b v))) hid (cc (ca D r')) (fun D w b v => cc (cb D (bnd r' D w b v)))).
- exact (q_trans _ _ _ _ Ha (q_sym _ _ _ (Q_hid _ _ _ (q_r _ _ _ Ha)))).
- exact (pi_fnat w sA (cc (ca G r)) (fun D w b v => cc (cb D (bnd r D w b v))) (Q_rst _ _ _ _ _ _ w H1)).
- exact (pi_fnat _ _ _ _ H2).
- intros X u b v b' v' Hb; destruct (bnd_sim _ _ _ w _ _ u _ _ _ _ Hr Hr' Hs Hb) as [He Hse].
  exact (irr_sim _ _ _ _ _ _ _ _ _ Hse (HB _ _ (bnd_VE _ _ _ (u ∘ w) b v Hr (eqE_l _ _ _ He))) (HB _ _ (bnd_VE _ _ _ u b' v' Hr' (eqE_r _ _ _ He)))).
Qed.
Lemma bnd_nat G (r : env G) X (u : X ⊑ G) b v Y (y : Y ⊑ X) : VE Γ r -> okE (Ex b (ca G r) u v) ->
  okE (Ex (Rh y b) (ca G r) (y ∘ u) (rv U_leaf (cc (ca G r)) X u Y y v)) /\
  sim (rste y (bnd r X u b v)) (bnd r Y (y ∘ u) (Rh y b) (rv U_leaf (cc (ca G r)) X u Y y v)).
Proof.
intros Hr Hb; set (a := cc (ca G r)) in *; pose proof (Q_e a a (proj1 Hb)) as Hq; pose proof (T_e a a (proj2 Hb)) as Hb1.
assert (Hb2 : okE (Ex (Rh y b) (ca G r) (y ∘ u) (rv U_leaf a X u Y y v))).
{ split; [exact (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ y Hq))|exact (T_i a a (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ Hq Hb1))]. }
split; [exact Hb2|]; intros [|n]; [|exact (rstE_comp _ _ _ y u _ (proj1 Hr n))]; split; [exact (Q_rcc _ _ a _ u _ y (proj1 Hb))|].
apply (eq_ind _ (fun z : cV (ca G r) Y (y ∘ u) => T (rc y (rc u a)) (rc (y ∘ u) a) (Rh y b) (res (rc u a) y v) (Rh y b) z)) with (2 := rv_rc _ _ a _ u _ hid _ y v).
exact (proj2 (EQ_rcc _ _ a _ u _ y b v (proj1 Hb) (proj2 Hb))).
Qed.
Lemma bnd_inst G (r : env G) X (u : X ⊑ G) b v Y (y : Y ⊑ X) v' t : inst (bnd r Y (y ∘ u) (Rh y b) v') t = Rh y (inst (bnd r X u b v) t).
Proof. rewrite <- inst_rst; unfold inst; apply ext_term; intros [|n]; [reflexivity|]; symmetry; exact (Rh_comp _ _ _ y u _). Qed.
End Pi.

(** ** Abstraction *)
Section Lam.
Context (Γ : context) (sA s' : sort) (ca : cfam) (mt : tfam) (A B : term) (HA : LRf Γ sA A ca).
Notation cb := (fun G r => mkCd (pc0 (mt G r))).
Context (HB : LRf (Γ ,, A @ sA) s' B cb).
Definition lamv {G} (r : env G) := fun D (w : D ⊑ G) b (v : cV (ca G r) D w) => pv0 (mt D (bnd ca r D w b v)).
Definition ok2 t u := forall G (r : env G), VE (Γ ,, A @ sA) r -> V2 r t u (pc0 (mt G r)) (pv0 (mt G r)).
Lemma lam_gnat t G (r : env G) D (w : D ⊑ G) A1 : ok2 t t -> VE Γ r ->
  gnat w sA (cc (ca G r)) (fun D w b v => cc (cb D (bnd ca r D w b v))) (Rh w (inst r (tLambda A1 sA t))) (fun X u => lamv r X (u ∘ w)).
Proof.
intros Ht Hr X u b v Y y Hb; pose proof (bnd_VE _ _ _ _ HA _ _ _ (u ∘ w) b v Hr Hb) as V1.
destruct (bnd_nat Γ ca _ r _ (u ∘ w) b v _ y Hr Hb) as [Hb2 Hs]; pose proof (bnd_VE _ _ _ _ HA _ _ _ (y ∘ u ∘ w) _ _ Hr Hb2) as V3.
pose proof (HB _ _ V1) as L1; pose proof (irr_sim _ _ _ _ _ _ _ _ _ Hs (LR_rst _ _ _ _ _ _ _ y (proj1 V1) L1) (HB _ _ V3)) as HQ.
pose proof (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs HQ (Vd_rst _ _ _ _ _ _ _ y (proj1 V1) (LR_wf _ _ _ _ _ _ L1) (proj1 (Ht _ _ V1))) (proj1 (Ht _ _ V3))) as K.
rewrite inst_rst, (bnd_inst _ _ _ _ (u ∘ w) b v _ y) in K; rewrite Rh_comp.
pose proof (Rh_red _ _ y _ _ (beta_inst _ r _ (u ∘ w) A1 sA t (Ex b (ca G r) (u ∘ w) v))) as R.
refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (Q_l_iff _ _ (cc (cb X (bnd ca r X (u ∘ w) b v))) _ _ _ y) HQ) R R _).
exact (proj1 (T_l_iff _ _ (cc (cb X (bnd ca r X (u ∘ w) b v))) _ _ _ y _ _ _ _) K).
Qed.
Lemma lam_T t u A1 A2 G (r : env G) D (w : D ⊑ G) r' : ok2 t u -> ok2 t t -> ok2 u u -> VE Γ r -> VE Γ r' -> sim (rste w r) r' ->
  T (rc w (Pi sA ca cb r)) (Pi sA ca cb r') (Rh w (inst r (tLambda A1 sA t))) (res (Pi sA ca cb r) w (lamv r)) (inst r' (tLambda A2 sA u)) (lamv r').
Proof.
intros H Ht Hu Hr Hr' Hs.
pose proof (lam_gnat u _ r' _ hid A2 Hu Hr') as N2; rewrite Rh_id in N2.
refine (pi_T_nat w sA (cc (ca G r)) (fun D w b v => cc (cb D (bnd ca r D w b v))) hid (cc (ca D r')) (fun D w b v => cc (cb D (bnd ca r' D w b v)))
  _ (fun X u => lamv r X (u ∘ w)) _ _ (Pi_Q _ _ _ _ _ _ _ HA HB _ _ _ w _ Hr Hr' Hs) (lam_gnat t _ r _ w A1 Ht Hr) N2 _).
intros X x b v b' v' Hb; destruct (bnd_sim _ _ _ _ HA _ _ _ w _ _ x _ _ _ _ Hr Hr' Hs Hb) as [He Hse].
pose proof (bnd_VE _ _ _ _ HA _ _ _ (x ∘ w) b v Hr (eqE_l _ _ _ He)) as V1; pose proof (bnd_VE _ _ _ _ HA _ _ _ x b' v' Hr' (eqE_r _ _ _ He)) as V3.
pose proof (irr_sim _ _ _ _ _ _ _ _ _ Hse (HB _ _ V1) (HB _ _ V3)) as HQ; destruct (H _ _ V1) as (_&K2&K3).
pose proof (e_trans _ _ _ _ (q_l _ _ _ HQ) HQ K3 (Vd_rel _ _ _ _ _ _ _ _ _ _ Hse HQ K2 (proj1 (Hu _ _ V3)))) as K.
rewrite Rh_comp; exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ (beta_inst _ r _ (x ∘ w) A1 sA t (Ex b (ca G r) (x ∘ w) v)) (beta_inst _ r' _ x A2 sA u (Ex b' (ca D r') x v')) K).
Qed.
Lemma lam_Vd t A1 G (r : env G) : ok2 t t -> VE Γ r -> Vd r (tLambda A1 sA t) (Pi sA ca cb r) (lamv r).
Proof.
intros Ht Hr; split.
- refine (vlA G r _ G hid sA _ (cc (ca G r)) _ (fun D w b v => cc (cb D (bnd ca r D w b v))) (lamv r) _); intros D w b v Hb; pose proof (bnd_VE _ _ _ _ HA _ _ _ w b v Hr Hb) as V1.
  refine (VAL_red_gen _ _ _ _ _ _ (proj1 (proj1 (Ht _ _ V1))) (proj1 V1) _ _ None id (proj1 V1) _ (sim_REN _ _ _ (proj1 V1) (proj1 V1))).
  rewrite rinstId'_term.
  assert (e : (ren_term (upRen_term_term shift) t)[(tRel 0)..] = t) by (rewrite renSubst_term; rewrite <- (instId'_term t) at 2; apply ext_term; now intros [|n]).
  refine (eq_ind _ (fun z => red _ _ None z) (rBeta _ _ sA _ (tRel 0)) _ e).
- split; [pose proof (lam_T t t A1 A1 _ r _ hid (rste hid r) Ht Ht Ht Hr (VE_rst _ _ _ _ hid Hr) (sim_rst _ _ hid _ _ (proj1 Hr))) as K; rewrite Rh_id in K|].
  + exact (e_l _ _ _ (Pi_Q _ _ _ _ _ _ _ HA HB _ _ _ hid _ Hr (VE_rst _ _ _ _ hid Hr) (sim_rst _ _ hid _ _ (proj1 Hr))) K).
  + intros D w r' Hs; pose proof (VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) Hs) as Hr'.
    exact (mix2 _ _ (Pi_Q _ _ _ _ _ _ _ HA HB _ _ _ w _ Hr Hr' Hs) (lam_T t t A1 A1 _ r _ w r' Ht Ht Ht Hr Hr' Hs)).
Qed.
Lemma lam_V2 t u A1 A2 G (r : env G) : ok2 t u -> VE Γ r -> V2 r (tLambda A1 sA t) (tLambda A2 sA u) (Pi sA ca cb r) (lamv r).
Proof.
intros H Hr; assert (Ht : ok2 t t) by (intros X x Hx; exact (V2_l _ _ _ _ _ _ _ (H _ _ Hx))).
assert (Hu : ok2 u u) by (intros X x Hx; pose proof (LR_wf _ _ _ _ _ _ (HB _ _ Hx)) as Hc; exact (V2_l _ _ _ _ _ _ _ (V2_sym _ _ _ _ _ _ _ Hc (H _ _ Hx)))).
split; [now apply lam_Vd|split; [now apply lam_Vd|]].
pose proof (lam_T t u A1 A2 _ r _ hid (rste hid r) H Ht Hu Hr (VE_rst _ _ _ _ hid Hr) (sim_rst _ _ hid _ _ (proj1 Hr))) as K; rewrite inst_rst, !Rh_id in K.
exact (mix2 _ _ (Pi_Q _ _ _ _ _ _ _ HA HB _ _ _ hid _ Hr (VE_rst _ _ _ _ hid Hr) (sim_rst _ _ hid _ _ (proj1 Hr))) K).
Qed.
End Lam.
