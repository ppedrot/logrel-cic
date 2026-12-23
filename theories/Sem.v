(* Semantic judgements, and the rules for products. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel IdRel LR Subst Irr Valid.
Section Gt.
Context {GT : GenTyping}.


(** * Valid environments *)
Record Cd G := mkCd { cV : forall D, D ⊑ G -> Type; cc : bcode G cV }.
Record Pt G := mkPt { pV0 : forall D, D ⊑ G -> Type; pc0 : bcode G pV0; pv0 : pV0 G hid }.
Arguments mkCd {G cV}. Arguments cV {G}. Arguments cc {G}. Arguments mkPt {G pV0}. Arguments pV0 {G}. Arguments pc0 {G}. Arguments pv0 {G}.
Fixpoint ctxr (Γ : context) {G} (r : env G) : Prop := match Γ with
| nil => True | Datatypes.cons d Γ => ctxr Γ (fun n => r (S n)) /\ LR (decl_sort d) G (fun n => r (S n)) (decl_type d) _ (ec (r 0)) end.
Definition VE (Γ : context) {G} (r : env G) : Prop := okenv r /\ ctxr Γ r.
Notation Ex b c w v := (@Ent _ _ b (fun X y => cV c X (y ∘ w)) (rc w (cc c)) v).
Lemma VE_tl Γ s A G (r : env G) : VE (Γ ,, A @ s) r -> VE Γ (fun n => r (S n)).
Proof. intros [Hr [H _]]; split; [intros n; exact (Hr (S n))|exact H]. Qed.
Lemma VE_ext Γ s A G (r : env G) D (w : D ⊑ G) V (c : bcode G V) b v : VE Γ r -> LR s G r A _ c -> okE (@Ent _ _ b (fun X y => V X (y ∘ w)) (rc w c) v) ->
  VE (Γ ,, A @ s) (cons (@Ent _ _ b (fun X y => V X (y ∘ w)) (rc w c) v) (rste w r)).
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

(** * From validity to judgements *)
(* the instance of the body of a binder *)
Definition upi {G} (r : env G) t : term := subst_term (up_term_term (sub r)) t.
Lemma inst_cons G (r : env G) e t : inst (cons e r) t = (upi r t)[(et e)..].
Proof. unfold inst, upi; rewrite substSubst_term; apply ext_term; intros [|n]; [reflexivity|]; symmetry; change ((shf (sub r n))[(et e)..] = sub r n); apply Pred.shf_one. Qed.
Lemma upi_rst D G (w : D ⊑ G) (r : env G) t : upi (rste w r) t = Rb w (upi r t).
Proof.
unfold upi, Rb; rewrite substRen_term; apply ext_term; intros [|n]; [reflexivity|]; cbn; unfold funcomp; cbn.
unfold sub; cbn; unfold rste, rstE; cbn; unfold Rh, Pred.R; rewrite !renRen_term; now apply extRen_term.
Qed.
Lemma LR_Tcv so G (r : env G) A V (c : bcode G V) : okenv r -> LR so G r A _ c -> Tcv G (inst r A) (ty c G hid).
Proof. intros Hr H; exact (LR_TS _ _ _ _ _ _ H Hr G hid r (fun n => rstE_id _ _ (Hr n))). Qed.
Lemma Vd_ttm so G (r : env G) t A V (c : bcode G V) v : okenv r -> LR so G r A _ c -> Vd r t c v -> ttm G (inst r A) (inst r t).
Proof. intros Hr H [_ [Ht _]]; exact (ttm_conv _ _ _ _ (tcv_l _ _ _ _ (escape _ _ _ (LR_wf _ _ _ _ _ _ H) Ht)) (Tcv_sym _ _ _ (LR_Tcv _ _ _ _ _ _ Hr H))). Qed.
Lemma V2_tcv so G (r : env G) t u A V (c : bcode G V) v : okenv r -> LR so G r A _ c -> V2 r t u c v -> tcv G (inst r A) (inst r t) (inst r u).
Proof. intros Hr H (_&_&K); exact (tcv_conv _ _ _ _ _ (escape _ _ _ (LR_wf _ _ _ _ _ _ H) K) (Tcv_sym _ _ _ (LR_Tcv _ _ _ _ _ _ Hr H))). Qed.
(* a valid environment may be extended with a fresh variable: it gives the instances of terms under a binder *)
Lemma fresh Γ s A G (r : env G) V (c : bcode G V) C : VE Γ r -> LR s G r A _ c -> Tcv G C (inst r A) ->
  exists (KC : Tcv G C C) (r1 : env (cex G C KC)), VE (Γ ,, A @ s) r1 /\ (forall n, r1 (S n) = rstE (nxt G C KC) (r n)) /\ forall t, inst r1 t = upi r t.
Proof.
intros Hr HA HC; pose proof (Tcv_l _ _ _ HC) as KC; exists KC; pose proof (Tcv_trans _ _ _ _ HC (LR_Tcv _ _ _ _ _ _ (proj1 Hr) HA)) as E0.
pose proof (Tcv_Rh _ _ (nxt G C KC) _ _ E0) as E1; rewrite Rh_nxt, (fn (ty c) G hid _ (nxt G C KC)) in E1.
pose proof (N0_conv _ _ _ _ _ (N0_ne _ _ _ _ (ncv_var0 G C KC)) E1) as N; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ (nxt G C KC) (LR_wf _ _ _ _ _ _ HA)) as Hu.
assert (He : okE (@Ent _ _ (tRel 0) (fun X y => V X (y ∘ nxt G C KC)) (rc (nxt G C KC) c) (dv U_leaf c _ (nxt G C KC) (tmf (tRel 0))))) by exact (conj (Q_i c c Hu) (T_i c c (neu _ _ _ Hu _ _ N))).
eexists; split; [exact (VE_ext _ _ _ _ _ _ (nxt G C KC) _ _ _ _ Hr HA He)|split; [reflexivity|]].
intros t; rewrite inst_sb; apply sb_nxt.
Qed.

(** * Semantic conversion: families of codes and values, over valid environments *)
(* they take the proof that the environment is valid; by [fam_Q] and [tm_rel], the result does not depend on it *)
Definition cfam Γ := forall G (r : env G), VE Γ r -> Cd G.
Definition LRf Γ s A (c : cfam Γ) : Prop := forall G (r : env G) (H : VE Γ r), LR s G r A _ (cc (c G r H)).
Record ETy Γ s A B := { tyc : cfam Γ; ty_ok : forall G (r : env G) (H : VE Γ r), LR s G r A _ (cc (tyc G r H)) /\ LR s G r B _ (cc (tyc G r H)) /\ Tcv G (inst r A) (inst r B) }.
Definition tfam Γ := forall G (r : env G), VE Γ r -> Pt G.
Record ETm Γ s t u A := { tmc : tfam Γ; tm_ok : forall G (r : env G) (H : VE Γ r), LR s G r A _ (pc0 (tmc G r H)) /\ V2 r t u (pc0 (tmc G r H)) (pv0 (tmc G r H)) }.
Arguments tyc {Γ s A B}. Arguments ty_ok {Γ s A B}. Arguments tmc {Γ s t u A}. Arguments tm_ok {Γ s t u A}.
Lemma fam_Q Γ s A (c : cfam Γ) G (r : env G) D (w : D ⊑ G) r' (Hr : VE Γ r) (Hr' : VE Γ r') : LRf Γ s A c -> sim (rste w r) r' -> Q (rc w (cc (c G r Hr))) (cc (c D r' Hr')).
Proof. intros H Hs; exact (irr_sim _ _ _ _ _ _ _ _ _ Hs (LR_rst _ _ _ _ _ _ _ w (proj1 Hr) (H _ _ Hr)) (H _ _ Hr')). Qed.
Lemma tm_rel Γ s t A (e : ETm Γ s t t A) G (r r' : env G) (Hr : VE Γ r) (Hr' : VE Γ r') : sim r r' ->
  Q (pc0 (tmc e G r Hr)) (pc0 (tmc e G r' Hr')) /\ T (pc0 (tmc e G r Hr)) (pc0 (tmc e G r' Hr')) (inst r t) (pv0 (tmc e G r Hr)) (inst r' t) (pv0 (tmc e G r' Hr')).
Proof.
intros Hs; destruct (tm_ok e _ _ Hr) as [H1 [H2 _]], (tm_ok e _ _ Hr') as [K1 [K2 _]].
pose proof (irr_sim _ _ _ _ _ _ _ _ _ Hs H1 K1) as HQ; split; [exact HQ|exact (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs HQ H2 K2)].
Qed.
(* in particular, for two proofs that the same environment is valid *)
Corollary tm_irr Γ s t A (e : ETm Γ s t t A) G (r : env G) (Hr Hr' : VE Γ r) : EQ (inst r t) (pc0 (tmc e G r Hr)) (pv0 (tmc e G r Hr)) (pc0 (tmc e G r Hr')) (pv0 (tmc e G r Hr')).
Proof. exact (tm_rel _ _ _ _ e _ _ _ Hr Hr' (proj1 Hr)). Qed.

(** * Products *)
(* the arguments of semantic products: valid ones, and their relation *)
Definition KE {G V} (c : bcode G V) : KT V := fun D w b v b' v' => eqE (Ent b (rc w c) v) (Ent b' (rc w c) v').
Notation KX b c w v := (KE (cc c) _ w b v b v).
Lemma KE_ok G G0 (w0 : G ⊑ G0) V (c : bcode G0 V) : wf (rc w0 c) -> Kok w0 c (KE c).
Proof.
intros Hc X u b v b' v'; split; [intros [_ H]; exact (T_e c c H)|intros H; split; [|exact (T_i c c H)]].
exact (Q_i c c (Eq_rst _ _ _ _ _ _ _ _ _ u (Q_e c c Hc))).
Qed.
Lemma sim_step X D G (u : X ⊑ D) (w : D ⊑ G) (r : env G) r' : okenv r -> sim (rste w r) r' -> sim (rste (u ∘ w) r) (rste u r').
Proof. intros Hr H n; exact (eqE_trans _ _ _ _ (eqE_sym _ _ _ (rstE_comp _ _ _ u w _ (Hr n))) (eqE_rst _ _ u _ _ (H n))). Qed.
Definition gnat {G G0} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) t (g : forall X (u : X ⊑ G) b (v : Va X (u ∘ w0)) (k : Ka X (u ∘ w0) b v b v), Vf X (u ∘ w0) b v k X hid) : Prop :=
  forall X (u : X ⊑ G) b v Y (y : Y ⊑ X) k k1, okE (Ent b (rc (u ∘ w0) a) v) ->
  E (rl U_leaf (f X (u ∘ w0) b v k) _ _ (f Y (y ∘ u ∘ w0) (Rh y b) (rv U_leaf a X (u ∘ w0) Y y v) k1)) Y y hid
    (Rh y (tApp (Rh u t) b)) (rv U_leaf (f X (u ∘ w0) b v k) X hid Y y (g X u b v k)) (Rh y (tApp (Rh u t) b)) (g Y (y ∘ u) (Rh y b) (rv U_leaf a X (u ∘ w0) Y y v) k1).
Section Intro.
Context {G : con} {Bf : bfam G} {G0 : con} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)).
Context {Bf' : bfam G} {G0' : con} (w0' : G ⊑ G0') {Va'} (a' : bcode G0' Va') {Ka' : KT Va'} {Vf' : forall D (w : D ⊑ G0') (b : term) (v : Va' D w) (k : Ka' D w b v b v) X, X ⊑ D -> Type}
  (f' : forall D (w : D ⊑ G0') b (v : Va' D w) (k : Ka' D w b v b v), bcode D (Vf' D w b v k)).
Notation P := (cPi G Bf G0 w0 a f). Notation P' := (cPi G Bf' G0' w0' a' f').
Lemma pi_T_nat t g t' g' : Sq P P' -> ttm G (ty P G hid) t -> ttm G (ty P' G hid) t' -> gnat w0 a f t g -> gnat w0' a' f' t' g' ->
  (forall X (u : X ⊑ G) b v b' v', T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k',
     T (f X (u ∘ w0) b v k) (f' X (u ∘ w0') b' v' k') (tApp (Rh u t) b) (g X u b v k) (tApp (Rh u t') b') (g' X u b' v' k')) -> T P P' t g t' g'.
Proof.
intros HQ Tg Tg' Hg Hg' H; apply (Se U_leaf P P' _ _ _ HQ); split; [exact (pi_tcv _ _ _ _ _ _ t g t' g' HQ Tg Tg' H)|]; intros X u b v b' v' Hb Y y k k1 k' k1'; cbv zeta.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u (proj1 HQ)) as Hu.
assert (O : okE (Ent b (rc (u ∘ w0) a) v)) by (split; [apply (Q_i a a); exact (q_l _ _ _ Hu)|apply (T_i a a); exact (e_l _ _ _ Hu Hb)]).
assert (O' : okE (Ent b' (rc (u ∘ w0') a') v')) by (split; [apply (Q_i a' a'); exact (q_r _ _ _ Hu)|apply (T_i a' a'); exact (e_r _ _ _ Hu Hb)]).
pose proof (pi_fnat _ _ _ (S_l w0 a f w0' a' f' HQ) _ _ _ _ O Y y k k1) as N; pose proof (pi_fnat _ _ _ (S_r w0 a f w0' a' f' HQ) _ _ _ _ O' Y y k' k1') as N'.
pose proof (Hg _ _ _ _ _ y k k1 O) as K; pose proof (Hg' _ _ _ _ _ y k' k1' O') as K'; pose proof (T_i a a' (w := u ∘ w0) (w' := u ∘ w0') Hb) as Hb'.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y (pi_Q _ _ _ _ _ _ _ _ _ _ _ _ HQ Hb' k k')) as M.
pose proof (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ (pi_Q _ _ _ _ _ _ _ _ _ _ _ _ HQ Hb' k k') (H X u _ _ _ _ Hb' k k')) as L.
split; [exact L|split; [exact (e_trans _ _ _ _ M N' L K')|split; [exact (e_trans _ _ _ _ (q_sym _ _ _ N) M (e_sym _ _ _ N K) L)|]]].
exact (e_trans _ _ _ _ (q_sym _ _ _ N) (q_trans _ _ _ _ M N') (e_sym _ _ _ N K) (e_trans _ _ _ _ M N' L K')).
Qed.
End Intro.

Section Pi.
Context {Γ : context} {sA s' : sort} {ca : cfam Γ} {A : term} (HA : LRf Γ sA A ca).
Definition bnd {G} {r : env G} (Hr : VE Γ r) D (w : D ⊑ G) b (v : cV (ca G r Hr) D w) : env D := cons (Ex b (ca G r Hr) w v) (rste w r).
Lemma bnd_VE G (r : env G) (Hr : VE Γ r) D (w : D ⊑ G) b v : okE (Ex b (ca G r Hr) w v) -> VE (Γ ,, A @ sA) (bnd Hr D w b v).
Proof. intros He; exact (VE_ext _ _ _ _ _ _ w _ _ b v Hr (HA _ _ Hr) He). Qed.
Context (cb : cfam (Γ ,, A @ sA)) (B : term).
(* the codomain is only defined on valid arguments, as they extend a valid environment *)
Definition Pi {G} {r : env G} (Hr : VE Γ r) :=
  cPi G (bdf (upi r B)) G hid (cc (ca G r Hr)) (fun D w b v (k : KX b (ca G r Hr) w v) => cc (cb D (bnd Hr D w b v) (bnd_VE _ _ Hr _ w b v k))).
Context (HB : LRf (Γ ,, A @ sA) s' B cb).
Lemma Pi_coB G (r : env G) (Hr : VE Γ r) : coB U_leaf (bdf (upi r B)) hid (cc (ca G r Hr)) _ (fun D w b v (k : KX b (ca G r Hr) w v) => cc (cb D (bnd Hr D w b v) (bnd_VE _ _ Hr _ w b v k))) G hid.
Proof.
split; intros X u.
- destruct (fresh _ _ _ _ _ _ _ (ty (cc (ca G r Hr)) X u) (VE_rst _ _ _ _ u Hr) (LR_rst _ _ _ _ _ _ _ u (proj1 Hr) (HA _ _ Hr))) as (KC&r1&V1&_&E1).
  { apply Tcv_sym; pose proof (LR_Tcv _ _ _ _ _ _ (proj1 (VE_rst _ _ _ _ u Hr)) (LR_rst _ _ _ _ _ _ _ u (proj1 Hr) (HA _ _ Hr))) as K; rewrite ty_rc in K; exact K. }
  pose proof (Tcv_l _ _ _ (LR_Tcv _ _ _ _ _ _ (proj1 V1) (HB _ _ V1))) as K; rewrite E1, upi_rst in K; exact K.
- intros b v k; pose proof (bnd_VE _ _ Hr _ u b v k) as V1; pose proof (LR_Tcv _ _ _ _ _ _ (proj1 V1) (HB _ _ (bnd_VE _ _ Hr _ u b v k))) as K.
  unfold bnd at 1 in K; rewrite inst_cons, upi_rst in K; exact (Tcv_sym _ _ _ K).
Qed.
Lemma Pi_plo G (r : env G) (Hr : VE Γ r) : plo s' (Pi Hr).
Proof. destruct s'; [exact I|]; intros X u b v k; exact (prop_pl _ _ _ _ _ (HB _ _ (bnd_VE _ _ Hr _ u b v k))). Qed.
Lemma Pi_ok G (r : env G) (Hr : VE Γ r) : Sq (Pi Hr) (Pi Hr) /\ LR s' G r (tProd A B) _ (pc s' (Pi Hr)).
Proof.
refine (let K := lrPi_free s' sA G r A B (bdf (upi r B)) G hid _ (cc (ca G r Hr)) _ _ (fun D w b v (k : KX b (ca G r Hr) w v) => cc (cb D (bnd Hr D w b v) (bnd_VE _ _ Hr _ w b v k))) (proj1 Hr) (KE_ok _ _ hid _ (cc (ca G r Hr)) (LR_wf _ _ _ _ _ _ (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (HA _ _ Hr) (q_sym _ _ _ (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HA _ _ Hr))))))) (Pi_coB _ _ Hr) _ _ in conj (proj1 K) (proj2 K (Pi_plo _ _ Hr))).
- exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (HA _ _ Hr) (q_sym _ _ _ (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HA _ _ Hr))))).
- intros D w b v k He; exact (HB _ _ (bnd_VE _ _ Hr _ w b v k)).
Qed.
Lemma bnd_sim G (r : env G) D (w : D ⊑ G) r' (Hr : VE Γ r) (Hr' : VE Γ r') X (u : X ⊑ D) b v b' v' : sim (rste w r) r' ->
  T (rc (u ∘ w) (cc (ca G r Hr))) (rc u (cc (ca D r' Hr'))) b v b' v' -> eqE (Ex b (ca G r Hr) (u ∘ w) v) (Ex b' (ca D r' Hr') u v') /\ sim (bnd Hr X (u ∘ w) b v) (bnd Hr' X u b' v').
Proof.
intros Hs Hb; pose proof (fam_Q _ _ _ _ _ _ _ w _ Hr Hr' HA Hs) as Ha; pose proof (Q_e (cc (ca G r Hr)) (cc (ca D r' Hr')) (w := w) (w' := hid)) as K.
assert (Ha' : Q (rc (u ∘ w) (cc (ca G r Hr))) (rc u (cc (ca D r' Hr')))).
{ refine (Q_i _ _ (Eq_rst _ _ _ _ _ _ _ _ _ u (K _))); exact (q_trans _ _ _ _ Ha (q_sym _ _ _ (Q_hid _ _ _ (q_r _ _ _ Ha)))). }
assert (He : eqE (Ex b (ca G r Hr) (u ∘ w) v) (Ex b' (ca D r' Hr') u v')) by exact (conj Ha' Hb).
split; [exact He|]; apply sim_cons; [exact He|exact (sim_step _ _ _ u w _ _ (proj1 Hr) Hs)].
Qed.
(* the code of the product is natural in the environment; the case of the identity weakening gives independence from the proof *)
Lemma Pi_Q G (r : env G) D (w : D ⊑ G) r' (Hr : VE Γ r) (Hr' : VE Γ r') : sim (rste w r) r' -> Sq (rc w (Pi Hr)) (Pi Hr').
Proof.
intros Hs; pose proof (proj1 (Pi_ok _ _ Hr)) as H1; pose proof (proj1 (Pi_ok _ _ Hr')) as H2; pose proof (S_rst _ _ _ _ _ _ _ w H1) as H1w.
pose proof (fam_Q _ _ _ _ _ _ _ w _ Hr Hr' HA Hs) as Ha.
refine (pi_Q_intro w (cc (ca G r Hr)) (fun D w b v (k : KX b (ca G r Hr) w v) => cc (cb D (bnd Hr D w b v) (bnd_VE _ _ Hr _ w b v k)))
  hid (cc (ca D r' Hr')) (fun X w b v (k : KX b (ca D r' Hr') w v) => cc (cb X (bnd Hr' X w b v) (bnd_VE _ _ Hr' _ w b v k))) _ _ _ _ _ _ _ _).
- exact (q_trans _ _ _ _ Ha (q_sym _ _ _ (Q_hid _ _ _ (q_r _ _ _ Ha)))).
- exact (pi_Kv _ _ _ H1w).
- exact (pi_Kv _ _ _ H2).
- exact (pi_fnat _ _ _ H1w).
- exact (pi_fnat _ _ _ H2).
- exact (pi_coB _ _ _ H1w).
- exact (pi_coB _ _ _ H2).
- intros X u b v b' v' Hb k k'; destruct (bnd_sim _ _ _ w _ Hr Hr' _ u _ _ _ _ Hs Hb) as [_ Hse].
  exact (irr_sim _ _ _ _ _ _ _ _ _ Hse (HB _ _ (bnd_VE _ _ Hr _ (u ∘ w) b v k)) (HB _ _ (bnd_VE _ _ Hr' _ u b' v' k'))).
Qed.
Lemma bnd_nat G (r : env G) (Hr : VE Γ r) X (u : X ⊑ G) b v Y (y : Y ⊑ X) : okE (Ex b (ca G r Hr) u v) ->
  okE (Ex (Rh y b) (ca G r Hr) (y ∘ u) (rv U_leaf (cc (ca G r Hr)) X u Y y v)) /\
  sim (rste y (bnd Hr X u b v)) (bnd Hr Y (y ∘ u) (Rh y b) (rv U_leaf (cc (ca G r Hr)) X u Y y v)).
Proof.
intros Hb; set (a := cc (ca G r Hr)) in *; pose proof (Q_e a a (proj1 Hb)) as Hq; pose proof (T_e a a (proj2 Hb)) as Hb1.
assert (Hb2 : okE (Ex (Rh y b) (ca G r Hr) (y ∘ u) (rv U_leaf a X u Y y v))).
{ split; [exact (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ y Hq))|exact (T_i a a (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ Hq Hb1))]. }
split; [exact Hb2|]; intros [|n]; [|exact (rstE_comp _ _ _ y u _ (proj1 Hr n))]; split; [exact (Q_rcc _ _ a _ u _ y (proj1 Hb))|].
apply (eq_ind _ (fun z : cV (ca G r Hr) Y (y ∘ u) => T (rc y (rc u a)) (rc (y ∘ u) a) (Rh y b) (res (rc u a) y v) (Rh y b) z)) with (2 := rv_rc _ _ a _ u _ hid _ y v).
exact (proj2 (EQ_rcc _ _ a _ u _ y b v (proj1 Hb) (proj2 Hb))).
Qed.
Lemma bnd_inst G (r : env G) (Hr : VE Γ r) X (u : X ⊑ G) b v Y (y : Y ⊑ X) v' t : inst (bnd Hr Y (y ∘ u) (Rh y b) v') t = Rh y (inst (bnd Hr X u b v) t).
Proof. rewrite <- inst_rst; unfold inst; apply ext_term; intros [|n]; [reflexivity|]; symmetry; exact (Rh_comp _ _ _ y u _). Qed.
End Pi.
Arguments bnd {Γ} ca {G r} Hr D w b v. Arguments bnd_VE {Γ sA ca A} HA {G r} Hr {D} w {b v} k. Arguments Pi {Γ sA ca A} HA cb B {G r} Hr.

(** ** Abstraction *)
Section Lam.
Context {Γ : context} {sA s' : sort} {ca : cfam Γ} {A : term} (HA : LRf Γ sA A ca) (mt : tfam (Γ ,, A @ sA)) {B : term}.
Notation cb := (fun G r H => mkCd (pc0 (mt G r H))).
Context (HB : LRf (Γ ,, A @ sA) s' B cb).
Definition lamv {G} {r : env G} (Hr : VE Γ r) := fun D (w : D ⊑ G) b (v : cV (ca G r Hr) D w) (k : okE (Ex b (ca G r Hr) w v)) => pv0 (mt D (bnd ca Hr D w b v) (bnd_VE HA Hr w k)).
Notation fc Hr := (fun D w b v (k : KX b (ca _ _ Hr) w v) => cc (cb D (bnd ca Hr D w b v) (bnd_VE HA Hr w k))).
Definition ok2 t u := forall G (r : env G) (H : VE (Γ ,, A @ sA) r), V2 r t u (pc0 (mt G r H)) (pv0 (mt G r H)).
(* beta-reduction is typed *)
Lemma ok2_l t u : ok2 t u -> ok2 t t. Proof. intros H X x Hx; exact (V2_l _ _ _ _ _ _ _ (H _ _ Hx)). Qed.
Lemma ok2_r t u : ok2 t u -> ok2 u u.
Proof. intros H X x Hx; pose proof (LR_wf _ _ _ _ _ _ (HB _ _ Hx)) as Hc; exact (V2_l _ _ _ _ _ _ _ (V2_sym _ _ _ _ _ _ _ Hc (H _ _ Hx))). Qed.
Lemma ann_Tcv A1 (HA1 : LRf Γ sA A1 ca) G (r : env G) (Hr : VE Γ r) : Tcv G (inst r A1) (inst r A).
Proof. exact (Tcv_trans _ _ _ _ (LR_Tcv _ _ _ _ _ _ (proj1 Hr) (HA1 _ _ Hr)) (Tcv_sym _ _ _ (LR_Tcv _ _ _ _ _ _ (proj1 Hr) (HA _ _ Hr)))). Qed.
Lemma body_ttm t C G (r : env G) (Hr : VE Γ r) : ok2 t t -> Tcv G C (inst r A) -> Tcv (ct G ,, C @ set) (upi r B) (upi r B) /\ ttm (ct G ,, C @ set) (upi r B) (upi r t).
Proof.
intros Ht HC; destruct (fresh _ _ _ _ _ _ _ C Hr (HA _ _ Hr) HC) as (KC&r1&V1&_&E1); pose proof (Vd_ttm _ _ _ _ _ _ _ _ (proj1 V1) (HB _ _ V1) (proj1 (Ht _ _ V1))) as K.
pose proof (Tcv_l _ _ _ (LR_Tcv _ _ _ _ _ _ (proj1 V1) (HB _ _ V1))) as K'; rewrite !E1 in K; rewrite E1 in K'; exact (conj K' K).
Qed.
Lemma beta_trd t A1 (HA1 : LRf Γ sA A1 ca) (Ht : ok2 t t) G (r1 : env G) : VE (Γ ,, A @ sA) r1 ->
  trd G (inst r1 B) (tApp (inst (fun n => r1 (S n)) (tLambda A1 t)) (et (r1 0))) (inst r1 t).
Proof.
intros V1; pose proof (VE_tl _ _ _ _ _ V1) as Hr; set (r := fun n => r1 (S n)) in *; pose proof (ann_Tcv _ HA1 _ _ Hr) as E1.
destruct (body_ttm t _ _ _ Hr Ht E1) as [KB Kt]; pose proof (Vd_ttm _ _ _ _ _ _ _ _ (proj1 V1) (HB _ _ V1) (proj1 (Ht _ _ V1))) as Kr.
assert (E : forall u, inst r1 u = (upi r u)[(et (r1 0))..]).
{ intros u; rewrite <- (inst_cons _ r (r1 0)); unfold inst; apply ext_term; now intros [|n]. }
rewrite !E in Kr |- *; refine (trd_beta _ _ _ _ _ (Tcv_l _ _ _ E1) KB Kt _ Kr).
destruct V1 as [V1 [_ V2]]; refine (ttm_conv _ _ _ _ (tcv_l _ _ _ _ (escape _ _ _ (proj1 (V1 0)) (proj2 (V1 0)))) _).
exact (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ (LR_Tcv _ _ _ _ _ _ (proj1 Hr) V2)) (Tcv_sym _ _ _ E1)).
Qed.
Lemma beta_bnd t A1 (HA1 : LRf Γ sA A1 ca) (Ht : ok2 t t) G (r : env G) (Hr : VE Γ r) D (w : D ⊑ G) b v (k : KX b (ca G r Hr) w v) :
  trd D (ty (pc0 (mt D (bnd ca Hr D w b v) (bnd_VE HA Hr w k))) D hid) (tApp (Rh w (inst r (tLambda A1 t))) b) (inst (bnd ca Hr D w b v) t).
Proof.
pose (V1 := bnd_VE HA Hr w k); pose proof (beta_trd t A1 HA1 Ht _ _ V1) as R; rewrite <- inst_rst.
exact (trd_conv _ _ _ _ _ R (LR_Tcv _ _ _ _ _ _ (proj1 V1) (HB _ _ V1))).
Qed.
Lemma lam_ttm t A1 (HA1 : LRf Γ sA A1 ca) (Ht : ok2 t t) G (r : env G) (Hr : VE Γ r) : ttm G (ty (Pi HA cb B Hr) G hid) (inst r (tLambda A1 t)).
Proof.
pose proof (ann_Tcv _ HA1 _ _ Hr) as E1; destruct (body_ttm t _ _ _ Hr Ht E1) as [KB Kt].
pose proof (LR_Tcv _ _ _ _ _ _ (proj1 Hr) (HA _ _ Hr)) as E2; destruct (body_ttm t _ _ _ Hr Ht (Tcv_sym _ _ _ E2)) as [KB' _].
refine (ttm_conv _ _ _ _ (ttm_lam _ _ _ _ (Tcv_l _ _ _ E1) KB Kt) _); change (ty (Pi HA cb B Hr) G hid) with (tProd (ty (cc (ca G r Hr)) G hid) (Rb (@hid _ G) (upi r B))); rewrite Rb_id.
exact (Tcv_prod _ _ _ _ _ (Tcv_trans _ _ _ _ E1 E2) KB KB').
Qed.
Lemma lam_gnat t G (r : env G) (Hr : VE Γ r) D (w : D ⊑ G) A1 : LRf Γ sA A1 ca -> ok2 t t ->
  gnat w (cc (ca G r Hr)) (fc Hr) (Rh w (inst r (tLambda A1 t))) (fun X u => lamv Hr X (u ∘ w)).
Proof.
intros HA1 Ht X u b v Y y k k1 Hb; pose (V1 := bnd_VE HA Hr (u ∘ w) k).
destruct (bnd_nat _ r Hr _ (u ∘ w) b v _ y Hb) as [Hb2 Hs]; pose (V3 := bnd_VE HA Hr (y ∘ u ∘ w) k1).
pose proof (HB _ _ V1) as L1; pose proof (irr_sim _ _ _ _ _ _ _ _ _ Hs (LR_rst _ _ _ _ _ _ _ y (proj1 V1) L1) (HB _ _ V3)) as HQ.
pose proof (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs HQ (Vd_rst _ _ _ _ _ _ _ y (proj1 V1) (LR_wf _ _ _ _ _ _ L1) (proj1 (Ht _ _ V1))) (proj1 (Ht _ _ V3))) as K.
rewrite inst_rst, (bnd_inst _ _ Hr _ (u ∘ w) b v _ y) in K; rewrite Rh_comp.
pose proof (trd_fn (ty (cc (cb X (bnd ca Hr X (u ∘ w) b v) V1))) _ _ _ y _ _ (beta_bnd t A1 HA1 Ht _ r Hr _ (u ∘ w) b v k)) as R.
refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (Q_l_iff _ _ (cc (cb X (bnd ca Hr X (u ∘ w) b v) V1)) _ _ _ y) HQ) R R _).
exact (proj1 (T_l_iff _ _ (cc (cb X (bnd ca Hr X (u ∘ w) b v) V1)) _ _ _ y _ _ _ _) K).
Qed.
Lemma lam_T t u A1 A2 G (r : env G) D (w : D ⊑ G) r' (Hr : VE Γ r) (Hr' : VE Γ r') : LRf Γ sA A1 ca -> LRf Γ sA A2 ca -> ok2 t u -> sim (rste w r) r' ->
  T (rc w (Pi HA cb B Hr)) (Pi HA cb B Hr') (Rh w (inst r (tLambda A1 t))) (res (Pi HA cb B Hr) w (lamv Hr)) (inst r' (tLambda A2 u)) (lamv Hr').
Proof.
intros HA1 HA2 H Hs; pose proof (ok2_l _ _ H) as Ht; pose proof (ok2_r _ _ H) as Hu.
pose proof (lam_gnat u _ r' Hr' _ hid A2 HA2 Hu) as N2; rewrite Rh_id in N2.
pose proof (ttm_Rh _ _ w _ _ (lam_ttm t A1 HA1 Ht _ r Hr)) as T1; rewrite (fn (ty (Pi HA cb B Hr))) in T1.
refine (pi_T_nat w (cc (ca G r Hr)) (fc Hr) hid (cc (ca D r' Hr')) (fc Hr') _ (fun X u => lamv Hr X (u ∘ w)) _ _ (Pi_Q HA _ _ HB _ _ _ w _ Hr Hr' Hs) T1 (lam_ttm u A2 HA2 Hu _ r' Hr') (lam_gnat t _ r Hr _ w A1 HA1 Ht) N2 _).
intros X x b v b' v' Hb k k'; destruct (bnd_sim HA _ _ _ w _ Hr Hr' _ x _ _ _ _ Hs Hb) as [He Hse].
pose (V1 := bnd_VE HA Hr (x ∘ w) k); pose (V3 := bnd_VE HA Hr' x k').
pose proof (irr_sim _ _ _ _ _ _ _ _ _ Hse (HB _ _ V1) (HB _ _ V3)) as HQ; destruct (H _ _ V1) as (_&K2&K3).
pose proof (e_trans _ _ _ _ (q_l _ _ _ HQ) HQ K3 (Vd_rel _ _ _ _ _ _ _ _ _ _ Hse HQ K2 (proj1 (Hu _ _ V3)))) as K.
rewrite Rh_comp; refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ (beta_bnd t A1 HA1 Ht _ r Hr _ (x ∘ w) b v k) _ K).
exact (trd_conv _ _ _ _ _ (beta_bnd u A2 HA2 Hu _ r' Hr' _ x b' v' k') (Tcv_sym _ _ _ (Eq_ty _ _ _ HQ))).
Qed.
Lemma lam_Vd t A1 G (r : env G) (Hr : VE Γ r) : LRf Γ sA A1 ca -> ok2 t t -> Vd r (tLambda A1 t) (Pi HA cb B Hr) (lamv Hr).
Proof.
intros HA1 Ht; pose (Hh := VE_rst _ _ _ _ hid Hr); pose proof (sim_rst _ _ hid _ _ (proj1 Hr)) as Sh; split.
- refine (vlA G r _ (bdf (upi r B)) G hid _ (cc (ca G r Hr)) _ _ (fc Hr) (lamv Hr) _); intros D w b v k Hb; pose (V1 := bnd_VE HA Hr w k).
  assert (e : (ren_term (upRen_term_term shift) t)[(tRel 0)..] = t) by (rewrite renSubst_term; rewrite <- (instId'_term t) at 2; apply ext_term; now intros [|n]).
  refine (proj1 (Vd_red _ _ _ None t _ _ _ (proj1 V1) (LR_wf _ _ _ _ _ _ (HB _ _ V1)) _ _ (proj1 (Ht _ _ V1)))).
  + refine (eq_ind _ (fun z => red _ _ None z) (rBeta _ _ _ (tRel 0)) _ e).
  + apply TR_none; intros X u r1 Hr1; pose proof (VE_sim _ _ _ _ (VE_rst _ _ _ _ u V1) Hr1) as V2.
    pose proof (beta_trd t A1 HA1 Ht _ _ V2) as R; change (tLambda (ren_term shift A1) (ren_term (upRen_term_term shift) t)) with (ren_term shift (tLambda A1 t)).
    change (inst r1 (tApp (ren_term shift (tLambda A1 t)) (tRel 0))) with (tApp (inst r1 (ren_term shift (tLambda A1 t))) (et (r1 0))); rewrite inst_x.
    exact (trd_conv _ _ _ _ _ R (LR_TS _ _ _ _ _ _ (HB _ _ V1) (proj1 V1) _ u _ Hr1)).
- split; [pose proof (lam_T t t A1 A1 _ r _ hid (rste hid r) Hr Hh HA1 HA1 Ht Sh) as K; rewrite Rh_id in K|].
  + exact (e_l _ _ _ (S_Q _ _ _ _ _ _ (Pi_Q HA _ _ HB _ _ _ hid _ Hr Hh Sh)) K).
  + intros D w r' Hs; pose (Hr' := VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) Hs).
    exact (mix2 _ _ (S_Q _ _ _ _ _ _ (Pi_Q HA _ _ HB _ _ _ w _ Hr Hr' Hs)) (lam_T t t A1 A1 _ r _ w r' Hr Hr' HA1 HA1 Ht Hs)).
Qed.
Lemma lam_V2 t u A1 A2 G (r : env G) (Hr : VE Γ r) : LRf Γ sA A1 ca -> LRf Γ sA A2 ca -> ok2 t u -> V2 r (tLambda A1 t) (tLambda A2 u) (Pi HA cb B Hr) (lamv Hr).
Proof.
intros HA1 HA2 H; pose proof (ok2_l _ _ H) as Ht; pose proof (ok2_r _ _ H) as Hu.
split; [now apply lam_Vd|split; [now apply lam_Vd|]].
pose (Hh := VE_rst _ _ _ _ hid Hr); pose proof (sim_rst _ _ hid _ _ (proj1 Hr)) as Sh.
pose proof (lam_T t u A1 A2 _ r _ hid (rste hid r) Hr Hh HA1 HA2 H Sh) as K; rewrite inst_rst, !Rh_id in K.
exact (mix2 _ _ (S_Q _ _ _ _ _ _ (Pi_Q HA _ _ HB _ _ _ hid _ Hr Hh Sh)) K).
Qed.
End Lam.

End Gt.
Arguments mkCd {GT G cV}. Arguments cV {GT G}. Arguments cc {GT G}. Arguments mkPt {GT G pV0}. Arguments pV0 {GT G}. Arguments pc0 {GT G}. Arguments pv0 {GT G}.
Arguments tyc {GT Γ s A B}. Arguments ty_ok {GT Γ s A B}. Arguments tmc {GT Γ s t u A}. Arguments tm_ok {GT Γ s t u A}.
Notation KX b c w v := (KE (cc c) _ w b v b v).
Arguments bnd {GT Γ} ca {G r} Hr D w b v. Arguments bnd_VE {GT Γ sA ca A} HA {G r} Hr {D} w {b v} k. Arguments Pi {GT Γ sA ca A} HA cb B {G r} Hr.
Notation Ex b c w v := (@Ent _ _ b (fun X y => cV c X (y ∘ w)) (rc w (cc c)) v).
