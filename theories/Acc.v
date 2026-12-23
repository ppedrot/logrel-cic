(* Semantic rules: accessibility and its eliminator. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes AccRel LR Subst Irr Valid Sem Rules Nat.
Import Pred (cv, cv_sym, cv_trans).

(* structural validity of the code of a product *)
Notation wS c := (Sq c c).

Lemma sim_trans G (r r' r'' : env G) : sim r r' -> sim r' r'' -> sim r r''. Proof. intros H H' n; exact (eqE_trans _ _ _ _ (H n) (H' n)). Qed.
Lemma V2_sim G (r r' : env G) t u V (c : bcode G V) v : wf c -> sim r r' -> V2 r t u c v -> V2 r' t u c v.
Proof.
intros Hc Hs (H1&H2&H3); pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hs H1 (EQ_refl _ _ _ _ Hc (proj1 (proj2 H1)))) as K1.
pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hs H2 (EQ_refl _ _ _ _ Hc (proj1 (proj2 H2)))) as K2; split; [exact K1|split; [exact K2|]].
exact (e_trans _ _ _ _ Hc Hc (e_sym _ _ _ Hc (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs Hc H1 K1)) (e_trans _ _ _ _ Hc Hc H3 (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs Hc H2 K2))).
Qed.
Lemma V2_rst G (r : env G) t u V (c : bcode G V) v D (w : D ⊑ G) : okenv r -> wf c -> V2 r t u c v -> V2 (rste w r) t u (rc w c) (res c w v).
Proof.
intros Hr Hc (H1&H2&H3); split; [now apply Vd_rst|split; [now apply Vd_rst|]]; rewrite !inst_rst; exact (T_rst _ _ _ _ _ _ w _ _ _ _ Hc H3).
Qed.

(** * Abstraction, in a given environment *)
Section Local.
Context {G G0 : context} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)).
Definition lok (r : env G) t t' (g : forall X (u : X ⊑ G) b (v : Va X (u ∘ w0)) (k : Ka X (u ∘ w0) b v b v), Vf X (u ∘ w0) b v k X hid) : Prop :=
  forall X (u : X ⊑ G) b v k, okE (Ent b (rc (u ∘ w0) a) v) -> V2 (cons (Ent b (rc (u ∘ w0) a) v) (rste u r)) t t' (f X (u ∘ w0) b v k) (g X u b v k).
End Local.
Section LocalLam.
Context {G G0 : context} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) (Hc : wS (cPi G G0 w0 a f)).
Lemma pi_cwf X (u : X ⊑ G) b v k : okE (Ent b (rc (u ∘ w0) a) v) -> wf (f X (u ∘ w0) b v k).
Proof. intros [_ Hb]; exact (pi_Q _ _ _ _ _ _ X u _ _ _ _ Hc Hb k k). Qed.
Lemma ent_nat X (u : X ⊑ G) b v Y (y : Y ⊑ X) (r : env G) : okenv r -> okE (Ent b (rc (u ∘ w0) a) v) ->
  okE (Ent (Rh y b) (rc (y ∘ u ∘ w0) a) (rv U_leaf a X (u ∘ w0) Y y v)) /\
  sim (rste y (cons (Ent b (rc (u ∘ w0) a) v) (rste u r))) (cons (Ent (Rh y b) (rc (y ∘ u ∘ w0) a) (rv U_leaf a X (u ∘ w0) Y y v)) (rste (y ∘ u) r)).
Proof.
intros Hr Hb; pose proof (Q_e a a (proj1 Hb)) as Hq; pose proof (T_e a a (proj2 Hb)) as Hb1.
assert (Hb2 : okE (Ent (Rh y b) (rc (y ∘ u ∘ w0) a) (rv U_leaf a X (u ∘ w0) Y y v))).
{ split; [exact (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ y Hq))|exact (T_i a a (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ Hq Hb1))]. }
split; [exact Hb2|]; intros [|n]; [|exact (rstE_comp _ _ _ y u _ (Hr n))]; split; [exact (Q_rcc _ _ a _ (u ∘ w0) _ y (proj1 Hb))|].
apply (eq_ind _ (fun z : Va Y (y ∘ u ∘ w0) => T (rc y (rc (u ∘ w0) a)) (rc (y ∘ u ∘ w0) a) (Rh y b) (res (rc (u ∘ w0) a) y v) (Rh y b) z)) with (2 := rv_rc _ _ a _ (u ∘ w0) _ hid _ y v).
exact (proj2 (EQ_rcc _ _ a _ (u ∘ w0) _ y b v (proj1 Hb) (proj2 Hb))).
Qed.
Lemma ll_gnat (r : env G) t g A1 : okenv r -> lok w0 a f r t t g -> gnat w0 a f (inst r (tLambda A1 t)) g.
Proof.
intros Hr Ht X u b v Y y k k1 Hb; destruct (ent_nat X u b v Y y r Hr Hb) as [Hb2 Hs].
pose proof (Ht X u b v k Hb) as (V1&_&_); pose proof (Ht Y (y ∘ u) _ _ k1 Hb2) as (V3&_&_).
pose proof (pi_fnat _ _ _ Hc _ _ _ _ Hb Y y k k1) as HQ; pose proof (pi_cwf _ _ _ _ k Hb) as Hc1.
assert (Ho : okenv (cons (Ent b (rc (u ∘ w0) a) v) (rste u r))) by (apply sim_cons; [exact Hb|now apply sim_rst]).
pose proof (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs (proj2 (Q_l_iff _ _ (f X (u ∘ w0) b v k) _ _ _ y) HQ) (Vd_rst _ _ _ _ _ _ _ y Ho Hc1 V1) V3) as K.
assert (e : inst (cons (Ent (Rh y b) (rc (y ∘ u ∘ w0) a) (rv U_leaf a X (u ∘ w0) Y y v)) (rste (y ∘ u) r)) t = Rh y (inst (cons (Ent b (rc (u ∘ w0) a) v) (rste u r)) t)).
{ rewrite <- inst_rst; unfold inst; apply ext_term; intros [|n]; [reflexivity|]; symmetry; exact (Rh_comp _ _ _ y u _). }
rewrite inst_rst, e in K; pose proof (Rh_red _ _ y _ _ (beta_inst _ r _ u A1 t (Ent b (rc (u ∘ w0) a) v))) as R.
exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ R R (proj1 (T_l_iff _ _ (f X (u ∘ w0) b v k) _ _ _ y _ _ _ _) K)).
Qed.
Lemma ll_T (r r' : env G) t t' g A1 A2 : sim r r' -> lok w0 a f r t t' g -> lok w0 a f r t t g -> lok w0 a f r' t' t' g ->
  T (cPi G G0 w0 a f) (cPi G G0 w0 a f) (inst r (tLambda A1 t)) g (inst r' (tLambda A2 t')) g.
Proof.
intros Hs H Ht Ht'; pose proof (sim_r _ _ _ (sim_sym _ _ _ Hs)) as Hr; pose proof (sim_r _ _ _ Hs) as Hr'.
refine (pi_T_nat w0 a f w0 a f _ _ _ _ Hc (ll_gnat _ _ _ A1 Hr Ht) (ll_gnat _ _ _ A2 Hr' Ht') _).
intros X u b v b' v' Hb k k'; pose proof ((pi_dom _ _ _ _ _ _ Hc) X u) as Ha.
pose proof (conj Ha (e_l _ _ _ Ha Hb)) as Ol; pose proof (conj Ha (e_r _ _ _ Ha Hb)) as Or.
destruct (H X u b v k Ol) as (_&K2&K3); destruct (Ht' X u b' v' k' Or) as (K1&_&_).
assert (Hse : sim (cons (Ent b (rc (u ∘ w0) a) v) (rste u r)) (cons (Ent b' (rc (u ∘ w0) a) v') (rste u r'))) by (apply sim_cons; [exact (conj Ha Hb)|intros n; apply eqE_rst, Hs]).
pose proof (pi_Q _ _ _ _ _ _ X u _ _ _ _ Hc Hb k k') as HQ.
pose proof (e_trans _ _ _ _ (q_l _ _ _ HQ) HQ K3 (Vd_rel _ _ _ _ _ _ _ _ _ _ Hse HQ K2 K1)) as K.
exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ (beta_inst _ r _ u A1 t (Ent b (rc (u ∘ w0) a) v)) (beta_inst _ r' _ u A2 t' (Ent b' (rc (u ∘ w0) a) v')) K).
Qed.
Lemma lok_sym r t t' g : lok w0 a f r t t' g -> lok w0 a f r t' t g.
Proof. intros H X u b v k Hb; exact (V2_sym _ _ _ _ _ _ _ (pi_cwf _ _ _ _ k Hb) (H X u b v k Hb)). Qed.
Lemma lok_l r t t' g : lok w0 a f r t t' g -> lok w0 a f r t t g.
Proof. intros H X u b v k Hb; exact (V2_l _ _ _ _ _ _ _ (H X u b v k Hb)). Qed.
End LocalLam.
Lemma lok_sim G (r : env G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g t t' D (w : D ⊑ G) r' :
  wS (cPi G G0 w0 a f) -> okenv r -> sim (rste w r) r' -> lok w0 a f r t t' g -> lok (w ∘ w0) a f r' t t' (fun X u => g X (u ∘ w)).
Proof.
intros Hc Hr Hs H X u b v k Hb; pose proof (H X (u ∘ w) b v k Hb) as K; refine (V2_sim _ _ _ _ _ _ _ _ (pi_cwf w0 a f Hc X (u ∘ w) _ _ k Hb) _ K).
apply sim_cons; [exact Hb|exact (sim_step _ _ _ u w _ _ Hr Hs)].
Qed.
Lemma ll_Vd G (r : env G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g t A1 :
  wS (cPi G G0 w0 a f) -> okenv r -> lok w0 a f r t t g -> Vd r (tLambda A1 t) (cPi G G0 w0 a f) g.
Proof.
intros Hc Hr Ht; split; [|split; [exact (ll_T w0 a f Hc r r t t g A1 A1 Hr Ht Ht Ht)|]].
- refine (vlA G r _ G0 w0 _ a _ _ f g _); intros D w b v k Hb.
  assert (Ho : okenv (cons (Ent b (rc (w ∘ w0) a) v) (rste w r))) by (apply sim_cons; [exact Hb|now apply sim_rst]).
  refine (VAL_red_gen _ _ _ _ _ _ (proj1 (proj1 (Ht D w b v k Hb))) Ho _ _ None id Ho _ (sim_REN _ _ _ Ho Ho)); rewrite rinstId'_term.
  assert (e : (ren_term (upRen_term_term shift) t)[(tRel 0)..] = t) by (rewrite renSubst_term; rewrite <- (instId'_term t) at 2; apply ext_term; now intros [|n]).
  exact (eq_ind _ (fun z => red _ _ None z) (rBeta _ _ _ (tRel 0)) _ e).
- intros D w r' Hs; pose proof (sim_rst _ _ w _ _ Hr) as Hw; rewrite <- inst_rst.
  refine (ll_T (w ∘ w0) a f (S_rst _ _ _ _ _ _ _ w Hc) (rste w r) r' t t (fun X u => g X (u ∘ w)) A1 A1 Hs _ _ _); eapply lok_sim; eassumption.
Qed.
Theorem ll_V2 G (r : env G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g t t' A1 A2 :
  wS (cPi G G0 w0 a f) -> okenv r -> lok w0 a f r t t' g -> V2 r (tLambda A1 t) (tLambda A2 t') (cPi G G0 w0 a f) g.
Proof.
intros Hc Hr H; pose proof (lok_l w0 a f _ _ _ _ H) as Hl; pose proof (lok_l w0 a f _ _ _ _ (lok_sym w0 a f Hc _ _ _ _ H)) as Hl'.
split; [now apply ll_Vd|split; [now apply ll_Vd|exact (ll_T w0 a f Hc r r t t' g A1 A2 Hr H Hl Hl')]].
Qed.

(** * Products of propositions *)
Section Sqr.
Context {G G0 : context} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} (C : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), rel D).
Notation P := (cPi G G0 w0 a (fun D w b v k => cS U_leaf D (C D w b v k))).
Context (Hc : wS P).
Definition appR (t t' : term) : Prop := forall X (u : X ⊑ G) b v b' v' k, E (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0) b v b' v' -> C X (u ∘ w0) b v k X hid (tApp (Rh u t) b) (tApp (Rh u t') b').
Lemma C_ok X (u : X ⊑ G) b v k : okE (Ent b (rc (u ∘ w0) a) v) -> cand (C X (u ∘ w0) b v k).
Proof. intros Hb; exact (proj1 (pi_cwf w0 a _ Hc X u b v k Hb)). Qed.
Lemma appR_T t t' g g' : T P P t g t' g' <-> appR t t'.
Proof.
pose proof ((pi_dom _ _ _ _ _ _ Hc)) as Ha; pose proof (pi_K _ _ _ Hc) as HK; split.
- intros H X u b v b' v' k Hb; pose proof (T_i a a (w := u ∘ w0) (w' := u ∘ w0) Hb) as Hb1.
  pose proof (proj2 (HK X u b' v') (conj (Ha X u) (e_r _ _ _ (Ha X u) Hb1))) as k'; exact (proj1 (pi_T _ _ _ _ _ _ Hc _ _ _ _ X u _ _ _ _ H Hb1 k k')).
- intros H.
  assert (A : forall X (u : X ⊑ G) b v b' v' k k', T (rc (u ∘ w0) a) (rc (u ∘ w0) a) b v b' v' -> eqr (C X (u ∘ w0) b v k) (C X (u ∘ w0) b' v' k')).
  { intros X u b v b' v' k k' Hb; exact (proj2 (proj2 (pi_Q _ _ _ _ _ _ X u _ _ _ _ Hc Hb k k'))). }
  assert (Hd : forall X (u : X ⊑ G) b v b' v' k k', T (rc (u ∘ w0) a) (rc (u ∘ w0) a) b v b' v' ->
    C X (u ∘ w0) b v k X hid (tApp (Rh u t) b) (tApp (Rh u t) b) /\ C X (u ∘ w0) b' v' k' X hid (tApp (Rh u t') b') (tApp (Rh u t') b')).
  { intros X u b v b' v' k k' Hb; pose proof (T_e a a Hb) as Hb1; pose proof (Q_e a a (Ha X u)) as Hq.
    pose proof (H X u _ _ _ _ k Hb1) as K1; pose proof (H X u _ _ _ _ k' (e_r _ _ _ Hq Hb1)) as K2; pose proof (proj2 (A X u _ _ _ _ k k' Hb X hid _ _) K2) as K2'.
    pose proof (C_ok X u b v k (conj (Ha X u) (e_l _ _ _ (Ha X u) Hb))) as HC; split.
    - exact (c_trans _ HC _ _ _ _ _ K1 (c_sym _ HC _ _ _ _ K1)).
    - exact (proj1 (A X u _ _ _ _ k k' Hb X hid _ _) (c_trans _ HC _ _ _ _ _ (c_sym _ HC _ _ _ _ K1) K1)). }
  assert (N : forall s gs, (forall X (u : X ⊑ G) b v k, okE (Ent b (rc (u ∘ w0) a) v) -> C X (u ∘ w0) b v k X hid (tApp (Rh u s) b) (tApp (Rh u s) b)) ->
    gnat w0 a (fun D w b v k => cS U_leaf D (C D w b v k)) s gs).
  { intros s gs Hsf X u b v Y y k k1 Hb; pose proof (C_ok X u b v k Hb) as HC; pose proof (c_mono _ HC X hid Y y _ _ (Hsf X u b v k Hb)) as K.
    split; [exact K|exact (proj1 (proj2 (proj2 (pi_fnat _ _ _ Hc _ _ _ _ Hb Y y k k1)) Y hid _ _) K)]. }
  refine (pi_T_nat w0 a _ w0 a _ _ _ _ _ Hc (N _ _ _) (N _ _ _) _).
  + intros X u b v k [_ Hb]; exact (proj1 (Hd X u _ _ _ _ k k Hb)).
  + intros X u b v k [_ Hb]; exact (proj2 (Hd X u _ _ _ _ k k Hb)).
  + intros X u b v b' v' Hb k k'; pose proof (H X u _ _ _ _ k (T_e a a Hb)) as K; exact (conj K (proj1 (A X u _ _ _ _ k k' Hb X hid _ _) K)).
Qed.
End Sqr.
Lemma sqr_iff G G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) (C : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), rel D) :
  wS (cPi G G0 w0 a (fun D w b v k => cS U_leaf D (C D w b v k))) ->
  forall D (w : D ⊑ G) t t', sqr (cPi G G0 w0 a (fun D w b v k => cS U_leaf D (C D w b v k))) D w t t' <-> appR (w ∘ w0) a C t t'.
Proof. intros Hc D w t t'; exact (appR_T (w ∘ w0) a C (S_rst _ _ _ _ _ _ _ w Hc) t t' _ _). Qed.

(** * Weakening *)
Polymorphic Lemma rv_id G V (c : bcode G V) D (w : D ⊑ G) v : rv U_leaf c D w D hid v = v. Proof. destruct c; try reflexivity; apply (Lr_id U_leaf). Qed.
Polymorphic Lemma EQ_rc2 G V (c : bcode G V) D (w : D ⊑ G) X (u : X ⊑ D) t v : wf (rc w c) -> T (rc w c) (rc w c) t v t v -> EQ (Rh u t) (rc u (rc w c)) (res (rc w c) u v) (rc (u ∘ w) c) (rv U_leaf c D w X u v).
Proof. intros H K; exact (eq_ind _ (fun z : V X (u ∘ w) => EQ (Rh u t) (rc u (rc w c)) (res (rc w c) u v) (rc (u ∘ w) c) z) (EQ_rcc _ _ c _ w _ u t v H K) _ (rv_rc _ _ c _ w _ hid _ u v)). Qed.
Lemma wk_LR G V (c : bcode G V) so D (w : D ⊑ G) (r1 : env D) A X (u : X ⊑ D) e : okenv r1 -> okE e -> LR so D r1 A _ (rc w c) -> LR so X (cons e (rste u r1)) (shf A) _ (rc (u ∘ w) c).
Proof.
intros Hr He H; assert (Ho : okenv (cons e (rste u r1))) by (apply sim_cons; [exact He|now apply sim_rst]).
exact (proj1 renaming _ _ _ _ _ _ H _ u shift _ _ _ Hr Ho (REN_shift _ _ u e _ Hr) (Q_rcc _ _ c _ w _ u (LR_wf _ _ _ _ _ _ H))).
Qed.
Lemma V2_ren G (r : env G) t t' V (c : bcode G V) v D (w : D ⊑ G) x r' V' (c' : bcode D V') v' : okenv r -> okenv r' -> wf c -> REN w x r r' -> V2 r t t' c v ->
  EQ (Rh w (inst r t)) (rc w c) (res c w v) c' v' -> V2 r' (ren_term x t) (ren_term x t') c' v'.
Proof.
intros Hr Hr' Hc H (H1&H2&H3) He; pose proof (EQ_tm _ _ _ _ _ _ _ _ _ _ _ He (Q_rst _ _ _ _ _ _ w Hc) (T_rst _ _ _ _ _ _ w _ _ _ _ Hc H3)) as He'.
pose proof (Vd_ren _ _ _ _ _ _ _ w x _ _ _ _ Hr Hr' Hc H H1 He) as K1; pose proof (Vd_ren _ _ _ _ _ _ _ w x _ _ _ _ Hr Hr' Hc H H2 He') as K2.
split; [exact K1|split; [exact K2|]]; pose proof (proj1 He) as HQ; pose proof (q_r _ _ _ HQ) as Hc'.
(* the instances in [r'] are related to those in [r] *)
assert (A : forall s, Vd r s c v -> Vd r' (ren_term x s) c' v' -> EQ (Rh w (inst r s)) (rc w c) (res c w v) c' v' -> T c' c' (Rh w (inst r s)) v' (inst r' (ren_term x s)) v').
{ intros s [_ [S1 S2]] _ Hes; rewrite inst_x; pose proof (S2 D w (fun n => r' (x n)) H) as L; exact (EQ_T _ _ _ _ _ _ _ _ Hes L). }
exact (e_trans _ _ _ _ Hc' Hc' (e_sym _ _ _ Hc' (A _ H1 K1 He)) (e_trans _ _ _ _ Hc' Hc' (EQ_T _ _ _ _ _ _ _ _ He (T_rst _ _ _ _ _ _ w _ _ _ _ Hc H3)) (A _ H2 K2 He'))).
Qed.
Lemma wk_V2 G V (c : bcode G V) D (w : D ⊑ G) (r1 : env D) t t' v X (u : X ⊑ D) e : okenv r1 -> okE e -> wf (rc w c) -> V2 r1 t t' (rc w c) v ->
  V2 (cons e (rste u r1)) (shf t) (shf t') (rc (u ∘ w) c) (rv U_leaf c D w X u v).
Proof.
intros Hr He Hc H; assert (Ho : okenv (cons e (rste u r1))) by (apply sim_cons; [exact He|now apply sim_rst]).
exact (V2_ren _ _ _ _ _ _ _ _ u shift _ _ _ _ Hr Ho Hc (REN_shift _ _ u e _ Hr) H (EQ_rc2 _ _ c _ w _ u _ _ Hc (proj1 (proj2 (proj1 H))))).
Qed.
Lemma var_V2 G (r : env G) n V (c : bcode G V) v : okenv r -> EQ (et (r n)) (ec (r n)) (ev (r n)) c v -> V2 r (tRel n) (tRel n) c v.
Proof. intros Hr H; destruct (VAL_var _ r n Hr) as [H1 H2]; exact (V2_l _ _ _ _ _ _ _ (conj (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hr (conj H1 H2) H) (conj (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hr (conj H1 H2) H) (EQ_T _ _ _ _ _ _ _ _ H (proj1 H2))))). Qed.
Lemma cand_eqr G (C C' : rel G) : cand C -> eqr C C' -> cand C'.
Proof.
intros H HE; constructor; intros D w.
- intros t t' K; apply HE; apply HE in K; exact (c_sym _ H _ _ _ _ K).
- intros t t' t'' K K'; apply HE; apply HE in K, K'; exact (c_trans _ H _ _ _ _ _ K K').
- intros X u t t' K; apply HE; apply HE in K; exact (c_mono _ H _ _ _ _ _ _ K).
- intros t t' W W' Hc; apply HE; exact (c_ne _ H _ _ _ _ W W' Hc).
- intros t u t' u' R R' K; apply HE; apply HE in K; exact (c_exp _ H _ _ _ _ _ _ R R' K).
- intros t t' K; apply HE in K; exact (c_esc _ H _ _ _ _ K).
Qed.
Polymorphic Lemma cS_Q G (C C' : rel G) : cand C -> eqr C C' -> Q (cS U_leaf G C) (cS U_leaf G C').
Proof. intros HC HE; split; [exact (cand_rst _ _ hid _ HC)|split; [exact (cand_rst _ _ hid _ (cand_eqr _ _ _ HC HE))|exact (eqr_rst _ _ hid _ _ HE)]]. Qed.
Polymorphic Lemma cS_hid X (C : rel X) : cand C -> Q (cS U_leaf X C) (rc hid (cS U_leaf X C)).
Proof. intros HC; exact (cS_Q _ _ _ HC (fun _ _ _ _ => conj (fun q => q) (fun q => q))). Qed.
Lemma V2_S G (r : env G) t t' (C C' : rel G) : okenv r -> cand C -> eqr C C' -> V2 r t t' (cS U_leaf G C) tt -> V2 r t t' (cS U_leaf G C') tt.
Proof.
intros Hr HC HE H; pose proof (proj1 (proj2 (proj1 H))) as [K _].
assert (He : EQ (inst r t) (cS U_leaf G C) tt (cS U_leaf G C') tt) by exact (conj (cS_Q _ _ _ HC HE) (conj K (proj1 (HE G hid _ _) K))).
exact (V2_EQ _ _ _ _ _ _ _ _ _ _ Hr H He).
Qed.

Lemma KE_h G V (c : bcode G V) : wf c -> Kok hid c (KE c).
Proof. intros H; exact (KE_ok G G hid V c (Q_rst _ _ _ _ _ _ hid H)). Qed.
Lemma KE_S G (C : rel G) : cand C -> Kok hid (cS U_leaf G C) (KE (cS U_leaf G C)).
Proof. intros H; exact (KE_h _ _ _ (cS_Q _ _ _ H (fun _ _ _ _ => iff_refl _))). Qed.
Lemma cons_ok D (r1 : env D) X (u : X ⊑ D) e : okenv r1 -> okE e -> okenv (cons e (rste u r1)).
Proof. intros Hr He; apply sim_cons; [exact He|now apply sim_rst]. Qed.
Lemma wk0 G V (c : bcode G V) v (r : env G) t t' X (u : X ⊑ G) e : okenv r -> okE e -> wf c -> V2 r t t' c v -> V2 (cons e (rste u r)) (shf t) (shf t') (rc u c) (res c u v).
Proof.
intros Hr He Hc H; pose proof (cons_ok _ _ _ u e Hr He) as Ho.
exact (V2_ren _ _ _ _ _ _ _ _ u shift _ _ _ _ Hr Ho Hc (REN_shift _ _ u e _ Hr) H (EQ_rst _ _ _ _ _ _ _ _ u (EQ_refl _ _ _ _ Hc (proj1 (proj2 (proj1 H)))))).
Qed.

(** * The codes of accessibility and of the type of the argument of its constructor *)
Section Inv.
Context {G : context} {V} (sA : sort) (a : bcode G V) vR (Ha : wf a) (HvR : exists t, T (cRB a) (cRB a) t vR t vR).
Notation R := (ord U_leaf a vR).
Lemma oR : oeq U_leaf a R a R G hid hid. Proof. destruct HvR as [t Ht]; exact (ord_oeq U_leaf a vR a vR G hid hid t t Ha Ht). Qed.
Lemma aw D (w : D ⊑ G) : wf (rc w a). Proof. exact (Q_rst _ _ _ _ _ _ w Ha). Qed.
Lemma ae D (w : D ⊑ G) : Eq (rl U_leaf a _ _ a) D w w. Proof. exact (Eq_rst _ _ _ _ _ _ _ _ _ w Ha). Qed.
Lemma kv D (w : D ⊑ G) x v : okE (Ent x (rc w a) v) <-> vK a D w x v.
Proof. split; [intros [_ H]; exact (T_e a a H)|intros H; exact (conj (aw _ w) (T_i a a H))]. Qed.
Lemma E_rc2 D (w : D ⊑ G) X (u u' : X ⊑ D) t v t' v' : E (rl U_leaf (rc w a) _ _ (rc w a)) X u u' t v t' v' <-> E (rl U_leaf a _ _ a) X (u ∘ w) (u' ∘ w) t v t' v'.
Proof. destruct a; reflexivity. Qed.
Lemma kv2 D (w : D ⊑ G) X (u : X ⊑ D) x v : okE (Ent x (rc u (rc w a)) v) <-> vK a X (u ∘ w) x v.
Proof.
split; [intros [_ H]; exact (proj1 (E_rc2 _ w _ u u _ _ _ _) (T_e (rc w a) (rc w a) H))|].
intros H; exact (conj (Q_rst _ _ _ _ _ _ u (aw _ w)) (T_i (rc w a) (rc w a) (proj2 (E_rc2 _ w _ u u _ _ _ _) H))).
Qed.
Lemma ord_irr X (w : X ⊑ G) y vy ky ky' x vx kx kx' : eqr (R X w y vy ky x vx kx) (R X w y vy ky' x vx kx').
Proof. exact (proj2 (proj2 (proj2 oR X w _ _ _ _ _ _ _ _ ky kx ky' kx' ky kx))). Qed.
Lemma ord_cand X (w : X ⊑ G) y vy ky x vx kx : cand (R X w y vy ky x vx kx).
Proof. exact (proj1 (proj2 oR X w _ _ _ _ _ _ _ _ ky kx ky kx ky kx)). Qed.
Lemma ord_nat' X (w : X ⊑ G) y vy ky x vx kx Y (z : Y ⊑ X) k1 kx1 : eqr (rst z (R X w y vy ky x vx kx)) (R Y (z ∘ w) (Rh z y) (rv U_leaf a X w Y z vy) k1 (Rh z x) (rv U_leaf a X w Y z vx) kx1).
Proof. destruct HvR as [t Ht]; exact (ord_nat U_leaf a vR t Ha Ht X w y vy ky x vx kx Y z k1 kx1). Qed.
Lemma HcR D (w : D ⊑ G) : wf (rc w (cRB a)). Proof. exact (Q_rst _ _ _ _ _ _ w (cRB_Eq _ _ a _ _ a G hid hid Ha)). Qed.
Lemma HcS D (w : D ⊑ G) : wS (cPi D G w a (fun X (u : X ⊑ G) y (vy : V X u) (_ : vE a X u y vy y vy) => cPi X G u a (fun Y (z : Y ⊑ G) x (vx : V Y z) (_ : vE a Y z x vx x vx) => cT U_leaf Y prop))).
Proof. exact (cRel_s U_leaf a a D w w (ae _ w)). Qed.
Definition AW D (w : D ⊑ G) x v : rel D := AccW U_leaf a R D w x v.
Definition IW D (w : D ⊑ G) x v : rel D := InvW U_leaf a R D w x v.
Lemma AW_cand D (w : D ⊑ G) x v : vK a D w x v -> cand (AW D w x v). Proof. exact (AccW_cand U_leaf a R D w x v oR). Qed.
Lemma AW_rst D (w : D ⊑ G) x v X (u : X ⊑ D) : eqr (rst u (AW D w x v)) (AW X (u ∘ w) (Rh u x) (rv U_leaf a D w X u v)).
Proof.
intros Y y p p'; split; intros K.
- exact (AccC_tr _ _ _ _ _ _ _ _ _ _ _ (eq_sym (Rh_comp _ _ _ _ _ _)) (eq_sym (rv_comp _ _ _ a _ w _ u _ y v)) K).
- exact (AccC_tr _ _ _ _ _ _ _ _ _ _ _ (Rh_comp _ _ _ _ _ _) (rv_comp _ _ _ a _ w _ u _ y v) K).
Qed.
(* neighbours *)
Lemma rel_LR X (w : X ⊑ G) (r2 : env X) Rt ty tx y vy ky x vx kx : okenv r2 -> V2 r2 Rt Rt (rc w (cRB a)) (res (cRB a) w vR) -> V2 r2 ty ty (rc w a) vy -> V2 r2 tx tx (rc w a) vx ->
  T (rc w a) (rc w a) y vy (inst r2 ty) vy -> T (rc w a) (rc w a) x vx (inst r2 tx) vx -> LR prop X r2 (tApp (tApp Rt ty) tx) _ (cS U_leaf X (R X w y vy ky x vx kx)).
Proof.
intros Hr HR Hy Hx Ey Ex.
pose (f1 := fun X (u : X ⊑ G) x (vx : V X u) (_ : vK a X u x vx) => cT U_leaf X prop); pose (f0 := fun D (w : D ⊑ G) y (vy : V D w) (_ : vK a D w y vy) => cPi D G w a f1).
pose proof (app_V2 X r2 _ _ _ _ G w _ a _ _ f0 (res (cRB a) w vR) vy y Hr (HcS _ w) HR Hy Ey ky) as K1.
assert (Hc1 : wS (cPi X G w a f1)) by exact (cRi_s U_leaf a a X w X w X hid hid (ae _ w)).
pose proof (app_V2 X r2 _ _ _ _ G w _ a _ _ f1 _ vx x Hr Hc1 K1 Hx Ex kx) as K2.
exact (VAL_inv _ _ _ _ _ _ (proj1 (proj1 K2))).
Qed.
Lemma rl_rcl D (w : D ⊑ G) X (u : X ⊑ D) (u' : X ⊑ G) t v t' v' : E (rl U_leaf (rc w a) _ _ a) X u u' t v t' v' <-> E (rl U_leaf a _ _ a) X (u ∘ w) u' t v t' v'.
Proof. destruct a; reflexivity. Qed.
Lemma acc_LR X (w : X ⊑ G) (r3 : env X) A3 R3 x3 x v : okenv r3 -> LR sA X r3 A3 _ (rc w a) -> V2 r3 R3 R3 (rc w (cRB a)) (res (cRB a) w vR) -> V2 r3 x3 x3 (rc w a) v ->
  T (rc w a) (rc w a) x v (inst r3 x3) v -> LR prop X r3 (tAcc A3 R3 x3) _ (cS U_leaf X (AW X w x v)).
Proof.
intros Hr HA (HR&_&_) (Hx&_&_) Ex; pose proof (aw _ w) as Haw.
assert (HaE : Eq (rl U_leaf a _ _ (rc w a)) X w hid) by exact (proj1 (Q_l_iff _ _ a _ _ (rc w a) w) Haw).
pose proof (cRB_Eq _ _ a _ _ (rc w a) X w hid HaE) as HRE.
destruct (e_to _ _ _ HRE (T_e (cRB a) (cRB a) (w := w) (w' := w) (proj1 (proj2 HR)))) as [vR' HvR'].
assert (ER : EQ (inst r3 R3) (rc w (cRB a)) (res (cRB a) w vR) (cRB (rc w a)) vR') by exact (conj HRE HvR').
pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hr HR ER) as [HR1 HR2].
refine (lrAcc sA X r3 A3 R3 x3 _ (rc w a) vR' v _ _ HA HR1 HR2 (proj1 Hx) (proj2 Hx) _).
pose proof (okA_cand _ _ _ _ _ _ (okA_i _ _ _ _ _ _ _ _ Haw HR2 (proj2 Hx))) as HC.
refine (cS_Q _ _ _ HC _).
pose proof (ord_oeq U_leaf a vR (rc w a) vR' X w hid _ _ HaE HvR') as O.
refine (AccW_eq U_leaf (rc w a) (ord U_leaf (rc w a) vR') a R X hid w (inst r3 x3) v x v (oeq_sym _ _ _ _ _ _ _ _ O) O _).
apply rl_rcl; exact (e_sym _ _ _ (ae _ w) (T_e a a Ex)).
Qed.

Section InvCode.
Context {D : context} (w : D ⊑ G) x v (kx : vK a D w x v).
Definition xk X (u : X ⊑ D) : vK a X (u ∘ w) (Rh u x) (rv U_leaf a D w X u v) := vK_rst U_leaf a D w X u x v (ae D w) kx.
Definition RR X (u : X ⊑ D) y vy ky : rel X := R X (u ∘ w) y vy ky (Rh u x) (rv U_leaf a D w X u v) (xk X u).
Definition KO X (u : X ⊑ D) y (vy : V X (u ∘ w)) y' (vy' : V X (u ∘ w)) : Prop := eqE (Ent y (rc u (rc w a)) vy) (Ent y' (rc u (rc w a)) vy').
Definition KR {X} (C : rel X) Y (z : Y ⊑ X) r (t : unit) r' (t' : unit) : Prop := eqE (Ent r (rc z (cS U_leaf X C)) t) (Ent r' (rc z (cS U_leaf X C)) t').
Definition ko X (u : X ⊑ D) y vy (k : KO X u y vy y vy) : vK a X (u ∘ w) y vy := proj1 (kv2 _ w _ u y vy) k.
(* the ascription identifies the universes of the leaf with those of the relation *)
Definition inP X (u : X ⊑ D) y vy ky := ltac:(let c := constr:(cPi X X hid (cS U_leaf X (RR X u y vy ky)) (fun Y (z : Y ⊑ X) r t (_ : KR (RR X u y vy ky) Y z r t r t) => cS U_leaf Y (rst z (AW X (u ∘ w) y vy)))) in let _ := constr:(cRB c) in exact c).
Definition outP := cPi D D hid (rc w a) (fun X (u : X ⊑ D) y vy (ky : KO X u y vy y vy) => cS U_leaf X (sqr (inP X u y vy (ko _ _ _ _ ky)))).
Lemma RR_nat X (u : X ⊑ D) y vy ky Y (z : Y ⊑ X) k1 : eqr (rst z (RR X u y vy ky)) (RR Y (z ∘ u) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) k1).
Proof.
unfold RR; pose proof (vK_rst U_leaf a _ (u ∘ w) _ z _ _ (ae _ _) (xk X u)) as k2.
refine (eqr_trans _ _ _ _ (ord_nat' X (u ∘ w) y vy ky _ _ (xk X u) Y z k1 k2) _).
assert (A : forall x0 (v0 : V Y (z ∘ u ∘ w)) x1 v1 (e : x0 = x1) (e' : v0 = v1) k0 k1', eqr (R Y (z ∘ u ∘ w) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) k1 x0 v0 k0) (R Y (z ∘ u ∘ w) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) k1 x1 v1 k1')).
{ intros; subst; apply ord_irr. }
exact (A _ _ _ _ (Rh_comp _ _ _ _ _ _) (rv_comp _ _ _ a _ w _ u _ z v) k2 _).
Qed.
Lemma inv_iff : (forall X u y vy ky, wS (inP X u y vy ky)) -> wS outP -> eqr (sqr outP) (IW D w x v).
Proof.
intros Hin Hout D1 u0 t t'; rewrite (sqr_iff _ _ hid _ (rc w a) _ (fun X (u : X ⊑ D) y vy (ky : KO X u y vy y vy) => sqr (inP X u y vy (ko _ _ _ _ ky))) Hout D1 u0 t t'); split.
- intros H Y y z vz kz kx1 z' vz' r r' Hz Hr.
  pose proof (proj2 (kv2 _ w _ (y ∘ u0) z vz) kz) as ky.
  pose proof (H Y y z vz z' vz' ky (proj2 (E_rc2 _ w _ (y ∘ u0) (y ∘ u0) _ _ _ _) Hz)) as K.
  apply (sqr_iff _ _ hid _ (cS U_leaf Y (RR Y (y ∘ u0) z vz (ko _ _ _ _ ky))) _ (fun Y1 z1 r1 t1 (_ : KR (RR Y (y ∘ u0) z vz (ko _ _ _ _ ky)) Y1 z1 r1 t1 r1 t1) => rst z1 (AW Y (y ∘ u0 ∘ w) z vz)) (Hin _ _ _ _ _)) in K.
  pose proof (proj1 (ord_irr Y (y ∘ u0 ∘ w) z vz kz (ko _ _ _ _ ky) _ _ kx1 (xk Y (y ∘ u0)) Y hid r r') Hr) as Hr1.
  pose proof (ord_cand Y (y ∘ u0 ∘ w) z vz (ko _ _ _ _ ky) _ _ (xk Y (y ∘ u0))) as HC.
  assert (kr : KR (RR Y (y ∘ u0) z vz (ko _ _ _ _ ky)) Y hid r tt r tt).
  { split; [exact (cS_Q _ (rst hid (RR Y (y ∘ u0) z vz (ko _ _ _ _ ky))) _ HC (fun _ _ _ _ => conj (fun q => q) (fun q => q)))|]; pose proof (c_trans _ HC _ _ _ _ _ Hr1 (c_sym _ HC _ _ _ _ Hr1)) as q; exact (conj q q). }
  pose proof (K Y hid r tt r' tt kr (conj Hr1 Hr1)) as L; rewrite !Rh_id in L.
  exact (AccC_tr _ _ _ _ _ _ _ _ _ _ _ (Rh_id _ _) (rv_id _ _ a _ _ vz) L).
- intros H X u y vy y' vy' ky Hy; apply (E_rc2 _ w _ (u ∘ u0) (u ∘ u0)) in Hy.
  apply (sqr_iff _ _ hid _ (cS U_leaf X (RR X (u ∘ u0) y vy (ko _ _ _ _ ky))) _ (fun Y1 z1 r1 t1 (_ : KR (RR X (u ∘ u0) y vy (ko _ _ _ _ ky)) Y1 z1 r1 t1 r1 t1) => rst z1 (AW X (u ∘ u0 ∘ w) y vy)) (Hin _ _ _ _ _)).
  intros Y z r tr r' tr' kr [Hr _].
  pose proof (E_rst _ _ _ _ _ _ _ _ _ z _ _ _ _ (ae _ (u ∘ u0 ∘ w)) Hy) as Hyz; pose proof (e_l _ _ _ (ae _ (z ∘ u ∘ u0 ∘ w)) Hyz) as kz.
  pose proof (proj1 (RR_nat X (u ∘ u0) y vy (ko _ _ _ _ ky) Y z kz Y hid r r') Hr) as Hr1.
  pose proof (H Y (z ∘ u) _ _ kz (xk Y (z ∘ u ∘ u0)) _ _ r r' Hyz Hr1) as L.
  rewrite !Rh_app, ?Rh_comp; exact L.
Qed.
End InvCode.

(** ** Types in an environment *)
Lemma EQ_rcv D (w : D ⊑ G) X (u : X ⊑ D) y vy : okE (Ent y (rc u (rc w a)) vy) -> EQ y (rc u (rc w a)) vy (rc (u ∘ w) a) vy.
Proof. intros H; destruct a; exact H. Qed.
Definition OK D (w : D ⊑ G) (r1 : env D) A1 R1 : Prop := okenv r1 /\ LR sA D r1 A1 _ (rc w a) /\ V2 r1 R1 R1 (rc w (cRB a)) (res (cRB a) w vR).
Definition Vx D (w : D ⊑ G) (r1 : env D) x1 x v : Prop := V2 r1 x1 x1 (rc w a) v /\ T (rc w a) (rc w a) x v (inst r1 x1) v.
Lemma OK_wk D (w : D ⊑ G) r1 A1 R1 X (u : X ⊑ D) e : OK D w r1 A1 R1 -> okE e -> OK X (u ∘ w) (cons e (rste u r1)) (shf A1) (shf R1).
Proof. intros (Hr&HA&HR) He; split; [now apply cons_ok|split; [exact (wk_LR _ _ a _ _ w _ _ _ u _ Hr He HA)|exact (wk_V2 _ _ (cRB a) _ w _ _ _ _ _ u _ Hr He (HcR _ w) HR)]]. Qed.
Lemma Vx_wk D (w : D ⊑ G) r1 x1 x v X (u : X ⊑ D) e : okenv r1 -> Vx D w r1 x1 x v -> okE e -> Vx X (u ∘ w) (cons e (rste u r1)) (shf x1) (Rh u x) (rv U_leaf a D w X u v).
Proof.
intros Hr [H1 H2] He; split; [exact (wk_V2 _ _ a _ w _ _ _ _ _ u _ Hr He (aw _ w) H1)|]; rewrite inst_x; change (inst (fun n => cons e (rste u r1) (shift n)) x1) with (inst (rste u r1) x1); rewrite inst_rst.
exact (T_i a a (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ (ae _ w) (T_e a a H2))).
Qed.
Lemma Vx_0 D (w : D ⊑ G) r1 X (u : X ⊑ D) y vy : okenv r1 -> okE (Ent y (rc u (rc w a)) vy) -> Vx X (u ∘ w) (cons (Ent y (rc u (rc w a)) vy) (rste u r1)) (tRel 0) y vy.
Proof.
intros Hr He; pose proof (EQ_rcv _ w _ u y vy He) as K; split; [exact (var_V2 _ _ 0 _ _ _ (cons_ok _ _ _ u _ Hr He) K)|exact (T_i a a (proj1 (kv2 _ w _ u y vy) He))].
Qed.
Lemma RR_LR D (w : D ⊑ G) x v kx (r1 : env D) A1 R1 x1 X (u : X ⊑ D) y vy (k : KO w X u y vy y vy) ky : OK D w r1 A1 R1 -> Vx D w r1 x1 x v ->
  LR prop X (cons (Ent y (rc u (rc w a)) vy) (rste u r1)) (accRel (shf R1) (tRel 0) (shf x1)) _ (cS U_leaf X (RR w x v kx X u y vy ky)).
Proof.
intros H Hx; pose proof (OK_wk _ _ _ _ _ _ u _ H k) as (Hr2&_&HR2); pose proof (Vx_wk _ _ _ _ _ _ _ u _ (proj1 H) Hx k) as [X1 X2]; pose proof (Vx_0 _ w _ _ u _ _ (proj1 H) k) as [Y1 Y2].
exact (rel_LR _ (u ∘ w) _ _ _ _ _ _ _ _ _ _ Hr2 HR2 Y1 X1 Y2 X2).
Qed.
Lemma dom_hid D (w : D ⊑ G) r1 A1 R1 : OK D w r1 A1 R1 -> LR sA D r1 A1 _ (rc hid (rc w a)).
Proof. intros (Hr&HA&_); exact (LR_Q _ _ _ _ _ _ _ _ Hr HA (q_sym _ _ _ (Q_hid _ _ _ (aw _ w)))). Qed.
Theorem inv_LR0 D (w : D ⊑ G) x v (kx : vK a D w x v) (r1 : env D) A1 R1 x1 : OK D w r1 A1 R1 -> Vx D w r1 x1 x v ->
  (forall X u y vy ky, wS (inP w x v kx X u y vy ky)) /\ wS (outP w x v kx) /\ cand (IW D w x v) /\ LR prop D r1 (accInvTy A1 R1 x1) _ (cS U_leaf D (IW D w x v)).
Proof.
intros H Hx; pose proof (proj1 H) as Hr.
assert (Hin : forall X (u : X ⊑ D) y vy (k : KO w X u y vy y vy) ky, wS (inP w x v kx X u y vy ky) /\
  LR prop X (cons (Ent y (rc u (rc w a)) vy) (rste u r1)) (tProd (accRel (shf R1) (tRel 0) (shf x1)) (tAcc (shf (shf A1)) (shf (shf R1)) (tRel 1))) _ (cS U_leaf X (sqr (inP w x v kx X u y vy ky)))).
{ intros X u y vy k ky; pose proof (OK_wk _ _ _ _ _ _ u _ H k) as H2; pose proof (Vx_0 _ w _ _ u _ _ Hr k) as Y0; pose proof (ord_cand X (u ∘ w) y vy ky _ _ (xk w x v kx X u)) as HC.
  refine (lrPi_free prop prop X _ _ _ X hid _ (cS U_leaf X (RR w x v kx X u y vy ky)) _ _ (fun Y (z : Y ⊑ X) q t (_ : KR (RR w x v kx X u y vy ky) Y z q t q t) => cS U_leaf Y (rst z (AW X (u ∘ w) y vy))) (proj1 H2) (KE_S _ _ HC) _ _).
  - exact (LR_Q _ _ _ _ _ _ _ _ (proj1 H2) (RR_LR _ w x v kx r1 A1 R1 x1 X u y vy k ky H Hx) (cS_hid _ _ HC)).
  - intros Y z q t _ Hq; pose proof (OK_wk _ _ _ _ _ _ z _ H2 Hq) as (Hr3&HA3&HR3); pose proof (Vx_wk _ _ _ _ _ _ _ z _ (proj1 H2) Y0 Hq) as [Y1 Y2].
    refine (LR_Q _ _ _ _ _ _ _ _ Hr3 (acc_LR _ _ _ _ _ _ _ _ Hr3 HA3 HR3 Y1 Y2) (cS_Q _ _ _ (AW_cand _ _ _ _ _) (eqr_sym _ _ _ (AW_rst _ _ _ _ _ z)))).
    exact (vK_rst U_leaf a _ _ _ z _ _ (ae _ _) ky). }
destruct (lrPi_free prop sA D r1 A1 (tProd (accRel (shf R1) (tRel 0) (shf x1)) (tAcc (shf (shf A1)) (shf (shf R1)) (tRel 1))) D hid _ (rc w a) _ _
  (fun X (u : X ⊑ D) y vy (ky : KO w X u y vy y vy) => cS U_leaf X (sqr (inP w x v kx X u y vy (ko _ _ _ _ _ ky)))) Hr (KE_h _ _ (rc w a) (aw _ w)) (dom_hid _ _ _ _ _ H)
  (fun X u y vy k _ => proj2 (Hin X u y vy k (ko _ _ _ _ _ k)))) as [Hout HL].
assert (Hin' : forall X u y vy ky, wS (inP w x v kx X u y vy ky)) by (intros X u y vy ky; exact (proj1 (Hin X u y vy (proj2 (kv2 _ w _ u y vy) ky) ky))).
pose proof (inv_iff w x v kx Hin' Hout) as HE; pose proof (sqr_cand _ _ _ (S_Q _ _ _ _ _ _ Hout)) as HC; split; [exact Hin'|split; [exact Hout|split; [exact (cand_eqr _ _ _ HC HE)|]]].
exact (LR_Q _ _ _ _ _ _ _ _ Hr HL (cS_Q _ _ _ HC HE)).
Qed.
Corollary inv_LR D (w : D ⊑ G) x v (kx : vK a D w x v) (r1 : env D) A1 R1 x1 : OK D w r1 A1 R1 -> Vx D w r1 x1 x v -> cand (IW D w x v) /\ LR prop D r1 (accInvTy A1 R1 x1) _ (cS U_leaf D (IW D w x v)).
Proof. intros H Hx; exact (proj2 (proj2 (inv_LR0 _ _ _ _ kx _ _ _ _ H Hx))). Qed.

(** ** Proofs: introductions and recursive calls *)
Notation app2 f y r := (tApp (tApp f y) r).
Lemma AW_hid D (w : D ⊑ G) x v p p' : AW D w x v D hid p p' <-> AccC U_leaf a R D w x v p p'.
Proof.
split; intros H; [exact (AccC_tr _ _ _ _ _ _ _ _ _ _ _ (Rh_id _ _) (rv_id _ _ a _ w v) H)|exact (AccC_tr _ _ _ _ _ _ _ _ _ _ _ (eq_sym (Rh_id _ _)) (eq_sym (rv_id _ _ a _ w v)) H)].
Qed.
Lemma ord_tr X (w : X ⊑ G) y vy ky x x' v v' (kx' : vK a X w x' v') : x = x' -> v = v' -> exists k, forall r r', R X w y vy ky x' v' kx' X hid r r' -> R X w y vy ky x v k X hid r r'.
Proof. intros -> ->; exists kx'; auto. Qed.
(* arguments of introductions, in extended contexts *)
Lemma IW_rst D (w : D ⊑ G) x v X (u : X ⊑ D) : eqr (rst u (IW D w x v)) (IW X (u ∘ w) (Rh u x) (rv U_leaf a D w X u v)).
Proof.
intros Y y f f'; split; intros H Z z b vb kb kx b' vb' r r' Hb Hr.
- destruct (ord_tr Z _ b vb kb _ _ _ _ kx (eq_sym (Rh_comp _ _ _ (z ∘ y) u x)) (eq_sym (rv_comp _ _ _ a _ w _ u _ (z ∘ y) v))) as [k K].
  exact (H Z z b vb kb k b' vb' r r' Hb (K _ _ Hr)).
- destruct (ord_tr Z _ b vb kb _ _ _ _ kx (Rh_comp _ _ _ (z ∘ y) u x) (rv_comp _ _ _ a _ w _ u _ (z ∘ y) v)) as [k K].
  exact (H Z z b vb kb k b' vb' r r' Hb (K _ _ Hr)).
Qed.
Lemma IW_mono D (w : D ⊑ G) x v f f' X (u : X ⊑ D) : IW D w x v D hid f f' -> IW D w x v X u (Rh u f) (Rh u f').
Proof. intros H Y y z vz kz kx z' vz' r r' Hz Hr; rewrite !Rh_comp; exact (H Y (y ∘ u) z vz kz kx z' vz' r r' Hz Hr). Qed.
Lemma KR_i {X} (C : rel X) Y (z : Y ⊑ X) f t : KR C Y z f t f t -> C Y z f f /\ cv f f.
Proof. intros [H [K _]]; split; [exact K|exact (c_esc _ (proj1 H) Y hid _ _ K)]. Qed.
Lemma KR_IW D (w : D ⊑ G) x v Y (z : Y ⊑ D) f t : KR (IW D w x v) Y z f t f t -> IW Y (z ∘ w) (Rh z x) (rv U_leaf a D w Y z v) Y hid f f.
Proof. intros H; exact (proj1 (IW_rst D w x v Y z Y hid f f) (proj1 (KR_i _ _ _ _ _ H))). Qed.
Lemma toI_intro A1 R1 x1 f : toI (tAccIntro A1 R1 x1 f) f.
Proof. exists A1, R1, x1; constructor; reflexivity. Qed.
Lemma intro_W D (w : D ⊑ G) x v X (u : X ⊑ D) A1 R1 x1 A2 R2 x2 f f' : IW D w x v X u f f' -> cv f f' -> AW D w x v X u (tAccIntro A1 R1 x1 f) (tAccIntro A2 R2 x2 f').
Proof. intros H [K]; refine (AccW_in _ _ _ _ _ _ _ _ _ _ _ _ _ H (toI_intro _ _ _ _) (toI_intro _ _ _ _) _); constructor; now apply eqNf_tAccIntro. Qed.
(* the parameters do not matter: a representative *)
Definition itr f := tAccIntro (tSort set) (tSort set) (tSort set) f.
Lemma itr_ok D (w : D ⊑ G) x v f X (u : X ⊑ D) : IW D w x v D hid f f -> cv f f -> AW X (u ∘ w) (Rh u x) (rv U_leaf a D w X u v) X hid (itr (Rh u f)) (itr (Rh u f)).
Proof. intros H Hc; apply intro_W; [exact (proj1 (IW_rst D w x v X u X hid _ _) (IW_mono D w x v f f X u H))|now apply cv_Rh]. Qed.
Lemma intro_Vd D (w : D ⊑ G) x v (r1 : env D) A1 R1 x1 f : cand (IW D w x v) -> Vd r1 f (cS U_leaf D (IW D w x v)) tt -> Vd r1 (tAccIntro A1 R1 x1 f) (cS U_leaf D (AW D w x v)) tt.
Proof.
intros HC [_ [H1 H2]]; assert (K : forall X (u : X ⊑ D) A1 R1 x1 A2 R2 x2 f f', IW D w x v X u f f' -> AW D w x v X u (tAccIntro A1 R1 x1 f) (tAccIntro A2 R2 x2 f')) by (intros; apply intro_W; [assumption|exact (c_esc _ HC _ _ _ _ H)]).
split; [apply vlS|split; [split; apply K; [exact (proj1 H1)|exact (proj2 H1)]|intros X u r' Hs; split; apply K; [exact (proj1 (H2 X u r' Hs))|exact (proj2 (H2 X u r' Hs))]]].
Qed.
(* variables and weakening *)
Lemma wkI D (w : D ⊑ G) x v (r1 : env D) t t' X (u : X ⊑ D) ent : okenv r1 -> okE ent -> cand (IW D w x v) -> V2 r1 t t' (cS U_leaf D (IW D w x v)) tt ->
  V2 (cons ent (rste u r1)) (shf t) (shf t') (cS U_leaf X (IW X (u ∘ w) (Rh u x) (rv U_leaf a D w X u v))) tt.
Proof.
intros Hr He HC H; exact (V2_S _ _ _ _ _ _ (cons_ok _ _ _ u _ Hr He) (cand_rst _ _ u _ HC) (IW_rst D w x v X u) (wk0 _ _ (cS U_leaf D (IW D w x v)) tt _ _ _ _ u _ Hr He (cS_Q _ _ _ HC (fun _ _ _ _ => iff_refl _)) H)).
Qed.
Section Rec.
Context {D : context} (w : D ⊑ G) x v (kx : vK a D w x v).
Lemma RRq X (u : X ⊑ D) y vy (ky : KO w X u y vy y vy) Y (z : Y ⊑ X) q t (kq : KR (RR w x v kx X u y vy (ko w X u y vy ky)) Y z q t q t) k1 :
  RR w x v kx Y (z ∘ u) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) k1 Y hid q q.
Proof. exact (proj1 (RR_nat w x v kx X u y vy (ko w X u y vy ky) Y z k1 Y hid q q) (proj1 (proj2 kq))). Qed.
Lemma rec_rel f f' (Hf : IW D w x v D hid f f') X (u : X ⊑ D) y vy (ky : KO w X u y vy y vy) Y (z : Y ⊑ X) q t (kq : KR (RR w x v kx X u y vy (ko w X u y vy ky)) Y z q t q t) :
  AW Y (z ∘ u ∘ w) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) Y hid (app2 (Rh (z ∘ u) f) (Rh z y) q) (app2 (Rh (z ∘ u) f') (Rh z y) q).
Proof.
apply AW_hid; pose (k1 := vK_rst U_leaf a X (u ∘ w) Y z y vy (ae X (u ∘ w)) (ko w X u y vy ky)).
exact (Hf Y (z ∘ u) _ _ k1 (xk w x v kx Y (z ∘ u)) _ _ q q k1 (RRq X u y vy ky Y z q t kq k1)).
Qed.
(* the recursive calls of an argument *)
Lemma rec_arg_V2 (r1 : env D) A1 R1 tx tf tf' : OK D w r1 A1 R1 -> Vx D w r1 tx x v -> V2 r1 tf tf' (cS U_leaf D (IW D w x v)) tt ->
  forall X (u : X ⊑ D) y vy (ky : KO w X u y vy y vy) Y (z : Y ⊑ X) q t (kq : KR (RR w x v kx X u y vy (ko w X u y vy ky)) Y z q t q t),
  V2 (cons (Ent q (rc z (cS U_leaf X (RR w x v kx X u y vy (ko w X u y vy ky)))) t) (rste z (cons (Ent y (rc u (rc w a)) vy) (rste u r1)))) (app2 (shf (shf tf)) (tRel 1) (tRel 0)) (app2 (shf (shf tf')) (tRel 1) (tRel 0))
    (cS U_leaf Y (AW Y (z ∘ u ∘ w) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy))) tt.
Proof.
intros O Hx Ht X u y vy ky Y z q t kq; pose proof (proj1 O) as Hr1.
assert (Hin : forall X (u : X ⊑ D) y vy ky, wS (inP w x v kx X u y vy ky)) by (intros; exact (proj1 (inv_LR0 D w x v kx r1 _ _ _ O Hx) _ _ _ _ _)).
pose proof (proj1 (proj2 (inv_LR0 D w x v kx r1 _ _ _ O Hx))) as Hout.
pose proof (inv_iff w x v kx Hin Hout) as HE.
(* as a function, applied to the last variable, twice *)
pose proof (V2_S _ _ _ _ _ _ Hr1 (cand_eqr _ _ _ (sqr_cand _ _ _ (S_Q _ _ _ _ _ _ Hout)) HE) (eqr_sym _ _ _ HE) Ht) as T0.
pose proof (out_V2 hid (rc w a) (fun X (u : X ⊑ D) y vy (ky : KO w X u y vy y vy) => cS U_leaf X (sqr (inP w x v kx X u y vy (ko _ _ _ _ _ ky)))) prop Hout (fun _ _ _ _ _ _ _ => I) r1 _ _ tt T0) as T1.
pose proof (wk0 _ _ _ _ _ _ _ _ u _ Hr1 ky (S_Q _ _ _ _ _ _ Hout) T1) as T2; pose proof (cons_ok _ _ _ u _ Hr1 ky) as Hr2; pose proof (S_rst _ _ _ _ _ _ _ u Hout) as Hc2.
pose proof (app_V2 X _ _ _ _ _ D u _ (rc w a) _ _ (fun X (u : X ⊑ D) y vy (ky : KO w X u y vy y vy) => cS U_leaf X (sqr (inP w x v kx X u y vy (ko _ _ _ _ _ ky)))) _ vy y Hr2 Hc2 T2 (var_V2 _ _ 0 _ _ _ Hr2 ky) (proj2 ky) ky) as T3.
pose proof (out_V2 hid (cS U_leaf X (RR w x v kx X u y vy (ko _ _ _ _ _ ky))) (fun Y (z : Y ⊑ X) r t (_ : KR (RR w x v kx X u y vy (ko _ _ _ _ _ ky)) Y z r t r t) => cS U_leaf Y (rst z (AW X (u ∘ w) y vy))) prop (Hin X u y vy (ko _ _ _ _ _ ky)) (fun _ _ _ _ _ _ _ => I) _ _ _ _ T3) as T4.
pose proof (Hin X u y vy (ko _ _ _ _ _ ky)) as Hci; unfold inP in Hci at 1 2.
pose proof (wk0 X _ (inP w x v kx X u y vy (ko _ _ _ _ _ ky)) _ _ _ _ _ z _ Hr2 kq (or_intror Hci) T4) as T5; pose proof (cons_ok _ _ _ z _ Hr2 kq) as Hr3; pose proof (S_rst hid (cS U_leaf X (RR w x v kx X u y vy (ko _ _ _ _ _ ky))) (fun Y (z : Y ⊑ X) r t (_ : KR (RR w x v kx X u y vy (ko _ _ _ _ _ ky)) Y z r t r t) => cS U_leaf Y (rst z (AW X (u ∘ w) y vy))) hid (cS U_leaf X (RR w x v kx X u y vy (ko _ _ _ _ _ ky))) (fun Y (z : Y ⊑ X) r t (_ : KR (RR w x v kx X u y vy (ko _ _ _ _ _ ky)) Y z r t r t) => cS U_leaf Y (rst z (AW X (u ∘ w) y vy))) _ z Hci) as Hc3.
pose proof (app_V2 Y _ _ _ _ _ X z _ (cS U_leaf X (RR w x v kx X u y vy (ko _ _ _ _ _ ky))) _ _ (fun Y (z : Y ⊑ X) r t (_ : KR (RR w x v kx X u y vy (ko _ _ _ _ _ ky)) Y z r t r t) => cS U_leaf Y (rst z (AW X (u ∘ w) y vy))) _ t q Hr3 Hc3 T5 (var_V2 _ _ 0 _ _ _ Hr3 kq) (proj2 kq) kq) as T6.
exact (V2_S _ _ _ _ _ _ Hr3 (cand_rst _ _ z _ (AW_cand _ _ _ _ (ko _ _ _ _ _ ky))) (AW_rst _ _ _ _ _ z) T6).
Qed.
Lemma rec_arg_T (r1 : env D) f tf (Hf : IW D w x v D hid f (inst r1 tf)) X (u : X ⊑ D) y vy (ky : KO w X u y vy y vy) Y (z : Y ⊑ X) q t (kq : KR (RR w x v kx X u y vy (ko w X u y vy ky)) Y z q t q t) :
  AW Y (z ∘ u ∘ w) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) Y hid (app2 (Rh (z ∘ u) f) (Rh z y) q)
    (inst (cons (Ent q (rc z (cS U_leaf X (RR w x v kx X u y vy (ko w X u y vy ky)))) t) (rste z (cons (Ent y (rc u (rc w a)) vy) (rste u r1)))) (app2 (shf (shf tf)) (tRel 1) (tRel 0))).
Proof.
pose proof (rec_rel f _ Hf X u y vy ky Y z q t kq) as K.
match goal with |- AW _ _ _ _ _ _ _ (inst ?r4 _) => assert (e : Rh (z ∘ u) (inst r1 tf) = inst r4 (shf (shf tf))) end.
{ rewrite !inst_x, <- inst_rst; unfold inst; apply ext_term; intros n; symmetry; exact (Rh_comp _ _ _ _ _ _). }
exact (eq_ind _ (fun T0 => AW Y (z ∘ u ∘ w) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) Y hid _ (app2 T0 (Rh z y) q)) K _ e).
Qed.
End Rec.

(** ** The motive *)
(* its code depends on the element and on the proof *)
Section Motive.
Context (s : sort) {CV : forall D (w : D ⊑ G) x v (k : vK a D w x v) p, AW D w x v D hid p p -> forall X, X ⊑ D -> Type}
  (Cn : forall D (w : D ⊑ G) x v (k : vK a D w x v) p (l : AW D w x v D hid p p), bcode D (CV D w x v k p l)).
Notation up2 ρ := (upRen_term_term (upRen_term_term ρ)).
Definition PK D (w : D ⊑ G) (r1 : env D) P1 : Prop := forall Y (z : Y ⊑ D) y vy k p l (r4 : env Y) ρ, okenv r4 ->
  sim (cons (accE p (AW Y (z ∘ w) y vy)) (cons (Ent y (rc (z ∘ w) a) vy) (rste z r1))) (fun n => r4 (ρ n)) -> LR s Y r4 (ren_term ρ P1) _ (Cn Y (z ∘ w) y vy k p l).
Lemma PK_wk D (w : D ⊑ G) r1 P1 X (u : X ⊑ D) e : okenv r1 -> PK D w r1 P1 -> PK X (u ∘ w) (cons e (rste u r1)) (ren_term (up2 shift) P1).
Proof.
intros Hr H Y z y vy k p l r4 ρ Hr4 Hs; rewrite renRen_term; refine (H Y (z ∘ u) y vy k p l r4 _ Hr4 _).
intros [|[|n]]; [exact (Hs 0)|exact (Hs 1)|]; exact (eqE_trans _ _ _ _ (eqE_sym _ _ _ (rstE_comp _ _ _ z u _ (Hr n))) (Hs (S (S (S n))))).
Qed.
(* the type of the motive, at terms related to the element and to the proof *)
Lemma PK_sub D (w : D ⊑ G) r1 P1 x v k p l tx tp : okenv r1 -> PK D w r1 P1 -> Vd r1 tx (rc w a) v -> T (rc w a) (rc w a) x v (inst r1 tx) v ->
  Vd r1 tp (cS U_leaf D (AW D w x v)) tt -> AW D w x v D hid p (inst r1 tp) -> LR s D r1 P1[tp .: tx..] _ (Cn D w x v k p l).
Proof.
intros Hr HP Hx Ex Hp Ep; pose proof (aw _ w) as Haw; pose proof (AW_cand D w x v k) as HC.
pose (r4 := cons (accE (inst r1 tp) (AW D w x v)) (cons (Ent (inst r1 tx) (rc w a) v) r1)).
assert (H4 : okenv r4).
{ apply sim_cons; [exact (accE_eq _ _ _ _ HC (proj1 (proj1 (proj2 Hp))))|apply sim_cons; [exact (conj Haw (proj1 (proj2 Hx)))|exact Hr]]. }
assert (H5 : sim (cons (accE p (AW D w x v)) (cons (Ent x (rc w a) v) (rste hid r1))) r4).
{ apply sim_cons; [exact (accE_eq _ _ _ _ HC Ep)|apply sim_cons; [exact (conj Haw Ex)|intros n; exact (rstE_id _ _ (Hr n))]]. }
pose proof (HP D hid x v k p l r4 (fun n => n) H4 H5) as K; rewrite (rinstId'_term P1 : ren_term (fun n => n) P1 = P1) in K.
refine (proj1 substitution_all _ _ _ _ _ _ K (tp .: tx..) r1 H4 Hr _).
intros [|[|n]]; [split; [reflexivity|right; split; [exact (HS_wf _ _ _ (cS_Q _ _ _ HC (fun _ _ _ _ => iff_refl _)))|exact Hp]]|split; [reflexivity|right; split; [exact (HS_wf _ _ _ Haw)|exact Hx]]|].
split; [reflexivity|left; exists n; split; [reflexivity|exact (Hr n)]].
Qed.
Definition ihI D (w : D ⊑ G) x v kx f (Hf : IW D w x v D hid f f) X (u : X ⊑ D) y vy (ky : KO w X u y vy y vy) :=
  cPi X X hid (cS U_leaf X (RR w x v kx X u y vy (ko _ _ _ _ _ ky))) (fun Y (z : Y ⊑ X) q t (kq : KR (RR w x v kx X u y vy (ko _ _ _ _ _ ky)) Y z q t q t) =>
    Cn Y (z ∘ u ∘ w) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) (vK_rst U_leaf a X (u ∘ w) Y z y vy (ae X (u ∘ w)) (ko _ _ _ _ _ ky))
      (app2 (Rh (z ∘ u) f) (Rh z y) q) (rec_rel w x v kx f f Hf X u y vy ky Y z q t kq)).
Definition ihP D (w : D ⊑ G) x v kx f Hf := cPi D D hid (rc w a) (fun X (u : X ⊑ D) y vy (ky : KO w X u y vy y vy) => pc s (ihI D w x v kx f Hf X u y vy ky)).
(* what is needed of a term for the argument of an introduction *)
Definition Vf D (w : D ⊑ G) (r1 : env D) f1 x v f : Prop := V2 r1 f1 f1 (cS U_leaf D (IW D w x v)) tt /\ IW D w x v D hid f (inst r1 f1).
Notation ihB R1 P1 x1 f1 := (tProd (accRel (shf R1) (tRel 0) (shf x1)) (ren_term (up2 shift) (ren_term (up2 shift) P1))[(app2 (shf (shf f1)) (tRel 1) (tRel 0)) .: (tRel 1)..]).
Theorem ih_LR D (w : D ⊑ G) x v kx f Hf (r1 : env D) A1 R1 P1 x1 f1 : OK D w r1 A1 R1 -> PK D w r1 P1 -> Vx D w r1 x1 x v -> Vf D w r1 f1 x v f ->
  wS (ihP D w x v kx f Hf) /\ LR s D r1 (accIhTy A1 R1 P1 x1 f1) _ (pc s (ihP D w x v kx f Hf)) /\
  forall X (u : X ⊑ D) y vy (ky : KO w X u y vy y vy), wS (ihI D w x v kx f Hf X u y vy ky) /\
    LR s X (cons (Ent y (rc u (rc w a)) vy) (rste u r1)) (ihB R1 P1 x1 f1) _ (pc s (ihI D w x v kx f Hf X u y vy ky)).
Proof.
intros H HP Hx [Hf1 Ef]; pose proof (proj1 H) as Hr.
assert (Hin : forall X (u : X ⊑ D) y vy (ky : KO w X u y vy y vy), wS (ihI D w x v kx f Hf X u y vy ky) /\
  LR s X (cons (Ent y (rc u (rc w a)) vy) (rste u r1)) (ihB R1 P1 x1 f1) _ (pc s (ihI D w x v kx f Hf X u y vy ky))).
{ intros X u y vy ky; pose proof (OK_wk _ _ _ _ _ _ u _ H ky) as H2; pose proof (ord_cand X (u ∘ w) y vy (ko _ _ _ _ _ ky) _ _ (xk w x v kx X u)) as HC.
  refine (lrPi_free s prop X _ _ _ X hid _ (cS U_leaf X (RR w x v kx X u y vy (ko _ _ _ _ _ ky))) _ _ _ (proj1 H2) (KE_S _ _ HC) _ _).
  - exact (LR_Q _ _ _ _ _ _ _ _ (proj1 H2) (RR_LR _ w x v kx r1 A1 R1 x1 X u y vy ky _ H Hx) (cS_hid _ _ HC)).
  - intros Y z q t kq Hq; pose proof (cons_ok _ _ _ z _ (proj1 H2) Hq) as Hr3.
    destruct (Vx_wk _ _ _ _ _ _ _ z _ (proj1 H2) (Vx_0 _ w _ _ u _ _ Hr ky) Hq) as [[Y1 _] Y2].
    exact (PK_sub Y (z ∘ u ∘ w) _ _ _ _ _ _ _ _ _ Hr3 (PK_wk _ _ _ _ _ z _ (proj1 H2) (PK_wk _ _ _ _ _ u _ Hr HP)) Y1 Y2
      (proj1 (rec_arg_V2 w x v kx r1 A1 R1 x1 f1 f1 H Hx Hf1 X u y vy ky Y z q t kq)) (rec_arg_T w x v kx r1 f f1 Ef X u y vy ky Y z q t kq)). }
destruct (lrPi_free s sA D r1 A1 (ihB R1 P1 x1 f1) D hid _ (rc w a) (KO w) _ (fun X u y vy ky => pc s (ihI D w x v kx f Hf X u y vy ky)) Hr (KE_h _ _ (rc w a) (aw _ w)) (dom_hid _ _ _ _ _ H)
  (fun X u y vy ky _ => proj2 (Hin X u y vy ky))) as [Hout HL].
exact (conj Hout (conj HL Hin)).
Qed.

(* the type of the branch *)
Definition ivk {D} (w : D ⊑ G) x v (kx : vK a D w x v) Y (z : Y ⊑ D) := vK_rst U_leaf a D w Y z x v (ae D w) kx.
Definition brI D (w : D ⊑ G) x v kx f (Hf : IW D w x v D hid f f) (Hc : cv f f) :=
  cPi D D hid (pc s (ihP D w x v kx f Hf)) (fun Z (q : Z ⊑ D) ih vih (_ : KE (pc s (ihP D w x v kx f Hf)) Z q ih vih ih vih) =>
    Cn Z (q ∘ w) (Rh q x) (rv U_leaf a D w Z q v) (ivk w x v kx Z q) (itr (Rh q f)) (itr_ok D w x v f Z q Hf Hc)).
Definition brF D (w : D ⊑ G) x v kx := cPi D D hid (cS U_leaf D (IW D w x v)) (fun Y (z : Y ⊑ D) f t (kf : KR (IW D w x v) Y z f t f t) =>
  pc s (brI Y (z ∘ w) (Rh z x) (rv U_leaf a D w Y z v) (ivk w x v kx Y z) f (KR_IW D w x v Y z f t kf) (proj2 (KR_i _ _ _ _ _ kf)))).
Definition brP := cPi G G hid a (fun D (w : D ⊑ G) x v (kx : KE a D w x v x v) => pc s (brF D w x v (proj1 (kv D w x v) kx))).
Notation brB A1 R1 P1 x1 f1 := (tProd (accIhTy A1 R1 P1 x1 f1)
  (ren_term (up2 shift) P1)[(tAccIntro (shf A1) (shf R1) (shf x1) (shf f1)) .: (shf x1)..]).
Lemma brI_LR D (w : D ⊑ G) x v kx f Hf Hc (r1 : env D) A1 R1 P1 x1 f1 : OK D w r1 A1 R1 -> PK D w r1 P1 -> Vx D w r1 x1 x v -> Vf D w r1 f1 x v f ->
  wS (brI D w x v kx f Hf Hc) /\ LR s D r1 (brB A1 R1 P1 x1 f1) _ (pc s (brI D w x v kx f Hf Hc)).
Proof.
intros H HP Hx HF; pose proof (proj1 H) as Hr; destruct (ih_LR D w x v kx f Hf r1 _ _ _ _ _ H HP Hx HF) as (I1&I2&_); destruct HF as [Hf1 Ef].
pose proof (proj1 (inv_LR D w x v kx r1 _ _ _ H Hx)) as HC.
refine (lrPi_free s s D r1 _ _ D hid _ (pc s (ihP D w x v kx f Hf)) _ _ _ Hr (KE_h _ _ _ (LR_wf _ _ _ _ _ _ I2)) _ _).
- exact (LR_Q _ _ _ _ _ _ _ _ Hr I2 (q_sym _ _ _ (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ I2)))).
- intros Z q ih vih _ Hih; pose proof (cons_ok _ _ _ q _ Hr Hih) as Hr2; destruct (Vx_wk _ _ _ _ _ _ _ q _ Hr Hx Hih) as [[X1 _] X2].
  pose proof (wkI D w x v r1 _ _ Z q _ Hr Hih HC Hf1) as F1; pose proof (cand_eqr _ _ _ (cand_rst _ _ q _ HC) (IW_rst D w x v Z q)) as HC2.
  refine (PK_sub Z (q ∘ w) _ _ _ _ _ _ _ _ _ Hr2 (PK_wk _ _ _ _ _ q _ Hr HP) X1 X2 (intro_Vd _ _ _ _ _ _ _ _ _ HC2 (proj1 F1)) _).
  assert (K : IW Z (q ∘ w) (Rh q x) (rv U_leaf a D w Z q v) Z hid (Rh q f) (inst (cons (Ent ih (rc q (pc s (ihP D w x v kx f Hf))) vih) (rste q r1)) (shf f1))).
  { rewrite inst_x; change (inst (fun n => cons (Ent ih (rc q (pc s (ihP D w x v kx f Hf))) vih) (rste q r1) (shift n)) f1) with (inst (rste q r1) f1); rewrite inst_rst.
    exact (proj1 (IW_rst D w x v Z q Z hid _ _) (IW_mono D w x v _ _ Z q Ef)). }
  exact (intro_W _ _ _ _ _ _ _ _ _ _ _ _ _ _ K (c_esc _ HC2 _ _ _ _ K)).
Qed.
Theorem br_LR (r1 : env G) A1 R1 P1 : OK G hid r1 A1 R1 -> PK G hid r1 P1 ->
  wS brP /\ LR s G r1 (elimAccHypTy A1 R1 P1) _ (pc s brP) /\
  forall D (w : D ⊑ G) x v (kx : okE (Ent x (rc w a) v)), wS (brF D w x v (proj1 (kv D w x v) kx)) /\ forall Y (z : Y ⊑ D) f t (kf : KR (IW D w x v) Y z f t f t),
    wS (brI Y (z ∘ w) (Rh z x) (rv U_leaf a D w Y z v) (ivk w x v (proj1 (kv D w x v) kx) Y z) f (KR_IW D w x v Y z f t kf) (proj2 (KR_i _ _ _ _ _ kf))).
Proof.
intros H HP; pose proof (proj1 H) as Hr.
assert (Hx : forall D (w : D ⊑ G) x v (kx : okE (Ent x (rc w a) v)), let r2 := cons (Ent x (rc w a) v) (rste w r1) in OK D w r2 (shf A1) (shf R1) /\ PK D w r2 (ren_term (up2 shift) P1) /\ Vx D w r2 (tRel 0) x v).
{ intros D w x v kx r2; split; [exact (OK_wk _ hid _ _ _ _ w _ H kx)|split; [exact (PK_wk _ hid _ _ _ w _ Hr HP)|]].
  split; [exact (var_V2 _ r2 0 _ (rc w a) v (cons_ok _ _ _ w _ Hr kx) kx)|exact (proj2 kx)]. }
pose (BT := brB (shf (shf A1)) (shf (shf R1)) (ren_term (up2 shift) (ren_term (up2 shift) P1)) (tRel 1) (tRel 0)).
assert (H1 : forall D (w : D ⊑ G) x v (kx : okE (Ent x (rc w a) v)) Y (z : Y ⊑ D) f t (kf : KR (IW D w x v) Y z f t f t),
  let r3 := cons (Ent f (rc z (cS U_leaf D (IW D w x v))) t) (rste z (cons (Ent x (rc w a) v) (rste w r1))) in
  let B := brI Y (z ∘ w) (Rh z x) (rv U_leaf a D w Y z v) (ivk w x v (proj1 (kv D w x v) kx) Y z) f (KR_IW D w x v Y z f t kf) (proj2 (KR_i _ _ _ _ _ kf)) in wS B /\ LR s Y r3 BT _ (pc s B)).
{ intros D w x v kx Y z f t Hf r3; destruct (Hx D w x v kx) as (O2&P2&X2); pose proof (proj1 O2) as Hr2; pose proof (cons_ok _ _ _ z _ Hr2 Hf) as Hr3.
  pose proof (OK_wk _ _ _ _ _ _ z _ O2 Hf) as O3; pose proof (PK_wk _ _ _ _ _ z (Ent f (rc z (cS U_leaf D (IW D w x v))) t) Hr2 P2) as P3; pose proof (Vx_wk _ _ _ _ _ _ _ z _ Hr2 X2 Hf) as X3.
  assert (F3 : Vf Y (z ∘ w) r3 (tRel 0) (Rh z x) (rv U_leaf a D w Y z v) f).
  { split; [|exact (KR_IW D w x v Y z f t Hf)]; destruct t.
    exact (V2_S _ _ _ _ _ _ Hr3 (proj1 (proj1 Hf)) (IW_rst D w x v Y z) (var_V2 _ r3 0 _ (cS U_leaf Y (rst z (IW D w x v))) tt Hr3 (Hr3 0))). }
  exact (brI_LR Y (z ∘ w) _ _ _ f _ _ r3 _ _ _ _ _ O3 P3 X3 F3). }
assert (H0 : forall D (w : D ⊑ G) x v (kx : okE (Ent x (rc w a) v)), wS (brF D w x v (proj1 (kv D w x v) kx)) /\
  LR s D (cons (Ent x (rc w a) v) (rste w r1)) (tProd (accInvTy (shf A1) (shf R1) (tRel 0)) BT) _ (pc s (brF D w x v (proj1 (kv D w x v) kx)))).
{ intros D w x v kx; destruct (Hx D w x v kx) as (O2&P2&X2); destruct (inv_LR D w x v (proj1 (kv D w x v) kx) _ _ _ _ O2 X2) as [HC HL].
  refine (lrPi_free s prop D _ _ _ D hid _ (cS U_leaf D (IW D w x v)) _ _ _ (proj1 O2) (KE_S _ _ HC) _ _).
  - exact (LR_Q _ _ _ _ _ _ _ _ (proj1 O2) HL (cS_hid _ _ HC)).
  - intros Y z f t kf _; exact (proj2 (H1 D w x v kx Y z f t kf)). }
destruct (lrPi_free s sA G r1 A1 _ G hid _ a (KE a) _ (fun D (w : D ⊑ G) x v (kx : KE a D w x v x v) => pc s (brF D w x v (proj1 (kv D w x v) kx))) Hr (KE_h _ _ a Ha) (proj1 (proj2 H))
  (fun D w x v kx _ => proj2 (H0 D w x v kx))) as [Hout HL].
split; [exact Hout|split; [exact HL|]]; intros D w x v kx; split; [exact (proj1 (H0 D w x v kx))|intros Y z f t kf; exact (proj1 (H1 D w x v kx Y z f t kf))].
Qed.
End Motive.
End Inv.
