(* Semantic rules: accessibility and its constructor. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel IdRel LR Subst Irr Valid Sem Rules Nat Empty Id.
Section Gt.
Context {GT : GenTyping}.
(* structural validity of the code of a product *)
Notation wS c := (Sq c c).

Lemma sim_trans G (r r' r'' : env G) : sim r r' -> sim r' r'' -> sim r r''. Proof. intros H H' n; exact (eqE_trans _ _ _ _ (H n) (H' n)). Qed.
Lemma sim_id G (r : env G) : okenv r -> sim (rste hid r) r. Proof. intros Hr n; exact (rstE_id _ _ (Hr n)). Qed.
Lemma V2_sim G (r r' : env G) t u V (c : bcode G V) v : wf c -> sim r r' -> V2 r t u c v -> V2 r' t u c v.
Proof.
intros Hc Hs (H1&H2&H3); pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hs H1 (EQ_refl _ _ _ _ Hc (proj1 (proj2 H1)))) as K1.
pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hs H2 (EQ_refl _ _ _ _ Hc (proj1 (proj2 H2)))) as K2; split; [exact K1|split; [exact K2|]].
exact (e_trans _ _ _ _ Hc Hc (e_sym _ _ _ Hc (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs Hc H1 K1)) (e_trans _ _ _ _ Hc Hc H3 (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs Hc H2 K2))).
Qed.
Lemma cons_ok D (r1 : env D) X (u : X ⊑ D) e : okenv r1 -> okE e -> okenv (cons e (rste u r1)).
Proof. intros Hr He; apply sim_cons; [exact He|now apply sim_rst]. Qed.
Lemma TS_rst G (r : env G) A V (c : bcode G V) D (w : D ⊑ G) r' : okenv r -> TS r A c -> sim (rste w r) r' -> TS r' A (rc w c).
Proof. intros Hr H Hs X u r1 H1; rewrite ty_rc; exact (H X (u ∘ w) r1 (sim_trans _ _ _ _ (sim_step _ _ _ u w _ _ Hr Hs) H1)). Qed.
Lemma TS_rc2 D (r : env D) A G0 (G : con) (w0 : G ⊑ G0) V (a : bcode G0 V) (w : D ⊑ G) : TS r A (rc w (rc w0 a)) -> TS r A (rc (w ∘ w0) a).
Proof. destruct a; exact (fun H => H). Qed.

(** * Binders, in a given environment *)
(* a fresh variable, as an entry at the code of its type *)
Polymorphic Lemma fr_ent {G G0 : con} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) C : Tcv G C (ty a G w0) -> Eq (rl U_leaf a _ _ a) G w0 w0 ->
  exists (KC : Tcv G C C) v, okE (Ent (tRel 0) (rc (nxt G C KC ∘ w0) a) v) /\ forall r t, inst (cons (Ent (tRel 0) (rc (nxt G C KC ∘ w0) a) v) (rste (nxt G C KC) r)) t = upi r t.
Proof.
intros HC Ha; pose proof (Tcv_l _ _ _ HC) as KC; exists KC; pose proof (Tcv_Rh _ _ (nxt G C KC) _ _ HC) as E1; rewrite Rh_nxt, (fn (ty a) G w0 _ (nxt G C KC)) in E1.
pose proof (N0_conv _ _ _ _ _ (N0_ne _ _ _ _ (ncv_var0 G C KC)) E1) as N; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ (nxt G C KC) Ha) as Hu.
eexists; split; [exact (conj (Q_i a a Hu) (T_i a a (neu _ _ _ Hu _ _ N)))|]; intros r t; rewrite inst_sb; apply sb_nxt.
Qed.
(* the codomain of a code may be given by a term *)
Polymorphic Lemma coB_i G (r : env G) (w1 : sort) {G0} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) B :
  okenv r -> wf (rc w0 a) -> Kok w0 a Ka ->
  (forall D (w : D ⊑ G) b v k, okE (Ent b (rc (w ∘ w0) a) v) -> LR w1 D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) -> coB U_leaf (bdf (upi r B)) w0 a Ka f G hid.
Proof.
intros Hr Ha Hk HB; pose proof (Q_e a a Ha) as Ha1; split; intros X u.
- pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u Ha1) as Hu; destruct (fr_ent (u ∘ w0) a _ (Tcv_l _ _ _ (Eq_ty _ _ _ Hu)) Hu) as (KC&v&O&E).
  set (z := nxt X (ty a X (u ∘ w0)) KC) in *; pose proof (HB _ (z ∘ u) _ v (proj2 (Hk _ (z ∘ u) _ v _ v) (T_e a a (proj2 O))) O) as L.
  assert (Ho : okenv (cons (Ent (tRel 0) (rc (z ∘ u ∘ w0) a) v) (rste (z ∘ u) r))) by now apply cons_ok.
  pose proof (Tcv_l _ _ _ (LR_Tcv _ _ _ _ _ _ Ho L)) as K.
  assert (e : inst (cons (Ent (tRel 0) (rc (z ∘ u ∘ w0) a) v) (rste (z ∘ u) r)) B = Rb u (upi r B)).
  { rewrite <- upi_rst, <- (E (rste u r)); unfold inst; apply ext_term; intros [|n]; [reflexivity|]; symmetry; exact (Rh_comp _ _ _ z u _). }
  rewrite e in K; exact K.
- intros b v k; assert (O : okE (Ent b (rc (u ∘ w0) a) v)) by (split; [exact (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ u Ha1))|exact (T_i a a (proj1 (Hk X u b v b v) k))]); pose proof (LR_Tcv _ _ _ _ _ _ (cons_ok _ _ _ u _ Hr O) (HB _ u _ _ k O)) as K.
  rewrite inst_cons, upi_rst in K; exact (Tcv_sym _ _ _ K).
Qed.

(* a term which is valid under a binder, in an environment only *)
Section Local.
Context {G G0 : con} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)).
Definition lok (r : env G) t t' (g : forall X (u : X ⊑ G) b (v : Va X (u ∘ w0)) (k : Ka X (u ∘ w0) b v b v), Vf X (u ∘ w0) b v k X hid) : Prop :=
  forall X (u : X ⊑ G) b v k, okE (Ent b (rc (u ∘ w0) a) v) -> V2 (cons (Ent b (rc (u ∘ w0) a) v) (rste u r)) t t' (f X (u ∘ w0) b v k) (g X u b v k).
End Local.
Section LocalLam.
Context {G : con} {Bf : bfam G} {G0 : con} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) (Hc : wS (cPi G Bf G0 w0 a f)).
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
Lemma lok_sym r t t' g : lok w0 a f r t t' g -> lok w0 a f r t' t g.
Proof. intros H X u b v k Hb; exact (V2_sym _ _ _ _ _ _ _ (pi_cwf _ _ _ _ k Hb) (H X u b v k Hb)). Qed.
Lemma lok_l r t t' g : lok w0 a f r t t' g -> lok w0 a f r t t g.
Proof. intros H X u b v k Hb; exact (V2_l _ _ _ _ _ _ _ (H X u b v k Hb)). Qed.
(* the abstraction, and its beta-reduction, are typed *)
Lemma ll_typ (r : env G) t g A1 : okenv r -> TS r A1 (rc w0 a) -> lok w0 a f r t t g ->
  ttm G (ty (cPi G Bf G0 w0 a f) G hid) (inst r (tLambda A1 t)) /\
  forall b v, okE (Ent b (rc w0 a) v) -> trd G (Bf G hid)[b..] (tApp (inst r (tLambda A1 t)) b) (upi r t)[b..].
Proof.
intros Hr HA Ht; pose proof (HA G hid r (sim_id _ _ Hr)) as HC; rewrite ty_rc in HC; change (ty a G (hid ∘ w0)) with (ty a G w0) in HC.
pose proof (cod_BC w0 a f Hc G hid _ HC) as HB; destruct (fr_ent w0 a _ HC (proj1 Hc)) as (KC&v0&O&E); set (z := nxt G (inst r A1) KC) in *.
pose proof (proj2 (pi_K _ _ _ Hc _ z _ _) O) as k0; destruct (Ht _ z _ _ k0 O) as (_&_&K0).
pose proof (ttm_conv _ _ _ _ (tcv_l _ _ _ _ (escape _ _ _ (pi_cwf _ z _ _ k0 O) K0)) (proj2 (pi_coB _ _ _ Hc) _ z _ _ k0)) as Kt.
rewrite E in Kt; pose proof (eq_ind _ (fun T => ttm (ct G ,, inst r A1 @ set) T (upi r t)) Kt _ (nxt_B (inst r A1) KC Bf)) as Hx.
pose proof (Tcv_l _ _ _ (Eq_ty _ _ _ (proj1 Hc))) as HA1; pose proof (cod_BC w0 a f Hc G hid _ HA1) as HB'.
split; [exact (ttm_conv _ _ _ _ (ttm_lam _ _ _ _ KC HB Hx) (Tcv_prod _ _ _ _ _ HC HB HB'))|].
intros b v Hb; pose proof (proj2 (pi_K _ _ _ Hc _ hid _ _) Hb) as k; pose proof (proj2 (pi_coB _ _ _ Hc) G hid b v k) as KB.
pose proof (tcv_l _ _ _ _ (escape _ _ _ (Q_e a a (proj1 Hb)) (T_e a a (proj2 Hb)))) as Kb; change (ttm G (ty a G w0) b) in Kb.
destruct (Ht _ hid _ _ k Hb) as (_&_&K1); pose proof (ttm_conv _ _ _ _ (tcv_l _ _ _ _ (escape _ _ _ (pi_cwf _ hid _ _ k Hb) K1)) KB) as Kt1.
rewrite inst_cons, upi_rst, Rb_id in Kt1; exact (trd_beta _ _ _ _ _ KC HB Hx (ttm_conv _ _ _ _ Kb (Tcv_sym _ _ _ HC)) Kt1).
Qed.
End LocalLam.
Lemma lok_sim G (r : env G) Bf G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g t t' D (w : D ⊑ G) r' :
  wS (cPi G Bf G0 w0 a f) -> okenv r -> sim (rste w r) r' -> lok w0 a f r t t' g -> lok (w ∘ w0) a f r' t t' (fun X u => g X (u ∘ w)).
Proof.
intros Hc Hr Hs H X u b v k Hb; pose proof (H X (u ∘ w) b v k Hb) as K; refine (V2_sim _ _ _ _ _ _ _ _ (pi_cwf w0 a f Hc X (u ∘ w) _ _ k Hb) _ K).
apply sim_cons; [exact Hb|exact (sim_step _ _ _ u w _ _ Hr Hs)].
Qed.
Section LocalLam2.
Context {G : con} {Bf : bfam G} {G0 : con} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) (Hc : wS (cPi G Bf G0 w0 a f)).
Lemma ll_beta (r : env G) t g A1 : okenv r -> TS r A1 (rc w0 a) -> lok w0 a f r t t g -> forall D (w : D ⊑ G) r', sim (rste w r) r' ->
  ttm D (ty (cPi G Bf G0 w0 a f) D w) (inst r' (tLambda A1 t)) /\
  forall b v, okE (Ent b (rc (w ∘ w0) a) v) -> trd D (Bf D w)[b..] (tApp (inst r' (tLambda A1 t)) b) (upi r' t)[b..].
Proof.
intros Hr HA Ht D w r' Hs; pose proof (sim_r _ _ _ Hs) as Hr'.
pose proof (TS_rc2 _ _ _ _ _ w0 _ a w (TS_rst _ _ _ _ _ _ w _ Hr HA Hs)) as HA'.
exact (ll_typ (Bf := rstb w Bf) (w ∘ w0) a f (S_rst _ _ _ _ _ _ _ w Hc) r' t _ A1 Hr' HA' (lok_sim _ _ _ _ _ _ _ _ _ _ _ _ _ _ w _ Hc Hr Hs Ht)).
Qed.
Lemma ll_bn (r : env G) t g A1 : okenv r -> TS r A1 (rc w0 a) -> lok w0 a f r t t g -> forall D (w : D ⊑ G) r', sim (rste w r) r' ->
  forall b v k, okE (Ent b (rc (w ∘ w0) a) v) -> trd D (ty (f D (w ∘ w0) b v k) D hid) (tApp (inst r' (tLambda A1 t)) b) (inst (cons (Ent b (rc (w ∘ w0) a) v) r') t).
Proof.
intros Hr HA Ht D w r' Hs b v k Hb; rewrite inst_cons.
exact (trd_conv _ _ _ _ _ (proj2 (ll_beta r t g A1 Hr HA Ht D w r' Hs) b v Hb) (Tcv_sym _ _ _ (proj2 (pi_coB _ _ _ Hc) D w b v k))).
Qed.
Lemma ll_gnat (r : env G) t g A1 : okenv r -> TS r A1 (rc w0 a) -> lok w0 a f r t t g -> gnat w0 a f (inst r (tLambda A1 t)) g.
Proof.
intros Hr HA Ht X u b v Y y k k1 Hb; destruct (ent_nat w0 a X u b v Y y r Hr Hb) as [Hb2 Hs].
pose proof (Ht X u b v k Hb) as (V1&_&_); pose proof (Ht Y (y ∘ u) _ _ k1 Hb2) as (V3&_&_).
pose proof (pi_fnat _ _ _ Hc _ _ _ _ Hb Y y k k1) as HQ; pose proof (pi_cwf w0 a f Hc _ _ _ _ k Hb) as Hc1.
pose proof (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs (proj2 (Q_l_iff _ _ (f X (u ∘ w0) b v k) _ _ _ y) HQ) (Vd_rst _ _ _ _ _ _ _ y (cons_ok _ _ _ u _ Hr Hb) Hc1 V1) V3) as K.
assert (e : inst (cons (Ent (Rh y b) (rc (y ∘ u ∘ w0) a) (rv U_leaf a X (u ∘ w0) Y y v)) (rste (y ∘ u) r)) t = Rh y (inst (cons (Ent b (rc (u ∘ w0) a) v) (rste u r)) t)).
{ rewrite <- inst_rst; unfold inst; apply ext_term; intros [|n]; [reflexivity|]; symmetry; exact (Rh_comp _ _ _ y u _). }
rewrite inst_rst, e in K; pose proof (trd_fn (ty (f X (u ∘ w0) b v k)) X hid _ y _ _ (ll_bn r t g A1 Hr HA Ht X u _ (sim_rst _ _ u _ _ Hr) b v k Hb)) as R; rewrite inst_rst in R.
exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ R (trd_conv _ _ _ _ _ R (Eq_ty _ _ _ (q_l _ _ _ HQ))) (proj1 (T_l_iff _ _ (f X (u ∘ w0) b v k) _ _ _ y _ _ _ _) K)).
Qed.
Lemma ll_T (r r' : env G) t t' g A1 A2 : sim r r' -> TS r A1 (rc w0 a) -> TS r' A2 (rc w0 a) -> lok w0 a f r t t' g -> lok w0 a f r t t g -> lok w0 a f r' t' t' g ->
  T (cPi G Bf G0 w0 a f) (cPi G Bf G0 w0 a f) (inst r (tLambda A1 t)) g (inst r' (tLambda A2 t')) g.
Proof.
intros Hs HA1 HA2 H Ht Ht'; pose proof (sim_r _ _ _ (sim_sym _ _ _ Hs)) as Hr; pose proof (sim_r _ _ _ Hs) as Hr'.
refine (pi_T_nat w0 a f w0 a f _ _ _ _ Hc (proj1 (ll_beta _ _ _ A1 Hr HA1 Ht G hid r (sim_id _ _ Hr))) (proj1 (ll_beta _ _ _ A2 Hr' HA2 Ht' G hid r' (sim_id _ _ Hr'))) (ll_gnat _ _ _ A1 Hr HA1 Ht) (ll_gnat _ _ _ A2 Hr' HA2 Ht') _).
intros X u b v b' v' Hb k k'; pose proof ((pi_dom _ _ _ _ _ _ Hc) X u) as Ha.
pose proof (conj Ha (e_l _ _ _ Ha Hb)) as Ol; pose proof (conj Ha (e_r _ _ _ Ha Hb)) as Or.
destruct (H X u b v k Ol) as (_&K2&K3); destruct (Ht' X u b' v' k' Or) as (K1&_&_).
assert (Hse : sim (cons (Ent b (rc (u ∘ w0) a) v) (rste u r)) (cons (Ent b' (rc (u ∘ w0) a) v') (rste u r'))) by (apply sim_cons; [exact (conj Ha Hb)|intros n; apply eqE_rst, Hs]).
pose proof (pi_Q _ _ _ _ _ _ X u _ _ _ _ Hc Hb k k') as HQ.
pose proof (e_trans _ _ _ _ (q_l _ _ _ HQ) HQ K3 (Vd_rel _ _ _ _ _ _ _ _ _ _ Hse HQ K2 K1)) as K.
pose proof (ll_bn r t g A1 Hr HA1 Ht X u _ (sim_rst _ _ u _ _ Hr) b v k Ol) as R1; pose proof (ll_bn r' t' g A2 Hr' HA2 Ht' X u _ (sim_rst _ _ u _ _ Hr') b' v' k' Or) as R2.
rewrite <- !inst_rst; exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ R1 (trd_conv _ _ _ _ _ R2 (Tcv_sym _ _ _ (Eq_ty _ _ _ HQ))) K).
Qed.
End LocalLam2.
Lemma ll_Vd G (r : env G) Bf G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g t A1 :
  wS (cPi G Bf G0 w0 a f) -> okenv r -> TS r A1 (rc w0 a) -> lok w0 a f r t t g -> Vd r (tLambda A1 t) (cPi G Bf G0 w0 a f) g.
Proof.
intros Hc Hr HA Ht; split; [|split; [exact (ll_T w0 a f Hc r r t t g A1 A1 Hr HA HA Ht Ht Ht)|]].
- refine (vlA G r _ Bf G0 w0 _ a _ _ f g _); intros D w b v k Hb; pose proof (cons_ok _ _ _ w _ Hr Hb) as Ho; pose proof (pi_cwf w0 a f Hc _ _ _ _ k Hb) as Hc1; pose proof (Ht D w b v k Hb) as (V1&_&_).
  assert (e : (ren_term (upRen_term_term shift) t)[(tRel 0)..] = t) by (rewrite renSubst_term; rewrite <- (instId'_term t) at 2; apply ext_term; now intros [|n]).
  refine (proj1 (Vd_red _ _ _ None t _ _ _ Ho Hc1 (eq_ind _ (fun z => red _ _ None z) (rBeta _ _ _ (tRel 0)) _ e) _ V1)); apply TR_none; intros X u r1 Hr1.
  (* the value of the last variable, at the code of the domain *)
  set (r0 := fun n => r1 (S n)); set (b1 := et (r1 0)); pose proof (Hr1 0) as [_ Hb1]; cbn in Hb1.
  pose proof (EQ_rcc _ _ a _ (w ∘ w0) _ u b v (proj1 Hb) (proj2 Hb)) as He; set (v1 := res (rc (w ∘ w0) a) u v) in *.
  assert (Hs0 : sim (rste (u ∘ w) r) r0) by (intros n; exact (eqE_trans _ _ _ _ (eqE_sym _ _ _ (rstE_comp _ _ _ u w _ (Hr n))) (Hr1 (S n)))).
  pose proof (EQ_T _ _ _ _ _ _ _ _ He (mix2 _ _ (proj1 (Hr1 0)) Hb1)) as Tb; pose proof (q_r _ _ _ (proj1 He)) as Hq.
  assert (Hb2 : okE (Ent b1 (rc (u ∘ w ∘ w0) a) v1)) by exact (conj Hq (e_r _ _ _ Hq Tb)).
  pose proof (proj2 (ll_beta w0 a f Hc r t g A1 Hr HA Ht X (u ∘ w) r0 Hs0) b1 v1 Hb2) as R.
  assert (Ei : inst r1 t = (upi r0 t)[b1..]) by (rewrite <- (inst_cons _ r0 (r1 0)); unfold inst; apply ext_term; now intros [|n]).
  assert (El : inst r1 (tApp (tLambda (ren_term shift A1) (ren_term (upRen_term_term shift) t)) (tRel 0)) = tApp (inst r0 (tLambda A1 t)) b1) by exact (f_equal (fun z => tApp z b1) (inst_x _ shift r1 (tLambda A1 t))).
  refine (eq_ind_r (fun z => trd X _ z _) _ El); rewrite Ei; refine (trd_conv _ _ _ _ _ R (Tcv_sym _ _ _ _)).
  pose proof (Tcv_Rh _ _ u _ _ (cod_f _ Hc D w b v k)) as E2; rewrite (fn (ty (f D (w ∘ w0) b v k))) in E2.
  refine (Tcv_trans _ _ _ _ E2 (eq_ind _ (fun T => Tcv X T _) (cod_cv _ Hc X (u ∘ w) _ _ _ _ (T_e a a Tb)) _ _)); symmetry; change (Rh u ((Bf D w)[b..]) = (Bf X (u ∘ w))[(Rh u b)..]).
  rewrite <- (bn Bf D w X u); unfold Rh, Rb, Pred.R; rewrite substRen_term, renSubst_term; apply ext_term; now intros [|n].
- intros D w r' Hs; pose proof (sim_rst _ _ w _ _ Hr) as Hw; rewrite <- inst_rst; pose proof (fun r1 H => TS_rst _ _ _ _ _ _ w r1 Hr HA H) as HT.
  assert (HT' : forall r1, sim (rste w r) r1 -> TS r1 A1 (rc (w ∘ w0) a)) by (intros r1 H1; exact (TS_rc2 _ _ _ _ _ w0 _ a w (HT r1 H1))).
  refine (ll_T (Bf := rstb w Bf) (w ∘ w0) a f (S_rst _ _ _ _ _ _ _ w Hc) (rste w r) r' t t (fun X u => g X (u ∘ w)) A1 A1 Hs (HT' _ Hw) (HT' _ Hs) _ _ _); eapply lok_sim; eassumption.
Qed.
Theorem ll_V2 G (r : env G) Bf G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g t t' A1 A2 :
  wS (cPi G Bf G0 w0 a f) -> okenv r -> TS r A1 (rc w0 a) -> TS r A2 (rc w0 a) -> lok w0 a f r t t' g -> V2 r (tLambda A1 t) (tLambda A2 t') (cPi G Bf G0 w0 a f) g.
Proof.
intros Hc Hr H1 H2 H; pose proof (lok_l w0 a f _ _ _ _ H) as Hl; pose proof (lok_l w0 a f _ _ _ _ (lok_sym w0 a f Hc _ _ _ _ H)) as Hl'.
split; [now apply ll_Vd|split; [now apply ll_Vd|exact (ll_T w0 a f Hc r r t t' g A1 A2 Hr H1 H2 H Hl Hl')]].
Qed.

(* the instances of a codomain determine it *)
Polymorphic Lemma coB_2 G (Bf : bfam G) {G0} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) : wf (rc w0 a) -> Kok w0 a Ka ->
  (forall X (u : X ⊑ G) b v k, Tcv X (ty (f X (u ∘ w0) b v k) X hid) (Bf X u)[b..]) -> coB U_leaf Bf w0 a Ka f G hid.
Proof.
intros Ha Hk H; split; [intros X u|intros X u b v k; exact (H X u b v k)]; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u (Q_e a a Ha)) as Hu.
destruct (fr_ent (u ∘ w0) a _ (Tcv_l _ _ _ (Eq_ty _ _ _ Hu)) Hu) as (KC&v&O&_); set (z := nxt X (ty a X (u ∘ w0)) KC) in *.
pose proof (Tcv_r _ _ _ (H _ (z ∘ u) _ v (proj2 (Hk _ (z ∘ u) _ v _ v) (T_e a a (proj2 O))))) as K.
exact (eq_ind _ (fun T => Tcv (ct X ,, ty a X (u ∘ w0) @ set) T T) K _ (nxt_B (ty a X (u ∘ w0)) KC (rstb u Bf))).
Qed.

(** * Products of propositions *)
Lemma app_ttm G (Bf : bfam G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) t D (w : D ⊑ G) :
  wS (cPi G Bf G0 w0 a f) -> ttm D (ty (cPi G Bf G0 w0 a f) D w) t -> forall X (u : X ⊑ D) b v k, okE (Ent b (rc (u ∘ w ∘ w0) a) v) -> ttm X (ty (f X (u ∘ w ∘ w0) b v k) X hid) (tApp (Rh u t) b).
Proof.
intros Hc Ht X u b v k [O1 O2]; pose proof (ttm_Rh _ _ u _ _ Ht) as Tu; rewrite (fn (ty (cPi G Bf G0 w0 a f))) in Tu.
pose proof (tcv_l _ _ _ _ (escape _ _ _ (Q_e a a O1) (T_e a a O2))) as Kb.
exact (ttm_conv _ _ _ _ (ttm_app _ _ _ _ _ (cod_A _ Hc X (u ∘ w)) (cod_B _ Hc X (u ∘ w)) Tu Kb) (Tcv_sym _ _ _ (cod_f _ Hc X (u ∘ w) b v k))).
Qed.
Section Sqr.
Context {G : con} {Bf : bfam G} {G0 : con} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} (F : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), fam D) (C : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), rel D).
Notation P := (cPi G Bf G0 w0 a (fun D w b v k => cS U_leaf D (F D w b v k) (C D w b v k))).
Context (Hc : wS P).
Definition appR (t t' : term) : Prop := forall X (u : X ⊑ G) b v b' v' k, E (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0) b v b' v' -> C X (u ∘ w0) b v k X hid (tApp (Rh u t) b) (tApp (Rh u t') b').
Lemma C_ok X (u : X ⊑ G) b v k : okE (Ent b (rc (u ∘ w0) a) v) -> cand (F X (u ∘ w0) b v k) (C X (u ∘ w0) b v k).
Proof. intros Hb; exact (proj1 (pi_cwf w0 a _ Hc X u b v k Hb)). Qed.
Lemma appR_T t t' g g' : T P P t g t' g' <-> ttm G (ty P G hid) t /\ ttm G (ty P G hid) t' /\ appR t t'.
Proof.
pose proof ((pi_dom _ _ _ _ _ _ Hc)) as Ha; pose proof (pi_K _ _ _ Hc) as HK; split.
- intros H; pose proof (escape _ _ _ (S_Q _ _ _ _ _ _ Hc) H) as Hesc; split; [exact (tcv_l _ _ _ _ Hesc)|split; [exact (tcv_r _ _ _ _ Hesc)|]]; intros X u b v b' v' k Hb; pose proof (T_i a a (w := u ∘ w0) (w' := u ∘ w0) Hb) as Hb1.
  pose proof (proj2 (HK X u b' v') (conj (Ha X u) (e_r _ _ _ (Ha X u) Hb1))) as k'; exact (proj1 (pi_T _ _ _ _ _ _ Hc _ _ _ _ X u _ _ _ _ H Hb1 k k')).
- intros (T1&T2&H).
  assert (A : forall X (u : X ⊑ G) b v b' v' k k', T (rc (u ∘ w0) a) (rc (u ∘ w0) a) b v b' v' -> eqr (C X (u ∘ w0) b v k) (C X (u ∘ w0) b' v' k')).
  { intros X u b v b' v' k k' Hb; exact (proj1 (proj2 (proj2 (pi_Q _ _ _ _ _ _ X u _ _ _ _ Hc Hb k k')))). }
  assert (Hd : forall X (u : X ⊑ G) b v b' v' k k', T (rc (u ∘ w0) a) (rc (u ∘ w0) a) b v b' v' ->
    C X (u ∘ w0) b v k X hid (tApp (Rh u t) b) (tApp (Rh u t) b) /\ C X (u ∘ w0) b' v' k' X hid (tApp (Rh u t') b') (tApp (Rh u t') b')).
  { intros X u b v b' v' k k' Hb; pose proof (T_e a a Hb) as Hb1; pose proof (Q_e a a (Ha X u)) as Hq.
    pose proof (H X u _ _ _ _ k Hb1) as K1; pose proof (H X u _ _ _ _ k' (e_r _ _ _ Hq Hb1)) as K2; pose proof (proj2 (A X u _ _ _ _ k k' Hb X hid _ _) K2) as K2'.
    pose proof (C_ok X u b v k (conj (Ha X u) (e_l _ _ _ (Ha X u) Hb))) as HC; split.
    - exact (c_trans HC _ _ _ _ _ K1 (c_sym HC _ _ _ _ K1)).
    - exact (proj1 (A X u _ _ _ _ k k' Hb X hid _ _) (c_trans HC _ _ _ _ _ (c_sym HC _ _ _ _ K1) K1)). }
  assert (N : forall s gs, (forall X (u : X ⊑ G) b v k, okE (Ent b (rc (u ∘ w0) a) v) -> C X (u ∘ w0) b v k X hid (tApp (Rh u s) b) (tApp (Rh u s) b)) ->
    gnat w0 a (fun D w b v k => cS U_leaf D (F D w b v k) (C D w b v k)) s gs).
  { intros s gs Hsf X u b v Y y k k1 Hb; pose proof (C_ok X u b v k Hb) as HC; pose proof (c_mono HC X hid Y y _ _ (Hsf X u b v k Hb)) as K.
    split; [exact K|exact (proj1 (proj1 (proj2 (proj2 (pi_fnat _ _ _ Hc _ _ _ _ Hb Y y k k1))) Y hid _ _) K)]. }
  refine (pi_T_nat w0 a _ w0 a _ _ _ _ _ Hc T1 T2 (N _ _ _) (N _ _ _) _).
  + intros X u b v k [_ Hb]; exact (proj1 (Hd X u _ _ _ _ k k Hb)).
  + intros X u b v k [_ Hb]; exact (proj2 (Hd X u _ _ _ _ k k Hb)).
  + intros X u b v b' v' Hb k k'; pose proof (H X u _ _ _ _ k (T_e a a Hb)) as K; exact (conj K (proj1 (A X u _ _ _ _ k k' Hb X hid _ _) K)).
Qed.
End Sqr.
Lemma sqr_iff G (Bf : bfam G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) F (C : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), rel D) :
  wS (cPi G Bf G0 w0 a (fun D w b v k => cS U_leaf D (F D w b v k) (C D w b v k))) ->
  forall D (w : D ⊑ G) t t', sqr (cPi G Bf G0 w0 a (fun D w b v k => cS U_leaf D (F D w b v k) (C D w b v k))) D w t t' <->
  ttm D (ty (cPi G Bf G0 w0 a (fun D w b v k => cS U_leaf D (F D w b v k) (C D w b v k))) D w) t /\ ttm D (ty (cPi G Bf G0 w0 a (fun D w b v k => cS U_leaf D (F D w b v k) (C D w b v k))) D w) t' /\ appR (w ∘ w0) a C t t'.
Proof. intros Hc D w t t'; exact (appR_T (Bf := rstb w Bf) (w ∘ w0) a F C (S_rst _ _ _ _ _ _ _ w Hc) t t' _ _). Qed.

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
Lemma cand_eqr G (A A' : fam G) (C C' : rel G) : cand A C -> eqr C C' -> Tcv G (A G hid) (A' G hid) -> cand A' C'.
Proof.
intros H HE HT; apply (cand_cv _ A A' _ HT); constructor; intros D w.
- intros t t' K; apply HE; apply HE in K; exact (c_sym H _ _ _ _ K).
- intros t t' t'' K K'; apply HE; apply HE in K, K'; exact (c_trans H _ _ _ _ _ K K').
- intros X u t t' K; apply HE; apply HE in K; exact (c_mono H _ _ _ _ _ _ K).
- intros t t' N; apply HE; exact (c_ne H _ _ _ _ N).
- intros t u t' u' R R' K; apply HE; apply HE in K; exact (c_exp H _ _ _ _ _ _ R R' K).
- intros t t' K; apply HE in K; exact (c_esc H _ _ _ _ K).
Qed.
Polymorphic Lemma cS_Q (G : con) (A A' : fam G) (C C' : rel G) : cand A C -> eqr C C' -> Tcv G (A G hid) (A' G hid) -> Q (cS U_leaf G A C) (cS U_leaf G A' C').
Proof. intros HC HE HT; split; [exact (cand_rst _ _ hid _ _ HC)|split; [exact (cand_rst _ _ hid _ _ (cand_eqr _ _ _ _ _ HC HE HT))|split; [exact (eqr_rst _ _ hid _ _ HE)|exact HT]]]. Qed.
Polymorphic Lemma cS_hid (X : con) (A : fam X) (C : rel X) : cand A C -> Tcv X (A X hid) (A X hid) -> Q (cS U_leaf X A C) (rc hid (cS U_leaf X A C)).
Proof. intros HC HT; exact (cS_Q _ _ _ _ _ HC (fun _ _ _ _ => conj (fun q => q) (fun q => q)) HT). Qed.
Lemma KE_h G V (c : bcode G V) : wf c -> Kok hid c (KE c).
Proof. intros H; exact (KE_ok G G hid V c (Q_rst _ _ _ _ _ _ hid H)). Qed.
Lemma KE_S G (A : fam G) (C : rel G) : cand A C -> Tcv G (A G hid) (A G hid) -> Kok hid (cS U_leaf G A C) (KE (cS U_leaf G A C)).
Proof. intros H H'; exact (KE_h _ _ _ (cS_Q _ _ _ _ _ H (fun _ _ _ _ => iff_refl _) H')). Qed.
Lemma V2_S G (r : env G) t t' (A A' : fam G) (C C' : rel G) : okenv r -> cand A C -> eqr C C' -> Tcv G (A G hid) (A' G hid) -> V2 r t t' (cS U_leaf G A C) tt -> V2 r t t' (cS U_leaf G A' C') tt.
Proof.
intros Hr HC HE HT H; pose proof (proj1 (proj2 (proj1 H))) as [K _].
assert (He : EQ (inst r t) (cS U_leaf G A C) tt (cS U_leaf G A' C') tt) by exact (conj (cS_Q _ _ _ _ _ HC HE HT) (conj K (proj1 (HE G hid _ _) K))).
exact (V2_EQ _ _ _ _ _ _ _ _ _ _ Hr H He).
Qed.
Lemma wk0 G V (c : bcode G V) v (r : env G) t t' X (u : X ⊑ G) e : okenv r -> okE e -> wf c -> V2 r t t' c v -> V2 (cons e (rste u r)) (shf t) (shf t') (rc u c) (res c u v).
Proof.
intros Hr He Hc H; pose proof (cons_ok _ _ _ u e Hr He) as Ho.
exact (V2_ren _ _ _ _ _ _ _ _ u shift _ _ _ _ Hr Ho Hc (REN_shift _ _ u e _ Hr) H (EQ_rst _ _ _ _ _ _ _ _ u (EQ_refl _ _ _ _ Hc (proj1 (proj2 (proj1 H)))))).
Qed.

(** * The codes of accessibility and of the type of the argument of its constructor *)
(* a valid term, related to the restriction of a given one *)
Definition Vx {G V} (c : bcode G V) {D} (w : D ⊑ G) (r1 : env D) t1 t v : Prop := V2 r1 t1 t1 (rc w c) v /\ T (rc w c) (rc w c) t v (inst r1 t1) v.
Lemma Vx_wk G V (c : bcode G V) D (w : D ⊑ G) r1 t1 t v X (u : X ⊑ D) e : wf c -> okenv r1 -> Vx c w r1 t1 t v -> okE e -> Vx c (u ∘ w) (cons e (rste u r1)) (shf t1) (Rh u t) (rv U_leaf c D w X u v).
Proof.
intros Hc Hr [H1 H2] He; split; [exact (wk_V2 _ _ c _ w _ _ _ _ _ u _ Hr He (Q_rst _ _ _ _ _ _ w Hc) H1)|]; rewrite inst_x; change (inst (fun n => cons e (rste u r1) (shift n)) t1) with (inst (rste u r1) t1); rewrite inst_rst.
exact (T_i c c (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ w Hc) (T_e c c H2))).
Qed.
Definition shB {G} (A : Codes.fam G) : bfam G.
Proof. refine (mkB (fun D w => shf (A D w)) _); intros D w X u; destruct (Codes.fnat A D w X u) as [e]; constructor; rewrite <- e; apply Pred.shf_ren. Defined.
Section Inv.
Context {G : con} {V} (sA : sort) (a : bcode G V) Rt vR (Ha : wf a) (HvR : T (cRB a) (cRB a) Rt vR Rt vR).
Notation R := (ord U_leaf a Rt vR).
Notation RT w y x := (tApp (tApp (Rh w Rt) y) x).
Notation AccT w x := (tAcc (ty a _ w) (Rh w Rt) x).
Lemma oR : oeq U_leaf a R a R G hid hid. Proof. refine (ord_oeq U_leaf a Rt vR a Rt vR G hid hid Ha _); rewrite !Rh_id; exact HvR. Qed.
Lemma oRw D (w : D ⊑ G) : oeq U_leaf a R a R D w w. Proof. exact (oeq_rst U_leaf a R a R _ _ _ _ w oR). Qed.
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
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 oR) X w _ _ _ _ _ _ _ _ ky kx ky' kx' ky kx)))). Qed.
Lemma ord_cand X (w : X ⊑ G) y vy ky x vx kx : cand (tmf (RT w y x)) (R X w y vy ky x vx kx).
Proof. exact (proj1 (proj2 (proj2 oR) X w _ _ _ _ _ _ _ _ ky kx ky kx ky kx)). Qed.
Lemma ord_rf X (w : X ⊑ G) y vy x vx : vK a X w y vy -> vK a X w x vx -> Tcv X (RT w y x) (RT w y x).
Proof. intros ky kx; exact (Tcv_tm _ _ _ _ (proj2 (proj2 (proj2 (proj2 (proj2 oR) X w _ _ _ _ _ _ _ _ ky kx ky kx ky kx))))). Qed.
Lemma ord_nat' X (w : X ⊑ G) y vy ky x vx kx Y (z : Y ⊑ X) k1 kx1 : eqr (rst z (R X w y vy ky x vx kx)) (R Y (z ∘ w) (Rh z y) (rv U_leaf a X w Y z vy) k1 (Rh z x) (rv U_leaf a X w Y z vx) kx1).
Proof. exact (ord_nat U_leaf a Rt vR Rt Ha HvR X w y vy ky x vx kx Y z k1 kx1). Qed.
Lemma HcR D (w : D ⊑ G) : wf (rc w (cRB a)). Proof. exact (Q_rst _ _ _ _ _ _ w (cRB_Eq _ _ a _ _ a G hid hid Ha)). Qed.
Definition AW D (w : D ⊑ G) x v : rel D := AccW U_leaf a R D w x v.
Definition AF D (w : D ⊑ G) x : fam D := accwf U_leaf a R D w x.
Definition IW D (w : D ⊑ G) x v : rel D := InvW U_leaf a R D w x v.
Definition IF D (w : D ⊑ G) x : fam D := invwf U_leaf a R D w x.
Lemma AW_cand D (w : D ⊑ G) x v : vK a D w x v -> cand (AF D w x) (AW D w x v). Proof. exact (AccW_cand U_leaf a R D w x v oR). Qed.
Lemma AF_rf D (w : D ⊑ G) x v : vK a D w x v -> forall X (u : X ⊑ D), Tcv X (AF D w x X u) (AF D w x X u).
Proof. intros H; apply fam_cv; pose proof (AccT_cv U_leaf a R a R D w w _ _ _ _ (oRw _ w) H) as K; rewrite <- (Rh_id D x) in K; exact K. Qed.
Lemma AW_rst D (w : D ⊑ G) x v X (u : X ⊑ D) : eqr (rst u (AW D w x v)) (AW X (u ∘ w) (Rh u x) (rv U_leaf a D w X u v)).
Proof.
intros Y y p p'; split; intros K.
- exact (AccC_tr _ _ _ _ _ _ _ _ _ _ _ (eq_sym (Rh_comp _ _ _ _ _ _)) (eq_sym (rv_comp _ _ _ a _ w _ u _ y v)) K).
- exact (AccC_tr _ _ _ _ _ _ _ _ _ _ _ (Rh_comp _ _ _ _ _ _) (rv_comp _ _ _ a _ w _ u _ y v) K).
Qed.
Lemma AF_rst D (w : D ⊑ G) x v X (u : X ⊑ D) : vK a D w x v -> Tcv X (rstf u (AF D w x) X hid) (AF X (u ∘ w) (Rh u x) X hid).
Proof. intros H; pose proof (AF_rf _ w _ _ H X u) as K; change (Tcv X (AccT (u ∘ w) (Rh u x)) (AccT (u ∘ w) (Rh (@hid _ X) (Rh u x)))); rewrite Rh_id; exact K. Qed.
Lemma HcS D (w : D ⊑ G) : wS (cPi D (rstb w (relB (ty a))) G w a (fun D (w : D ⊑ G) y (vy : V D w) (_ : vE a D w y vy y vy) => cPi D (bdf (tSort prop)) G w a (fun X (u : X ⊑ G) x (vx : V X u) (_ : vE a X u x vx x vx) => cT U_leaf X prop))).
Proof. exact (cRel_s U_leaf a a D w w (ae _ w)). Qed.
(* neighbours *)
Lemma rel_LR X (w : X ⊑ G) (r2 : env X) R2 ty0 tx y vy ky x vx kx : okenv r2 -> Vx (cRB a) w r2 R2 (Rh w Rt) (res (cRB a) w vR) -> Vx a w r2 ty0 y vy -> Vx a w r2 tx x vx ->
  LR prop X r2 (tApp (tApp R2 ty0) tx) _ (cS U_leaf X (tmf (RT w y x)) (R X w y vy ky x vx kx)).
Proof.
intros Hr [HR ER] [Hy Ey] [Hx Ex].
pose (f1 := fun X (u : X ⊑ G) x (vx : V X u) (_ : vE a X u x vx x vx) => cT U_leaf X prop); pose (f0 := fun D (w : D ⊑ G) y (vy : V D w) (_ : vE a D w y vy y vy) => cPi D (bdf (tSort prop)) G w a f1).
pose proof (app_V2 X r2 _ _ _ _ _ G w _ a _ _ f0 (res (cRB a) w vR) vy y Hr (HcS _ w) HR Hy Ey ky) as K1.
assert (Hc1 : wS (cPi X (bdf (tSort prop)) G w a f1)) by exact (cRi_s U_leaf a a X w X w X hid hid (ae _ w)).
pose proof (app_V2 X r2 _ _ _ _ _ G w _ a _ _ f1 _ vx x Hr Hc1 K1 Hx Ex kx) as K2.
(* the two types are convertible *)
assert (Et : Tcv X (inst r2 (tApp (tApp R2 ty0) tx)) (RT w y x)).
{ pose proof (T_e a a Ey) as Ey'; pose proof (T_e a a Ex) as Ex'.
  pose proof (pi_T w a f0 w a f0 (HcS _ w) _ _ _ _ X hid _ _ _ _ ER Ey ky (e_r _ _ _ (ae _ w) Ey')) as M1; pose proof (pi_T w a f1 w a f1 Hc1 _ _ _ _ X hid _ _ _ _ M1 Ex kx (e_r _ _ _ (ae _ w) Ex')) as M2.
  pose proof (Tcv_tm _ _ _ _ (proj1 M2)) as M3; repeat rewrite Rh_id in M3; exact (Tcv_sym _ _ _ M3). }
pose proof (Tcv_Rh _ _ (@hid _ X) _ _ Et) as Eh.
exact (LR_Q _ _ _ _ _ _ _ _ Hr (VAL_inv _ _ _ _ _ _ (proj1 (proj1 K2))) (cS_Q _ (tmf (inst r2 (tApp (tApp R2 ty0) tx))) (tmf (RT w y x)) _ _ (cand_cv _ (tmf (RT w y x)) (tmf (inst r2 (tApp (tApp R2 ty0) tx))) _ (Tcv_sym _ _ _ Eh) (ord_cand X w y vy ky x vx kx)) (eqr_refl _ _) Eh)).
Qed.
Lemma rl_rcl D (w : D ⊑ G) X (u : X ⊑ D) (u' : X ⊑ G) t v t' v' : E (rl U_leaf (rc w a) _ _ a) X u u' t v t' v' <-> E (rl U_leaf a _ _ a) X (u ∘ w) u' t v t' v'.
Proof. destruct a; reflexivity. Qed.
(* the orders given by valid terms *)
Lemma oeq_V X (w : X ⊑ G) (r3 : env X) R3 : Vx (cRB a) w r3 R3 (Rh w Rt) (res (cRB a) w vR) -> exists vR',
  EQ (inst r3 R3) (rc w (cRB a)) (res (cRB a) w vR) (cRB (rc w a)) vR' /\ oeq U_leaf a R (rc w a) (ord U_leaf (rc w a) (inst r3 R3) vR') X w hid.
Proof.
intros [(HR&_&_) ER]; pose proof (aw _ w) as Haw.
assert (HaE : Eq (rl U_leaf a _ _ (rc w a)) X w hid) by exact (proj1 (Q_l_iff _ _ a _ _ (rc w a) w) Haw).
pose proof (cRB_Eq _ _ a _ _ (rc w a) X w hid HaE) as HRE; pose proof (T_e (cRB a) (cRB a) (w := w) (w' := w) ER) as ER'.
destruct (e_to _ _ _ HRE (T_e (cRB a) (cRB a) (w := w) (w' := w) (proj1 (proj2 HR)))) as [vR' HvR'].
exists vR'; split; [exact (conj HRE HvR')|]; refine (ord_oeq U_leaf a Rt vR (rc w a) (inst r3 R3) vR' X w hid HaE _); rewrite Rh_id.
exact (e_trans _ _ _ _ (cRB_Eq _ _ a _ _ a X w w (ae _ w)) HRE ER' HvR').
Qed.
Lemma acc_LR X (w : X ⊑ G) (r3 : env X) A3 R3 x3 x v : okenv r3 -> LR sA X r3 A3 _ (rc w a) -> Vx (cRB a) w r3 R3 (Rh w Rt) (res (cRB a) w vR) -> Vx a w r3 x3 x v ->
  LR prop X r3 (tAcc A3 R3 x3) _ (cS U_leaf X (AF X w x) (AW X w x v)).
Proof.
intros Hr HA HR [(Hx&_&_) Ex]; pose proof (aw _ w) as Haw; destruct (oeq_V X w r3 R3 HR) as (vR'&ER&O).
pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hr (proj1 (proj1 HR)) ER) as [HR1 HR2].
refine (lrAcc sA X r3 A3 R3 x3 _ (rc w a) vR' v _ _ HA HR1 HR2 (proj1 Hx) (proj2 Hx) _).
pose proof (okA_cand _ _ _ _ _ _ _ (okA_i _ _ _ _ _ _ _ _ Haw HR2 (proj2 Hx))) as HC.
assert (Hx' : E (rl U_leaf (rc w a) _ _ a) X hid w (inst r3 x3) v x v) by (apply rl_rcl; exact (e_sym _ _ _ (ae _ w) (T_e a a Ex))).
refine (cS_Q _ _ _ _ _ HC (AccW_eq U_leaf (rc w a) (ord U_leaf (rc w a) (inst r3 R3) vR') a R X hid w (inst r3 x3) v x v (oeq_sym _ _ _ _ _ _ _ _ O) Hx') _).
pose proof (AccT_cv U_leaf (rc w a) (ord U_leaf (rc w a) (inst r3 R3) vR') a R X hid w _ _ _ _ (oeq_sym _ _ _ _ _ _ _ _ O) Hx') as K.
pose proof (Tcv_Rh _ _ (@hid _ X) _ _ K) as K'; rewrite (AccT_Rh U_leaf (rc w a) (inst r3 R3)), (AccT_Rh U_leaf a Rt) in K'; exact K'.
Qed.

(* the body of the type of arguments, whose instances are products *)
Definition oB D (w : D ⊑ G) (x : term) : bfam D.
Proof.
refine (mkB (fun X u => tProd (tApp (tApp (shf (Rh (u ∘ w) Rt)) (tRel 0)) (shf (Rh u x))) (tAcc (shf (shf (ty a X (u ∘ w)))) (shf (shf (Rh (u ∘ w) Rt))) (tRel 1))) _).
intros X u Y y; constructor; rewrite (eq_sym (fn (ty a) X (u ∘ w) Y y) : ty a Y (y ∘ u ∘ w) = _), (eq_sym (Rh_comp _ _ _ y (u ∘ w) Rt) : Rh (y ∘ u ∘ w) Rt = _), (eq_sym (Rh_comp _ _ _ y u x) : Rh (y ∘ u) x = _); unfold Rb, Rh, Pred.R; cbn; repeat change (@ren1 _ _ _ Ren_term) with ren_term; now rewrite !Pred.shf_ren.
Defined.
Lemma oB_one D (w : D ⊑ G) x X (u : X ⊑ D) y : (oB D w x X u)[y..] = tProd (RT (u ∘ w) y (Rh u x)) (shf (AccT (u ∘ w) y)).
Proof.
assert (E : forall t, subst_term (up_term_term (y..)) (shf (shf t)) = shf t) by (intros t; rewrite Pred.shf_sub, Pred.shf_one; reflexivity).
unfold oB; cbn; repeat change (@subst1 _ _ _ Subst_term) with subst_term; rewrite !E; repeat change (@ren1 _ _ _ Ren_term) with ren_term; rewrite !Pred.shf_one; reflexivity.
Qed.
Section InvCode.
Context {D : con} (w : D ⊑ G) x v (kx : vK a D w x v).
Definition xk X (u : X ⊑ D) : vK a X (u ∘ w) (Rh u x) (rv U_leaf a D w X u v) := vK_rst U_leaf a D w X u x v (ae D w) kx.
Definition RR X (u : X ⊑ D) y vy ky : rel X := R X (u ∘ w) y vy ky (Rh u x) (rv U_leaf a D w X u v) (xk X u).
Definition RF X (u : X ⊑ D) y : fam X := tmf (RT (u ∘ w) y (Rh u x)).
Definition KO X (u : X ⊑ D) y (vy : V X (u ∘ w)) y' (vy' : V X (u ∘ w)) : Prop := eqE (Ent y (rc u (rc w a)) vy) (Ent y' (rc u (rc w a)) vy').
Definition KR {X} (F : fam X) (C : rel X) Y (z : Y ⊑ X) r (t : unit) r' (t' : unit) : Prop := eqE (Ent r (rc z (cS U_leaf X F C)) t) (Ent r' (rc z (cS U_leaf X F C)) t').
Definition ko X (u : X ⊑ D) y vy (k : KO X u y vy y vy) : vK a X (u ∘ w) y vy := proj1 (kv2 _ w _ u y vy) k.
(* the ascription identifies the universes of the leaf with those of the relation *)
Definition inP X (u : X ⊑ D) y vy ky := ltac:(let c := constr:(cPi X (shB (AF X (u ∘ w) y)) X hid (cS U_leaf X (RF X u y) (RR X u y vy ky)) (fun Y (z : Y ⊑ X) r t (_ : KR (RF X u y) (RR X u y vy ky) Y z r t r t) => cS U_leaf Y (rstf z (AF X (u ∘ w) y)) (rst z (AW X (u ∘ w) y vy)))) in let _ := constr:(cRB c) in exact c).
Definition outP := cPi D (oB D w x) D hid (rc w a) (fun X (u : X ⊑ D) y vy (ky : KO X u y vy y vy) => cS U_leaf X (ty (inP X u y vy (ko _ _ _ _ ky))) (sqr (inP X u y vy (ko _ _ _ _ ky)))).
Lemma RR_nat X (u : X ⊑ D) y vy ky Y (z : Y ⊑ X) k1 : eqr (rst z (RR X u y vy ky)) (RR Y (z ∘ u) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) k1).
Proof.
unfold RR; pose proof (vK_rst U_leaf a _ (u ∘ w) _ z _ _ (ae _ _) (xk X u)) as k2.
refine (eqr_trans _ _ _ _ (ord_nat' X (u ∘ w) y vy ky _ _ (xk X u) Y z k1 k2) _).
assert (A : forall x0 (v0 : V Y (z ∘ u ∘ w)) x1 v1 (e : x0 = x1) (e' : v0 = v1) k0 k1', eqr (R Y (z ∘ u ∘ w) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) k1 x0 v0 k0) (R Y (z ∘ u ∘ w) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) k1 x1 v1 k1')).
{ intros; subst; apply ord_irr. }
exact (A _ _ _ _ (Rh_comp _ _ _ _ _ _) (rv_comp _ _ _ a _ w _ u _ z v) k2 _).
Qed.
Lemma RR_cand X (u : X ⊑ D) y vy ky : cand (RF X u y) (RR X u y vy ky). Proof. exact (ord_cand X (u ∘ w) y vy ky _ _ (xk X u)). Qed.
Lemma RF_rf X (u : X ⊑ D) y vy : vK a X (u ∘ w) y vy -> forall Y (z : Y ⊑ X), Tcv Y (RF X u y Y z) (RF X u y Y z).
Proof. intros ky; apply fam_cv; exact (Tcv_Rh _ _ hid _ _ (ord_rf X (u ∘ w) _ _ _ _ ky (xk X u))). Qed.
Lemma ty_outP X (u : X ⊑ D) : ty outP X u = IF D w x X u.
Proof. change (tProd (ty (rc w a) X u) (oB D w x X u) = IF D w x X u); rewrite ty_rc; reflexivity. Qed.
Lemma IF_rf X (u : X ⊑ D) : Tcv X (IF D w x X u) (IF D w x X u).
Proof. apply fam_cv; pose proof (InvT_cv U_leaf a R a R D w w _ _ _ _ (oRw _ w) kx) as K; rewrite <- (Rh_id D x) in K; exact K. Qed.
Lemma inv_iff : (forall X u y vy ky, wS (inP X u y vy ky)) -> wS outP -> eqr (sqr outP) (IW D w x v).
Proof.
intros Hin Hout D1 u0 t t'.
assert (Iout := sqr_iff _ _ _ hid _ (rc w a) _ (fun X (u : X ⊑ D) y vy (ky : KO X u y vy y vy) => ty (inP X u y vy (ko _ _ _ _ ky))) (fun X (u : X ⊑ D) y vy (ky : KO X u y vy y vy) => sqr (inP X u y vy (ko _ _ _ _ ky))) Hout D1 u0 t t').
assert (Iin := fun X u y vy ky => sqr_iff _ _ _ hid _ (cS U_leaf X (RF X u y) (RR X u y vy ky)) _ (fun Y1 z1 r1 t1 (_ : KR (RF X u y) (RR X u y vy ky) Y1 z1 r1 t1 r1 t1) => rstf z1 (AF X (u ∘ w) y))
  (fun Y1 z1 r1 t1 (_ : KR (RF X u y) (RR X u y vy ky) Y1 z1 r1 t1 r1 t1) => rst z1 (AW X (u ∘ w) y vy)) (Hin X u y vy ky)).
split.
- intros S; destruct (proj1 Iout S) as (_&_&H); split.
  { pose proof (escape _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ u0 (S_Q _ _ _ _ _ _ Hout : Eq (rl U_leaf outP _ _ outP) D hid hid)) S) as K; exact (eq_ind _ (fun T => tcv D1 T t t') K _ (ty_outP D1 u0)). }
  intros Y y z vz kz kx1 z' vz' r r' Hz Hr.
  pose proof (proj2 (kv2 _ w _ (y ∘ u0) z vz) kz) as ky.
  pose proof (H Y y z vz z' vz' ky (proj2 (E_rc2 _ w _ (y ∘ u0) (y ∘ u0) _ _ _ _) Hz)) as K; apply Iin in K; destruct K as (_&_&K).
  pose proof (proj1 (ord_irr Y (y ∘ u0 ∘ w) z vz kz (ko _ _ _ _ ky) _ _ kx1 (xk Y (y ∘ u0)) Y hid r r') Hr) as Hr1.
  pose proof (RR_cand Y (y ∘ u0) z vz (ko _ _ _ _ ky)) as HC.
  assert (kr : KR (RF Y (y ∘ u0) z) (RR Y (y ∘ u0) z vz (ko _ _ _ _ ky)) Y hid r tt r tt).
  { split; [exact (Q_rst _ _ _ _ _ _ hid (cS_Q _ _ _ _ _ HC (eqr_refl _ _) (RF_rf _ _ _ _ kz _ hid)))|]; pose proof (c_trans HC _ _ _ _ _ Hr1 (c_sym HC _ _ _ _ Hr1)) as q; exact (conj q q). }
  pose proof (K Y hid r tt r' tt kr (conj Hr1 Hr1)) as L; repeat rewrite Rh_id in L.
  exact (AccC_tr _ _ _ _ _ _ _ _ _ _ _ (Rh_id _ _) (rv_id _ _ a _ _ vz) L).
- intros [Tf H]; pose proof (eq_ind_r (fun T => tcv D1 T t t') Tf (ty_outP D1 u0)) as Tf'; pose proof (tcv_l _ _ _ _ Tf') as T1; pose proof (tcv_r _ _ _ _ Tf') as T2.
  apply (proj2 Iout); split; [exact T1|split; [exact T2|]]; intros X u y vy y' vy' ky Hy0; pose proof Hy0 as Hy; apply (E_rc2 _ w _ (u ∘ u0) (u ∘ u0)) in Hy.
  pose proof (e_r _ _ _ (ae _ (u ∘ u0 ∘ w)) Hy) as ky'; apply (kv2 _ w _ (u ∘ u0)) in ky'.
  apply Iin; split; [exact (app_ttm _ _ _ _ _ _ _ _ _ t D1 u0 Hout T1 X u y vy ky ky)|split].
  { refine (ttm_conv _ _ _ _ (app_ttm _ _ _ _ _ _ _ _ _ t' D1 u0 Hout T2 X u y' vy' ky' ky') (Tcv_sym _ _ _ (Eq_ty _ _ _ (pi_Q _ _ _ _ _ _ X (u ∘ u0) _ _ _ _ Hout _ ky ky')))).
    exact (T_i (rc w a) (rc w a) Hy0). }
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
Definition OK D (w : D ⊑ G) (r1 : env D) A1 R1 : Prop := okenv r1 /\ LR sA D r1 A1 _ (rc w a) /\ Vx (cRB a) w r1 R1 (Rh w Rt) (res (cRB a) w vR).
Lemma OK_wk D (w : D ⊑ G) r1 A1 R1 X (u : X ⊑ D) e : OK D w r1 A1 R1 -> okE e -> OK X (u ∘ w) (cons e (rste u r1)) (shf A1) (shf R1).
Proof.
intros (Hr&HA&HR) He; split; [now apply cons_ok|split; [exact (wk_LR _ _ a _ _ w _ _ _ u _ Hr He HA)|]].
pose proof (Vx_wk _ _ (cRB a) _ w _ _ _ _ _ u _ (HcR _ hid) Hr HR He) as K; rewrite Rh_comp in K; exact K.
Qed.
Lemma Vx_0 D (w : D ⊑ G) r1 X (u : X ⊑ D) y vy : okenv r1 -> okE (Ent y (rc u (rc w a)) vy) -> Vx a (u ∘ w) (cons (Ent y (rc u (rc w a)) vy) (rste u r1)) (tRel 0) y vy.
Proof.
intros Hr He; pose proof (EQ_rcv _ w _ u y vy He) as K; split; [exact (var_V2 _ _ 0 _ _ _ (cons_ok _ _ _ u _ Hr He) K)|exact (T_i a a (proj1 (kv2 _ w _ u y vy) He))].
Qed.
Lemma dom_hid D (w : D ⊑ G) r1 A1 R1 : OK D w r1 A1 R1 -> LR sA D r1 A1 _ (rc hid (rc w a)).
Proof. intros (Hr&HA&_); exact (LR_Q _ _ _ _ _ _ _ _ Hr HA (q_sym _ _ _ (Q_hid _ _ _ (aw _ w)))). Qed.
Lemma RR_LR D (w : D ⊑ G) x v kx (r1 : env D) A1 R1 x1 X (u : X ⊑ D) y vy (k : KO w X u y vy y vy) ky : OK D w r1 A1 R1 -> Vx a w r1 x1 x v ->
  LR prop X (cons (Ent y (rc u (rc w a)) vy) (rste u r1)) (accRel (shf R1) (tRel 0) (shf x1)) _ (rc hid (cS U_leaf X (RF w x X u y) (RR w x v kx X u y vy ky))).
Proof.
intros H Hx; pose proof (OK_wk _ _ _ _ _ _ u _ H k) as (Hr2&_&HR2); pose proof (Vx_wk _ _ a _ _ _ _ _ _ _ u _ Ha (proj1 H) Hx k) as X1; pose proof (Vx_0 _ w _ _ u _ _ (proj1 H) k) as Y1.
refine (LR_Q _ _ _ _ _ _ _ _ Hr2 (rel_LR _ (u ∘ w) _ _ _ _ _ _ _ _ _ _ Hr2 HR2 Y1 X1) (cS_hid _ _ _ (RR_cand _ _ _ kx _ _ _ _ _) (RF_rf _ _ _ kx _ _ _ _ ky _ _))).
Qed.
Theorem inv_LR D (w : D ⊑ G) x v (kx : vK a D w x v) (r1 : env D) A1 R1 x1 : OK D w r1 A1 R1 -> Vx a w r1 x1 x v ->
  cand (IF D w x) (IW D w x v) /\ LR prop D r1 (accInvTy A1 R1 x1) _ (cS U_leaf D (IF D w x) (IW D w x v)).
Proof.
intros H Hx; pose proof (proj1 H) as Hr.
assert (Hin : forall X (u : X ⊑ D) y vy (k : KO w X u y vy y vy) ky, wS (inP w x v kx X u y vy ky) /\
  LR prop X (cons (Ent y (rc u (rc w a)) vy) (rste u r1)) (tProd (accRel (shf R1) (tRel 0) (shf x1)) (tAcc (shf (shf A1)) (shf (shf R1)) (tRel 1))) _ (cS U_leaf X (ty (inP w x v kx X u y vy ky)) (sqr (inP w x v kx X u y vy ky)))).
{ intros X u y vy k ky; pose proof (OK_wk _ _ _ _ _ _ u _ H k) as H2; pose proof (Vx_0 _ w _ _ u _ _ Hr k) as Y0.
  pose proof (cS_Q _ _ _ _ _ (RR_cand w x v kx X u y vy ky) (eqr_refl _ _) (RF_rf w x v kx X u y vy ky _ hid)) as Wd.
  refine (let K := lrPi_free prop prop X _ _ _ (shB (AF X (u ∘ w) y)) X hid _ (cS U_leaf X (RF w x X u y) (RR w x v kx X u y vy ky)) _ _ (fun Y (z : Y ⊑ X) q t (_ : KR (RF w x X u y) (RR w x v kx X u y vy ky) Y z q t q t) => cS U_leaf Y (rstf z (AF X (u ∘ w) y)) (rst z (AW X (u ∘ w) y vy))) (proj1 H2) (KE_h _ _ _ Wd) _ _ _ in conj (proj1 K) (proj2 K (fun _ _ _ _ _ => I))).
  - refine (coB_2 _ _ _ _ _ _ _ (Q_rst _ _ _ _ _ _ hid Wd) (KE_h _ _ _ Wd) _); intros Y z b t _.
    change ((shB (AF X (u ∘ w) y) Y z)[b..]) with ((shf (AF X (u ∘ w) y Y z))[b..]); rewrite Pred.shf_one; exact (AF_rf _ _ _ _ ky Y z).
  - exact (RR_LR _ w x v kx r1 A1 R1 x1 X u y vy k ky H Hx).
  - intros Y z q t _ Hq; pose proof (OK_wk _ _ _ _ _ _ z _ H2 Hq) as (Hr3&HA3&HR3); pose proof (Vx_wk _ _ a _ _ _ _ _ _ _ z _ Ha (proj1 H2) Y0 Hq) as Y1.
    pose proof (vK_rst U_leaf a _ _ _ z _ _ (ae _ _) ky) as kz.
    exact (LR_Q _ _ _ _ _ _ _ _ Hr3 (acc_LR _ _ _ _ _ _ _ _ Hr3 HA3 HR3 Y1) (cS_Q _ _ _ _ _ (AW_cand _ _ _ _ kz) (eqr_sym _ _ _ (AW_rst _ _ _ _ _ z)) (Tcv_sym _ _ _ (AF_rst _ _ _ _ _ z ky)))). }
assert (Hin' : forall X u y vy ky, wS (inP w x v kx X u y vy ky)) by (intros X u y vy ky; exact (proj1 (Hin X u y vy (proj2 (kv2 _ w _ u y vy) ky) ky))).
assert (Hb : coB U_leaf (oB D w x) hid (rc w a) (KO w) (fun X (u : X ⊑ D) y vy (ky : KO w X u y vy y vy) => cS U_leaf X (ty (inP w x v kx X u y vy (ko _ _ _ _ _ ky))) (sqr (inP w x v kx X u y vy (ko _ _ _ _ _ ky)))) D hid).
{ refine (coB_2 _ _ _ _ _ _ _ (Q_rst _ _ _ _ _ _ hid (aw _ w)) (KE_h _ _ (rc w a) (aw _ w)) _); intros X u y vy ky; pose proof (Eq_ty _ _ _ (S_Q _ _ _ _ _ _ (Hin' X u y vy (ko _ _ _ _ _ ky)))) as K.
  refine (eq_ind _ (fun T => Tcv X (ty (inP w x v kx X u y vy (ko _ _ _ _ _ ky)) X hid) T) K _ _); rewrite oB_one.
  change (tProd (Rh (@hid _ X) (RT (u ∘ w) y (Rh u x))) (shf (AccT (u ∘ w) (Rh (@hid _ X) y))) = tProd (RT (u ∘ w) y (Rh u x)) (shf (AccT (u ∘ w) y))); now rewrite !Rh_id. }
destruct (lrPi_free prop sA D r1 A1 (tProd (accRel (shf R1) (tRel 0) (shf x1)) (tAcc (shf (shf A1)) (shf (shf R1)) (tRel 1))) (oB D w x) D hid _ (rc w a) _ _
  (fun X (u : X ⊑ D) y vy (ky : KO w X u y vy y vy) => cS U_leaf X (ty (inP w x v kx X u y vy (ko _ _ _ _ _ ky))) (sqr (inP w x v kx X u y vy (ko _ _ _ _ _ ky)))) Hr (KE_h _ _ (rc w a) (aw _ w)) Hb (dom_hid _ _ _ _ _ H)
  (fun X u y vy k _ => proj2 (Hin X u y vy k (ko _ _ _ _ _ k)))) as [Hout HL].
specialize (HL (fun _ _ _ _ _ => I)); pose proof (inv_iff w x v kx Hin' Hout) as HE; pose proof (sqr_cand _ _ _ (S_Q _ _ _ _ _ _ Hout) (fun _ _ _ _ _ => I)) as HC.
assert (HT : Tcv D (ty (outP w x v kx) D hid) (IF D w x D hid)) by (rewrite ty_outP; exact (IF_rf w x v kx _ hid)).
split; [exact (cand_eqr _ _ _ _ _ HC HE HT)|exact (LR_Q _ _ _ _ _ _ _ _ Hr HL (cS_Q _ _ _ _ _ HC HE HT))].
Qed.
End Inv.

(** * The type of orders *)
Lemma cR_LR G (r : env G) sA A V (a : bcode G V) : okenv r -> LR sA G r A _ a -> LR set G r (accRelTy A) _ (cRB a).
Proof.
intros Hr HA; pose proof (LR_wf _ _ _ _ _ _ HA) as Ha; pose proof (cRB_Eq _ _ a _ _ a G hid hid Ha : wf (cRB a)) as Hc; pose proof (cRel_s U_leaf a a G hid hid Ha) as Hs.
refine (proj2 (lrPi_free set sA G r A (tProd (shf A) (tSort prop)) (relB (ty a)) G hid _ a (vE a) _ (fun D (w : D ⊑ G) y (vy : V D w) _ => cPi D (bdf (tSort prop)) G w a (fun X (u : X ⊑ G) x (vx : V X u) (_ : vE a X u x vx x vx) => cT U_leaf X prop))
  Hr (fun _ _ _ _ _ _ => iff_refl _) (pi_coB _ _ _ Hs) _ _) I).
- exact (LR_Q _ _ _ _ _ _ _ _ Hr HA (q_sym _ _ _ (Q_hid _ _ _ Ha))).
- intros D w y vy ky Hy; pose proof (cons_ok _ _ _ w _ Hr Hy) as Hr2.
  refine (proj2 (lrPi_free set sA D _ (shf A) (tSort prop) (bdf (tSort prop)) G w _ a (vE a) _ (fun X (u : X ⊑ G) x (vx : V X u) (_ : vE a X u x vx x vx) => cT U_leaf X prop) Hr2 (fun _ _ _ _ _ _ => iff_refl _) (pi_coB _ _ _ (cRi_s U_leaf a a D w D w D hid hid (Eq_rst _ _ _ _ _ _ _ _ _ w Ha))) _ _) I).
  + exact (wk_LR _ _ a _ _ hid _ _ _ w _ Hr Hy (LR_Q _ _ _ _ _ _ _ _ Hr HA (q_sym _ _ _ (Q_hid _ _ _ Ha)))).
  + intros X u x vx kx _; apply lrProp; exact eq_refl.
Qed.
(* instances of convertible terms are convertible *)
Lemma V2_Tw G (r : env G) t u V (c : bcode G V) v D (w : D ⊑ G) r1 : wf c -> V2 r t u c v -> sim (rste w r) r1 -> T (rc w c) (rc w c) (Rh w (inst r t)) (res c w v) (inst r1 u) (res c w v).
Proof. intros Hc (_&[_ [_ Hu]]&H) Hs; exact (e_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w Hc) (Q_rst _ _ _ _ _ _ w Hc) (T_rst _ _ _ _ _ _ w _ _ _ _ Hc H) (Hu D w r1 Hs)). Qed.
Lemma V2_esc G (r : env G) t u V (c : bcode G V) v D (w : D ⊑ G) r1 : wf c -> V2 r t u c v -> sim (rste w r) r1 -> tcv D (ty c D w) (Rh w (inst r t)) (inst r1 u).
Proof. intros Hc H Hs; pose proof (escape _ _ _ (Q_rst _ _ _ _ _ _ w Hc) (V2_Tw _ _ _ _ _ _ _ _ w _ Hc H Hs)) as K; rewrite ty_rc in K; exact K. Qed.
Lemma VVx G (r : env G) t u V (c : bcode G V) v : okenv r -> wf c -> V2 r t u c v -> Vx c hid r u (Rh (@hid _ G) (inst r t)) (res c hid v).
Proof.
intros Hr Hc H; rewrite Rh_id, res_id; split; [exact (V2_rhid _ _ _ _ _ _ _ Hr Hc (V2_l _ _ _ _ _ _ _ (V2_sym _ _ _ _ _ _ _ Hc H)))|exact (T_rhid _ _ _ _ _ _ _ (proj2 (proj2 H)))].
Qed.

Section Acc.
Context {Γ : context} {sA : sort} {A A' R R' x x' : term} (eA : ETy Γ sA A A') (eR : ETm Γ set R R' (accRelTy A)) (ex : ETm Γ sA x x' A).
Section Env.
Context {G : con} {r : env G} (Hr : VE Γ r).
Notation a := (cc (tyc eA G r Hr)).
Lemma vR_Q : Q (pc0 (tmc eR G r Hr)) (cRB a).
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok eR G r Hr)) _ _ (proj1 Hr) (cR_LR _ _ _ _ _ _ (proj1 Hr) (iLR eA Hr))). Qed.
Definition ovr := cst vR_Q (pv0 (tmc eR G r Hr)).
Lemma ovr_V2 : V2 r R R' (cRB a) ovr. Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ vR_Q (proj1 Hr) (proj2 (tm_ok eR G r Hr))). Qed.
Lemma ovr_T : T (cRB a) (cRB a) (inst r R) ovr (inst r R) ovr. Proof. exact (proj1 (proj2 (proj1 ovr_V2))). Qed.
Lemma cR_wf : wf (cRB a). Proof. exact (LR_wf _ _ _ _ _ _ (cR_LR _ _ _ _ _ _ (proj1 Hr) (iLR eA Hr))). Qed.
Notation ovx := (vof eA Hr ex).
Lemma ovx_k : vK a G hid (inst r x) ovx. Proof. exact (vof_l eA Hr ex). Qed.
Lemma OK_l : OK sA a (inst r R) ovr G hid r A R.
Proof.
split; [exact (proj1 Hr)|split; [exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (iLR eA Hr) (q_sym _ _ _ (Q_hid _ _ _ (iWf eA Hr))))|]].
exact (VVx _ _ _ _ _ _ _ (proj1 Hr) cR_wf (V2_l _ _ _ _ _ _ _ ovr_V2)).
Qed.
Lemma OK_r : OK sA a (inst r R) ovr G hid r A' R'.
Proof.
split; [exact (proj1 Hr)|split; [exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (proj1 (proj2 (ty_ok eA G r Hr))) (q_sym _ _ _ (Q_hid _ _ _ (iWf eA Hr))))|]].
exact (VVx _ _ _ _ _ _ _ (proj1 Hr) cR_wf ovr_V2).
Qed.
Lemma xV {t} : V2 r x t a ovx -> Vx a hid r t (inst r x) ovx.
Proof. intros H; pose proof (VVx _ _ _ _ _ _ _ (proj1 Hr) (iWf eA Hr) H) as K; rewrite Rh_id, res_id in K; exact K. Qed.
Lemma xV_l : Vx a hid r x (inst r x) ovx. Proof. exact (xV (V2_l _ _ _ _ _ _ _ (vof_V2 eA Hr ex))). Qed.
Lemma xV_r : Vx a hid r x' (inst r x) ovx. Proof. exact (xV (vof_V2 eA Hr ex)). Qed.
(* the relations of accessibility proofs, and of their arguments *)
Definition aW := AW a (inst r R) ovr G hid (inst r x) ovx.
Definition aF := AF a (inst r R) ovr G hid (inst r x).
Definition iW := IW a (inst r R) ovr G hid (inst r x) ovx.
Definition iF := IF a (inst r R) ovr G hid (inst r x).
Lemma acc_ok : LR prop G r (tAcc A R x) _ (cS U_leaf G aF aW) /\ LR prop G r (tAcc A' R' x') _ (cS U_leaf G aF aW) /\ Tcv G (inst r (tAcc A R x)) (inst r (tAcc A' R' x')).
Proof.
pose proof (acc_LR sA a _ _ (iWf eA Hr) ovr_T G hid r A R x (inst r x) ovx (proj1 Hr) (proj1 (proj2 OK_l)) (proj2 (proj2 OK_l)) xV_l) as L1.
pose proof (acc_LR sA a _ _ (iWf eA Hr) ovr_T G hid r A' R' x' (inst r x) ovx (proj1 Hr) (proj1 (proj2 OK_r)) (proj2 (proj2 OK_r)) xV_r) as L2.
exact (conj L1 (conj L2 (LR2_Tcv _ _ _ _ _ _ _ _ (proj1 Hr) L1 L2))).
Qed.
Lemma inv_ok : LR prop G r (accInvTy A R x) _ (cS U_leaf G iF iW) /\ LR prop G r (accInvTy A' R' x') _ (cS U_leaf G iF iW) /\ Tcv G (inst r (accInvTy A R x)) (inst r (accInvTy A' R' x')).
Proof.
pose proof (proj2 (inv_LR sA a _ _ (iWf eA Hr) ovr_T G hid (inst r x) ovx ovx_k r A R x OK_l xV_l)) as L1.
pose proof (proj2 (inv_LR sA a _ _ (iWf eA Hr) ovr_T G hid (inst r x) ovx ovx_k r A' R' x' OK_r xV_r)) as L2.
exact (conj L1 (conj L2 (LR2_Tcv _ _ _ _ _ _ _ _ (proj1 Hr) L1 L2))).
Qed.
(* the parameters of an introduction, in related environments *)
Definition prm D (w : D ⊑ G) (r1 : env D) A1 R1 x1 : Prop := Tcv D (ty a D w) (inst r1 A1) /\ tcv D (accRelTy (ty a D w)) (Rh w (inst r R)) (inst r1 R1) /\ tcv D (ty a D w) (Rh w (inst r x)) (inst r1 x1) /\
  Tcv D (iF D w) (accInvTy (inst r1 A1) (inst r1 R1) (inst r1 x1)).
Lemma inst_inv D (r1 : env D) A1 R1 x1 : inst r1 (accInvTy A1 R1 x1) = accInvTy (inst r1 A1) (inst r1 R1) (inst r1 x1).
Proof. unfold accInvTy, inst; cbn; repeat change (@subst1 _ _ _ Subst_term) with subst_term; repeat change (@ren1 _ _ _ Ren_term) with ren_term; now rewrite !Pred.shf_sub. Qed.
Lemma prm_l D (w : D ⊑ G) r1 : sim (rste w r) r1 -> prm D w r1 A R x.
Proof.
intros Hs; split; [exact (Tcv_sym _ _ _ (LR_TS _ _ _ _ _ _ (iLR eA Hr) (proj1 Hr) D w r1 Hs))|split; [exact (V2_esc _ _ _ _ _ _ _ _ w _ cR_wf (V2_l _ _ _ _ _ _ _ ovr_V2) Hs)|split; [exact (V2_esc _ _ _ _ _ _ _ _ w _ (iWf eA Hr) (V2_l _ _ _ _ _ _ _ (vof_V2 eA Hr ex)) Hs)|]]].
rewrite <- inst_inv; exact (Tcv_sym _ _ _ (LR_TS _ _ _ _ _ _ (proj1 inv_ok) (proj1 Hr) D w r1 Hs)).
Qed.
Lemma prm_r D (w : D ⊑ G) r1 : sim (rste w r) r1 -> prm D w r1 A' R' x'.
Proof.
intros Hs; split; [exact (Tcv_sym _ _ _ (LR_TS _ _ _ _ _ _ (proj1 (proj2 (ty_ok eA G r Hr))) (proj1 Hr) D w r1 Hs))|split; [exact (V2_esc _ _ _ _ _ _ _ _ w _ cR_wf ovr_V2 Hs)|split; [exact (V2_esc _ _ _ _ _ _ _ _ w _ (iWf eA Hr) (vof_V2 eA Hr ex) Hs)|]]].
rewrite <- inst_inv; exact (Tcv_sym _ _ _ (LR_TS _ _ _ _ _ _ (proj1 (proj2 inv_ok)) (proj1 Hr) D w r1 Hs)).
Qed.
(* introductions *)
Lemma intro_T D (w : D ⊑ G) (r1 r2 : env D) A1 R1 x1 A2 R2 x2 f f' : prm D w r1 A1 R1 x1 -> prm D w r2 A2 R2 x2 -> iW D w (inst r1 f) (inst r2 f') -> aW D w (inst r1 (tAccIntro A1 R1 x1 f)) (inst r2 (tAccIntro A2 R2 x2 f')).
Proof.
intros (P1&P2&P3&P4) (Q1&Q2&Q3&Q4) H; pose proof (proj1 H) as Tf; pose proof (tcv_refl _ _ _ _ Tf) as Tl; pose proof (tcv_refl _ _ _ _ (tcv_sym _ _ _ _ Tf)) as Tr.
pose proof (tcv_accIntro _ _ _ _ _ _ _ _ _ P1 P2 P3 P4 Tl) as I1; pose proof (tcv_accIntro _ _ _ _ _ _ _ _ _ Q1 Q2 Q3 Q4 (tcv_sym _ _ _ _ Tf)) as I2; pose proof (tcv_accIntro _ _ _ _ _ _ _ _ _ Q1 Q2 Q3 Q4 Tf) as I3.
refine (AccW_in _ _ _ _ _ _ _ _ w _ _ _ _ H (mkI _ _ _ _ _ _ _ _ _ (trd_refl _ _ _ (tcv_r _ _ _ _ I1)) P1 P2 P3 P4 (tcv_l _ _ _ _ Tf)) (mkI _ _ _ _ _ _ _ _ _ (trd_refl _ _ _ (tcv_r _ _ _ _ I3)) Q1 Q2 Q3 Q4 (tcv_r _ _ _ _ Tf)) _).
exact (tcv_trans _ _ _ _ _ (tcv_sym _ _ _ _ I1) I3).
Qed.
Lemma cS_v (F : fam G) (C : rel G) t t' v : V2 r t t' (cS U_leaf G F C) v -> v = tt /\ C G hid (inst r t) (inst r t') /\ forall D (w : D ⊑ G) r1, sim (rste w r) r1 -> C D w (Rh w (inst r t)) (inst r1 t) /\ C D w (Rh w (inst r t')) (inst r1 t').
Proof. destruct v; intros ([_ [_ H1]]&[_ [_ H2]]&H3); split; [reflexivity|split; [exact (proj1 H3)|]]; intros D w r1 Hs; exact (conj (proj1 (H1 D w r1 Hs)) (proj1 (H2 D w r1 Hs))). Qed.
Lemma intro_V2 f f' : V2 r f f' (cS U_leaf G iF iW) tt -> V2 r (tAccIntro A R x f) (tAccIntro A' R' x' f') (cS U_leaf G aF aW) tt.
Proof.
intros H; destruct (cS_v _ _ _ _ _ H) as (_&_&H2); pose proof (sim_id _ _ (proj1 Hr)) as Hi.
assert (S : forall A1 R1 x1 g, (forall D (w : D ⊑ G) r1, sim (rste w r) r1 -> prm D w r1 A1 R1 x1) -> (forall D (w : D ⊑ G) r1, sim (rste w r) r1 -> iW D w (Rh w (inst r g)) (inst r1 g)) -> Vd r (tAccIntro A1 R1 x1 g) (cS U_leaf G aF aW) tt).
{ intros A1 R1 x1 g HP Hg; split; [apply vlS|].
  assert (K : forall D (w : D ⊑ G) r1, sim (rste w r) r1 -> aW D w (inst (rste w r) (tAccIntro A1 R1 x1 g)) (inst r1 (tAccIntro A1 R1 x1 g))).
  { intros D w r1 Hs; refine (intro_T D w _ _ _ _ _ _ _ _ _ _ (HP _ _ _ (sim_rst _ _ w _ _ (proj1 Hr))) (HP _ _ _ Hs) _); rewrite inst_rst; exact (Hg D w r1 Hs). }
  split; [|intros D w r1 Hs; pose proof (K D w r1 Hs) as K1; rewrite inst_rst in K1; exact (conj K1 K1)].
  pose proof (Hg G hid r Hi) as Hg0; rewrite Rh_id in Hg0; pose proof (intro_T G hid r r _ _ _ _ _ _ _ _ (HP _ _ _ Hi) (HP _ _ _ Hi) Hg0) as K0; exact (conj K0 K0). }
split; [exact (S _ _ _ _ prm_l (fun D w r1 Hs => proj1 (H2 D w r1 Hs)))|split; [exact (S _ _ _ _ prm_r (fun D w r1 Hs => proj2 (H2 D w r1 Hs)))|]].
pose proof (intro_T G hid r r _ _ _ _ _ _ _ _ (prm_l _ _ _ Hi) (prm_r _ _ _ Hi) (proj1 (proj2 (proj2 H)))) as K; exact (conj K K).
Qed.
End Env.
Definition ty_acc : ETy Γ prop (tAcc A R x) (tAcc A' R' x').
Proof. exact {| tyc := fun G r Hr => mkCd (cS U_leaf G (aF Hr) (aW Hr)); ty_ok := fun G r Hr => acc_ok Hr |}. Defined.
Definition ty_inv : ETy Γ prop (accInvTy A R x) (accInvTy A' R' x').
Proof. exact {| tyc := fun G r Hr => mkCd (cS U_leaf G (iF Hr) (iW Hr)); ty_ok := fun G r Hr => inv_ok Hr |}. Defined.
Definition tm_accIntro {f f'} (ef : ETm Γ prop f f' (accInvTy A R x)) : ETm Γ prop (tAccIntro A R x f) (tAccIntro A' R' x' f') (tAcc A R x).
Proof.
refine {| tmc := fun G r Hr => @mkPt _ G _ (cS U_leaf G (aF Hr) (aW Hr)) tt |}; intros G r Hr; split; [exact (proj1 (acc_ok Hr))|].
destruct (tm_ok ef _ _ Hr) as [H1 H2]; exact (intro_V2 Hr _ _ (cS_ty _ _ _ _ _ _ _ _ _ _ (proj1 Hr) H1 (proj1 (inv_ok Hr)) H2)).
Defined.
End Acc.
End Gt.
