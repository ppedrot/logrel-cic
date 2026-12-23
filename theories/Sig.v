(* Semantic rules: dependent pairs, with surjective pairing. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel IdRel LR Subst Irr Valid Sem Rules Nat Id.
Section Gt.
Context {GT : GenTyping}.


Polymorphic Lemma rv_comp G V (c : bcode G V) D (w : D ⊑ G) X (u : X ⊑ D) Y (y : Y ⊑ X) v :
  rv U_leaf c X (u ∘ w) Y y (rv U_leaf c D w X u v) = rv U_leaf c D w Y (y ∘ u) v.
Proof. destruct c; try reflexivity; apply (Lr_comp U_leaf). Qed.
Polymorphic Lemma rv_hid G V (c : bcode G V) D (w : D ⊑ G) v : rv U_leaf c D w D hid v = v. Proof. destruct c; try reflexivity; apply (Lr_id U_leaf). Qed.
Lemma T_rc2 G V (c : bcode G V) D (w : D ⊑ G) X (u : X ⊑ D) (v : V D w) t t' : T (rc u (rc w c)) (rc u (rc w c)) t (res (rc w c) u v) t' (res (rc w c) u v) ->
  E (rl U_leaf c _ _ c) X (u ∘ w) (u ∘ w) t (rv U_leaf c D w X u v) t' (rv U_leaf c D w X u v).
Proof. destruct c; exact (fun H => H). Qed.
Lemma ttm_fn {G : con} (A : fam G) D (w : D ⊑ G) X (u : X ⊑ D) t : ttm D (A D w) t -> ttm X (A X (u ∘ w)) (Rh u t).
Proof. intros H; exact (trd_l _ _ _ _ (trd_fn A D w X u _ _ (trd_refl _ _ _ H))). Qed.
(* reductions of all instances, and values *)
Lemma Vd_red0 G (r : env G) t t' V (c : bcode G V) v : okenv r -> wf c -> red r t None t' -> (forall D (w : D ⊑ G) r', sim (rste w r) r' -> trd D (ty c D w) (inst r' t) (inst r' t')) -> Vd r t' c v -> Vd r t c v.
Proof. intros Hr Hc Hred HT H; exact (Vd_red _ _ _ _ _ _ _ _ Hr Hc Hred (TR_none _ _ _ _ _ _ HT) H). Qed.

(** * The value of a pair *)
(* it is built from values of the components; the second one is cast to the codomain at the other representatives of the first *)
Section Pair.
Context {G : con} {Bf : bfam G} {G0 : con} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)).
Notation P := (cSg G Bf G0 w0 a f).
Context (x : term) (v : Va G w0) (k0 : Ka G w0 x v x v) (y : term) (vy : Vf G w0 x v k0 G hid).
Notation fb := (f G w0 x v k0).
Context (Hc : wf P) (Hx : T (rc w0 a) (rc w0 a) x v x v).
Definition vx X (u : X ⊑ G) : Va X (u ∘ w0) := rv U_leaf a G w0 X u v.
Definition Rp X (u : X ⊑ G) b : Prop := E (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0) (Rh u x) (vx X u) b (vx X u).
Lemma Qa X (u : X ⊑ G) : Eq (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0).
Proof. exact (Eq_rst _ _ _ _ _ _ _ _ _ u (proj1 Hc)). Qed.
Lemma Qp X (u : X ⊑ G) b k : Rp X u b -> Eq (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) X u hid.
Proof.
intros Hb; assert (kx : Ka X (u ∘ w0) (Rh u x) (vx X u) (Rh u x) (vx X u)).
{ apply (pi_K _ _ _ (sg_P Hc)); exact (conj (Q_i a a (Qa X u)) (T_i a a (e_l _ _ _ (Qa X u) Hb))). }
pose proof (pi_fnat _ _ _ (sg_P Hc) G hid x v (conj (sg_a _ _ _ Hc) Hx) X u k0 kx) as N.
exact (q_trans _ _ _ _ N (pi_Q w0 a f w0 a f X u _ _ _ _ (sg_P Hc) (T_i a a Hb) kx k)).
Qed.
(* the type of the second component *)
Lemma Rh_Bf D (w : D ⊑ G) X (u : X ⊑ D) b : Rh u ((Bf D w)[b..]) = (Bf X (u ∘ w))[(Rh u b)..].
Proof. rewrite <- (bn Bf D w X u), <- sb_eq; pose proof (Rh_sb X D D u hid b (Bf D w)) as H; rewrite (sb_eq _ _ hid), Rb_id in H; exact H. Qed.
Lemma Rp_k X (u : X ⊑ G) b : Rp X u b -> Ka X (u ∘ w0) b (vx X u) b (vx X u).
Proof. intros Hb; apply (pi_K _ _ _ (sg_P Hc)); exact (conj (Q_i a a (Qa X u)) (T_i a a (e_r _ _ _ (Qa X u) Hb))). Qed.
Lemma ty_fb X (u : X ⊑ G) b : Rp X u b -> Tcv X (ty fb X u) ((Bf X u)[b..]).
Proof. intros Hb; exact (Tcv_trans _ _ _ _ (Eq_ty _ _ _ (Qp X u b (Rp_k X u b Hb) Hb)) (cod_f _ (sg_P Hc) X u b _ (Rp_k X u b Hb))). Qed.
Definition pv : sgv (fun X (u : X ⊑ G) => Va X (u ∘ w0)) (fun X u b v => Ka X (u ∘ w0) b v b v) (fun X u b v k => Vf X (u ∘ w0) b v k X hid) :=
  mkG vx Rp (fun X u b k q => up U_leaf fb (laws U_leaf fb) X u X _ (f X (u ∘ w0) b (vx X u) k) hid (Qp X u b k q) (rv U_leaf fb G hid X u vy)).
Context (Hy : T fb fb y vy y vy).
Notation VY u := (rv U_leaf fb G hid _ u vy).
(* all second components are related to the given one *)
Lemma ctr X (u : X ⊑ G) b k (q : Rp X u b) Y (z : Y ⊑ X) s : E (rl U_leaf fb _ _ fb) Y (z ∘ u) (z ∘ u) (Rh (z ∘ u) y) (VY (z ∘ u)) s (VY (z ∘ u)) ->
  Eq (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) Y (z ∘ u) z /\
  E (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) Y (z ∘ u) z s (VY (z ∘ u)) s (rv U_leaf (f X (u ∘ w0) b (vx X u) k) X hid Y z (g2 pv X u b k q)).
Proof.
intros Hs; pose (H0 := Qp X u b k q); pose proof (Eq_rst _ _ _ _ _ _ _ _ _ z H0) as H1; split; [exact H1|].
pose proof (q_l _ _ _ H0) as Hb; assert (Hb0 : wf fb) by exact (pi_Q w0 a f w0 a f G hid _ _ _ _ (sg_P Hc) Hx k0 k0).
pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ Hb0 Hy) as M0.
pose proof (l_up U_leaf fb (laws U_leaf fb) X u X _ (f X (u ∘ w0) b (vx X u) k) hid H0 (Rh u y) (rv U_leaf fb G hid X u vy) M0) as M1.
pose proof (E_rst _ _ _ _ _ _ _ _ _ z _ _ _ _ H0 M1) as M2; rewrite Rh_comp in M2.
assert (M3 : E (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) Y (z ∘ u) z (Rh (z ∘ u) y) (VY (z ∘ u)) (Rh (z ∘ u) y) (rv U_leaf (f X (u ∘ w0) b (vx X u) k) X hid Y z (g2 pv X u b k q))).
{ exact (eq_ind _ (fun z0 : Vf G w0 x v k0 Y (z ∘ u) => E (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) Y (z ∘ u) z (Rh (z ∘ u) y) z0 (Rh (z ∘ u) y) (rv U_leaf (f X (u ∘ w0) b (vx X u) k) X hid Y z (g2 pv X u b k q)))
    M2 _ (rv_comp _ _ fb G hid X u Y z vy)). }
exact (l_mix U_leaf fb (laws U_leaf fb) Y (z ∘ u) X _ (f X (u ∘ w0) b (vx X u) k) z _ _ s _ H1 M3 Hs).
Qed.
Lemma ctr0 X (u : X ⊑ G) b k (q : Rp X u b) s : E (rl U_leaf fb _ _ fb) X u u (Rh u y) (VY u) s (VY u) ->
  Eq (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) X u hid /\ E (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) X u hid s (VY u) s (g2 pv X u b k q).
Proof.
intros Hs; destruct (ctr X u b k q X hid s Hs) as [H1 H2]; split; [exact H1|].
exact (eq_ind _ (fun z0 : Vf X (u ∘ w0) b (vx X u) k X hid => E (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) X u hid s (VY u) s z0) H2 _ (rv_hid _ _ (f X (u ∘ w0) b (vx X u) k) X hid _)).
Qed.
(* terms which reduce to components related to the given ones *)
Definition gd D (w : D ⊑ G) x1 y1 : Prop := E (rl U_leaf a _ _ a) D (w ∘ w0) (w ∘ w0) (Rh w x) (vx D w) x1 (vx D w) /\ E (rl U_leaf fb _ _ fb) D w w (Rh w y) (VY w) y1 (VY w).
Lemma gd_exp D (w : D ⊑ G) t x1 y1 : trd D (ty a D (w ∘ w0)) (tFst t) x1 -> trd D (ty fb D w) (tSnd t) y1 -> gd D w x1 y1 -> forall X (u : X ⊑ D),
  E (rl U_leaf a _ _ a) X (u ∘ w ∘ w0) (u ∘ w ∘ w0) (Rh (u ∘ w) x) (vx X (u ∘ w)) (tFst (Rh u t)) (vx X (u ∘ w)) /\
  E (rl U_leaf fb _ _ fb) X (u ∘ w) (u ∘ w) (Rh (u ∘ w) y) (VY (u ∘ w)) (tSnd (Rh u t)) (VY (u ∘ w)).
Proof.
intros R1 R2 [H1 H2] X u; assert (Hb0 : wf fb) by exact (pi_Q w0 a f w0 a f G hid _ _ _ _ (sg_P Hc) Hx k0 k0).
pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ (Qa D w) H1) as K1; pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ w Hb0) H2) as K2; rewrite Rh_comp in K1, K2; split.
- refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Qa X (u ∘ w)) (trd_refl _ _ _ (tcv_l _ _ _ _ (escape _ _ _ (Qa X (u ∘ w)) K1))) (trd_fn (ty a) D (w ∘ w0) X u _ _ R1) _).
  exact (eq_ind _ (fun z : Va X (u ∘ w ∘ w0) => E (rl U_leaf a _ _ a) X (u ∘ w ∘ w0) (u ∘ w ∘ w0) (Rh (u ∘ w) x) z (Rh u x1) z) K1 _ (rv_comp _ _ a G w0 D w X u v)).
- refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ (u ∘ w) Hb0) (trd_refl _ _ _ (tcv_l _ _ _ _ (escape _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ (u ∘ w) Hb0) K2))) (trd_fn (ty fb) D w X u _ _ R2) _).
  exact (eq_ind _ (fun z : Vf G w0 x v k0 X (u ∘ w) => E (rl U_leaf fb _ _ fb) X (u ∘ w) (u ∘ w) (Rh (u ∘ w) y) z (Rh u y1) z) K2 _ (rv_comp _ _ fb G hid D w X u vy)).
Qed.
Lemma pair_E D (w : D ⊑ G) t t' x1 y1 x2 y2 : trd D (ty a D (w ∘ w0)) (tFst t) x1 -> trd D (ty fb D w) (tSnd t) y1 -> trd D (ty a D (w ∘ w0)) (tFst t') x2 -> trd D (ty fb D w) (tSnd t') y2 ->
  ttm D (ty P D w) t -> ttm D (ty P D w) t' -> gd D w x1 y1 -> gd D w x2 y2 ->
  T (rc w P) (rc w P) t (res P w pv) t' (res P w pv).
Proof.
intros R1 R2 R1' R2' Tt Tt' H H'; pose proof (gd_exp _ _ _ _ _ R1 R2 H) as A; pose proof (gd_exp _ _ _ _ _ R1' R2' H') as A'; clear H H'.
assert (Hb0 : wf fb) by exact (pi_Q w0 a f w0 a f G hid _ _ _ _ (sg_P Hc) Hx k0 k0).
split; [|split; [|split; [|split]]].
- destruct (A D hid) as [M N], (A' D hid) as [M' N']; change (@hid _ D ∘ w) with w in *; rewrite (Rh_id D t) in M, N; rewrite (Rh_id D t') in M', N'.
  pose proof (Qa D w) as q; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ w Hb0) as qb.
  exact (tcv_etaS _ _ _ _ _ (cod_A _ (sg_P Hc) D w) (cod_B _ (sg_P Hc) D w) Tt Tt' (escape _ _ _ q (e_trans _ _ _ _ q q (e_sym _ _ _ q M) M'))
    (tcv_conv _ _ _ _ _ (escape _ _ _ qb (e_trans _ _ _ _ qb qb (e_sym _ _ _ qb N) N')) (ty_fb D w _ M))).
- intros X u Y z; cbv zeta; destruct (A Y (z ∘ u)) as [M _], (A' Y (z ∘ u)) as [M' _]; pose proof (Qa Y (z ∘ u ∘ w)) as q.
  pose proof (e_trans _ _ _ _ q q (e_sym _ _ _ q M) M') as N; pose proof (rv_comp _ _ a G w0 X (u ∘ w) Y z v) as e.
  assert (K : forall h h' : Va Y (z ∘ u ∘ w ∘ w0), h = vx Y (z ∘ u ∘ w) -> h' = vx Y (z ∘ u ∘ w) -> E (rl U_leaf a _ _ a) Y (z ∘ u ∘ w ∘ w0) (z ∘ u ∘ w ∘ w0) (tFst (Rh (z ∘ u) t)) h (tFst (Rh (z ∘ u) t')) h') by (intros h h' -> ->; exact N).
  split; [exact (K _ _ e e)|split; [exact (K _ _ e eq_refl)|split; [exact (K _ _ eq_refl e)|exact N]]].
- intros X u b Hb; pose proof (Qa X (u ∘ w)) as q; exact (e_trans _ _ _ _ q q (proj1 (A' X u)) (e_sym _ _ _ q Hb)).
- intros X u b Hb; pose proof (Qa X (u ∘ w)) as q; exact (e_trans _ _ _ _ q q (proj1 (A X u)) Hb).
- intros X u b b' _ _ Y z k k1 k' k1' q q1 q' q1'; cbv zeta.
  pose proof (proj2 (A Y (z ∘ u))) as M; pose proof (proj2 (A' Y (z ∘ u))) as M'; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ (z ∘ u ∘ w) Hb0) as qb.
  pose proof (e_trans _ _ _ _ qb qb (e_sym _ _ _ qb M) M') as N.
  destruct (ctr X (u ∘ w) b k q Y z _ M) as [C1 D1], (ctr X (u ∘ w) b' k' q' Y z _ M') as [C2 D2].
  destruct (ctr0 Y (z ∘ u ∘ w) (Rh z b) k1 q1 _ M) as [C3 D3], (ctr0 Y (z ∘ u ∘ w) (Rh z b') k1' q1' _ M') as [C4 D4].
  split; [exact (e_trans _ _ _ _ (q_sym _ _ _ C1) C2 (e_sym _ _ _ C1 D1) (e_trans _ _ _ _ qb C2 N D2))|split;
    [exact (e_trans _ _ _ _ (q_sym _ _ _ C1) C4 (e_sym _ _ _ C1 D1) (e_trans _ _ _ _ qb C4 N D4))|split;
    [exact (e_trans _ _ _ _ (q_sym _ _ _ C3) C2 (e_sym _ _ _ C3 D3) (e_trans _ _ _ _ qb C2 N D2))|exact (e_trans _ _ _ _ (q_sym _ _ _ C3) C4 (e_sym _ _ _ C3 D3) (e_trans _ _ _ _ qb C4 N D4))]]].
Qed.
Lemma gd_rst D (w : D ⊑ G) x1 y1 : T (rc w0 a) (rc w0 a) x v x1 v -> T fb fb y vy y1 vy -> gd D w (Rh w x1) (Rh w y1).
Proof.
intros H1 H2; assert (Hb0 : wf fb) by exact (pi_Q w0 a f w0 a f G hid _ _ _ _ (sg_P Hc) Hx k0 k0).
split; [exact (E_rst _ _ _ _ _ _ _ _ _ w _ _ _ _ (Qa G hid) (T_e a a (w := w0) (w' := w0) H1))|exact (E_rst _ _ _ _ _ _ _ _ _ w _ _ _ _ Hb0 H2)].
Qed.
Section Vd.
Context (r : env G) (Hr : okenv r) (a1 b1 A1 B1 : term) (Ha : Vd r a1 (rc w0 a) v) (Hb : Vd r b1 fb vy).
Context (Ex : T (rc w0 a) (rc w0 a) x v (inst r a1) v) (Ey : T fb fb y vy (inst r b1) vy).
Notation p := (tPair A1 B1 a1 b1).
(* the projections of the instances are typed *)
Context (HR : forall D (w : D ⊑ G) r', sim (rste w r) r' -> trd D (ty a D (w ∘ w0)) (tFst (inst r' p)) (inst r' a1) /\ trd D (ty fb D w) (tSnd (inst r' p)) (inst r' b1) /\ ttm D (ty P D w) (inst r' p)).
Lemma HR0 : trd G (ty a G w0) (tFst (inst r p)) (inst r a1) /\ trd G (ty fb G hid) (tSnd (inst r p)) (inst r b1) /\ ttm G (ty P G hid) (inst r p).
Proof. exact (HR G hid r (fun n => rstE_id _ _ (Hr n))). Qed.
Lemma gd_env D (w : D ⊑ G) r' : sim (rste w r) r' -> gd D w (inst r' a1) (inst r' b1).
Proof.
intros Hs; destruct (gd_rst D w _ _ Ex Ey) as [M1 M2].
assert (Hb0 : wf fb) by exact (pi_Q w0 a f w0 a f G hid _ _ _ _ (sg_P Hc) Hx k0 k0); pose proof (Eq_rst _ _ _ _ _ _ _ _ _ w Hb0) as qb; split.
- refine (e_trans _ _ _ _ (Qa D w) (Qa D w) M1 (T_rc2 _ _ a G w0 D w v _ _ (proj2 (proj2 Ha) D w r' Hs))).
- exact (e_trans _ _ _ _ qb qb M2 (T_e fb fb (proj2 (proj2 Hb) D w r' Hs))).
Qed.
Lemma pair_STB : STB r p P pv.
Proof.
destruct HR0 as (R1&R2&R3); split.
- pose proof (gd_rst G hid _ _ Ex Ey) as K; repeat rewrite Rh_id in K.
  exact (pair_E G hid (inst r p) (inst r p) _ _ _ _ R1 R2 R1 R2 R3 R3 K K).
- intros D w r' Hs; destruct (HR D w r' Hs) as (S1&S2&S3); exact (pair_E D w (Rh w (inst r p)) (inst r' p) _ _ _ _ (trd_fn (ty a) G w0 D w _ _ R1) (trd_fn (ty fb) G hid D w _ _ R2)
    S1 S2 (ttm_fn (ty P) G hid D w _ R3) S3 (gd_rst D w _ _ Ex Ey) (gd_env D w r' Hs)).
Qed.
Lemma pair_Vd : Vd r p P pv.
Proof.
split; [|exact pair_STB]; constructor; [exact Hc|exact pair_STB| |].
- pose proof (Vd_red0 _ _ _ _ _ (rc w0 a) _ Hr (sg_a _ _ _ Hc) (rF _ A1 B1 a1 b1) (fun D w r' Hs => eq_ind_r (fun T => trd D T _ _) (proj1 (HR D w r' Hs)) (ty_rc _ _ _ w0 _ a _ w)) Ha) as K.
  exact (eq_ind_r (fun z : Va G w0 => VAL G r _ _ (rc w0 a) z) (proj1 K) (rv_hid _ _ a G w0 v)).
- intros k q; pose proof (gd_rst G hid _ _ Ex Ey) as [_ K]; repeat rewrite Rh_id in K; destruct HR0 as (R1&R2&_).
  pose proof (gd_exp G hid (inst r p) _ _ R1 R2 (gd_env G hid r (fun n => rstE_id _ _ (Hr n))) G hid) as [_ M].
  destruct (ctr0 G hid (inst r (tFst p)) k q _ M) as [C D]; rewrite Rh_id in D.
  assert (Hb0 : wf fb) by exact (pi_Q w0 a f w0 a f G hid _ _ _ _ (sg_P Hc) Hx k0 k0).
  refine (VAL_sim G r r (tSnd p) _ fb (rv U_leaf fb G hid G hid vy) _ _ _ Hr (conj C D) _).
  pose proof (Vd_red0 _ _ _ _ _ fb _ Hr Hb0 (rG _ A1 B1 a1 b1) (fun D w r' Hs => proj1 (proj2 (HR D w r' Hs))) Hb) as K1.
  exact (eq_ind_r (fun z : Vf G w0 x v k0 G hid => VAL G r _ _ fb z) (proj1 K1) (rv_hid _ _ fb G hid vy)).
Qed.
End Vd.
End Pair.

(** * Surjective pairing: the relation is closed under expansion of both projections *)
Section Exp.
Context {G : con} {Bf : bfam G} {G0 : con} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)).
Notation P := (cSg G Bf G0 w0 a f).
Context (Hc : wf P).
(* typed reductions of both projections *)
Definition prd2 t t1 : Prop := trd G (ty a G w0) (tFst t) (tFst t1) /\ trd G ((Bf G hid)[(tFst t1)..]) (tSnd t) (tSnd t1) /\ ttm G (ty P G hid) t.
Lemma prd2_E t t1 g t1' g' : prd2 t t1 -> T P P t1 g t1' g' -> forall X (u : X ⊑ G), E (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0) (tFst (Rh u t)) (g1 g X u) (tFst (Rh u t1)) (g1 g X u).
Proof.
intros (R1&_&_) (_&A&_) X u; pose proof (Qa w0 a f Hc X u) as q; pose proof (e_l _ _ _ q (proj2 (proj2 (proj2 (A X u X hid))))) as M.
exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ q (trd_fn (ty a) G w0 X u _ _ R1) (trd_refl _ _ _ (tcv_l _ _ _ _ (escape _ _ _ q M))) M).
Qed.
Lemma prd2_cv t t1 g : prd2 t t1 -> T P P t1 g t1 g -> tcv G (ty P G hid) t t1.
Proof.
intros HR H; pose proof (prd2_E _ _ _ _ _ HR H G hid) as M; repeat rewrite Rh_id in M; destruct HR as (R1&R2&R3).
pose proof (sg_A _ _ _ _ _ _ H) as A0; pose proof (sg_k _ _ _ Hc H) as k; pose proof (sg_q _ _ _ _ _ _ H A0) as q.
pose proof (tcv_conv _ _ _ _ _ (escape _ _ _ (proj1 (sg_B _ _ _ _ _ _ Hc H A0 A0 k q k q)) (proj2 (sg_B _ _ _ _ _ _ Hc H A0 A0 k q k q))) (cod_f _ (sg_P Hc) G hid _ _ k)) as tc2.
pose proof (tcv_r _ _ _ _ (escape _ _ _ (Qa w0 a f Hc G hid) M)) as tf; pose proof (tcv_refl _ _ _ _ (tcv_sym _ _ _ _ (escape _ _ _ (Qa w0 a f Hc G hid) M))) as tc1.
exact (tcv_etaS _ _ _ _ _ (cod_A _ (sg_P Hc) G hid) (cod_B _ (sg_P Hc) G hid) R3 (tcv_l _ _ _ _ (proj1 H)) (trd_cv _ _ _ _ R1 tc1)
  (tcv_conv _ _ _ _ _ (trd_cv _ _ _ _ R2 tc2) (Tcv_sym _ _ _ (cod_cv _ (sg_P Hc) G hid _ _ _ _ M)))).
Qed.
Lemma sn_trd t t1 s0 X (u : X ⊑ G) b v k v0 v0' : trd G ((Bf G hid)[s0..]) (tSnd t) (tSnd t1) -> E (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0) b v0 (Rh u s0) v0' ->
  forall Y (y : Y ⊑ X), trd Y (ty (f X (u ∘ w0) b v k) Y y) (tSnd (Rh (y ∘ u) t)) (tSnd (Rh (y ∘ u) t1)).
Proof.
intros R H Y y; rewrite !(SR y u); refine (trd_fn (ty (f X (u ∘ w0) b v k)) X hid Y y _ _ _).
pose proof (trd_Rh _ _ u _ _ _ R) as R'; rewrite Rh_Bf in R'.
exact (trd_conv _ _ _ _ _ R' (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ (cod_cv _ (sg_P Hc) X u _ _ _ _ H)) (Tcv_sym _ _ _ (cod_f _ (sg_P Hc) X u b v k)))).
Qed.
Lemma sg_exp t t1 t' t1' g g' : prd2 t t1 -> prd2 t' t1' -> T P P t1 g t1' g' -> T P P t g t' g'.
Proof.
intros HR HR' H; pose proof H as (T0&A&B&B'&C); pose proof (Qa w0 a f Hc) as Qa.
pose proof (e_l _ _ _ Hc H) as Hl; pose proof (e_r _ _ _ Hc H) as Hr.
assert (M : forall X (u : X ⊑ G), E (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0) (tFst (Rh u t1)) (g1 g X u) (tFst (Rh u t1')) (g1 g' X u)) by (intros X u; exact (proj2 (proj2 (proj2 (A X u X hid))))).
pose proof (prd2_E _ _ _ _ _ HR Hl) as X0; pose proof (prd2_E _ _ _ _ _ HR' Hr) as X0'.
assert (X1 : forall X (u : X ⊑ G), E (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0) (tFst (Rh u t1)) (g1 g X u) (tFst (Rh u t)) (g1 g X u)) by (intros X u; exact (e_sym _ _ _ (Qa X u) (X0 X u))).
assert (X2 : forall X (u : X ⊑ G), E (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0) (tFst (Rh u t')) (g1 g' X u) (tFst (Rh u t1')) (g1 g' X u)) by exact X0'.
split; [|split; [|split; [|split]]].
- exact (tcv_trans _ _ _ _ _ (prd2_cv _ _ _ HR Hl) (tcv_trans _ _ _ _ _ T0 (tcv_sym _ _ _ _ (prd2_cv _ _ _ HR' Hr)))).
- intros X u Y y; destruct (A X u Y y) as (A1&A2&A3&A4); cbv zeta in *; pose proof (Qa Y (y ∘ u)) as q; pose proof (trd_fn (ty a) G w0 Y (y ∘ u) _ _ (proj1 HR)) as S1; pose proof (trd_fn (ty a) G w0 Y (y ∘ u) _ _ (proj1 HR')) as S2.
  split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ q S1 S2 A1)|split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ q S1 S2 A2)|split;
    [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ q S1 S2 A3)|exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ q S1 S2 A4)]]].
- intros X u b Hb; apply (B X u b); exact (e_trans _ _ _ _ (Qa X u) (Qa X u) Hb (X2 X u)).
- intros X u b Hb; apply (B' X u b); exact (e_trans _ _ _ _ (Qa X u) (Qa X u) (X1 X u) Hb).
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; cbv zeta.
  pose proof (e_trans _ _ _ _ (Qa X u) (Qa X u) Hb (X2 X u)) as Nb; pose proof (e_trans _ _ _ _ (Qa X u) (Qa X u) (X1 X u) Hb') as Nb'.
  destruct (C X u b b' Nb Nb' Y y k k1 k' k1' q q1 q' q1') as (C1&C2&C3&C4); cbv zeta in *.
  destruct (G_E4 U_leaf Bf w0 a Ka f (laws _ a) (fun D w b v k => laws _ (f D w b v k)) G hid _ _ _ w0 _ a _ _ f hid Hc _ _ _ _ H X u b b' Nb Nb' Y y k k1 k' k1') as (F1&F2&F3&F4).
  pose proof (e_trans _ _ _ _ (Qa X u) (Qa X u) Nb (e_sym _ _ _ (Qa X u) (M X u))) as Nc.
  pose proof (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ (Qa X u) Nb) as Nb1; pose proof (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ (Qa X u) Nc) as Nc1.
  assert (Nb2 : exists v v', E (rl U_leaf a _ _ a) Y (y ∘ u ∘ w0) (y ∘ u ∘ w0) (Rh y b) v (Rh (y ∘ u) (tFst t1')) v') by (eexists _, _; rewrite <- (Rh_comp _ _ _ y u); exact Nb1).
  assert (Nc2 : exists v v', E (rl U_leaf a _ _ a) Y (y ∘ u ∘ w0) (y ∘ u ∘ w0) (Rh y b) v (Rh (y ∘ u) (tFst t1)) v') by (eexists _, _; rewrite <- (Rh_comp _ _ _ y u); exact Nc1).
  destruct Nb2 as (v2&v2'&Nb2), Nc2 as (v3&v3'&Nc2); destruct HR as (_&R2&_), HR' as (_&R2'&_).
  pose proof (sn_trd _ _ _ X u b (g1 g X u) k _ _ R2 Nc Y y) as S1; pose proof (sn_trd _ _ _ X u b (g1 g X u) k _ _ R2' Nb Y y) as S2.
  pose proof (sn_trd _ _ _ Y (y ∘ u) (Rh y b) (g1 g Y (y ∘ u)) k1 _ _ R2 Nc2 Y hid) as S3; pose proof (sn_trd _ _ _ Y (y ∘ u) (Rh y b) (g1 g Y (y ∘ u)) k1 _ _ R2' Nb2 Y hid) as S4.
  split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1 S1 S2 C1)|split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ F2 S1 S2 C2)|split;
    [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ F3 S3 S4 C3)|exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ F4 S3 S4 C4)]]].
Qed.
End Exp.
Lemma sg_eta G (r : env G) t A1 B1 (Bf : bfam G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g :
  okenv r -> wf (cSg G Bf G0 w0 a f) -> Vd r t (cSg G Bf G0 w0 a f) g ->
  (forall D (w : D ⊑ G) r', sim (rste w r) r' -> prd2 (Bf := rstb w Bf) (w ∘ w0) a f (inst r' (tPair A1 B1 (tFst t) (tSnd t))) (inst r' t)) -> V2 r (tPair A1 B1 (tFst t) (tSnd t)) t (cSg G Bf G0 w0 a f) g.
Proof.
intros Hr Hc [H1 [H2 H3]] HR; set (p := tPair A1 B1 (tFst t) (tSnd t)) in *.
assert (HR0 : prd2 (Bf := Bf) w0 a f (inst r p) (inst r t)).
{ destruct (HR G hid r (fun n => rstE_id _ _ (Hr n))) as (X1&X2&X3); split; [exact X1|split; [exact X2|exact X3]]. }
assert (Hrw : forall D (w : D ⊑ G), prd2 (Bf := rstb w Bf) (w ∘ w0) a f (Rh w (inst r p)) (Rh w (inst r t))).
{ intros D w; destruct HR0 as (X1&X2&X3); split; [exact (trd_fn (ty a) G w0 D w _ _ X1)|split; [|exact (ttm_fn (ty (cSg G Bf G0 w0 a f)) G hid D w _ X3)]].
  pose proof (trd_Rh _ _ w _ _ _ X2) as X2'; rewrite Rh_Bf in X2'; exact X2'. }
assert (Tl : prd2 (Bf := Bf) w0 a f (inst r t) (inst r t)).
{ destruct HR0 as (X1&X2&X3); split; [exact (trd_refl _ _ _ (trd_r _ _ _ _ X1))|split; [exact (trd_refl _ _ _ (trd_r _ _ _ _ X2))|exact (tcv_l _ _ _ _ (proj1 H2))]]. }
assert (S : STB r p (cSg G Bf G0 w0 a f) g).
{ split; [exact (sg_exp w0 a f Hc _ _ _ _ _ _ HR0 HR0 H2)|]; intros D w r' Hs.
  exact (sg_exp (Bf := rstb w Bf) (w ∘ w0) a f (Q_rst _ _ _ _ _ _ w Hc) _ _ _ _ _ _ (Hrw D w) (HR D w r' Hs) (H3 D w r' Hs)). }
assert (K : T (cSg G Bf G0 w0 a f) (cSg G Bf G0 w0 a f) (inst r p) g (inst r t) g) by exact (sg_exp w0 a f Hc _ _ _ _ _ _ HR0 Tl H2).
split; [split; [|exact S]|split; [exact (conj H1 (conj H2 H3))|exact K]]; destruct (VAL_inv _ _ _ _ _ _ H1) as [V1 W2]; constructor; [exact Hc|exact S| |].
- exact (proj1 (Vd_red0 _ _ _ _ _ (rc w0 a) _ Hr (sg_a _ _ _ Hc) (rF _ A1 B1 (tFst t) (tSnd t)) (fun D w r' Hs => eq_ind_r (fun T => trd D T _ _) (proj1 (HR D w r' Hs)) (ty_rc _ _ _ w0 _ a _ w))
    (conj V1 (STB_fst _ _ _ _ _ _ _ _ _ _ _ _ Hc (conj H2 H3))))).
- intros k q; pose proof (sg_k _ _ _ Hc H2) as k0; pose proof (sg_q _ _ _ _ _ _ H2 (sg_A _ _ _ _ _ _ H2)) as q0.
  refine (VAL_sim _ r r _ _ _ _ _ _ _ Hr _ (proj1 (Vd_red0 _ _ _ _ _ (f G w0 (inst r (tFst t)) (g1 g G hid) k0) _ Hr _ (rG _ A1 B1 (tFst t) (tSnd t)) _ (conj (W2 k0 q0) (STB_snd _ _ _ _ _ _ _ _ _ _ _ _ Hc (conj H2 H3) k0 q0))))).
  + exact (sg_B _ _ _ _ _ _ Hc (proj1 S) (e_sym _ _ _ (sg_a _ _ _ Hc) (sg_A _ _ _ _ _ _ K)) (sg_A _ _ _ _ _ _ (proj1 S)) k0 q0 k q).
  + exact (proj1 (sg_B _ _ _ _ _ _ Hc H2 (sg_A _ _ _ _ _ _ H2) (sg_A _ _ _ _ _ _ H2) k0 q0 k0 q0)).
  + intros D w r' Hs; refine (trd_conv _ _ _ _ _ (proj1 (proj2 (HR D w r' Hs))) (Tcv_sym _ _ _ _)).
    pose proof (cod_f _ (sg_P Hc) G hid _ _ k0) as E1; pose proof (Tcv_Rh _ _ w _ _ E1) as E2; rewrite Rh_Bf in E2.
    pose proof (T_rc2 _ _ a G w0 D w _ _ _ (proj2 (STB_fst _ _ _ _ _ _ _ _ _ _ _ _ Hc (conj H2 H3)) D w r' Hs)) as E3.
    refine (Tcv_trans _ _ _ _ (eq_ind _ (fun T => Tcv D T _) E2 _ (fn (ty (f G w0 (inst r (tFst t)) (g1 g G hid) k0)) G hid D w)) _).
    exact (cod_cv _ (sg_P Hc) D w _ _ _ _ E3).
Qed.

(** * Semantic types *)
Lemma ty_atT {Γ sA sB A A' B B'} (eA : ETy Γ sA A A') (eB : ETy (Γ ,, A @ sA) sB B B') G (r r' : env G) (Hr : VE Γ r) b v b' v' : sim r r' ->
  T (cc (tyc eA G r Hr)) (cc (tyc eA G r Hr)) b v b' v' -> Tcv G (upi r B)[b..] (upi r' B')[b'..].
Proof.
intros Hs Hb; pose proof (iWf eA Hr) as Hc; rewrite <- (inst_cons _ _ (Ent b (cc (tyc eA G r Hr)) v)), <- (inst_cons _ _ (Ent b' (cc (tyc eA G r Hr)) v')).
refine (ty_tcv _ _ _ _ eB _ _ _ (VE_cons _ _ _ _ _ _ _ _ _ Hr (proj1 (ty_ok eA _ _ Hr)) (conj Hc (e_trans _ _ _ _ Hc Hc Hb (e_sym _ _ _ Hc Hb)))) _).
apply sim_cons; [exact (conj Hc Hb)|exact Hs].
Qed.
Lemma ty_at {Γ sA sB A A' B B' a a'} (eA : ETy Γ sA A A') (eB : ETy (Γ ,, A @ sA) sB B B') (ea : ETm Γ sA a a' A) G (r r' : env G) : VE Γ r -> sim r r' ->
  Tcv G (upi r B)[(inst r a)..] (upi r' B')[(inst r' a')..].
Proof. intros Hr Hs; exact (ty_atT eA eB _ _ _ Hr _ _ _ _ Hs (V2_T _ _ _ _ _ _ _ _ (iWf eA Hr) Hs (vof_V2 eA Hr ea))). Qed.
Section Sig.
Context {Γ : context} {sA sB : sort} {ca : cfam Γ} {A : term} (HA : LRf Γ sA A ca) (cb : cfam (Γ ,, A @ sA)) (B : term).
Notation fc Hr := (fun D w b v (k : KX b (ca _ _ Hr) w v) => cc (cb D (bnd ca Hr D w b v) (bnd_VE HA Hr w k))).
Definition Sg {G} {r : env G} (Hr : VE Γ r) :=
  cSg G (bdf (upi r B)) G hid (cc (ca G r Hr)) (fun D w b v (k : KX b (ca G r Hr) w v) => cc (cb D (bnd ca Hr D w b v) (bnd_VE HA Hr w k))).
Context (HB : LRf (Γ ,, A @ sA) sB B cb).
Lemma Sg_ok G (r : env G) (Hr : VE Γ r) : wf (Sg Hr) /\ LR set G r (tSig A B) _ (Sg Hr).
Proof.
refine (lrSig_free sA sB G r A B (bdf (upi r B)) G hid _ (cc (ca G r Hr)) _ _ (fun D w b v (k : KX b (ca G r Hr) w v) => cc (cb D (bnd ca Hr D w b v) (bnd_VE HA Hr w k))) (proj1 Hr) (KE_ok _ _ hid _ _ (Q_rst _ _ _ _ _ _ hid (LR_wf _ _ _ _ _ _ (HA _ _ Hr)))) (Pi_coB HA _ _ HB _ _ Hr) _ _).
- exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (HA _ _ Hr) (q_sym _ _ _ (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HA _ _ Hr))))).
- intros D w b v k He; exact (HB _ _ (bnd_VE HA Hr w k)).
Qed.
Lemma Sg_cong {C D} (HC : LRf Γ sA C ca) (HD : LRf (Γ ,, A @ sA) sB D cb) (HAC : forall G (r : env G), VE Γ r -> Tcv G (inst r A) (inst r C))
  (HBD : forall G (r : env G), VE (Γ ,, A @ sA) r -> Tcv G (inst r B) (inst r D)) G (r : env G) (Hr : VE Γ r) :
  LR set G r (tSig A B) _ (Sg Hr) /\ LR set G r (tSig C D) _ (Sg Hr) /\ Tcv G (inst r (tSig A B)) (inst r (tSig C D)).
Proof.
split; [exact (proj2 (Sg_ok _ _ Hr))|split].
- refine (proj2 (lrSig_free sA sB G r C D (bdf (upi r B)) G hid _ (cc (ca G r Hr)) _ _ (fun X w b v (k : KX b (ca G r Hr) w v) => cc (cb X (bnd ca Hr X w b v) (bnd_VE HA Hr w k))) (proj1 Hr) (KE_ok _ _ hid _ _ (Q_rst _ _ _ _ _ _ hid (LR_wf _ _ _ _ _ _ (HA _ _ Hr)))) (Pi_coB HA _ _ HB _ _ Hr) _ _)).
  + exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (HC _ _ Hr) (q_sym _ _ _ (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HC _ _ Hr))))).
  + intros X w b v k He; exact (HD _ _ (bnd_VE HA Hr w k)).
- pose proof (HAC _ _ Hr) as K1; destruct (fresh _ _ _ _ _ _ _ _ Hr (HA _ _ Hr) (Tcv_l _ _ _ K1)) as (KC&r1&V1&_&E1); destruct (fresh _ _ _ _ _ _ _ _ Hr (HA _ _ Hr) (Tcv_sym _ _ _ K1)) as (KC'&r2&V2&_&E2).
  pose proof (HBD _ _ V1) as K2; pose proof (Tcv_r _ _ _ (HBD _ _ V2)) as K3; rewrite !E1 in K2; rewrite E2 in K3; exact (Tcv_sig _ _ _ _ _ K1 K2 K3).
Qed.
End Sig.

(** * Rules *)
Section Rules.
Context {Γ : context} {sA sB : sort} {A A' B B' : term} (eA : ETy Γ sA A A') (eB : ETy (Γ ,, A @ sA) sB B B').
Notation HA := (fun G r H => proj1 (ty_ok eA G r H)).
Notation HB := (fun G r H => proj1 (ty_ok eB G r H)).
Definition ty_sig : ETy Γ set (tSig A B) (tSig A' B').
Proof.
refine {| tyc := fun G r Hr => mkCd (Sg HA (tyc eB) B Hr) |}; intros G r Hr.
exact (Sg_cong HA (tyc eB) _ HB (fun G r H => proj1 (proj2 (ty_ok eA G r H))) (fun G r H => proj1 (proj2 (ty_ok eB G r H)))
  (fun G r H => proj2 (proj2 (ty_ok eA G r H))) (fun G r H => proj2 (proj2 (ty_ok eB G r H))) _ _ Hr).
Defined.

(** ** The codomain at a term *)
Section Arg.
Context {a a' : term} (ea : ETm Γ sA a a' A) {G : con} {r : env G} (Hr : VE Γ r).
Definition sav := arg HA Hr (proj1 (tm_ok ea G r Hr)) (pv0 (tmc ea G r Hr)).
Lemma sav_V2 : V2 r a a' (rc hid (cc (tyc eA G r Hr))) sav.
Proof. exact (arg_V2 HA Hr _ _ _ _ _ (proj1 (tm_ok ea G r Hr)) (proj2 (tm_ok ea G r Hr))). Qed.
Lemma sav_ok : okE (Ex (inst r a) (tyc eA G r Hr) hid sav).
Proof. exact (arg_ok HA Hr _ _ (proj1 sav_V2)). Qed.
Definition scd := tyc eB G (bnd (tyc eA) Hr G hid (inst r a) sav) (bnd_VE HA Hr hid sav_ok).
Lemma scd_LR : LR sB G r B[a..] _ (cc scd). Proof. exact (inst_LR HA HB Hr _ _ (proj1 sav_V2) sav_ok). Qed.
End Arg.
Definition ty_subst {a a'} (ea : ETm Γ sA a a' A) : ETy Γ sB B[a..] B[a'..].
Proof.
refine {| tyc := fun G r Hr => scd ea Hr |}; intros G r Hr; split; [exact (scd_LR ea Hr)|].
destruct (sav_V2 ea Hr) as (V1&V3&V4); pose proof (Q_rst _ _ _ _ _ _ hid (LR_wf _ _ _ _ _ _ (HA _ _ Hr))) as Ha.
assert (k' : okE (Ex (inst r a') (tyc eA G r Hr) hid (sav ea Hr))) by exact (arg_ok HA Hr _ _ V3).
assert (Hs : sim (bnd (tyc eA) Hr G hid (inst r a) (sav ea Hr)) (bnd (tyc eA) Hr G hid (inst r a') (sav ea Hr))) by (apply sim_cons; [exact (conj Ha V4)|exact (sim_rst _ _ hid _ _ (proj1 Hr))]).
assert (L : LR sB G r B[a'..] _ (cc (scd ea Hr))).
{ refine (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (inst_LR HA HB Hr _ _ V3 k') _); apply q_sym; exact (irr_sim _ _ _ _ _ _ _ _ _ Hs (HB _ _ _) (HB _ _ (bnd_VE HA Hr hid k'))). }
split; [exact L|].
rewrite !inst_one; exact (ty_at eA (ty_l eB) ea _ _ _ Hr (proj1 Hr)).
Defined.

(** ** Pairs *)
Section PairR.
Context {a a' b b' : term} (ea : ETm Γ sA a a' A) (eb : ETm Γ sB b b' B[a..]).
Lemma sbv_Q G (r : env G) (Hr : VE Γ r) : Q (pc0 (tmc eb G r Hr)) (cc (scd ea Hr)).
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok eb G r Hr)) _ _ (proj1 Hr) (scd_LR ea Hr)). Qed.
Definition sbv {G} {r : env G} (Hr : VE Γ r) := cst (sbv_Q G r Hr) (pv0 (tmc eb G r Hr)).
Lemma sbv_V2 G (r : env G) (Hr : VE Γ r) : V2 r b b' (cc (scd ea Hr)) (sbv Hr).
Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ (sbv_Q G r Hr) (proj1 Hr) (proj2 (tm_ok eb G r Hr))). Qed.
(* the instances of a pair whose annotations are related to its type *)
Lemma pr_typed {A1 B1 a0 b0} (eA1 : ETy Γ sA A A1) (eB1 : ETy (Γ ,, A @ sA) sB B B1) (ea0 : ETm Γ sA a a0 A) (eb0 : ETm Γ sB b b0 B[a..]) G (r : env G) : VE Γ r ->
  trd G (inst r A) (tFst (inst r (tPair A1 B1 a0 b0))) (inst r a0) /\ trd G (inst r B[a..]) (tSnd (inst r (tPair A1 B1 a0 b0))) (inst r b0) /\ ttm G (inst r (tSig A B)) (inst r (tPair A1 B1 a0 b0)).
Proof.
intros Hr; change (inst r (tPair A1 B1 a0 b0)) with (tPair (inst r A1) (upi r B1) (inst r a0) (inst r b0)); change (inst r (tSig A B)) with (tSig (inst r A) (upi r B)); rewrite inst_one.
pose proof (ty_tcv _ _ _ _ eA1 _ _ _ Hr (proj1 Hr)) as KA.
pose proof (under_ty _ _ _ _ _ _ _ HA eB1 _ _ _ _ Hr (proj1 Hr) (Tcv_l _ _ _ KA)) as KB; pose proof (Tcv_r _ _ _ (under_ty _ _ _ _ _ _ _ HA eB1 _ _ _ _ Hr (proj1 Hr) (Tcv_sym _ _ _ KA))) as KB1.
pose proof (tm_tcv _ _ _ _ _ ea0 _ _ _ Hr (proj1 Hr)) as Ta; pose proof (tm_tcv _ _ _ _ _ eb0 _ _ _ Hr (proj1 Hr)) as Tb; rewrite inst_one in Tb.
pose proof (ty_at eA eB1 ea0 _ _ _ Hr (proj1 Hr)) as C1; pose proof (ttm_conv _ _ _ _ (tcv_r _ _ _ _ Ta) KA) as ta; pose proof (ttm_conv _ _ _ _ (tcv_r _ _ _ _ Tb) C1) as tb.
pose proof (trd_conv _ _ _ _ _ (trd_fstb _ _ _ _ _ (Tcv_r _ _ _ KA) KB1 ta tb) (Tcv_sym _ _ _ KA)) as F; pose proof (iWf eA Hr) as Hc; pose proof (LR_Tcv _ _ _ _ _ _ (proj1 Hr) (HA _ _ Hr)) as K0.
pose proof (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc (trd_refl _ _ _ (ttm_conv _ _ _ _ (tcv_l _ _ _ _ Ta) K0)) (trd_conv _ _ _ _ _ F K0) (V2_T _ _ _ _ _ _ _ _ Hc (proj1 Hr) (vof_V2 eA Hr ea0))) as M.
pose proof (ty_atT eA eB1 _ _ _ Hr _ _ _ _ (proj1 Hr) M) as C2.
split; [exact F|split; [exact (trd_conv _ _ _ _ _ (trd_sndb _ _ _ _ _ (Tcv_r _ _ _ KA) KB1 ta tb (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ C1) C2)) (Tcv_sym _ _ _ C2))|]].
exact (ttm_conv _ _ _ _ (ttm_pair _ _ _ _ _ (Tcv_r _ _ _ KA) KB1 ta tb) (Tcv_sym _ _ _ (Tcv_sig _ _ _ _ _ KA KB KB1))).
Qed.
Lemma pr_HR {A1 B1 a0 b0} (eA1 : ETy Γ sA A A1) (eB1 : ETy (Γ ,, A @ sA) sB B B1) (ea0 : ETm Γ sA a a0 A) (eb0 : ETm Γ sB b b0 B[a..]) G (r : env G) (Hr : VE Γ r) D (w : D ⊑ G) r' : sim (rste w r) r' ->
  trd D (ty (cc (tyc eA G r Hr)) D w) (tFst (inst r' (tPair A1 B1 a0 b0))) (inst r' a0) /\ trd D (ty (cc (scd ea Hr)) D w) (tSnd (inst r' (tPair A1 B1 a0 b0))) (inst r' b0) /\
  ttm D (ty (Sg HA (tyc eB) B Hr) D w) (inst r' (tPair A1 B1 a0 b0)).
Proof.
intros Hs; destruct (pr_typed eA1 eB1 ea0 eb0 D r' (VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) Hs)) as (R1&R2&R3).
split; [exact (trd_conv _ _ _ _ _ R1 (LR_TS _ _ _ _ _ _ (HA _ _ Hr) (proj1 Hr) D w r' Hs))|split].
- exact (trd_conv _ _ _ _ _ R2 (LR_TS _ _ _ _ _ _ (scd_LR ea Hr) (proj1 Hr) D w r' Hs)).
- exact (ttm_conv _ _ _ _ R3 (LR_TS _ _ _ _ _ _ (proj2 (Sg_ok HA (tyc eB) B HB _ _ Hr)) (proj1 Hr) D w r' Hs)).
Qed.
Definition tm_pair {A1 B1 A2 B2} (eA1 : ETy Γ sA A A1) (eB1 : ETy (Γ ,, A @ sA) sB B B1) (eA2 : ETy Γ sA A A2) (eB2 : ETy (Γ ,, A @ sA) sB B B2) : ETm Γ set (tPair A1 B1 a b) (tPair A2 B2 a' b') (tSig A B).
Proof.
refine {| tmc := fun G r Hr => @mkPt _ G _ (Sg HA (tyc eB) B Hr) (pv hid (cc (tyc eA G r Hr)) (fun D w b v (k : KX b (tyc eA G r Hr) w v) => cc (tyc eB D (bnd (tyc eA) Hr D w b v) (bnd_VE HA Hr w k)))
  (inst r a) (sav ea Hr) (sav_ok ea Hr) (sbv Hr) (proj1 (Sg_ok HA (tyc eB) B HB _ _ Hr)) (proj1 (proj2 (proj1 (sav_V2 ea Hr))))) |}; intros G r Hr.
destruct (Sg_ok HA (tyc eB) B HB _ _ Hr) as [Hc HL]; split; [exact HL|].
destruct (sav_V2 ea Hr) as (V1&V2&V3), (sbv_V2 _ _ Hr) as (W1&W2&W3).
pose proof (proj1 (Sg_ok HA (tyc eB) B HB _ _ Hr)) as Hc'; pose proof (proj1 (proj2 V1)) as Hx; pose proof (proj1 (proj2 W1)) as Hy.
split; [|split].
- exact (pair_Vd hid _ _ _ _ _ (inst r b) _ _ _ Hy r (proj1 Hr) _ _ _ _ V1 W1 Hx Hy (pr_HR eA1 eB1 (tm_l ea) (tm_l eb) G r Hr)).
- exact (pair_Vd hid _ _ _ _ _ (inst r b) _ _ _ Hy r (proj1 Hr) _ _ _ _ V2 W2 V3 W3 (pr_HR eA2 eB2 ea eb G r Hr)).
- pose proof (gd_rst hid _ _ _ _ _ (inst r b) _ (proj1 (Sg_ok HA (tyc eB) B HB _ _ Hr)) (proj1 (proj2 (proj1 (sav_V2 ea Hr)))) G hid _ _ Hx Hy) as K; pose proof (gd_rst hid _ _ _ _ _ (inst r b) _ (proj1 (Sg_ok HA (tyc eB) B HB _ _ Hr)) (proj1 (proj2 (proj1 (sav_V2 ea Hr)))) G hid _ _ V3 W3) as K'; repeat rewrite Rh_id in K; repeat rewrite Rh_id in K'.
  pose proof (fun n => rstE_id _ _ (proj1 Hr n)) as Hi; destruct (pr_HR eA1 eB1 (tm_l ea) (tm_l eb) G r Hr G hid r Hi) as (R1&R2&R3), (pr_HR eA2 eB2 ea eb G r Hr G hid r Hi) as (S1&S2&S3).
  exact (pair_E hid _ _ _ _ _ (inst r b) _ _ _ Hy G hid (inst r (tPair A1 B1 a b)) (inst r (tPair A2 B2 a' b')) _ _ _ _ R1 R2 S1 S2 R3 S3 K K').
Defined.
(** ** Computation *)
Definition tm_fstBeta : ETm Γ sA (tFst (tPair A B a b)) a A.
Proof.
refine {| tmc := tmc ea |}; intros G r Hr; destruct (tm_ok ea _ _ Hr) as [H1 H2]; split; [exact H1|].
refine (V2_red _ _ _ _ _ _ _ (proj1 Hr) (LR_wf _ _ _ _ _ _ H1) (rF _ _ _ _ _) (TR_none _ _ _ _ _ _ (fun D w r' Hs => _)) (proj1 H2)).
exact (trd_conv _ _ _ _ _ (proj1 (pr_typed (ty_l eA) (ty_l eB) (tm_l ea) (tm_l eb) D r' (VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) Hs))) (LR_TS _ _ _ _ _ _ H1 (proj1 Hr) D w r' Hs)).
Defined.
Definition tm_sndBeta0 : ETm Γ sB (tSnd (tPair A B a b)) b B[a..].
Proof.
refine {| tmc := tmc eb |}; intros G r Hr; destruct (tm_ok eb _ _ Hr) as [H1 H2]; split; [exact H1|].
refine (V2_red _ _ _ _ _ _ _ (proj1 Hr) (LR_wf _ _ _ _ _ _ H1) (rG _ _ _ _ _) (TR_none _ _ _ _ _ _ (fun D w r' Hs => _)) (proj1 H2)).
exact (trd_conv _ _ _ _ _ (proj1 (proj2 (pr_typed (ty_l eA) (ty_l eB) (tm_l ea) (tm_l eb) D r' (VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) Hs)))) (LR_TS _ _ _ _ _ _ H1 (proj1 Hr) D w r' Hs)).
Defined.
End PairR.

(** ** Projections, and eta *)
Section Proj.
Context {p p' : term} (ep : ETm Γ set p p' (tSig A B)).
Lemma sgv_Q G (r : env G) (Hr : VE Γ r) : Q (pc0 (tmc ep G r Hr)) (Sg HA (tyc eB) B Hr).
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok ep G r Hr)) _ _ (proj1 Hr) (proj2 (Sg_ok HA (tyc eB) B HB _ _ Hr))). Qed.
Definition spv {G} {r : env G} (Hr : VE Γ r) := cst (sgv_Q G r Hr) (pv0 (tmc ep G r Hr)).
Lemma spv_V2 G (r : env G) (Hr : VE Γ r) : V2 r p p' (Sg HA (tyc eB) B Hr) (spv Hr).
Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ (sgv_Q G r Hr) (proj1 Hr) (proj2 (tm_ok ep G r Hr))). Qed.
Lemma fst_V2 G (r : env G) (Hr : VE Γ r) : V2 r (tFst p) (tFst p') (rc hid (cc (tyc eA G r Hr))) (g1 (spv Hr) G hid).
Proof.
pose proof (proj1 (Sg_ok HA (tyc eB) B HB _ _ Hr)) as Hc; destruct (spv_V2 _ _ Hr) as ([V1 V2]&[W1 W2]&K).
split; [exact (conj (proj1 (VAL_inv _ _ _ _ _ _ V1)) (STB_fst _ _ _ _ _ _ _ _ _ _ _ _ Hc V2))|split; [exact (conj (proj1 (VAL_inv _ _ _ _ _ _ W1)) (STB_fst _ _ _ _ _ _ _ _ _ _ _ _ Hc W2))|]].
exact (sg_A _ _ _ _ _ _ K).
Qed.
Definition tm_fst : ETm Γ sA (tFst p) (tFst p') A.
Proof.
refine {| tmc := fun G r Hr => mkPt (rc hid (cc (tyc eA G r Hr))) (g1 (spv Hr) G hid) |}; intros G r Hr; split; [|exact (fst_V2 _ _ Hr)].
exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (HA _ _ Hr) (q_sym _ _ _ (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HA _ _ Hr))))).
Defined.
Lemma fst_ok G (r : env G) (Hr : VE Γ r) : okE (Ex (inst r (tFst p)) (tyc eA G r Hr) hid (g1 (spv Hr) G hid)).
Proof. exact (arg_ok HA Hr _ _ (proj1 (fst_V2 _ _ Hr))). Qed.
Lemma fst_gR G (r : env G) (Hr : VE Γ r) : gR (spv Hr) G hid (inst r (tFst p)).
Proof. pose proof (proj1 (proj2 (proj1 (spv_V2 _ _ Hr)))) as K; exact (sg_q _ _ _ _ _ _ K (sg_A _ _ _ _ _ _ K)). Qed.
Definition tm_snd : ETm Γ sB (tSnd p) (tSnd p') B[(tFst p)..].
Proof.
refine {| tmc := fun G r Hr => @mkPt _ G _ (cc (tyc eB G (bnd (tyc eA) Hr G hid (inst r (tFst p)) (g1 (spv Hr) G hid)) (bnd_VE HA Hr hid (fst_ok _ _ Hr)))) (g2 (spv Hr) G hid (inst r (tFst p)) (fst_ok _ _ Hr) (fst_gR _ _ Hr)) |}; intros G r Hr.
split; [exact (inst_LR HA HB Hr _ _ (proj1 (fst_V2 _ _ Hr)) (fst_ok _ _ Hr))|].
pose proof (proj1 (Sg_ok HA (tyc eB) B HB _ _ Hr)) as Hc; destruct (spv_V2 _ _ Hr) as ([V1 V2]&[W1 W2]&K).
pose proof (sg_A _ _ _ _ _ _ K) as KA; pose proof (sg_A _ _ _ _ _ _ (proj1 V2)) as VA; pose proof (sg_A _ _ _ _ _ _ (proj1 W2)) as WA.
split; [exact (conj (proj2 (VAL_inv _ _ _ _ _ _ V1) _ _) (STB_snd _ _ _ _ _ _ _ _ _ _ _ _ Hc V2 _ _))|split].
- pose proof (sg_k _ _ _ Hc (proj1 W2)) as k0; pose proof (sg_q _ _ _ _ _ _ (proj1 W2) WA) as q0.
  refine (Vd_EQ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) (conj (proj2 (VAL_inv _ _ _ _ _ _ W1) k0 q0) (STB_snd _ _ _ _ _ _ _ _ _ _ _ _ Hc W2 k0 q0)) _).
  exact (sg_B _ _ _ _ _ _ Hc (proj1 W2) WA (e_sym _ _ _ (sg_a _ _ _ Hc) KA) k0 q0 _ _).
- exact (proj2 (sg_B _ _ _ _ _ _ Hc K KA VA _ _ _ _)).
Defined.
Definition tm_sigEta : ETm Γ set (tPair A B (tFst p) (tSnd p)) p (tSig A B).
Proof.
refine {| tmc := fun G r Hr => mkPt (Sg HA (tyc eB) B Hr) (spv Hr) |}; intros G r Hr; destruct (Sg_ok HA (tyc eB) B HB _ _ Hr) as [Hc HL]; split; [exact HL|].
refine (sg_eta _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Hc (proj1 (spv_V2 _ _ Hr)) _); intros D w r' Hs; pose proof (VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) Hs) as Hr'.
destruct (pr_typed (ty_l eA) (ty_l eB) (tm_l tm_fst) (tm_l tm_snd) D r' Hr') as (R1&R2&R3).
split; [exact (trd_conv _ _ _ _ _ R1 (LR_TS _ _ _ _ _ _ (HA _ _ Hr) (proj1 Hr) D w r' Hs))|split; [|exact (ttm_conv _ _ _ _ R3 (LR_TS _ _ _ _ _ _ HL (proj1 Hr) D w r' Hs))]].
rewrite inst_one in R2; refine (trd_conv _ _ _ _ _ R2 _); pose proof (VE_rst _ _ _ _ w Hr) as Hw; pose proof (iWf eA Hw) as Ha.
pose proof (e_r _ _ _ Ha (V2_T _ _ _ _ _ _ _ _ Ha Hs (vof_V2 eA Hw (tm_l tm_fst)))) as M.
pose proof (ty_atT eA (ty_l eB) _ _ _ Hw _ _ _ _ Hs M) as K; rewrite upi_rst in K; exact (Tcv_sym _ _ _ K).
Defined.
End Proj.
End Rules.
End Gt.

Print Assumptions tm_pair. Print Assumptions tm_snd. Print Assumptions tm_sigEta.
