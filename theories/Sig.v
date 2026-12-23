(* Semantic rules: dependent pairs, with surjective pairing. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Import LR Subst Irr Valid Sem Rules Nat.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, sc, bot, bot_dec).

Polymorphic Lemma rv_comp {σ} G V (c : bcode σ G V) D (w : D ⊑ G) X (u : X ⊑ D) Y (y : Y ⊑ X) v :
  rv U_leaf c X (u ∘ w) Y y (rv U_leaf c D w X u v) = rv U_leaf c D w Y (y ∘ u) v.
Proof. destruct c; try reflexivity; apply (Lr_comp U_leaf). Qed.
Polymorphic Lemma rv_hid {σ} G V (c : bcode σ G V) D (w : D ⊑ G) v : rv U_leaf c D w D hid v = v. Proof. destruct c; try reflexivity; apply (Lr_id U_leaf). Qed.
Lemma T_rc2 {σ} G V (c : bcode σ G V) D (w : D ⊑ G) X (u : X ⊑ D) (v : V D w) t t' : T (rc u (rc w c)) (rc u (rc w c)) t (res (rc w c) u v) t' (res (rc w c) u v) ->
  E (rl U_leaf c _ _ c) X (u ∘ w) (u ∘ w) t (rv U_leaf c D w X u v) t' (rv U_leaf c D w X u v).
Proof. destruct c; exact (fun H => H). Qed.
Lemma SC_proj G (r : env G) t : SC r t -> SC r (tFst t) /\ SC r (tSnd t).
Proof. intros H; split; intros D w r' Hs; exact (H D w r' Hs). Qed.
Lemma VAL_red0 G (r : env G) t t' {σ} V (c : bcode σ G V) v : okenv r -> (σ = set -> SC r t) -> red r t None t' -> VAL G r t' _ c v -> VAL G r t _ c v.
Proof. intros Hr HS Hred H; refine (VAL_red_gen _ _ _ _ _ _ _ H Hr r t None id Hr HS _ (sim_REN _ _ _ Hr Hr)); now rewrite rinstId'_term. Qed.

Lemma sc_E {G V} (c : bcode set G V) {D} {w w' : D ⊑ G} {t v t' v'} : Eq (rl U_leaf c _ _ c) D w w' -> E (rl U_leaf c _ _ c) D w w' t v t' v' -> sc D t /\ sc D t'.
Proof. intros H K; destruct (escape' _ _ _ H eq_refl K) as (S1&S2&_); exact (conj S1 S2). Qed.

(** * The value of a pair *)
(* it is built from values of the components; the second one is cast to the codomain at the other representatives of the first *)
Section Pair.
Context {G G0 : context} (w0 : G ⊑ G0) {Va} (a : bcode set G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)).
Notation P := (cSg G G0 w0 a f).
Context (x : term) (v : Va G w0) (k0 : Ka G w0 x v) (y : term) (vy : Vf G w0 x v k0 G hid).
Notation fb := (f G w0 x v k0).
Context (Hc : wf P) (Hx : T (rc w0 a) (rc w0 a) x v x v).
Definition vx X (u : X ⊑ G) : Va X (u ∘ w0) := rv U_leaf a G w0 X u v.
Definition Rp X (u : X ⊑ G) b : Prop := E (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0) (Rh u x) (vx X u) b (vx X u).
Lemma Qa X (u : X ⊑ G) : Eq (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0).
Proof. exact (Eq_rst _ _ _ _ _ _ _ _ _ u (proj1 (proj2 Hc))). Qed.
Lemma Qp X (u : X ⊑ G) b k : Rp X u b -> Eq (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) X u hid.
Proof.
intros Hb; assert (kx : Ka X (u ∘ w0) (Rh u x) (vx X u)).
{ apply (pi_K _ _ _ _ (sg_P Hc)); exact (conj (Q_i a a (Qa X u)) (T_i a a (e_l (Qa X u) Hb))). }
pose proof (pi_fnat _ _ _ _ (sg_P Hc) G hid x v (conj (sg_a _ _ _ Hc) Hx) X u k0 kx) as N.
exact (q_trans N (pi_Q w0 set a f w0 set a f X u _ _ _ _ (sg_P Hc) (T_i a a Hb) kx k)).
Qed.
Definition pv : sgv (fun X (u : X ⊑ G) => Va X (u ∘ w0)) (fun X u b v => Ka X (u ∘ w0) b v) (fun X u b v k => Vf X (u ∘ w0) b v k X hid) :=
  mkG vx Rp (fun X u b k q => up U_leaf fb (laws U_leaf fb) X u X _ (f X (u ∘ w0) b (vx X u) k) hid (Qp X u b k q) (rv U_leaf fb G hid X u vy)).
Context (Hy : T fb fb y vy y vy).
Notation VY u := (rv U_leaf fb G hid _ u vy).
(* all second components are related to the given one *)
Lemma ctr X (u : X ⊑ G) b k (q : Rp X u b) Y (z : Y ⊑ X) s : E (rl U_leaf fb _ _ fb) Y (z ∘ u) (z ∘ u) (Rh (z ∘ u) y) (VY (z ∘ u)) s (VY (z ∘ u)) ->
  Eq (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) Y (z ∘ u) z /\
  E (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) Y (z ∘ u) z s (VY (z ∘ u)) s (rv U_leaf (f X (u ∘ w0) b (vx X u) k) X hid Y z (g2 pv X u b k q)).
Proof.
intros Hs; pose (H0 := Qp X u b k q); pose proof (Eq_rst _ _ _ _ _ _ _ _ _ z H0) as H1; split; [exact H1|].
pose proof (q_l H0) as Hb; assert (Hb0 : wf fb) by exact (pi_Q w0 set a f w0 set a f G hid _ _ _ _ (sg_P Hc) Hx k0 k0).
pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ Hb0 Hy) as M0.
pose proof (l_up (laws U_leaf fb) H0 M0) as M1.
pose proof (E_rst _ _ _ _ _ _ _ _ _ z _ _ _ _ H0 M1) as M2; rewrite Rh_comp in M2.
assert (M3 : E (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) Y (z ∘ u) z (Rh (z ∘ u) y) (VY (z ∘ u)) (Rh (z ∘ u) y) (rv U_leaf (f X (u ∘ w0) b (vx X u) k) X hid Y z (g2 pv X u b k q))).
{ exact (eq_ind _ (fun z0 : Vf G w0 x v k0 Y (z ∘ u) => E (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) Y (z ∘ u) z (Rh (z ∘ u) y) z0 (Rh (z ∘ u) y) (rv U_leaf (f X (u ∘ w0) b (vx X u) k) X hid Y z (g2 pv X u b k q)))
    M2 _ (rv_comp _ _ fb G hid X u Y z vy)). }
exact (l_mix (laws U_leaf fb) H1 M3 Hs).
Qed.
Lemma ctr0 X (u : X ⊑ G) b k (q : Rp X u b) s : E (rl U_leaf fb _ _ fb) X u u (Rh u y) (VY u) s (VY u) ->
  Eq (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) X u hid /\ E (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) X u hid s (VY u) s (g2 pv X u b k q).
Proof.
intros Hs; destruct (ctr X u b k q X hid s Hs) as [H1 H2]; split; [exact H1|].
exact (eq_ind _ (fun z0 : Vf X (u ∘ w0) b (vx X u) k X hid => E (rl U_leaf fb _ _ (f X (u ∘ w0) b (vx X u) k)) X u hid s (VY u) s z0) H2 _ (rv_hid _ _ (f X (u ∘ w0) b (vx X u) k) X hid _)).
Qed.
(* terms which reduce to components related to the given ones *)
Definition gd D (w : D ⊑ G) x1 y1 : Prop := E (rl U_leaf a _ _ a) D (w ∘ w0) (w ∘ w0) (Rh w x) (vx D w) x1 (vx D w) /\ E (rl U_leaf fb _ _ fb) D w w (Rh w y) (VY w) y1 (VY w).
Lemma gd_exp D (w : D ⊑ G) t x1 y1 : sc D t -> [tFst t ⤳* x1] -> [tSnd t ⤳* y1] -> gd D w x1 y1 -> forall X (u : X ⊑ D),
  E (rl U_leaf a _ _ a) X (u ∘ w ∘ w0) (u ∘ w ∘ w0) (Rh (u ∘ w) x) (vx X (u ∘ w)) (tFst (Rh u t)) (vx X (u ∘ w)) /\
  E (rl U_leaf fb _ _ fb) X (u ∘ w) (u ∘ w) (Rh (u ∘ w) y) (VY (u ∘ w)) (tSnd (Rh u t)) (VY (u ∘ w)).
Proof.
intros St R1 R2 [H1 H2] X u; pose proof (sc_Rh _ _ u _ St : sc X (tFst (Rh u t))) as Z1; pose proof (sc_Rh _ _ u _ St : sc X (tSnd (Rh u t))) as Z2; assert (Hb0 : wf fb) by exact (pi_Q w0 set a f w0 set a f G hid _ _ _ _ (sg_P Hc) Hx k0 k0).
pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ (Qa D w) H1) as K1; pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ w Hb0) H2) as K2; rewrite Rh_comp in K1, K2; split.
- refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Qa X (u ∘ w)) (fun _ => conj (proj1 (sc_E _ (Qa X (u ∘ w)) K1)) Z1) _ (Rh_red _ _ u _ _ R1) _); [reflexivity|].
  exact (eq_ind _ (fun z : Va X (u ∘ w ∘ w0) => E (rl U_leaf a _ _ a) X (u ∘ w ∘ w0) (u ∘ w ∘ w0) (Rh (u ∘ w) x) z (Rh u x1) z) K1 _ (rv_comp _ _ a G w0 D w X u v)).
- refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ (u ∘ w) Hb0) (fun _ => conj (proj1 (sc_E _ (Eq_rst _ _ _ _ _ _ _ _ _ (u ∘ w) Hb0) K2)) Z2) _ (Rh_red _ _ u _ _ R2) _); [reflexivity|].
  exact (eq_ind _ (fun z : Vf G w0 x v k0 X (u ∘ w) => E (rl U_leaf fb _ _ fb) X (u ∘ w) (u ∘ w) (Rh (u ∘ w) y) z (Rh u y1) z) K2 _ (rv_comp _ _ fb G hid D w X u vy)).
Qed.
Lemma pair_E D (w : D ⊑ G) t t' x1 y1 x2 y2 : sc D t -> sc D t' -> [tFst t ⤳* x1] -> [tSnd t ⤳* y1] -> [tFst t' ⤳* x2] -> [tSnd t' ⤳* y2] -> gd D w x1 y1 -> gd D w x2 y2 ->
  T (rc w P) (rc w P) t (res P w pv) t' (res P w pv).
Proof.
intros St St' R1 R2 R1' R2' H H'; pose proof (gd_exp _ _ _ _ _ St R1 R2 H) as A; pose proof (gd_exp _ _ _ _ _ St' R1' R2' H') as A'; clear H H'.
assert (Hb0 : wf fb) by exact (pi_Q w0 set a f w0 set a f G hid _ _ _ _ (sg_P Hc) Hx k0 k0).
split; [|split; [|split]].
- intros X u Y z; cbv zeta; destruct (A Y (z ∘ u)) as [M _], (A' Y (z ∘ u)) as [M' _]; pose proof (Qa Y (z ∘ u ∘ w)) as q.
  pose proof (e_trans q q (e_sym q M) M') as N; pose proof (rv_comp _ _ a G w0 X (u ∘ w) Y z v) as e.
  assert (K : forall h h' : Va Y (z ∘ u ∘ w ∘ w0), h = vx Y (z ∘ u ∘ w) -> h' = vx Y (z ∘ u ∘ w) -> E (rl U_leaf a _ _ a) Y (z ∘ u ∘ w ∘ w0) (z ∘ u ∘ w ∘ w0) (tFst (Rh (z ∘ u) t)) h (tFst (Rh (z ∘ u) t')) h') by (intros h h' -> ->; exact N).
  split; [exact (K _ _ e e)|split; [exact (K _ _ e eq_refl)|split; [exact (K _ _ eq_refl e)|exact N]]].
- intros X u b Hb; pose proof (Qa X (u ∘ w)) as q; exact (e_trans q q (proj1 (A' X u)) (e_sym q Hb)).
- intros X u b Hb; pose proof (Qa X (u ∘ w)) as q; exact (e_trans q q (proj1 (A X u)) Hb).
- intros X u b b' _ _ Y z k k1 k' k1' q q1 q' q1'; cbv zeta.
  pose proof (proj2 (A Y (z ∘ u))) as M; pose proof (proj2 (A' Y (z ∘ u))) as M'; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ (z ∘ u ∘ w) Hb0) as qb.
  pose proof (e_trans qb qb (e_sym qb M) M') as N.
  destruct (ctr X (u ∘ w) b k q Y z _ M) as [C1 D1], (ctr X (u ∘ w) b' k' q' Y z _ M') as [C2 D2].
  destruct (ctr0 Y (z ∘ u ∘ w) (Rh z b) k1 q1 _ M) as [C3 D3], (ctr0 Y (z ∘ u ∘ w) (Rh z b') k1' q1' _ M') as [C4 D4].
  split; [exact (e_trans (q_sym C1) C2 (e_sym C1 D1) (e_trans qb C2 N D2))|split;
    [exact (e_trans (q_sym C1) C4 (e_sym C1 D1) (e_trans qb C4 N D4))|split;
    [exact (e_trans (q_sym C3) C2 (e_sym C3 D3) (e_trans qb C2 N D2))|exact (e_trans (q_sym C3) C4 (e_sym C3 D3) (e_trans qb C4 N D4))]]].
Qed.
Lemma gd_sc D (w : D ⊑ G) x1 y1 A1 B1 : gd D w x1 y1 -> sc D (tPair A1 B1 x1 y1).
Proof.
intros [H1 H2]; assert (Hb0 : wf fb) by exact (pi_Q w0 set a f w0 set a f G hid _ _ _ _ (sg_P Hc) Hx k0 k0).
exact (conj eq_refl (conj eq_refl (conj (proj2 (sc_E _ (Qa D w) H1)) (proj2 (sc_E _ (Eq_rst _ _ _ _ _ _ _ _ _ w Hb0) H2))))).
Qed.
Lemma gd_rst D (w : D ⊑ G) x1 y1 : T (rc w0 a) (rc w0 a) x v x1 v -> T fb fb y vy y1 vy -> gd D w (Rh w x1) (Rh w y1).
Proof.
intros H1 H2; assert (Hb0 : wf fb) by exact (pi_Q w0 set a f w0 set a f G hid _ _ _ _ (sg_P Hc) Hx k0 k0).
split; [exact (E_rst _ _ _ _ _ _ _ _ _ w _ _ _ _ (Qa G hid) (T_e a a (w := w0) (w' := w0) H1))|exact (E_rst _ _ _ _ _ _ _ _ _ w _ _ _ _ Hb0 H2)].
Qed.
Section Vd.
Context (r : env G) (Hr : okenv r) (a1 b1 A1 B1 : term) (Ha : Vd r a1 (rc w0 a) v) (Hb : Vd r b1 fb vy).
Context (Ex : T (rc w0 a) (rc w0 a) x v (inst r a1) v) (Ey : T fb fb y vy (inst r b1) vy).
Notation p := (tPair A1 B1 a1 b1).
Lemma gd_env D (w : D ⊑ G) r' : sim (rste w r) r' -> gd D w (inst r' a1) (inst r' b1).
Proof.
intros Hs; destruct (gd_rst D w _ _ Ex Ey) as [M1 M2].
assert (Hb0 : wf fb) by exact (pi_Q w0 set a f w0 set a f G hid _ _ _ _ (sg_P Hc) Hx k0 k0); pose proof (Eq_rst _ _ _ _ _ _ _ _ _ w Hb0) as qb; split.
- refine (e_trans (Qa D w) (Qa D w) M1 (T_rc2 _ _ a G w0 D w v _ _ (proj2 (proj2 Ha) D w r' Hs))).
- exact (e_trans qb qb M2 (T_e fb fb (proj2 (proj2 Hb) D w r' Hs))).
Qed.
Lemma pair_STB : STB r p P pv.
Proof.
split.
- pose proof (gd_rst G hid _ _ Ex Ey) as K; rewrite !Rh_id in K.
  pose proof (gd_sc _ _ _ _ (inst r A1) (subst_term (up_term_term (sub r)) B1) K : sc G (inst r p)) as Z.
  exact (pair_E G hid (inst r p) (inst r p) _ _ _ _ Z Z (redalg_one_step fstPair) (redalg_one_step sndPair) (redalg_one_step fstPair) (redalg_one_step sndPair) K K).
- intros D w r' Hs.
  assert (Z : sc D (Rh w (inst r p))) by (pose proof (gd_rst G hid _ _ Ex Ey) as K; rewrite !Rh_id in K; exact (sc_Rh _ _ w _ (gd_sc _ _ _ _ (inst r A1) (subst_term (up_term_term (sub r)) B1) K))).
  pose proof (gd_sc _ _ _ _ (inst r' A1) (subst_term (up_term_term (sub r')) B1) (gd_env D w r' Hs) : sc D (inst r' p)) as Z'.
  exact (pair_E D w (Rh w (inst r p)) (inst r' p) _ _ _ _ Z Z' (Rh_red _ _ w _ _ (redalg_one_step fstPair)) (Rh_red _ _ w _ _ (redalg_one_step sndPair))
    (redalg_one_step fstPair) (redalg_one_step sndPair) (gd_rst D w _ _ Ex Ey) (gd_env D w r' Hs)).
Qed.
Lemma pair_Vd : Vd r p P pv.
Proof.
split; [|exact pair_STB]; constructor; [exact Hc|exact pair_STB| |].
- refine (VAL_red0 _ _ _ _ _ _ _ Hr (fun _ => proj1 (SC_proj _ _ _ (SC_STB _ _ _ P _ eq_refl Hc pair_STB))) (rF _ _ _ _ _) _).
  exact (eq_ind_r (fun z : Va G w0 => VAL G r a1 _ (rc w0 a) z) (proj1 Ha) (rv_hid _ _ a G w0 v)).
- intros k q; pose proof (gd_rst G hid _ _ Ex Ey) as [_ K]; rewrite !Rh_id in K.
  pose proof (gd_exp G hid (inst r p) _ _ (SC_i _ _ _ Hr (SC_STB _ _ _ P _ eq_refl Hc pair_STB)) (redalg_one_step fstPair) (redalg_one_step sndPair) (gd_env G hid r (fun n => rstE_id _ _ (Hr n))) G hid) as [_ M].
  destruct (ctr0 G hid (inst r (tFst p)) k q _ M) as [C D]; rewrite Rh_id in D.
  refine (VAL_sim G r r (tSnd p) _ fb (rv U_leaf fb G hid G hid vy) _ _ _ Hr (conj C D) _); refine (VAL_red0 _ _ _ _ _ _ _ Hr (fun _ => proj2 (SC_proj _ _ _ (SC_STB _ _ _ P _ eq_refl Hc pair_STB))) (rG _ _ _ _ _) _).
  exact (eq_ind_r (fun z : Vf G w0 x v k0 G hid => VAL G r b1 _ fb z) (proj1 Hb) (rv_hid _ _ fb G hid vy)).
Qed.
End Vd.
End Pair.

(** * Surjective pairing: the relation is closed under expansion of both projections *)
Lemma sg_exp G G0 (w0 : G ⊑ G0) Va (a : bcode set G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) t t1 t' t1' g g' :
  wf (cSg G G0 w0 a f) -> sc G t -> sc G t1 -> sc G t' -> sc G t1' -> [tFst t ⤳* tFst t1] -> [tSnd t ⤳* tSnd t1] -> [tFst t' ⤳* tFst t1'] -> [tSnd t' ⤳* tSnd t1'] ->
  T (cSg G G0 w0 a f) (cSg G G0 w0 a f) t1 g t1' g' -> T (cSg G G0 w0 a f) (cSg G G0 w0 a f) t g t' g'.
Proof.
intros Hc St St1 St' St1'.
assert (Z : forall Y (y : Y ⊑ G) z, sc G z -> sc Y (tFst (Rh y z)) /\ sc Y (tSnd (Rh y z))) by (intros Y y z Hz; exact (conj (sc_Rh _ _ y _ Hz) (sc_Rh _ _ y _ Hz))).
intros R1 R2 R1' R2' H; pose proof H as (A&B&B'&C); pose proof (Qa w0 a f Hc) as Qa.
assert (M : forall X (u : X ⊑ G), E (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0) (tFst (Rh u t1)) (g1 g X u) (tFst (Rh u t1')) (g1 g' X u)) by (intros X u; exact (proj2 (proj2 (proj2 (A X u X hid))))).
assert (X1 : forall X (u : X ⊑ G), E (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0) (tFst (Rh u t1)) (g1 g X u) (tFst (Rh u t)) (g1 g X u)).
{ intros X u; refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Qa X u) (fun _ => conj (proj1 (Z X u _ St1)) (proj1 (Z X u _ St))) _ (Rh_red _ _ u _ _ R1) (e_l (Qa X u) (M X u))); reflexivity. }
assert (X2 : forall X (u : X ⊑ G), E (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0) (tFst (Rh u t')) (g1 g' X u) (tFst (Rh u t1')) (g1 g' X u)).
{ intros X u; refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Qa X u) (fun _ => conj (proj1 (Z X u _ St')) (proj1 (Z X u _ St1'))) (Rh_red _ _ u _ _ R1') _ (e_r (Qa X u) (M X u))); reflexivity. }
split; [|split; [|split]].
- intros X u Y y; destruct (A X u Y y) as (A1&A2&A3&A4); cbv zeta in *; pose proof (Qa Y (y ∘ u)) as q; pose proof (Rh_red _ _ (y ∘ u) _ _ R1) as S1; pose proof (Rh_red _ _ (y ∘ u) _ _ R1') as S2.
  split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q (fun _ => conj (proj1 (Z Y (y ∘ u) _ St)) (proj1 (Z Y (y ∘ u) _ St'))) S1 S2 A1)|split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q (fun _ => conj (proj1 (Z Y (y ∘ u) _ St)) (proj1 (Z Y (y ∘ u) _ St'))) S1 S2 A2)|split;
    [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q (fun _ => conj (proj1 (Z Y (y ∘ u) _ St)) (proj1 (Z Y (y ∘ u) _ St'))) S1 S2 A3)|exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q (fun _ => conj (proj1 (Z Y (y ∘ u) _ St)) (proj1 (Z Y (y ∘ u) _ St'))) S1 S2 A4)]]].
- intros X u b Hb; apply (B X u b); exact (e_trans (Qa X u) (Qa X u) Hb (X2 X u)).
- intros X u b Hb; apply (B' X u b); exact (e_trans (Qa X u) (Qa X u) (X1 X u) Hb).
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; cbv zeta.
  pose proof (e_trans (Qa X u) (Qa X u) Hb (X2 X u)) as Nb; pose proof (e_trans (Qa X u) (Qa X u) (X1 X u) Hb') as Nb'.
  destruct (C X u b b' Nb Nb' Y y k k1 k' k1' q q1 q' q1') as (C1&C2&C3&C4); cbv zeta in *.
  destruct (G_E4 U_leaf w0 a Ka f (laws _ a) (fun D w b v k => laws _ (f D w b v k)) G hid _ _ w0 _ a _ _ f hid Hc _ _ _ _ A X u b b' Nb Nb' Y y k k1 k' k1') as (F1&F2&F3&F4).
  pose proof (Rh_red _ _ (y ∘ u) _ _ R2) as S1; pose proof (Rh_red _ _ (y ∘ u) _ _ R2') as S2.
  split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1 (fun _ => conj (proj2 (Z Y (y ∘ u) _ St)) (proj2 (Z Y (y ∘ u) _ St'))) S1 S2 C1)|split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F2 (fun _ => conj (proj2 (Z Y (y ∘ u) _ St)) (proj2 (Z Y (y ∘ u) _ St'))) S1 S2 C2)|split;
    [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F3 (fun _ => conj (proj2 (Z Y (y ∘ u) _ St)) (proj2 (Z Y (y ∘ u) _ St'))) S1 S2 C3)|exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F4 (fun _ => conj (proj2 (Z Y (y ∘ u) _ St)) (proj2 (Z Y (y ∘ u) _ St'))) S1 S2 C4)]]].
Qed.
Lemma sg_eta G (r : env G) t A1 B1 G0 (w0 : G ⊑ G0) Va (a : bcode set G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g :
  okenv r -> wf (cSg G G0 w0 a f) -> Vd r t (cSg G G0 w0 a f) g -> V2 r (tPair A1 B1 (tFst t) (tSnd t)) t (cSg G G0 w0 a f) g.
Proof.
intros Hr Hc [H1 [H2 H3]]; set (p := tPair A1 B1 (tFst t) (tSnd t)); pose proof (SC_STB _ _ _ (cSg G G0 w0 a f) _ eq_refl Hc (conj H2 H3)) as St.
assert (Sp : SC r p) by (intros D w r' Hs; pose proof (St D w r' Hs) as K; exact (conj eq_refl (conj eq_refl (conj K K)))); pose proof (SC_i _ _ _ Hr St) as St0; pose proof (SC_i _ _ _ Hr Sp) as Sp0.
assert (Ra : forall D (s : env D), [tFst (inst s p) ⤳* tFst (inst s t)]) by (intros; exact (redalg_one_step fstPair)).
assert (Rb : forall D (s : env D), [tSnd (inst s p) ⤳* tSnd (inst s t)]) by (intros; exact (redalg_one_step sndPair)).
assert (S : STB r p (cSg G G0 w0 a f) g).
{ split; [exact (sg_exp _ _ w0 _ a _ _ f _ _ _ _ _ _ Hc Sp0 St0 Sp0 St0 (Ra _ r) (Rb _ r) (Ra _ r) (Rb _ r) H2)|]; intros D w r' Hs.
  exact (sg_exp _ _ (w ∘ w0) _ a _ _ f _ _ _ _ _ _ (Q_rst _ _ _ _ _ _ w Hc) (sc_Rh _ _ w _ Sp0) (sc_Rh _ _ w _ St0) (Sp D w r' Hs) (St D w r' Hs) (Rh_red _ _ w _ _ (Ra _ r)) (Rh_red _ _ w _ _ (Rb _ r)) (Ra _ r') (Rb _ r') (H3 D w r' Hs)). }
assert (K : T (cSg G G0 w0 a f) (cSg G G0 w0 a f) (inst r p) g (inst r t) g) by (refine (sg_exp _ _ w0 _ a _ _ f _ _ _ _ _ _ Hc Sp0 St0 St0 St0 (Ra _ r) (Rb _ r) _ _ H2); reflexivity).
split; [split; [|exact S]|split; [exact (conj H1 (conj H2 H3))|exact K]]; destruct (VAL_inv H1) as [V1 W2]; constructor; [exact Hc|exact S| |].
- exact (VAL_red0 _ _ _ _ _ _ _ Hr (fun _ => proj1 (SC_proj _ _ _ Sp)) (rF _ _ _ _ _) V1).
- intros k q; pose proof (sg_k _ _ _ Hc H2) as k0; pose proof (sg_q _ _ _ _ _ _ H2 (sg_A _ _ _ _ _ _ H2)) as q0.
  refine (VAL_sim _ r r _ _ _ _ _ _ _ Hr _ (VAL_red0 _ _ _ _ _ _ _ Hr (fun _ => proj2 (SC_proj _ _ _ Sp)) (rG _ _ _ _ _) (W2 k0 q0))).
  exact (sg_B _ _ _ _ _ _ Hc (proj1 S) (e_sym (sg_a _ _ _ Hc) (sg_A _ _ _ _ _ _ K)) (sg_A _ _ _ _ _ _ (proj1 S)) k0 q0 k q).
Qed.

(** * Semantic types *)
Section Sig.
Context {Γ : context} {ca : cfam set Γ} {A : term} (HA : LRf Γ set A ca) (cb : cfam set (Γ ,, A @ set)).
Notation fc Hr := (fun D w b v k => cc (cb D (bnd ca Hr D w b v) (bnd_VE HA Hr w k))).
Definition Sg {G} {r : env G} (Hr : VE Γ r) :=
  cSg G G hid (cc (ca G r Hr)) (fun D w b v (k : okE (Ex b (ca G r Hr) w v)) => cc (cb D (bnd ca Hr D w b v) (bnd_VE HA Hr w k))).
Context {B : term} (HB : LRf (Γ ,, A @ set) set B cb).
Lemma Sg_ok G (r : env G) (Hr : VE Γ r) : wf (Sg Hr) /\ LR set G r (tSig A B) _ (Sg Hr).
Proof.
refine (lrSig_free G r A B G hid _ (cc (ca G r Hr)) _ _ (fun D w b v (k : okE (Ex b (ca G r Hr) w v)) => cc (cb D (bnd ca Hr D w b v) (bnd_VE HA Hr w k))) (proj1 Hr) (fun X u b v => iff_refl _) _ _).
- exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (HA _ _ Hr) (q_sym (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HA _ _ Hr))))).
- intros D w b v k He; exact (HB _ _ (bnd_VE HA Hr w k)).
Qed.
End Sig.

(** * Rules *)
Section Rules.
Context {Γ : context} {A A' B B' : term} (eA : ETy Γ set A A') (eB : ETy (Γ ,, A @ set) set B B').
Notation HA := (fun G r H => proj1 (ty_ok eA G r H)).
Notation HB := (fun G r H => proj1 (ty_ok eB G r H)).
Definition ty_sig : ETy Γ set (tSig A B) (tSig A' B').
Proof.
refine {| tyc := fun G r Hr => mkCd (Sg HA (tyc eB) Hr) |}; intros G r Hr.
split; [exact (proj2 (Sg_ok HA (tyc eB) HB _ _ Hr))|split; [|exact (cv_tSig _ _ _ _ _ (ty_cv _ _ _ _ eA _ _ _ Hr (proj1 Hr)) (bnd_cv HA _ _ (ty_cv _ _ _ _ eB) _ _ _ Hr (proj1 Hr)))]].
refine (proj2 (lrSig_free G r A' B' G hid _ (cc (tyc eA G r Hr)) _ _ (fun X w b v (k : okE (Ex b (tyc eA G r Hr) w v)) => cc (tyc eB X (bnd (tyc eA) Hr X w b v) (bnd_VE HA Hr w k))) (proj1 Hr) (fun X u b v => iff_refl _) (dom_LR eA _ _ Hr) _)).
intros X w b v k He; exact (proj1 (proj2 (ty_ok eB _ _ (bnd_VE HA Hr w k)))).
Defined.

(** ** The codomain at a term *)
Section Arg.
Context {a a' : term} (ea : ETm Γ set a a' A) {G : context} {r : env G} (Hr : VE Γ r).
Definition sav := arg HA Hr (proj1 (tm_ok ea G r Hr)) (pv0 (tmc ea G r Hr)).
Lemma sav_V2 : V2 r a a' (rc hid (cc (tyc eA G r Hr))) sav.
Proof. exact (arg_V2 HA Hr _ _ _ _ _ (proj1 (tm_ok ea G r Hr)) (proj2 (tm_ok ea G r Hr))). Qed.
Lemma sav_ok : okE (Ex (inst r a) (tyc eA G r Hr) hid sav).
Proof. exact (arg_ok HA Hr _ _ (proj1 sav_V2)). Qed.
Definition scd := tyc eB G (bnd (tyc eA) Hr G hid (inst r a) sav) (bnd_VE HA Hr hid sav_ok).
Lemma scd_LR : LR set G r B[a..] _ (cc scd). Proof. exact (inst_LR HA Hr HB _ _ (proj1 sav_V2) sav_ok). Qed.
End Arg.
Definition ty_subst {a a'} (ea : ETm Γ set a a' A) : ETy Γ set B[a..] B[a'..].
Proof.
refine {| tyc := fun G r Hr => scd ea Hr |}; intros G r Hr; split; [exact (scd_LR ea Hr)|].
destruct (sav_V2 ea Hr) as (V1&V3&V4); pose proof (Q_rst _ _ _ _ _ _ hid (LR_wf _ _ _ _ _ _ (HA _ _ Hr))) as Ha.
assert (k' : okE (Ex (inst r a') (tyc eA G r Hr) hid (sav ea Hr))) by exact (arg_ok HA Hr _ _ V3).
assert (Hs : sim (bnd (tyc eA) Hr G hid (inst r a) (sav ea Hr)) (bnd (tyc eA) Hr G hid (inst r a') (sav ea Hr))) by (apply sim_cons; [exact (conj Ha V4)|exact (sim_rst _ _ hid _ _ (proj1 Hr))]).
assert (L : LR set G r B[a'..] _ (cc (scd ea Hr))).
{ refine (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (inst_LR HA Hr HB _ _ V3 k') _); apply q_sym; exact (irr_sim _ _ _ _ _ _ _ _ _ Hs (HB _ _ _) (HB _ _ (bnd_VE HA Hr hid k'))). }
split; [exact L|].
assert (e : forall t v, inst r B[t..] = inst (bnd (tyc eA) Hr G hid (inst r t) v) B).
{ intros t v; unfold inst; rewrite substSubst_term; apply ext_term; intros [|n]; [reflexivity|]; symmetry; exact (Rh_id _ _). }
rewrite (e a (sav ea Hr)), (e a' (sav ea Hr)); pose proof (ty_cv _ _ _ _ eB _ _ _ (bnd_VE HA Hr hid (sav_ok ea Hr)) Hs) as K1.
exact (cv_trans _ _ _ K1 (cv_sym _ _ (cv_trans _ _ _ (ty_cv _ _ _ _ eB _ _ _ (bnd_VE HA Hr hid k') (sim_r _ _ _ Hs)) (cv_trans _ _ _ (cv_sym _ _ (ty_cv _ _ _ _ eB _ _ _ (bnd_VE HA Hr hid (sav_ok ea Hr)) Hs)) K1)))).
Defined.

(** ** Pairs *)
Section PairR.
Context {a a' b b' : term} (ea : ETm Γ set a a' A) (eb : ETm Γ set b b' B[a..]).
Lemma sbv_Q G (r : env G) (Hr : VE Γ r) : Q (pc0 (tmc eb G r Hr)) (cc (scd ea Hr)).
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok eb G r Hr)) _ _ (proj1 Hr) (scd_LR ea Hr)). Qed.
Definition sbv {G} {r : env G} (Hr : VE Γ r) := cst (sbv_Q G r Hr) (pv0 (tmc eb G r Hr)).
Lemma sbv_V2 G (r : env G) (Hr : VE Γ r) : V2 r b b' (cc (scd ea Hr)) (sbv Hr).
Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ (sbv_Q G r Hr) (proj1 Hr) (proj2 (tm_ok eb G r Hr))). Qed.
Definition tm_pair A1 B1 A2 B2 : ETm Γ set (tPair A1 B1 a b) (tPair A2 B2 a' b') (tSig A B).
Proof.
refine {| tmc := fun G r Hr => @mkPt set G _ (Sg HA (tyc eB) Hr) (pv hid (cc (tyc eA G r Hr)) (fun D w b v (k : okE (Ex b (tyc eA G r Hr) w v)) => cc (tyc eB D (bnd (tyc eA) Hr D w b v) (bnd_VE HA Hr w k)))
  (inst r a) (sav ea Hr) (sav_ok ea Hr) (sbv Hr) (proj1 (Sg_ok HA (tyc eB) HB _ _ Hr)) (proj1 (proj2 (proj1 (sav_V2 ea Hr))))) |}; intros G r Hr.
destruct (Sg_ok HA (tyc eB) HB _ _ Hr) as [Hc HL]; split; [exact HL|].
destruct (sav_V2 ea Hr) as (V1&V2&V3), (sbv_V2 _ _ Hr) as (W1&W2&W3).
pose proof (proj1 (Sg_ok HA (tyc eB) HB _ _ Hr)) as Hc'; pose proof (proj1 (proj2 V1)) as Hx; pose proof (proj1 (proj2 W1)) as Hy.
split; [|split].
- exact (pair_Vd hid _ _ _ _ _ (inst r b) _ _ _ Hy r (proj1 Hr) _ _ _ _ V1 W1 Hx Hy).
- exact (pair_Vd hid _ _ _ _ _ (inst r b) _ _ _ Hy r (proj1 Hr) _ _ _ _ V2 W2 V3 W3).
- pose proof (gd_rst hid _ _ _ _ _ (inst r b) _ (proj1 (Sg_ok HA (tyc eB) HB _ _ Hr)) (proj1 (proj2 (proj1 (sav_V2 ea Hr)))) G hid _ _ Hx Hy) as K; pose proof (gd_rst hid _ _ _ _ _ (inst r b) _ (proj1 (Sg_ok HA (tyc eB) HB _ _ Hr)) (proj1 (proj2 (proj1 (sav_V2 ea Hr)))) G hid _ _ V3 W3) as K'; rewrite !Rh_id in K, K'.
  exact (pair_E hid _ _ _ _ _ (inst r b) _ _ _ Hy G hid (inst r (tPair A1 B1 a b)) (inst r (tPair A2 B2 a' b')) _ _ _ _
    (gd_sc hid _ _ _ _ _ (inst r b) _ Hc' Hx _ _ _ _ (inst r A1) (subst_term (up_term_term (sub r)) B1) K) (gd_sc hid _ _ _ _ _ (inst r b) _ Hc' Hx _ _ _ _ (inst r A2) (subst_term (up_term_term (sub r)) B2) K') (redalg_one_step fstPair) (redalg_one_step sndPair) (redalg_one_step fstPair) (redalg_one_step sndPair) K K').
Defined.
(** ** Computation *)
Definition tm_fstBeta A1 B1 : ETm Γ set (tFst (tPair A1 B1 a b)) a A.
Proof.
refine {| tmc := tmc ea |}; intros G r Hr; destruct (tm_ok ea _ _ Hr) as [H1 H2]; split; [exact H1|].
exact (V2_red _ _ _ _ _ _ _ (proj1 Hr) (LR_wf _ _ _ _ _ _ H1) (fun _ => proj1 (SC_proj _ _ (tPair A1 B1 a b) (fun D w r' Hs => conj eq_refl (conj eq_refl (conj (tm_SC _ _ _ _ ea _ _ Hr D w r' Hs) (tm_SC _ _ _ _ eb _ _ Hr D w r' Hs)))))) (rF _ _ _ _ _) (proj1 H2)).
Defined.
Definition tm_sndBeta0 A1 B1 : ETm Γ set (tSnd (tPair A1 B1 a b)) b B[a..].
Proof.
refine {| tmc := tmc eb |}; intros G r Hr; destruct (tm_ok eb _ _ Hr) as [H1 H2]; split; [exact H1|].
exact (V2_red _ _ _ _ _ _ _ (proj1 Hr) (LR_wf _ _ _ _ _ _ H1) (fun _ => proj2 (SC_proj _ _ (tPair A1 B1 a b) (fun D w r' Hs => conj eq_refl (conj eq_refl (conj (tm_SC _ _ _ _ ea _ _ Hr D w r' Hs) (tm_SC _ _ _ _ eb _ _ Hr D w r' Hs)))))) (rG _ _ _ _ _) (proj1 H2)).
Defined.
End PairR.

(** ** Projections, and eta *)
Section Proj.
Context {p p' : term} (ep : ETm Γ set p p' (tSig A B)).
Lemma sgv_Q G (r : env G) (Hr : VE Γ r) : Q (pc0 (tmc ep G r Hr)) (Sg HA (tyc eB) Hr).
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok ep G r Hr)) _ _ (proj1 Hr) (proj2 (Sg_ok HA (tyc eB) HB _ _ Hr))). Qed.
Definition spv {G} {r : env G} (Hr : VE Γ r) := cst (sgv_Q G r Hr) (pv0 (tmc ep G r Hr)).
Lemma spv_V2 G (r : env G) (Hr : VE Γ r) : V2 r p p' (Sg HA (tyc eB) Hr) (spv Hr).
Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ (sgv_Q G r Hr) (proj1 Hr) (proj2 (tm_ok ep G r Hr))). Qed.
Lemma fst_V2 G (r : env G) (Hr : VE Γ r) : V2 r (tFst p) (tFst p') (rc hid (cc (tyc eA G r Hr))) (g1 (spv Hr) G hid).
Proof.
pose proof (proj1 (Sg_ok HA (tyc eB) HB _ _ Hr)) as Hc; destruct (spv_V2 _ _ Hr) as ([V1 V2]&[W1 W2]&K).
split; [exact (conj (proj1 (VAL_inv V1)) (STB_fst _ _ _ _ _ _ _ _ _ _ _ Hc V2))|split; [exact (conj (proj1 (VAL_inv W1)) (STB_fst _ _ _ _ _ _ _ _ _ _ _ Hc W2))|]].
exact (sg_A _ _ _ _ _ _ K).
Qed.
Definition tm_fst : ETm Γ set (tFst p) (tFst p') A.
Proof.
refine {| tmc := fun G r Hr => mkPt (rc hid (cc (tyc eA G r Hr))) (g1 (spv Hr) G hid) |}; intros G r Hr; split; [|exact (fst_V2 _ _ Hr)].
exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (HA _ _ Hr) (q_sym (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HA _ _ Hr))))).
Defined.
Lemma fst_ok G (r : env G) (Hr : VE Γ r) : okE (Ex (inst r (tFst p)) (tyc eA G r Hr) hid (g1 (spv Hr) G hid)).
Proof. exact (arg_ok HA Hr _ _ (proj1 (fst_V2 _ _ Hr))). Qed.
Lemma fst_gR G (r : env G) (Hr : VE Γ r) : gR (spv Hr) G hid (inst r (tFst p)).
Proof. pose proof (proj1 (proj2 (proj1 (spv_V2 _ _ Hr)))) as K; exact (sg_q _ _ _ _ _ _ K (sg_A _ _ _ _ _ _ K)). Qed.
Definition tm_snd : ETm Γ set (tSnd p) (tSnd p') B[(tFst p)..].
Proof.
refine {| tmc := fun G r Hr => @mkPt set G _ (cc (tyc eB G (bnd (tyc eA) Hr G hid (inst r (tFst p)) (g1 (spv Hr) G hid)) (bnd_VE HA Hr hid (fst_ok _ _ Hr)))) (g2 (spv Hr) G hid (inst r (tFst p)) (fst_ok _ _ Hr) (fst_gR _ _ Hr)) |}; intros G r Hr.
split; [exact (inst_LR HA Hr HB _ _ (proj1 (fst_V2 _ _ Hr)) (fst_ok _ _ Hr))|].
pose proof (proj1 (Sg_ok HA (tyc eB) HB _ _ Hr)) as Hc; destruct (spv_V2 _ _ Hr) as ([V1 V2]&[W1 W2]&K).
pose proof (sg_A _ _ _ _ _ _ K) as KA; pose proof (sg_A _ _ _ _ _ _ (proj1 V2)) as VA; pose proof (sg_A _ _ _ _ _ _ (proj1 W2)) as WA.
split; [exact (conj (proj2 (VAL_inv V1) _ _) (STB_snd _ _ _ _ _ _ _ _ _ _ _ Hc V2 _ _))|split].
- pose proof (sg_k _ _ _ Hc (proj1 W2)) as k0; pose proof (sg_q _ _ _ _ _ _ (proj1 W2) WA) as q0.
  refine (Vd_EQ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) (conj (proj2 (VAL_inv W1) k0 q0) (STB_snd _ _ _ _ _ _ _ _ _ _ _ Hc W2 k0 q0)) _).
  exact (sg_B _ _ _ _ _ _ Hc (proj1 W2) WA (e_sym (sg_a _ _ _ Hc) KA) k0 q0 _ _).
- exact (proj2 (sg_B _ _ _ _ _ _ Hc K KA VA _ _ _ _)).
Defined.
Definition tm_sigEta A1 B1 : ETm Γ set (tPair A1 B1 (tFst p) (tSnd p)) p (tSig A B).
Proof.
refine {| tmc := fun G r Hr => mkPt (Sg HA (tyc eB) Hr) (spv Hr) |}; intros G r Hr; destruct (Sg_ok HA (tyc eB) HB _ _ Hr) as [Hc HL]; split; [exact HL|].
exact (sg_eta _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Hc (proj1 (spv_V2 _ _ Hr))).
Defined.
End Proj.
End Rules.
