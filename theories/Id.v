(* Semantic rules: equality, reflexivity and its eliminator, whose motive depends on the proof. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes AccRel IdRel LR Subst Irr Valid Sem Rules Nat.
Import Pred (cv, cv_sym, cv_trans).

(** * Variables and weakening *)
Definition tm_var Γ n A s (H : in_ctx Γ n A s) : ETm Γ s (tRel n) (tRel n) A.
Proof.
refine {| tmc := fun G r _ => mkPt (ec (r n)) (ev (r n)) |}; intros G r Hr; split; [exact (VE_var _ _ _ _ H _ _ Hr)|].
destruct (VAL_var _ r n (proj1 Hr)) as [H1 H2]; split; [exact (conj H1 H2)|split; [exact (conj H1 H2)|exact (proj1 H2)]].
Defined.
Lemma LR_shf G (r : env G) A s V (c : bcode G V) : okenv r -> LR s G (fun n => r (S n)) A _ c -> LR s G r (shf A) _ c.
Proof.
intros Hr H; assert (Hx : REN hid shift (fun n => r (S n)) r) by (intros n; exact (rstE_id _ _ (Hr (S n)))).
exact (proj1 renaming _ _ _ _ _ _ H _ hid shift _ _ _ (fun n => Hr (S n)) Hr Hx (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H))).
Qed.
Definition ty_wk {Γ C s' s A B} (e : ETy Γ s A B) : ETy (Γ ,, C @ s') s (shf A) (shf B).
Proof.
refine {| tyc := fun G r Hr => tyc e G _ (VE_tl _ _ _ _ _ Hr) |}; intros G r Hr; destruct (ty_ok e _ _ (VE_tl _ _ _ _ _ Hr)) as (H1&H2&H3).
split; [exact (LR_shf _ _ _ _ _ _ (proj1 Hr) H1)|split; [exact (LR_shf _ _ _ _ _ _ (proj1 Hr) H2)|rewrite !inst_x; exact H3]].
Defined.
Definition tm_wk {Γ C s' s t u A} (e : ETm Γ s t u A) : ETm (Γ ,, C @ s') s (shf t) (shf u) (shf A).
Proof.
refine {| tmc := fun G r Hr => tmc e G _ (VE_tl _ _ _ _ _ Hr) |}; intros G r Hr; destruct (tm_ok e _ _ (VE_tl _ _ _ _ _ Hr)) as (H1&H2).
split; [exact (LR_shf _ _ _ _ _ _ (proj1 Hr) H1)|exact (V2_wk _ r shift _ _ _ _ _ (proj1 Hr) (LR_wf _ _ _ _ _ _ H1) H2)].
Defined.
Definition tm_l {Γ s t u A} (e : ETm Γ s t u A) : ETm Γ s t t A.
Proof. refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2]; split; [exact H1|exact (V2_l _ _ _ _ _ _ _ H2)]. Defined.
Definition tm_r {Γ s t u A} (e : ETm Γ s t u A) : ETm Γ s u u A.
Proof.
refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2]; split; [exact H1|].
exact (V2_l _ _ _ _ _ _ _ (V2_sym _ _ _ _ _ _ _ (LR_wf _ _ _ _ _ _ H1) H2)).
Defined.
Lemma cv_l t u : cv t u -> cv t t. Proof. intros H; exact (cv_trans _ _ _ H (cv_sym _ _ H)). Qed.
Lemma cv_r t u : cv t u -> cv u u. Proof. intros H; exact (cv_trans _ _ _ (cv_sym _ _ H) H). Qed.

(** * Values of terms, at the code of their type *)
Section Vof.
Context {Γ : context} {sA : sort} {A A' : term} (eA : ETy Γ sA A A') {G : context} {r : env G} (Hr : VE Γ r).
Notation a := (cc (tyc eA G r Hr)).
Lemma iLR : LR sA G r A _ a. Proof. exact (proj1 (ty_ok eA G r Hr)). Qed.
Lemma iWf : wf a. Proof. exact (LR_wf _ _ _ _ _ _ iLR). Qed.
Lemma vof_Q {y y'} (ey : ETm Γ sA y y' A) : Q (pc0 (tmc ey G r Hr)) a.
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok ey G r Hr)) _ _ (proj1 Hr) iLR). Qed.
Definition vof {y y'} (ey : ETm Γ sA y y' A) := cst (vof_Q ey) (pv0 (tmc ey G r Hr)).
Lemma vof_V2 {y y'} (ey : ETm Γ sA y y' A) : V2 r y y' a (vof ey).
Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ (vof_Q ey) (proj1 Hr) (proj2 (tm_ok ey G r Hr))). Qed.
(* the relation of equality proofs *)
Definition iB {y y' z z'} (ey : ETm Γ sA y y' A) (ez : ETm Γ sA z z' A) : rel G := IdB a (inst r y) (vof ey) (inst r z) (vof ez).
Lemma iB_cand {y y' z z'} (ey : ETm Γ sA y y' A) (ez : ETm Γ sA z z' A) : cand (iB ey ez).
Proof. exact (id_cand _ _ _ _ _ _ _ iWf). Qed.
Lemma id_ok {y y' z z'} (ey : ETm Γ sA y y' A) (ez : ETm Γ sA z z' A) :
  LR prop G r (tId A y z) _ (cS U_leaf G (iB ey ez)) /\ LR prop G r (tId A' y' z') _ (cS U_leaf G (iB ey ez)) /\ cv (inst r (tId A y z)) (inst r (tId A' y' z')).
Proof.
destruct (ty_ok eA G r Hr) as (_&HA'&[K1]); destruct (vof_V2 ey) as ([Y1 Y2]&[Y1' Y2']&Y3), (vof_V2 ez) as ([Z1 Z2]&[Z1' Z2']&Z3).
split; [|split].
- exact (lrId sA G r A y z _ a (vof ey) (vof ez) _ (cS U_leaf G (iB ey ez)) iLR Y1 Y2 Z1 Z2 (id_Q _ _ _ _ _ _ _ _ _ _ _ _ _ iWf iWf iWf (proj1 Y2) (proj1 Z2))).
- exact (lrId sA G r A' y' z' _ a (vof ey) (vof ez) _ (cS U_leaf G (iB ey ez)) HA' Y1' Y2' Z1' Z2' (id_Q _ _ _ _ _ _ _ _ _ _ _ _ _ iWf iWf iWf (e_sym _ _ _ iWf Y3) (e_sym _ _ _ iWf Z3))).
- destruct (escape _ _ _ iWf Y3) as [K2], (escape _ _ _ iWf Z3) as [K3]; constructor; now apply eqNf_tId.
Qed.
End Vof.
Definition ty_id {Γ sA A A' y y' z z'} (eA : ETy Γ sA A A') (ey : ETm Γ sA y y' A) (ez : ETm Γ sA z z' A) : ETy Γ prop (tId A y z) (tId A' y' z').
Proof. exact {| tyc := fun G r Hr => mkCd (cS U_leaf G (iB eA Hr ey ez)); ty_ok := fun G r Hr => id_ok eA Hr ey ez |}. Defined.

(* in a code without values *)
Lemma cS_ty {so} G (r : env G) t t' B V (c : bcode G V) v C : okenv r -> LR so G r B _ c -> LR so G r B _ (cS U_leaf G C) -> V2 r t t' c v -> V2 r t t' (cS U_leaf G C) tt.
Proof.
intros Hr H1 H2 H; pose proof (V2_cst _ _ _ _ _ _ _ _ _ (proj1 irr _ _ _ _ _ _ H1 _ _ Hr H2) Hr H) as K.
revert K; generalize (cst (proj1 irr _ _ _ _ _ _ H1 _ _ Hr H2) v); intros []; exact (fun K => K).
Qed.

(** * Reflexivity *)
Section Refl.
Context {Γ : context} {sA : sort} {A A' x x' : term} (eA : ETy Γ sA A A') (ex : ETm Γ sA x x' A).
Lemma refl_in G (r : env G) (Hr : VE Γ r) D (w : D ⊑ G) A1 x1 A2 x2 : cv A1 A1 -> cv A2 A2 -> cv x1 x1 -> cv x2 x2 -> iB eA Hr ex ex D w (tRefl A1 x1) (tRefl A2 x2).
Proof.
intros [H1] [H2] [H3] [H4]; right; split; [constructor; now apply eqNf_tRefl|split; [apply isR_refl|split; [apply isR_refl|]]].
exact (T_e _ _ (T_rst _ _ _ _ _ _ w _ _ _ _ (iWf eA Hr) (proj1 (proj2 (proj1 (vof_V2 eA Hr ex)))))).
Qed.
Lemma refl_cv G (r r' : env G) : VE Γ r -> sim r r' -> (cv (inst r A) (inst r A) /\ cv (inst r' A) (inst r' A) /\ cv (inst r' A') (inst r' A')) /\ (cv (inst r x) (inst r x) /\ cv (inst r' x) (inst r' x) /\ cv (inst r' x') (inst r' x')).
Proof.
intros Hr Hs; pose proof (VE_sim _ _ _ _ Hr Hs) as Hr'; pose proof (ty_cv _ _ _ _ eA _ _ _ Hr' (proj1 Hr')) as K; pose proof (tm_cv _ _ _ _ _ ex _ _ _ Hr' (proj1 Hr')) as L.
split; (split; [|split; [exact (cv_l _ _ K) || exact (cv_l _ _ L)|exact (cv_r _ _ K) || exact (cv_r _ _ L)]]).
- exact (cv_l _ _ (ty_cv _ _ _ _ eA _ _ _ Hr (proj1 Hr))).
- exact (cv_l _ _ (tm_cv _ _ _ _ _ ex _ _ _ Hr (proj1 Hr))).
Qed.
End Refl.
Lemma refl_Vd {Γ sA A A' x x'} (eA : ETy Γ sA A A') (ex : ETm Γ sA x x' A) {A1 A2 x1 x2} (eA1 : ETy Γ sA A1 A2) (ex1 : ETm Γ sA x1 x2 A1) G (r : env G) (Hr : VE Γ r) :
  Vd r (tRefl A1 x1) (cS U_leaf G (iB eA Hr ex ex)) tt.
Proof.
destruct (refl_cv eA1 ex1 _ _ _ Hr (proj1 Hr)) as ((K1&_)&(K2&_)); split; [apply vlS|split].
- pose proof (refl_in eA ex _ r Hr _ hid _ _ _ _ K1 K1 K2 K2) as K; exact (conj K K).
- intros D w r' Hs; pose proof (VE_rst _ _ _ _ w Hr) as Hw; destruct (refl_cv eA1 ex1 _ _ _ Hw Hs) as ((L1&L2&_)&(L3&L4&_)); rewrite !inst_rst in L1, L3.
  pose proof (refl_in eA ex _ r Hr _ w _ _ _ _ L1 L2 L3 L4) as K; exact (conj K K).
Qed.
Definition ty_r {Γ s A B} (e : ETy Γ s A B) : ETy Γ s B B.
Proof.
refine {| tyc := tyc e |}; intros G r Hr; destruct (ty_ok e _ _ Hr) as (H1&H2&H3); exact (conj H2 (conj H2 (cv_r _ _ H3))).
Defined.
Definition ty_l {Γ s A B} (e : ETy Γ s A B) : ETy Γ s A A.
Proof. refine {| tyc := tyc e |}; intros G r Hr; destruct (ty_ok e _ _ Hr) as (H1&H2&H3); exact (conj H1 (conj H1 (cv_l _ _ H3))). Defined.
Definition tm_conv {Γ s t u A B} (e : ETm Γ s t u A) (eA : ETy Γ s A B) : ETm Γ s t u B.
Proof.
refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2], (ty_ok eA _ _ Hr) as (K1&K2&_); split; [|exact H2].
exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) K2 (proj1 irr _ _ _ _ _ _ K1 _ _ (proj1 Hr) H1)).
Defined.
Definition tm_refl {Γ sA A A' x x'} (eA : ETy Γ sA A A') (ex : ETm Γ sA x x' A) : ETm Γ prop (tRefl A x) (tRefl A' x') (tId A x x).
Proof.
refine {| tmc := fun G r Hr => @mkPt G _ (cS U_leaf G (iB eA Hr ex ex)) tt |}; intros G r Hr; split; [exact (proj1 (id_ok eA Hr ex ex))|].
destruct (refl_cv eA ex _ _ _ Hr (proj1 Hr)) as ((K1&_&K1')&(K2&_&K2')).
split; [exact (refl_Vd eA ex eA ex _ _ Hr)|split; [exact (refl_Vd eA ex (ty_r eA) (tm_conv (tm_r ex) eA) _ _ Hr)|]].
pose proof (refl_in eA ex _ r Hr _ hid _ _ _ _ K1 K1' K2 K2') as K; exact (conj K K).
Defined.

(** * Elimination *)
(* a valid proof is stably reflexivity, or stably neutral *)
Lemma idB_rep G V (a : bcode G V) x v y v' D (w : D ⊑ G) p p' : IdB a x v y v' D w p p -> isR p -> isR p' -> cv p' p' -> IdB a x v y v' D w p p'.
Proof. intros [H|(H&_&_&HE)] K K' Hc; [destruct (isR_ne _ _ H K)|right; split; [exact (isR_cv _ _ K K' H Hc)|auto]]. Qed.
Lemma idB_isR G V (a : bcode G V) x v y v' D (w : D ⊑ G) p p' : IdB a x v y v' D w p p' -> isR p -> isR p'.
Proof. intros [H|(_&_&H&_)] K; [destruct (isR_ne _ _ H K)|exact H]. Qed.
Lemma idB_isR' G V (a : bcode G V) x v y v' D (w : D ⊑ G) p p' : IdB a x v y v' D w p p' -> isR p' -> isR p.
Proof. intros [H|(_&H&_)] K; [destruct (isR_ne _ _ (Pred.N0_sym _ _ H) K)|exact H]. Qed.
Lemma idB_N0 G V (a : bcode G V) x v y v' D (w : D ⊑ G) p p' : IdB a x v y v' D w p p' -> ~ isR p -> Pred.N0r p p'.
Proof. intros [H|(_&H&_)] K; [exact H|destruct (K H)]. Qed.
Lemma idB_wn G V (a : bcode G V) x v y v' D (w : D ⊑ G) p p' : IdB a x v y v' D w p p' -> wn p.
Proof. intros [H|(_&H&_)]; [exact (wn_ne _ _ H)|exact (isR_wn _ H)]. Qed.
Lemma idB_RFS G (r : env G) V (a : bcode G V) x v y v' p : Vd r p (cS U_leaf G (IdB a x v y v')) tt -> isR (inst r p) -> RFS r p.
Proof. intros [_ [H1 H2]] K; split; [exact K|]; intros D w r' Hs; exact (idB_isR _ _ _ _ _ _ _ _ _ _ _ (proj1 (H2 D w r' Hs)) (isR_ren _ _ w _ K)). Qed.
Lemma idB_ERS G (r : env G) V (a : bcode G V) x v y v' p : Vd r p (cS U_leaf G (IdB a x v y v')) tt -> ~ isR (inst r p) -> ERS r p.
Proof.
intros [_ [H1 H2]] K; pose proof (idB_N0 _ _ _ _ _ _ _ _ _ _ _ (proj1 H1) K) as N; split; [exact (conj N N)|]; intros D w r' Hs.
assert (Kw : ~ isR (Rh w (inst r p))) by exact (isR_ne _ _ (c_mono _ (N0_cand G) _ hid _ w _ _ N)).
pose proof (idB_N0 _ _ _ _ _ _ _ _ _ _ _ (proj1 (H2 D w r' Hs)) Kw) as L; exact (conj L L).
Qed.

Lemma inst_up2 G (r : env G) e e' B : et e = tRel 0 -> et e' = tRel 0 ->
  inst (cons e' (rste (of_wk (Pred.nxt (G ,, tNat @ set))) (cons e (rste (of_wk (Pred.nxt G)) r)))) B = subst_term (up_term_term (up_term_term (sub r))) B.
Proof.
intros H H'; rewrite inst_up by exact H'; apply ext_term; intros [|[|n]]; [reflexivity| |].
- change (shf (et e) = tRel 1); now rewrite H.
- change (shf (Rh (of_wk (Pred.nxt G)) (et (r n))) = shf (shf (et (r n)))); now rewrite Rh_nxt.
Qed.
Section Elim.
Context {Γ : context} {sA s : sort} {A A' x x' : term} (eA : ETy Γ sA A A') (ex : ETm Γ sA x x' A).
Notation HA := (fun G r H => proj1 (ty_ok eA G r H)).
(* the type of proofs in the context of the motive *)
Notation I := (tId (shf A) (shf x) (tRel 0)).
Definition ev0 : ETm (Γ ,, A @ sA) sA (tRel 0) (tRel 0) (shf A) := tm_var _ 0 _ _ (in_here Γ A sA).
Definition eI : ETy (Γ ,, A @ sA) prop I (tId (shf A') (shf x') (tRel 0)) := ty_id (ty_wk eA) (tm_wk ex) ev0.
Notation HI := (fun G r H => proj1 (ty_ok eI G r H)).
Context {P P' : term} (eP : ETy (Γ ,, A @ sA ,, I @ prop) s P P').
Lemma HP1 : LRf (Γ ,, A @ sA ,, I @ prop) s P (tyc eP). Proof. intros X z Hz; exact (proj1 (ty_ok eP _ _ Hz)). Qed.
Lemma HP2 : LRf (Γ ,, A @ sA ,, I @ prop) s P' (tyc eP). Proof. intros X z Hz; exact (proj1 (proj2 (ty_ok eP _ _ Hz))). Qed.

(** ** Convertibility of eliminations of neutral proofs *)
Definition elI {G} (r : env G) A x P hr y n := tIdElim (inst r A) (inst r x) (subst_term (up_term_term (up_term_term (sub r))) P) (inst r hr) (inst r y) n.
Lemma id_cv {y y' hr hr' B} (ey : ETm Γ sA y y' A) (eh : ETm Γ s hr hr' B) G (r r' : env G) n n' : VE Γ r -> sim r r' -> Pred.N0r n n' ->
  cv (elI r A x P hr y n) (elI r' A' x' P' hr' y' n').
Proof.
intros Hr Hs [m m' R R' W W' [K]]; refine (Pred.cv_exp _ _ _ _ (redalg_idElim R) (redalg_idElim R') _).
destruct (ty_cv _ _ _ _ eA _ _ _ Hr Hs) as [K1], (tm_cv _ _ _ _ _ ex _ _ _ Hr Hs) as [K2], (tm_cv _ _ _ _ _ ey _ _ _ Hr Hs) as [K3], (tm_cv _ _ _ _ _ eh _ _ _ Hr Hs) as [K4].
set (u := of_wk (Pred.nxt G)); set (c := cc (tyc eA G r Hr)); assert (Hc : wf (rc u c)) by exact (Q_rst _ _ _ _ _ _ u (iWf eA Hr)).
assert (He : okE (Ex (tRel 0) (tyc eA G r Hr) u (dv0 (rc u c)))) by exact (conj Hc (neutral _ _ _ Hc (Pred.N0_var 0))).
pose proof (bnd_VE HA Hr u He) as H1; pose proof (sim_cons _ _ _ _ _ He (sim_rst _ _ u _ _ Hs)) as S1.
set (u2 := of_wk (Pred.nxt (G ,, tNat @ set))); pose proof (Q_rst _ _ _ _ _ _ u2 (LR_wf _ _ _ _ _ _ (HI _ _ H1))) as HcI.
assert (He2 : okE (Ex (tRel 0) (tyc eI _ _ H1) u2 tt)) by exact (conj HcI (neutral _ _ _ HcI (Pred.N0_var 0))).
destruct (ty_cv _ _ _ _ eP _ _ _ (bnd_VE HI H1 u2 He2) (sim_cons _ _ _ _ _ He2 (sim_rst _ _ u2 _ _ S1))) as [KP].
unfold bnd in KP; unfold u, u2 in KP; rewrite !inst_up2 in KP by reflexivity; constructor; now apply eqNf_tIdElim.
Qed.
Lemma id_CVS {y y' hr hr' B} (ey : ETm Γ sA y y' A) (eh : ETm Γ s hr hr' B) G (r : env G) n : VE Γ r -> ERS r n -> CVS r (tIdElim A x P hr y n) /\ CVS r (tIdElim A' x' P' hr' y' n).
Proof.
intros Hr Hn; split; intros D w r' Hs; rewrite <- inst_rst; pose proof (VE_rst _ _ _ _ w Hr) as Hw;
  assert (N : Pred.N0r (inst (rste w r) n) (inst r' n)) by (rewrite inst_rst; exact (proj1 (proj2 Hn D w r' Hs))).
- exact (cv_trans _ _ _ (id_cv ey eh _ _ _ _ _ Hw Hs N) (cv_sym _ _ (id_cv ey eh _ _ _ _ _ (VE_sim _ _ _ _ Hw Hs) (sim_r _ _ _ Hs) (Pred.N0_trans _ _ _ (Pred.N0_sym _ _ N) N)))).
- exact (cv_trans _ _ _ (cv_sym _ _ (id_cv ey eh _ _ _ _ _ Hw (proj1 Hw) (Pred.N0_trans _ _ _ N (Pred.N0_sym _ _ N)))) (id_cv ey eh _ _ _ _ _ Hw Hs N)).
Qed.

Section Env.
Context {G : context} {r : env G} (Hr : VE Γ r).
Notation a := (cc (tyc eA G r Hr)).
Definition ok1 b v := okE (Ex b (tyc eA G r Hr) hid v).
Definition E1 {b v} (k : ok1 b v) : VE (Γ ,, A @ sA) (bnd (tyc eA) Hr G hid b v) := bnd_VE HA Hr hid k.
Definition ok2' {b v} (k : ok1 b v) q := okE (Ex q (tyc eI G _ (E1 k)) hid tt).
Definition r2 {b v} (k : ok1 b v) q : env G := bnd (tyc eI) (E1 k) G hid q tt.
Definition E2 {b v} (k : ok1 b v) {q} (l : ok2' k q) : VE (Γ ,, A @ sA ,, I @ prop) (r2 k q) := bnd_VE HI (E1 k) hid l.
(* the code of the motive, at an element and a proof *)
Definition cM {b v} (k : ok1 b v) {q} (l : ok2' k q) := cc (tyc eP G _ (E2 k l)).
Lemma tyI y vy (Vy : Vd r y (rc hid a) vy) (k : ok1 (inst r y) vy) : LR prop G r (tId A x y) _ (cc (tyc eI G _ (E1 k))).
Proof.
pose proof (inst_LR HA HI Hr y vy Vy k) as H.
assert (E : I[y..] = tId A x y) by (cbn; now rewrite !Pred.shf_one).
exact (eq_ind _ (fun t => LR prop G r t _ _) H _ E).
Qed.
(* the substitution of both variables *)
Lemma P_LR P0 y e vy (Vy : Vd r y (rc hid a) vy) (k : ok1 (inst r y) vy) (Ve : Vd r e (rc hid (cc (tyc eI G _ (E1 k)))) tt) (l : ok2' k (inst r e)) :
  LRf (Γ ,, A @ sA ,, I @ prop) s P0 (tyc eP) -> LR s G r P0[e .: y..] _ (cM k l).
Proof.
intros HP; refine (proj1 substitution_all _ _ _ _ _ _ (HP _ _ (E2 k l)) (e .: y..) r (proj1 (E2 k l)) (proj1 Hr) _).
intros [|[|n]].
- split; [reflexivity|right; split; [exact (HS_wf _ _ _ (proj1 l))|exact Ve]].
- split; [symmetry; apply Rh_id|]; right.
  pose proof (Q_hid _ _ _ (proj1 k)) as K.
  pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Vy (EQ_sym _ _ _ _ _ _ _ (EQ_hid _ _ _ _ (proj1 k) (proj1 (proj2 Vy))))) as [V1 V2].
  split; [exact (HS_wf _ _ _ (q_l _ _ _ K))|split; [exact V1|exact V2]].
- split; [exact (eq_trans (eq_sym (Rh_id _ _)) (f_equal (Rh hid) (eq_sym (Rh_id _ _))))|left; exists n; split; [reflexivity|]].
  exact (eqE_trans _ _ _ _ (rstE_id _ _ (eqE_rst _ _ hid _ _ (proj1 Hr n))) (rstE_id _ _ (proj1 Hr n))).
Qed.
(* related arguments give equivalent codes *)
Lemma r2_sim {b v b' v'} (k : ok1 b v) (k' : ok1 b' v') q q' (l : ok2' k q) (l' : ok2' k' q') : T (rc hid a) (rc hid a) b v b' v' ->
  T (rc hid (cc (tyc eI G _ (E1 k)))) (rc hid (cc (tyc eI G _ (E1 k)))) q tt q' tt -> sim (r2 k q) (r2 k' q').
Proof.
intros Hb Hq; assert (H1 : sim (bnd (tyc eA) Hr G hid b v) (bnd (tyc eA) Hr G hid b' v')) by (apply sim_cons; [exact (conj (proj1 k) Hb)|exact (sim_rst _ _ hid _ _ (proj1 Hr))]).
pose proof (irr_sim _ _ _ _ _ _ _ _ _ H1 (HI _ _ (E1 k)) (HI _ _ (E1 k'))) as HQ; pose proof (Q_rst _ _ _ _ _ _ hid HQ) as HQ'.
apply sim_cons; [split; [exact HQ'|exact (conj (proj1 Hq) (proj1 (proj2 (proj2 HQ') G hid q q') (proj1 Hq)))]|exact (sim_rst _ _ hid _ _ H1)].
Qed.
Lemma cM_Q {b v b' v'} (k : ok1 b v) (k' : ok1 b' v') q q' (l : ok2' k q) (l' : ok2' k' q') : T (rc hid a) (rc hid a) b v b' v' ->
  T (rc hid (cc (tyc eI G _ (E1 k)))) (rc hid (cc (tyc eI G _ (E1 k)))) q tt q' tt -> Q (cM k l) (cM k' l').
Proof. intros Hb Hq; exact (irr_sim _ _ _ _ _ _ _ _ _ (r2_sim k k' _ _ l l' Hb Hq) (HP1 _ _ (E2 k l)) (HP1 _ _ (E2 k' l'))). Qed.
(* the arguments of the eliminator, in that environment *)
Section Args.
Context {y y' e e' : term} (ey : ETm Γ sA y y' A) (ee : ETm Γ prop e e' (tId A x y)).
Notation vy := (vof eA Hr ey).
Lemma yV2 : V2 r y y' (rc hid a) vy. Proof. exact (V2_rhid _ _ _ _ _ _ _ (proj1 Hr) (iWf eA Hr) (vof_V2 eA Hr ey)). Qed.
Lemma ky : ok1 (inst r y) vy. Proof. exact (arg_ok HA Hr _ _ (proj1 yV2)). Qed.
Lemma eV2 (k : ok1 (inst r y) vy) : V2 r e e' (rc hid (cc (tyc eI G _ (E1 k)))) tt.
Proof.
pose proof (tyI y vy (proj1 yV2) k) as H; pose proof (LR_wf _ _ _ _ _ _ H) as Hc.
exact (V2_rhid _ _ _ _ _ _ _ (proj1 Hr) Hc (cS_ty _ _ _ _ _ _ _ _ _ (proj1 Hr) (proj1 (tm_ok ee G r Hr)) H (proj2 (tm_ok ee G r Hr)))).
Qed.
Lemma ke (k : ok1 (inst r y) vy) : ok2' k (inst r e).
Proof. exact (conj (Q_rst _ _ _ _ _ _ hid (LR_wf _ _ _ _ _ _ (HI _ _ (E1 k)))) (proj1 (proj2 (proj1 (eV2 k))))). Qed.
(* the relation of proofs, at the type of [ee] *)
Lemma eT : V2 r e e' (cS U_leaf G (iB eA Hr ex ey)) tt.
Proof. exact (cS_ty _ _ _ _ _ _ _ _ _ (proj1 Hr) (proj1 (tm_ok ee G r Hr)) (proj1 (id_ok eA Hr ex ey)) (proj2 (tm_ok ee G r Hr))). Qed.
End Args.
Section Value.
Context {y y' e e' hr hr' : term} (ey : ETm Γ sA y y' A) (ee : ETm Γ prop e e' (tId A x y)) (eh : ETm Γ s hr hr' P[(tRefl A x) .: x..]).
Notation vy := (vof eA Hr ey).
(* the codes of the motive, for the branch and for the elimination *)
Notation er := (tm_refl eA ex).
Definition cR := cM (ky ex) (ke ex er (ky ex)).
Definition cJ := cM (ky ey) (ke ey ee (ky ey)).
Lemma J_LR : LR s G r P[e .: y..] _ cJ.
Proof. exact (P_LR P y e _ (proj1 (yV2 ey)) (ky ey) (proj1 (eV2 ey ee (ky ey))) _ HP1). Qed.
Lemma vh_Q : Q (pc0 (tmc eh G r Hr)) cR.
Proof.
refine (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok eh G r Hr)) _ _ (proj1 Hr) _).
exact (P_LR P x (tRefl A x) _ (proj1 (yV2 ex)) (ky ex) (proj1 (eV2 ex er (ky ex))) _ HP1).
Qed.
Lemma e_T : iB eA Hr ex ey G hid (inst r e) (inst r e). Proof. exact (proj1 (proj1 (proj2 (proj1 (eT ey ee))))). Qed.
(* if the proof is reflexivity, both codes are equivalent *)
Lemma J_Q : isR (inst r e) -> Q cR cJ.
Proof.
intros K; apply cM_Q.
- destruct e_T as [N|(_&_&_&HE)]; [destruct (isR_ne _ _ N K)|].
  pose proof (T_i a a HE) as H; pose proof (res_id _ _ a (vof eA Hr ex)) as q; pose proof (res_id _ _ a vy) as q'; unfold res in q, q'; rewrite !Rh_id, q, q' in H; exact H.
- pose proof (proj1 (proj1 (proj2 (proj1 (eV2 ex er (ky ex)))))) as H.
  pose proof (idB_rep _ _ _ _ _ _ _ _ _ _ _ H (isR_refl _ _) K (c_esc _ (iB_cand eA Hr ex ey) _ _ _ _ e_T)) as L; exact (conj L L).
Qed.
Definition Jv := match isR_dec (inst r e) (idB_wn _ _ _ _ _ _ _ _ _ _ _ e_T) with
  | left K => cst (J_Q K) (cst vh_Q (pv0 (tmc eh G r Hr))) | right _ => dv0 cJ end.
Lemma J_LR' : LR s G r P'[e' .: y'..] _ cJ.
Proof.
pose (ey' := tm_r ey); pose (ee' := tm_conv (tm_r ee) (ty_id (ty_l eA) (tm_l ex) ey)).
pose proof (P_LR P' y' e' _ (proj1 (yV2 ey')) (ky ey') (proj1 (eV2 ey' ee' (ky ey'))) (ke ey' ee' (ky ey')) HP2) as H.
refine (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) H (q_sym _ _ _ (cM_Q _ _ _ _ _ _ _ (proj2 (proj2 (eV2 ey ee (ky ey))))))).
pose proof (Q_rst _ _ _ _ _ _ hid (iWf eA Hr)) as Hc; destruct (yV2 ey) as (_&Y2&Y3).
exact (e_trans _ _ _ _ Hc Hc Y3 (Vd_rel _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Hc Y2 (proj1 (yV2 ey')))).
Qed.
Lemma J_V2 : V2 r (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e') cJ Jv.
Proof.
pose proof J_LR as L; pose proof J_LR' as L'; pose proof (LR_wf _ _ _ _ _ _ L) as Hc; destruct (eT ey ee) as (V1&V1'&V3).
unfold Jv; destruct (isR_dec _ _) as [K|K].
- pose proof (idB_isR _ _ _ _ _ _ _ _ _ _ _ (proj1 V3) K) as K'.
  refine (V2_red2 _ _ _ _ None None _ _ _ _ _ (proj1 Hr) Hc (proj1 Hr) (rR _ _ _ _ _ _ _ (idB_RFS _ _ _ _ _ _ _ _ _ V1 K)) (rR _ _ _ _ _ _ _ (idB_RFS _ _ _ _ _ _ _ _ _ V1' K')) _).
  exact (V2_cst _ _ _ _ _ _ _ _ _ (J_Q K) (proj1 Hr) (V2_cst _ _ _ _ _ _ _ _ _ vh_Q (proj1 Hr) (proj2 (tm_ok eh G r Hr)))).
- assert (K' : ~ isR (inst r e')) by (intros q; exact (K (idB_isR' _ _ _ _ _ _ _ _ _ _ _ (proj1 V3) q))).
  pose proof (idB_ERS _ _ _ _ _ _ _ _ _ V1 K) as N; pose proof (idB_ERS _ _ _ _ _ _ _ _ _ V1' K') as N'.
  destruct (id_CVS ey eh _ _ _ Hr N) as [C1 _], (id_CVS ey eh _ _ _ Hr N') as [_ C2].
  pose proof (STB_id _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Hc N C1) as S1; pose proof (STB_id _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Hc N' C2) as S2.
  split; [split; [|exact S1]|split; [split; [|exact S2]|]].
  + apply reflect; [exact (proj1 Hr)|]; exact (neId s _ _ _ _ _ _ _ _ _ _ _ _ _ N L C1 (EQ_refl _ _ _ _ Hc (proj1 S1))).
  + apply reflect; [exact (proj1 Hr)|]; exact (neId s _ _ _ _ _ _ _ _ _ _ _ _ _ N' L' C2 (EQ_refl _ _ _ _ Hc (proj1 S2))).
  + exact (neutral _ _ _ Hc (N0_id _ _ _ _ _ _ _ _ _ _ _ _ (idB_N0 _ _ _ _ _ _ _ _ _ _ _ (proj1 V3) K) (id_cv ey eh _ _ _ _ _ Hr (proj1 Hr) (idB_N0 _ _ _ _ _ _ _ _ _ _ _ (proj1 V3) K)))).
Qed.
End Value.
End Env.
Definition tm_idElim {y y' e e' hr hr'} (eh : ETm Γ s hr hr' P[(tRefl A x) .: x..]) (ey : ETm Γ sA y y' A) (ee : ETm Γ prop e e' (tId A x y)) :
  ETm Γ s (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e') P[e .: y..].
Proof. exact {| tmc := fun G r Hr => mkPt (cJ Hr ey ee) (Jv Hr ey ee eh); tm_ok := fun G r Hr => conj (J_LR Hr ey ee) (J_V2 Hr ey ee eh) |}. Defined.
End Elim.
(* the computation rule: the value is that of the branch *)
Definition tm_idBeta {Γ s A1 A x1 x P y hr B} (eh : ETm Γ s hr hr B) : ETm Γ s (tIdElim A1 x1 P hr y (tRefl A x)) hr B.
Proof.
refine {| tmc := tmc eh |}; intros G r Hr; destruct (tm_ok eh _ _ Hr) as [H1 H2]; split; [exact H1|].
refine (V2_red _ _ _ _ _ _ _ (proj1 Hr) (LR_wf _ _ _ _ _ _ H1) (rR _ _ _ _ _ _ _ _) (proj1 H2)).
split; [|intros D w r' _]; apply isR_refl.
Defined.
