(* Semantic rules: the empty type, at both sorts, and its eliminator into both sorts. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes AccRel LR Subst Irr Valid Sem Rules Nat.
Import Pred (cv, cv_sym, cv_trans).

Definition caE {Γ} : cfam Γ := fun G _ _ => mkCd (cE G).
Lemma HE Γ s : LRf Γ s (tEmpty s) caE. Proof. intros G r Hr; exact (lrEmp s G r _ (cE G) (wfE G)). Qed.
Definition ty_empty Γ s : ETy Γ s (tEmpty s) (tEmpty s).
Proof. refine {| tyc := caE |}; intros G r Hr; split; [exact (HE _ _ _ _ Hr)|split; [exact (HE _ _ _ _ Hr)|apply Pred.cv_dnf; constructor]]. Defined.
(* its elements are the neutral terms *)
Lemma empty_V2 Γ s n n' (e : ETm Γ s n n' (tEmpty s)) G (r : env G) : VE Γ r -> V2 r n n' (cE G) tt.
Proof.
intros Hr; destruct (tm_ok e _ _ Hr) as [H1 H2].
pose proof (V2_cst _ _ _ _ _ _ _ _ _ (proj1 irr _ _ _ _ _ _ H1 _ _ (proj1 Hr) (HE Γ s _ _ Hr)) (proj1 Hr) H2) as K.
assert (U : forall x : unit, V2 r n n' (cE G) x -> V2 r n n' (cE G) tt) by (intros []; exact (fun H => H)); exact (U _ K).
Qed.

Section Elim.
Context {Γ : context} {s s' : sort} {P P' : term} (eP : ETy (Γ ,, tEmpty s @ s) s' P P').
Notation cb := (tyc eP).
Lemma emp_cv G (r r' : env G) n n' : VE Γ r -> sim r r' -> Pred.N0r n n' ->
  cv (tEmptyElim s (subst_term (up_term_term (sub r)) P) n) (tEmptyElim s (subst_term (up_term_term (sub r')) P') n').
Proof.
intros Hr Hs [m m' R R' W W' [K]]; refine (Pred.cv_exp _ _ _ _ (redalg_natEmpty R) (redalg_natEmpty R') _).
set (u := of_wk (Pred.nxt G));
assert (He : okE (@Ent (G ,, tNat @ set) (tRel 0) _ (cE _) tt)) by exact (conj (wfE _) (neutral _ (cE _) (cE _) (wfE _) (Pred.N0_var 0))).
pose proof (bnd_VE (HE Γ s) Hr u He) as Hu; pose proof (VE_sim _ _ _ _ Hr Hs) as Hr'.
destruct (ty_cv _ _ _ _ eP _ _ (bnd caE Hr' _ u (tRel 0) tt) Hu (sim_cons _ _ _ _ _ He (sim_rst _ _ u _ _ Hs))) as [KP].
unfold bnd in KP; rewrite !inst_up in KP by reflexivity; constructor; now apply eqNf_tEmptyElim.
Qed.
Lemma emp_CVS G (r : env G) n : VE Γ r -> ERS r n -> CVS r (tEmptyElim s P n) /\ CVS r (tEmptyElim s P' n).
Proof.
intros Hr Hn; split; intros D w r' Hs; rewrite <- inst_rst; pose proof (VE_rst _ _ _ _ w Hr) as Hw;
  assert (N : Pred.N0r (inst (rste w r) n) (inst r' n)) by (rewrite inst_rst; exact (proj1 (proj2 Hn D w r' Hs))).
- exact (cv_trans _ _ _ (emp_cv _ _ _ _ _ Hw Hs N) (cv_sym _ _ (emp_cv _ _ _ _ _ (VE_sim _ _ _ _ Hw Hs) (sim_r _ _ _ Hs) (Pred.N0_trans _ _ _ (Pred.N0_sym _ _ N) N)))).
- exact (cv_trans _ _ _ (cv_sym _ _ (emp_cv _ _ _ _ _ Hw (proj1 Hw) (Pred.N0_trans _ _ _ N (Pred.N0_sym _ _ N)))) (emp_cv _ _ _ _ _ Hw Hs N)).
Qed.
Lemma HP : LRf (Γ ,, tEmpty s @ s) s' P cb. Proof. intros X x Hx; exact (proj1 (ty_ok eP _ _ Hx)). Qed.
Lemma HP' : LRf (Γ ,, tEmpty s @ s) s' P' cb. Proof. intros X x Hx; exact (proj1 (proj2 (ty_ok eP _ _ Hx))). Qed.
Lemma ea_ok {n n'} (e : ETm Γ s n n' (tEmpty s)) {G} {r : env G} (Hr : VE Γ r) : okE (Ex (inst r n) (caE G r Hr) hid tt).
Proof. exact (conj (wfE G) (proj1 (proj2 (proj1 (empty_V2 _ _ _ _ e _ _ Hr))))). Qed.
Definition empty_elim n n' (e : ETm Γ s n n' (tEmpty s)) : ETm Γ s' (tEmptyElim s P n) (tEmptyElim s P' n') P[n..].
Proof.
refine {| tmc := fun G r Hr => let c := cc (cb G (bnd caE Hr G hid (inst r n) tt) (bnd_VE (HE Γ s) Hr hid (ea_ok e Hr))) in mkPt c (dv0 c) |}; intros G r Hr; cbv zeta.
destruct (empty_V2 _ _ _ _ e _ _ Hr) as (H1&H2&H3); set (k := ea_ok e Hr).
assert (k' : okE (Ex (inst r n') (caE G r Hr) hid tt)) by exact (conj (wfE G) (proj1 (proj2 H2))).
pose proof (inst_LR (HE Γ s) HP Hr n tt H1 k) as L; pose proof (inst_LR (HE Γ s) HP' Hr n' tt H2 k') as L'.
assert (HQ : Q (cc (cb G (bnd caE Hr G hid (inst r n') tt) (bnd_VE (HE Γ s) Hr hid k'))) (cc (cb G (bnd caE Hr G hid (inst r n) tt) (bnd_VE (HE Γ s) Hr hid k)))).
{ refine (irr_sim _ _ _ _ _ _ _ _ _ _ (HP _ _ _) (HP _ _ _)); apply sim_cons; [exact (conj (wfE G) (e_sym _ (cE G) (cE G) (wfE G) H3))|exact (sim_rst _ _ hid _ _ (proj1 Hr))]. }
pose proof (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) L' HQ) as L2; pose proof (LR_wf _ _ _ _ _ _ L) as Hc; split; [exact L|].
destruct (emp_CVS _ _ _ Hr (proj2 H1)) as [C1 _], (emp_CVS _ _ _ Hr (proj2 H2)) as [_ C2].
pose proof (STB_emp _ _ _ _ _ _ _ (proj1 Hr) Hc (proj2 H1) C1) as S1; pose proof (STB_emp _ _ _ _ _ _ _ (proj1 Hr) Hc (proj2 H2) C2) as S2.
split; [split; [|exact S1]|split; [split; [|exact S2]|]].
- apply reflect; [exact (proj1 Hr)|]; exact (neEmp s' _ _ _ _ _ _ _ _ _ _ (proj2 H1) L C1 (EQ_refl _ _ _ _ Hc (proj1 S1))).
- apply reflect; [exact (proj1 Hr)|]; exact (neEmp s' _ _ _ _ _ _ _ _ _ _ (proj2 H2) L2 C2 (EQ_refl _ _ _ _ Hc (proj1 S2))).
- exact (neutral _ _ _ Hc (N0_empty _ _ _ _ _ (proj1 H3) (emp_cv _ _ _ _ _ Hr (proj1 Hr) (proj1 H3)))).
Defined.
End Elim.
