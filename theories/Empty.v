(* Semantic rules: the empty type, at both sorts, and its eliminator into both sorts. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Import LR Subst Irr Valid Sem Rules Nat.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, sc, bot, bot_dec).

Definition caE {Γ} s : cfam s Γ := fun G _ _ => mkCd (cE0 s G).
Lemma HE Γ s : LRf Γ s (tEmpty s) (caE s). Proof. intros G r Hr; exact (lrEmp s G r _ (cE0 s G) (wfE s G)). Qed.
Definition ty_empty Γ s : ETy Γ s (tEmpty s) (tEmpty s).
Proof. refine {| tyc := caE s |}; intros G r Hr; split; [exact (HE _ _ _ _ Hr)|split; [exact (HE _ _ _ _ Hr)|apply Basics.cv_dnf; [exact I|constructor]]]. Defined.
(* its elements are the neutral terms *)
Lemma empty_V2 Γ s n n' (e : ETm Γ s n n' (tEmpty s)) G (r : env G) : VE Γ r -> V2 r n n' (cE0 s G) tt.
Proof.
intros Hr; destruct (tm_ok e _ _ Hr) as [H1 H2].
pose proof (V2_cst _ _ _ _ _ _ _ _ _ (proj1 irr _ _ _ _ _ _ H1 _ _ (proj1 Hr) (HE Γ s _ _ Hr)) (proj1 Hr) H2) as K.
assert (U : forall x : unit, V2 r n n' (cE0 s G) x -> V2 r n n' (cE0 s G) tt) by (intros []; exact (fun H => H)); exact (U _ K).
Qed.
(* there are none in the empty context *)
Lemma empty_bot s G n n' : T (cE0 s G) (cE0 s G) n tt n' tt -> bot G.
Proof. destruct s; [exact (Basics.N0_bot _ _ _)|intros [H _]; exact H]. Qed.
Lemma empty_sc s G n n' : T (cE0 s G) (cE0 s G) n tt n' tt -> s = set -> sc G n /\ sc G n'.
Proof. intros H ->; destruct (Basics.N0_esc _ _ _ H) as (S1&S2&_); exact (conj S1 S2). Qed.

Section Elim.
Context {Γ : context} {s s' : sort} {P P' : term} (eP : ETy (Γ ,, tEmpty s @ s) s' P P').
Notation cb := (tyc eP).
Lemma emp_scs G Q n : sc (G ,, tNat @ s) Q -> (s = set -> sc G n) -> sc G (tEmptyElim s Q n).
Proof. intros H H'; split; [exact H|]; destruct s; [exact (H' eq_refl)|reflexivity]. Qed.
Lemma emp_cv G (r r' : env G) n n' : VE Γ r -> sim r r' -> T (cE0 s G) (cE0 s G) n tt n' tt ->
  cv G (tEmptyElim s (subst_term (up_term_term (sub r)) P) n) (tEmptyElim s (subst_term (up_term_term (sub r')) P') n').
Proof.
intros Hr Hs N; destruct (bnd_cv (HE Γ s) _ _ (ty_cv _ _ _ _ eP) _ _ _ Hr Hs) as (P1&P2&[KP]).
pose proof (emp_scs _ _ _ P1 (fun e => proj1 (empty_sc _ _ _ _ N e))) as S1; pose proof (emp_scs _ _ _ P2 (fun e => proj2 (empty_sc _ _ _ _ N e))) as S2.
clear eP; destruct s; [|exact (Basics.cv_i _ _ _ S1 S2 (eqNf_tEmptyPropElim _ _ _ _ KP))].
destruct (Basics.N0_red _ _ _ N) as [m m' R R' W W' (_&_&[K])].
exact (Basics.cv_exp _ _ _ _ S1 S2 (redalg_natEmpty R) (redalg_natEmpty R') (Basics.cv_i _ _ _ (Basics.sc_red _ _ _ (redalg_natEmpty R) S1) (Basics.sc_red _ _ _ (redalg_natEmpty R') S2) (eqNf_tEmptyElim _ _ _ _ W W' KP K))).
Qed.
Lemma emp_CVS G (r : env G) n : VE Γ r -> ERS s r n -> CVS r (tEmptyElim s P n) /\ CVS r (tEmptyElim s P' n).
Proof.
intros Hr Hn; split; intros D w r' Hs; rewrite <- inst_rst; pose proof (VE_rst _ _ _ _ w Hr) as Hw;
  assert (N : T (cE0 s D) (cE0 s D) (inst (rste w r) n) tt (inst r' n) tt) by (rewrite inst_rst; pose proof (proj2 Hn D w r' Hs) as K; clear eP Hn; destruct s; exact K);
  pose proof (e_sym (wfE s D) N) as N'.
- exact (cv_trans _ _ _ (emp_cv _ _ _ _ _ Hw Hs N) (cv_sym _ _ (emp_cv _ _ _ _ _ (VE_sim _ _ _ _ Hw Hs) (sim_r _ _ _ Hs) (e_r (wfE s D) N)))).
- exact (cv_trans _ _ _ (cv_sym _ _ (emp_cv _ _ _ _ _ Hw (proj1 Hw) (e_l (wfE s D) N))) (emp_cv _ _ _ _ _ Hw Hs N)).
Qed.
Lemma HP : LRf (Γ ,, tEmpty s @ s) s' P cb. Proof. intros X x Hx; exact (proj1 (ty_ok eP _ _ Hx)). Qed.
Lemma HP' : LRf (Γ ,, tEmpty s @ s) s' P' cb. Proof. intros X x Hx; exact (proj1 (proj2 (ty_ok eP _ _ Hx))). Qed.
Lemma ea_ok {n n'} (e : ETm Γ s n n' (tEmpty s)) {G} {r : env G} (Hr : VE Γ r) : okE (Ex (inst r n) (caE s G r Hr) hid tt).
Proof. exact (conj (Q_rst _ _ _ _ _ _ hid (wfE s G)) (T_rhid _ _ (cE0 s G) _ _ _ _ (proj1 (proj2 (proj1 (empty_V2 _ _ _ _ e _ _ Hr)))))). Qed.
Definition ecd {n n'} (e : ETm Γ s n n' (tEmpty s)) {G} {r : env G} (Hr : VE Γ r) := cb G (bnd (caE s) Hr G hid (inst r n) tt) (bnd_VE (HE Γ s) Hr hid (ea_ok e Hr)).
Lemma ecd_LR {n n'} (e : ETm Γ s n n' (tEmpty s)) {G} {r : env G} (Hr : VE Γ r) : LR s' G r P[n..] _ (cc (ecd e Hr)).
Proof. exact (inst_LR (HE Γ s) Hr HP n tt (proj1 (V2_rhid _ _ _ _ _ _ _ (proj1 Hr) (wfE s G) (empty_V2 _ _ _ _ e _ _ Hr))) (ea_ok e Hr)). Qed.
End Elim.
Definition empty_elim_set {Γ s P P' n n'} (eP : ETy (Γ ,, tEmpty s @ s) set P P') (e : ETm Γ s n n' (tEmpty s)) : ETm Γ set (tEmptyElim s P n) (tEmptyElim s P' n') P[n..].
Proof.
refine {| tmc := fun G r Hr => mkPt (cc (ecd eP e Hr)) (dv0 (cc (ecd eP e Hr))) |}; intros G r Hr.
pose proof (ecd_LR eP e Hr) as L; pose proof (LR_wf _ _ _ _ _ _ L) as Hc; split; [exact L|].
destruct (empty_V2 _ _ _ _ e _ _ Hr) as (H1&H2&H3).
assert (V2' : V2 r n' n' (rc hid (cE0 s G)) tt) by exact (V2_rhid _ _ _ _ _ _ _ (proj1 Hr) (wfE s G) (conj H2 (conj H2 (proj1 (proj2 H2))))).
assert (k' : okE (Ex (inst r n') (caE s G r Hr) hid tt)) by exact (conj (Q_rst _ _ _ _ _ _ hid (wfE s G)) (proj1 (proj2 (proj1 V2')))).
pose proof (inst_LR (HE Γ s) Hr (HP' eP) n' tt (proj1 V2') k') as L'.
assert (HQ : Q (cc (tyc eP G (bnd (caE s) Hr G hid (inst r n') tt) (bnd_VE (HE Γ s) Hr hid k'))) (cc (ecd eP e Hr))).
{ refine (irr_sim _ _ _ _ _ _ _ _ _ _ (HP eP _ _ _) (HP eP _ _ _)); apply sim_cons; [|exact (sim_rst _ _ hid _ _ (proj1 Hr))].
  exact (conj (Q_rst _ _ _ _ _ _ hid (wfE s G)) (T_rhid _ _ (cE0 s G) _ _ _ _ (e_sym (wfE s G) H3))). }
pose proof (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) L' HQ) as L2.
destruct (emp_CVS eP _ _ _ Hr (proj2 H1)) as [C1 _], (emp_CVS eP _ _ _ Hr (proj2 H2)) as [_ C2].
pose proof (STB_emp _ _ _ _ _ _ _ (proj1 Hr) Hc (proj2 H1) C1) as S1; pose proof (STB_emp _ _ _ _ _ _ _ (proj1 Hr) Hc (proj2 H2) C2) as S2.
pose proof (N0_empty _ _ _ _ _ _ H3 (emp_cv eP _ _ _ _ _ Hr (proj1 Hr) H3)) as N.
split; [split; [|exact S1]|split; [split; [|exact S2]|]].
- apply reflect; [exact (proj1 Hr)|]; exact (neEmp s _ _ _ _ _ _ _ _ _ (proj2 H1) L C1 (EQ_refl _ _ _ _ Hc (proj1 S1))).
- apply reflect; [exact (proj1 Hr)|]; exact (neEmp s _ _ _ _ _ _ _ _ _ (proj2 H2) L2 C2 (EQ_refl _ _ _ _ Hc (proj1 S2))).
- exact (neutral _ _ _ Hc (Basics.N0_bot _ _ _ N) (fun _ => N)).
Defined.
(* anything holds in a world where the empty type is inhabited *)
Definition empty_elim_prop {Γ s P P' n n'} (eP : ETy (Γ ,, tEmpty s @ s) prop P P') (e : ETm Γ s n n' (tEmpty s)) t u : ETm Γ prop t u P[n..].
Proof.
refine (tm_pf (fun G r Hr => ecd eP e Hr) (fun G r Hr => ecd_LR eP e Hr) _); intros G r Hr.
exact (holds_bot _ (LR_wf _ _ _ _ _ _ (ecd_LR eP e Hr)) (empty_bot _ _ _ _ (proj2 (proj2 (empty_V2 _ _ _ _ e _ _ Hr))))).
Defined.
Definition tm_emptyElim {Γ s s' P P' n n'} : ETy (Γ ,, tEmpty s @ s) s' P P' -> ETm Γ s n n' (tEmpty s) -> ETm Γ s' (tEmptyElim s P n) (tEmptyElim s P' n') P[n..].
Proof. destruct s'; intros eP e; [exact (empty_elim_set eP e)|exact (empty_elim_prop eP e _ _)]. Defined.
