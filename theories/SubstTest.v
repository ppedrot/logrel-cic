(* Substitution at work: instances of semantic judgements. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel LR Subst Irr Valid Sem Rules Nat Empty Id Prod Fund LRTest.
Section Gt.
Context {GT : GenTyping}.

(* x : forall (X : U), X |- x PROP : PROP *)
Definition Γx : context := ε ,, tProd (tSort set) (tRel 0) @ set.
Definition app_PROP : ETm Γx set (tApp (tRel 0) (tSort prop)) (tApp (tRel 0) (tSort prop)) (tSort prop) :=
  tm_app (B := tRel 0) (ty_sort Γx set) (univ_ty (tm_var _ 0 _ set (in_here Γx (tSort set) set))) (tm_var Γx 0 _ set (in_here ε (tProd (tSort set) (tRel 0)) set)) (tm_prop Γx).
(* hence x PROP is a type of sort PROP: its code is a candidate *)
Corollary app_PROP_ty G (r : env G) : VE Γx r -> exists C : rel G, LR prop G r (tApp (tRel 0) (tSort prop)) _ (cS U_leaf G (tmf (inst r (tApp (tRel 0) (tSort prop)))) C).
Proof. intros Hr; exists (smf app_PROP G r Hr); exact (proj1 (ty_ok (univ_ty app_PROP) _ _ Hr)). Qed.

(* instances of a family defined by large elimination: T 0 is PROP *)
Theorem elim_zero_ty G (r : env G) : okenv r -> LR set G r Tt[tZero..] _ (cT U_leaf G prop).
Proof.
intros Hr; pose proof (nil_VE _ _ Hr) as V.
pose (e := elim_zero (P := tSort set) (P' := tSort set) (ty_sort _ set) (tm_prop ε) (tm_lam (ty_nat ε) (ty_nat ε) (ty_nat ε) (tm_lam (ty_sort _ set) (ty_sort _ set) (ty_sort _ set) (tm_nat _)))).
destruct (ty_ok (ty_trans (univ_ty e) (ty_sort ε prop)) _ _ V) as (H1&H2&_); refine (LR_Q _ _ _ _ _ _ _ _ Hr H1 _).
exact (proj1 irr _ _ _ _ _ _ H2 _ _ Hr (lrProp G r _ (cT U_leaf G prop) eq_refl)).
Qed.
End Gt.
Definition subst_tests := (@app_PROP_ty, @elim_zero_ty).
Print Assumptions subst_tests.
