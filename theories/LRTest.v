(* Types of the logical relation, over any instance of the interface, and predicativity of U. Any environment is valid for the empty context. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel LR Subst Irr Valid Sem Rules Nat Empty Id Prod Fund.
Section Gt.
Context {GT : GenTyping}.
Lemma nil_VE G (r : env G) : okenv r -> VE ε r. Proof. intros H; exact (conj H I). Qed.

(* PROP is an element of U *)
Theorem PROP_in_U G (r : env G) : okenv r -> V2 r (tSort prop) (tSort prop) (cL U_leaf G tt) (mkU (cT no_leaf G prop)).
Proof. intros Hr; exact (proj2 (tm_ok (tm_prop ε) _ _ (nil_VE _ _ Hr))). Qed.
(* forall (X : s), X is a type of sort s; in U its codomain has no fixed shape, and in PROP the product is impredicative *)
Definition ty_all s : ETy ε s (tProd (tSort s) (tRel 0)) (tProd (tSort s) (tRel 0)) := ty_pi (ty_sort ε s) (univ_ty (tm_var _ 0 _ set (in_here ε (tSort s) set))).
Theorem pi_all s G (r : env G) : okenv r -> exists V (c : bcode G V), LR s G r (tProd (tSort s) (tRel 0)) V c.
Proof. intros Hr; eexists _, _; exact (proj1 (ty_ok (ty_all s) _ _ (nil_VE _ _ Hr))). Qed.
(* forall (n : N), T n, where T 0 = PROP and T (S _) = N, by large elimination *)
Definition Tt := tNatElim (tSort set) (tSort prop) (tLambda tNat (tLambda (tSort set) tNat)) (tRel 0).
Definition tm_Tt : ETm (ε ,, tNat @ set) set Tt Tt (tSort set).
Proof.
pose (Γ := ε ,, tNat @ set); refine (elim_tm (P := tSort set) (P' := tSort set) (ty_sort _ set) (tm_prop Γ) _ _ _ (tm_var _ 0 _ set (in_here ε tNat set))).
exact (tm_lam (ty_nat Γ) (ty_nat Γ) (ty_nat Γ) (tm_lam (ty_sort _ set) (ty_sort _ set) (ty_sort _ set) (tm_nat _))).
Defined.
Theorem pi_elim G (r : env G) : okenv r -> exists V (c : bcode G V), LR set G r (tProd tNat Tt) V c.
Proof. intros Hr; eexists _, _; exact (proj1 (ty_ok (ty_pi (ty_nat ε) (univ_ty tm_Tt)) _ _ (nil_VE _ _ Hr))). Qed.

(* U is predicative: a product over U is not one of its elements, unless it is a proposition *)
Theorem U_pred G (r : env G) B S : okenv r -> VAL G r (tProd (tSort set) B) _ (cL U_leaf G tt) S -> plh (El (Uc S)).
Proof.
intros Hr H; pose proof (VAL_inv _ _ _ _ _ _ H) as K; destruct S as [W c]; cbn [VALi Uc] in *.
destruct (LR_inv _ _ _ _ _ _ K) as [(o&A'&R&_)|(s0&Bf&G0&w0&Va&a&Ka&Vf&f&HF&_&_&_&HQ)]; [inversion R|].
destruct (LR_inv _ _ _ _ _ _ HF) as [(o&A'&R&_)|[_ HU]]; [inversion R|].
destruct c as [| | |? []|G Bf' G0' w0' Va' a' Ka' Vf' f'|]; try contradiction; [exact I|]; destruct HQ as [HQ|HQ]; [exact (proj1 (proj2 HQ))|exfalso].
pose proof (q_trans _ (cL U_leaf G tt) (rc w0 a) (rc w0' (El a')) HU ((pi_dom _ _ _ _ _ _ HQ) G hid)) as K2; destruct a' as [| | |? []| |]; exact K2.
Qed.
(* nor is U *)
Theorem U_not_in_U G (r : env G) S : ~ VAL G r (tSort set) _ (cL U_leaf G tt) S.
Proof.
intros H; pose proof (VAL_inv _ _ _ _ _ _ H) as K; destruct S as [W c]; cbn [VALi Uc] in K.
destruct (LR_inv _ _ _ _ _ _ K) as [(o&A'&R&_)|[_ HU]]; [inversion R|]; destruct c as [| | |? []| |]; exact HU.
Qed.

End Gt.
Definition tests := (@PROP_in_U, @pi_all, @pi_elim, @U_pred, @U_not_in_U, @renaming, @irr, @irr_sim, @LR_Tcv).
Print Assumptions tests.
