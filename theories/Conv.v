(* Decidability of declarative conversion, for well-typed terms and types. At sort [set], and for types, it is equality of normal forms,
   by completeness (TypedFund.v). Two proofs of the same proposition are always convertible, so that they need not be normalized. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Import Normalize Typing Strong TypedFund Main.

Definition eqN_dec t u : (exists v, inhabited (isNf t v)) -> (exists v, inhabited (isNf u v)) -> {eqN t u} + {~ eqN t u}.
Proof.
intros H H'; destruct (nf_of t H) as [v Hv], (nf_of u H') as [w Hw]; destruct (eqnf_dec v w) as [E|E]; [left; constructor; exact (Build_eqNf _ _ v w Hv Hw E)|right].
intros [[v' w' Hv' Hw' E']]; apply E; rewrite (isNf_irr _ _ _ Hv Hv'), (isNf_irr _ _ _ Hw Hw'); exact E'.
Defined.

Theorem conv_ty_dec Γ s A B : [ Γ ⊢ A @ s ] -> [ Γ ⊢ B @ s ] -> {inhabited ([ Γ ⊢ A ≡ B @ s ])} + {~ inhabited ([ Γ ⊢ A ≡ B @ s ])}.
Proof. intros H K; destruct (eqN_dec A B (norm_ty _ _ _ H) (norm_ty _ _ _ K)) as [E|E]; [left|right]; rewrite (complete_ty _ _ _ _ H K); exact E. Defined.
Theorem conv_dec Γ s t u A : [ Γ ⊢ t : A @ s ] -> [ Γ ⊢ u : A @ s ] -> {inhabited ([ Γ ⊢ t ≡ u : A @ s ])} + {~ inhabited ([ Γ ⊢ t ≡ u : A @ s ])}.
Proof.
destruct s; intros H K; [|left; exact (inhabits (cqIrr _ _ _ _ H K))].
destruct (eqN_dec t u (norm_tm _ _ _ H) (norm_tm _ _ _ K)) as [E|E]; [left|right]; rewrite (complete_tm _ _ _ _ H K); exact E.
Defined.
Definition results := (@conv_ty_dec, @conv_dec).
Print Assumptions results.
