(* Examples. An impredicative term: the polymorphic identity on PROP, applied to its own type. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Import Typing Fund.
Notation Imp A := (tProd A prop (ren_term shift A)).
Definition IdT := tProd (tSort prop) set (Imp (tRel 0)).
Definition idt := tLambda (tSort prop) set (tLambda (tRel 0) prop (tRel 0)).
Lemma PROP_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ tSort prop @ set ]. Proof. now constructor. Qed.
Lemma ctxP : [ ⊢ (ε ,, tSort prop @ set) ]. Proof. constructor; [|apply PROP_ty]; constructor. Qed.
Lemma X_ty : [ (ε ,, tSort prop @ set) ⊢ tRel 0 : tSort prop @ set ].
Proof. exact (tmVar _ _ _ _ ctxP (in_here ε (tSort prop) set)). Qed.
Lemma ctxX : [ ⊢ (ε ,, tSort prop @ set ,, tRel 0 @ prop) ]. Proof. constructor; [exact ctxP|apply tyUniv, X_ty]. Qed.
(* its type quantifies over PROP and is in PROP *)
Lemma IdT_ty : [ ε ⊢ IdT : tSort prop @ set ].
Proof.
apply tmProd; [apply tmProp; constructor|]; apply tmProd; [exact X_ty|].
exact (tmVar _ _ _ _ ctxX (in_there _ _ _ _ _ (in_here ε (tSort prop) set))).
Qed.
Lemma idt_ty : [ ε ⊢ idt : IdT @ prop ].
Proof. apply tmLam; [apply PROP_ty; constructor|]; apply tmLam; [apply tyUniv, X_ty|]; exact (tmVar _ _ _ _ ctxX (in_here _ (tRel 0) prop)). Qed.
Lemma self_ty : [ ε ⊢ tApp (tApp idt IdT set) idt prop : IdT @ prop ].
Proof.
assert (H : [ ε ⊢ tApp idt IdT set : Imp IdT @ prop ]).
{ refine (tmApp _ _ _ (tSort prop) set (Imp (tRel 0)) prop _ _ idt_ty IdT_ty); [apply PROP_ty; constructor|].
  apply tyUniv; apply tmProd; [exact X_ty|]; exact (tmVar _ _ _ _ ctxX (in_there _ _ _ _ _ (in_here ε (tSort prop) set))). }
assert (K : [ ε ⊢ IdT @ prop ]) by exact (tyUniv _ _ _ IdT_ty).
refine (tmApp _ _ _ IdT prop (ren_term shift IdT) prop K _ H idt_ty).
assert (C : [ ⊢ (ε ,, IdT @ prop) ]) by (constructor; [constructor|exact K]).
apply tyUniv; apply tmProd; [now apply tmProp|].
assert (C1 : [ ⊢ (ε ,, IdT @ prop ,, tSort prop @ set) ]) by (constructor; [exact C|now apply PROP_ty]).
assert (V : [ (ε ,, IdT @ prop ,, tSort prop @ set) ⊢ tRel 0 : tSort prop @ set ]) by exact (tmVar _ _ _ _ C1 (in_here _ (tSort prop) set)).
apply tmProd; [exact V|]; refine (tmVar _ _ _ _ _ (in_there _ _ _ _ _ (in_here _ (tSort prop) set))); constructor; [exact C1|now apply tyUniv].
Qed.
Theorem self_norm : exists v, inhabited (isNf (tApp (tApp idt IdT set) idt prop) v). Proof. exact (norm_tm _ _ _ _ self_ty). Qed.
Print Assumptions self_norm.

(* a proof of False in PROP can be eliminated into U: ex falso, at a type which computes *)
Definition exf := tLambda (tEmpty prop) prop (tEmptyElim prop (tSort set) (tRel 0)).
Lemma exf_ty : [ ε ⊢ exf : tProd (tEmpty prop) prop (tSort set) @ set ].
Proof.
assert (E : forall Γ, [ ⊢ Γ ] -> [ Γ ⊢ tEmpty prop @ prop ]) by (intros; now constructor).
assert (C : [ ⊢ (ε ,, tEmpty prop @ prop) ]) by (constructor; [constructor|apply E; constructor]).
apply tmLam; [apply E; constructor|].
refine (tmEmptyElim _ prop (tSort set) (tRel 0) set _ (tmVar _ _ _ _ C (in_here ε (tEmpty prop) prop))).
apply tySort; constructor; [exact C|now apply E].
Qed.
Theorem exf_norm : exists v, inhabited (isNf exf v). Proof. exact (norm_tm _ _ _ _ exf_ty). Qed.
Print Assumptions exf_norm.
