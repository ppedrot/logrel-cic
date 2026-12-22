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

(* Induction with a motive in PROP: forall n : N, False -> False, by recursion on n *)
Definition EE := tProd (tEmpty prop) prop (tEmpty prop).
Definition ide := tLambda (tEmpty prop) prop (tRel 0).
Definition ind := tLambda tNat set (tNatElim prop EE ide (tLambda tNat set (tLambda EE prop (tRel 0))) (tRel 0)).
Lemma EE_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ EE @ prop ].
Proof. intros H; assert (E : [ Γ ⊢ tEmpty prop @ prop ]) by (now constructor); apply tyProd; [exact E|constructor; now constructor]. Qed.
Lemma ide_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ ide : EE @ prop ].
Proof.
intros H; assert (E : [ Γ ⊢ tEmpty prop @ prop ]) by (now constructor); apply tmLam; [exact E|].
refine (tmVar _ 0 (tEmpty prop) prop _ (in_here Γ (tEmpty prop) prop)); now constructor.
Qed.
Lemma ind_ty : [ ε ⊢ ind : tProd tNat set EE @ prop ].
Proof.
assert (C : [ ⊢ (ε ,, tNat @ set) ]) by (constructor; [|apply tyNat]; constructor).
assert (C2 : [ ⊢ (ε ,, tNat @ set ,, tNat @ set) ]) by (constructor; [exact C|now apply tyNat]).
apply tmLam; [apply tyNat; constructor|].
refine (tmElim _ prop EE ide _ (tRel 0) (EE_ty _ C2) (ide_ty _ C) _ (tmVar _ 0 tNat set C (in_here ε tNat set))).
apply tmLam; [now apply tyNat|]; apply tmLam; [now apply EE_ty|].
refine (tmVar _ 0 EE prop _ (in_here _ EE prop)); constructor; [exact C2|now apply EE_ty].
Qed.
(* it computes: at 1, it reduces to the identity *)
Lemma ind_1 : [ ε ⊢ tNatElim prop EE ide (tLambda tNat set (tLambda EE prop (tRel 0))) (tSucc tZero) : EE @ prop ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; assert (C1 : [ ⊢ (ε ,, tNat @ set) ]) by (constructor; [exact C|now apply tyNat]).
refine (tmElim _ prop EE ide _ (tSucc tZero) (EE_ty _ C1) (ide_ty _ C) _ (tmSucc _ _ (tmZero _ C))).
apply tmLam; [now apply tyNat|]; apply tmLam; [now apply EE_ty|].
refine (tmVar _ 0 EE prop _ (in_here _ EE prop)); constructor; [exact C1|now apply EE_ty].
Qed.
Theorem ind_norm : exists v, inhabited (isNf ind v). Proof. exact (norm_tm _ _ _ _ ind_ty). Qed.
Theorem ind_1_red : [ tNatElim prop EE ide (tLambda tNat set (tLambda EE prop (tRel 0))) (tSucc tZero) ⤳* ide ].
Proof.
etransitivity; [exact (redalg_one_step natElimSucc)|]; etransitivity; [exact (redalg_app (redalg_one_step BRed))|].
etransitivity; [exact (redalg_one_step BRed)|]; exact (redalg_one_step natElimZero).
Qed.
Print Assumptions ind_norm. Print Assumptions ind_1.
