(* Examples. An impredicative term: the polymorphic identity on PROP, applied to its own type. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Import Typing Main.
Import Pred (cv).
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
apply tmProdProp; [apply PROP_ty; constructor|]; apply tmProdProp; [apply tyUniv, X_ty|].
exact (tmVar _ _ _ _ ctxX (in_there _ _ _ _ _ (in_here ε (tSort prop) set))).
Qed.
Lemma idt_ty : [ ε ⊢ idt : IdT @ prop ].
Proof. apply tmLam; [apply PROP_ty; constructor|]; apply tmLam; [apply tyUniv, X_ty|]; exact (tmVar _ _ _ _ ctxX (in_here _ (tRel 0) prop)). Qed.
Lemma self_ty : [ ε ⊢ tApp (tApp idt IdT set) idt prop : IdT @ prop ].
Proof.
assert (H : [ ε ⊢ tApp idt IdT set : Imp IdT @ prop ]).
{ refine (tmApp _ _ _ (tSort prop) set (Imp (tRel 0)) prop _ _ idt_ty IdT_ty); [apply PROP_ty; constructor|].
  apply tyUniv; apply tmProdProp; [apply tyUniv, X_ty|]; exact (tmVar _ _ _ _ ctxX (in_there _ _ _ _ _ (in_here ε (tSort prop) set))). }
assert (K : [ ε ⊢ IdT @ prop ]) by exact (tyUniv _ _ _ IdT_ty).
refine (tmApp _ _ _ IdT prop (ren_term shift IdT) prop K _ H idt_ty).
assert (C : [ ⊢ (ε ,, IdT @ prop) ]) by (constructor; [constructor|exact K]).
apply tyUniv; apply tmProdProp; [now apply PROP_ty|].
assert (C1 : [ ⊢ (ε ,, IdT @ prop ,, tSort prop @ set) ]) by (constructor; [exact C|now apply PROP_ty]).
assert (V : [ (ε ,, IdT @ prop ,, tSort prop @ set) ⊢ tRel 0 : tSort prop @ set ]) by exact (tmVar _ _ _ _ C1 (in_here _ (tSort prop) set)).
apply tmProdProp; [exact (tyUniv _ _ _ V)|]; refine (tmVar _ _ _ _ _ (in_there _ _ _ _ _ (in_here _ (tSort prop) set))); constructor; [exact C1|now apply tyUniv].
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

(* Quantification over the large type U, in PROP: forall X : U, X -> False -> False *)
Definition BigT := tProd (tSort set) set (tProd (tRel 0) set EE).
Definition big := tLambda (tSort set) set (tLambda (tRel 0) set ide).
Lemma ctxU : [ ⊢ (ε ,, tSort set @ set) ]. Proof. constructor; [|apply tySort]; constructor. Qed.
Lemma XU_ty : [ (ε ,, tSort set @ set) ⊢ tRel 0 @ set ].
Proof. apply tyUniv; exact (tmVar _ _ _ _ ctxU (in_here ε (tSort set) set)). Qed.
Lemma ctxUX : [ ⊢ (ε ,, tSort set @ set ,, tRel 0 @ set) ]. Proof. constructor; [exact ctxU|exact XU_ty]. Qed.
Lemma BigT_ty : [ ε ⊢ BigT : tSort prop @ set ].
Proof.
apply tmProdProp; [apply tySort; constructor|]; apply tmProdProp; [exact XU_ty|].
assert (E : [ (ε ,, tSort set @ set ,, tRel 0 @ set) ⊢ tEmpty prop @ prop ]) by (constructor; exact ctxUX).
apply tmProdProp; [exact E|]; apply tmEmpty; constructor; [exact ctxUX|exact E].
Qed.
Lemma big_ty : [ ε ⊢ big : BigT @ prop ].
Proof. apply tmLam; [apply tySort; constructor|]; apply tmLam; [exact XU_ty|exact (ide_ty _ ctxUX)]. Qed.
Theorem BigT_norm : exists v, inhabited (isNf BigT v). Proof. exact (norm_tm _ _ _ _ BigT_ty). Qed.
Theorem big_norm : exists v, inhabited (isNf big v). Proof. exact (norm_tm _ _ _ _ big_ty). Qed.
Print Assumptions BigT_norm. Print Assumptions big_norm.

(* Accessibility: 0 is accessible for the empty order, and the proof can be eliminated into N *)
Definition NR := tLambda tNat set (tLambda tNat set (tEmpty prop)).
Definition acc0F := tLambda tNat set (tLambda (accRel set NR (tRel 0) tZero) prop (tEmptyElim prop (tAcc set tNat NR (tRel 2)) (tRel 0))).
Definition acc0 := tAccIntro set tNat NR tZero acc0F.
Definition accB := tLambda tNat set (tLambda (accInvTy set tNat NR (tRel 0)) prop (tLambda (accIhTy set tNat NR tNat (tRel 1) (tRel 0)) set (tSucc tZero))).
Lemma N_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ tNat @ set ]. Proof. now constructor. Qed.
Lemma N_ctx Γ : [ ⊢ Γ ] -> [ ⊢ (Γ ,, tNat @ set) ]. Proof. intros H; constructor; [exact H|now apply N_ty]. Qed.
Lemma NR1_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ tLambda tNat set (tEmpty prop) : tProd tNat set (tSort prop) @ set ].
Proof. intros H; apply tmLam; [now apply N_ty|]; constructor; now apply N_ctx. Qed.
Lemma NR_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ NR : accRelTy set tNat @ set ].
Proof. intros H; refine (tmLam _ _ _ (tProd tNat set (tSort prop)) _ _ _ _); [now apply N_ty|]; apply NR1_ty; now apply N_ctx. Qed.
Lemma NN_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ tProd tNat set (tSort prop) @ set ]. Proof. intros H; apply tyProd; [now apply N_ty|apply PROP_ty; now apply N_ctx]. Qed.
Lemma NRa_ty Γ x y : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat @ set ] -> [ Γ ⊢ y : tNat @ set ] -> [ Γ ⊢ accRel set NR y x : tSort prop @ set ].
Proof.
intros H Hx Hy; refine (tmApp _ _ _ tNat set (tSort prop) set (N_ty _ H) (PROP_ty _ (N_ctx _ H)) _ Hx).
exact (tmApp _ _ _ tNat set (tProd tNat set (tSort prop)) set (N_ty _ H) (NN_ty _ (N_ctx _ H)) (NR_ty _ H) Hy).
Qed.
Lemma NRa_cv Γ x y : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat @ set ] -> [ Γ ⊢ y : tNat @ set ] -> [ Γ ⊢ accRel set NR y x ≡ tEmpty prop @ prop ].
Proof.
intros H Hx Hy; apply ceUniv; pose proof (N_ctx _ H) as H1.
refine (cqTrans _ _ (tApp (tLambda tNat set (tEmpty prop)) x set) _ _ _ _ _).
- refine (cqApp _ _ _ _ _ tNat set (tSort prop) set (N_ty _ H) (PROP_ty _ H1) _ (cqRefl _ _ _ _ Hx)).
  exact (cqBeta _ y (tLambda tNat set (tEmpty prop)) tNat set (tProd tNat set (tSort prop)) set (N_ty _ H) (NR1_ty _ H1) Hy).
- refine (cqBeta _ x (tEmpty prop) tNat set (tSort prop) set (N_ty _ H) _ Hx); now constructor.
Qed.
Lemma acc_ty Γ x : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat @ set ] -> [ Γ ⊢ tAcc set tNat NR x @ prop ].
Proof. intros H Hx; apply tyUniv, tmAcc; [now apply N_ty|now apply NR_ty|exact Hx]. Qed.
Lemma v0 Γ : [ ⊢ Γ ] -> [ (Γ ,, tNat @ set) ⊢ tRel 0 : tNat @ set ]. Proof. intros H; exact (tmVar _ 0 tNat set (N_ctx _ H) (in_here Γ tNat set)). Qed.
Lemma v1 Γ B s : [ ⊢ (Γ ,, tNat @ set ,, B @ s) ] -> [ (Γ ,, tNat @ set ,, B @ s) ⊢ tRel 1 : tNat @ set ].
Proof. intros H; exact (tmVar _ 1 tNat set H (in_there _ _ _ _ _ (in_here Γ tNat set))). Qed.
Lemma rel_ctx Γ x : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat @ set ] -> [ (Γ ,, tNat @ set) ⊢ ren_term shift x : tNat @ set ] -> [ ⊢ (Γ ,, tNat @ set ,, accRel set NR (tRel 0) (ren_term shift x) @ prop) ].
Proof. intros H Hx Hx'; constructor; [now apply N_ctx|]; apply tyUniv, NRa_ty; [now apply N_ctx|exact Hx'|now apply v0]. Qed.
Lemma inv_ty Γ x : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat @ set ] -> [ (Γ ,, tNat @ set) ⊢ ren_term shift x : tNat @ set ] -> [ Γ ⊢ accInvTy set tNat NR x @ prop ].
Proof.
intros H Hx Hx'; pose proof (rel_ctx _ _ H Hx Hx') as C; apply tyProd; [now apply N_ty|]; apply tyProd; [now inversion C|].
apply acc_ty; [exact C|now apply v1].
Qed.
Lemma ih_ty Γ x f : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat @ set ] -> [ (Γ ,, tNat @ set) ⊢ ren_term shift x : tNat @ set ] -> [ Γ ⊢ accIhTy set tNat NR tNat x f @ set ].
Proof.
intros H Hx Hx'; pose proof (rel_ctx _ _ H Hx Hx') as C; apply tyProd; [now apply N_ty|]; apply tyProd; [now inversion C|now apply N_ty].
Qed.
Lemma acc0F_ty : [ ε ⊢ acc0F : accInvTy set tNat NR tZero @ prop ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; pose proof (rel_ctx ε tZero C (tmZero _ C) (tmZero _ (N_ctx _ C))) as C2.
apply tmLam; [now apply N_ty|]; apply tmLam; [now inversion C2|].
assert (C3 : [ ⊢ (ε ,, tNat @ set ,, accRel set NR (tRel 0) tZero @ prop ,, tEmpty prop @ prop) ]) by (constructor; [exact C2|now constructor]).
refine (tmEmptyElim _ prop (tAcc set tNat NR (tRel 2)) (tRel 0) prop (acc_ty _ _ C3 (tmVar _ 2 tNat set C3 (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here ε tNat set))))) _).
refine (tmConv _ _ _ _ _ (tmVar _ 0 _ prop C2 (in_here _ (accRel set NR (tRel 0) tZero) prop)) _).
exact (NRa_cv _ tZero (tRel 1) C2 (tmZero _ C2) (v1 _ _ _ C2)).
Qed.
Lemma acc0_ty : [ ε ⊢ acc0 : tAcc set tNat NR tZero @ prop ].
Proof. assert (C : [ ⊢ ε ]) by constructor; exact (tmAccIntro _ _ _ _ _ _ (N_ty _ C) (NR_ty _ C) (tmZero _ C) acc0F_ty). Qed.
Lemma accB_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ accB : elimAccHypTy set set tNat NR tNat @ set ].
Proof.
intros C; pose proof (N_ctx _ C) as C1; pose proof (N_ctx _ C1) as C1'.
apply tmLam; [now apply N_ty|].
assert (I1 : [ (Γ ,, tNat @ set) ⊢ accInvTy set tNat NR (tRel 0) @ prop ]) by exact (inv_ty _ (tRel 0) C1 (v0 _ C) (v1 _ _ _ C1')).
apply tmLam; [exact I1|]; assert (C2 : [ ⊢ (Γ ,, tNat @ set ,, accInvTy set tNat NR (tRel 0) @ prop) ]) by now constructor.
assert (I2 : [ (Γ ,, tNat @ set ,, accInvTy set tNat NR (tRel 0) @ prop) ⊢ accIhTy set tNat NR tNat (tRel 1) (tRel 0) @ set ]).
{ refine (ih_ty _ (tRel 1) (tRel 0) C2 (v1 _ _ _ C2) _); exact (tmVar _ 2 tNat set (N_ctx _ C2) (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here Γ tNat set)))). }
apply tmLam; [exact I2|]; apply tmSucc, tmZero; now constructor.
Qed.
(* the context of motives *)
Lemma mot_ctx Γ : [ ⊢ Γ ] -> [ ⊢ (Γ ,, tNat @ set ,, accMotTy set tNat NR @ prop) ].
Proof. intros C; pose proof (N_ctx _ C) as C1; constructor; [exact C1|exact (acc_ty _ (tRel 0) C1 (v0 _ C))]. Qed.
Lemma accel_ty : [ ε ⊢ tAccElim set set tNat NR tNat accB tZero acc0 : tNat @ set ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; exact (tmAccElim _ set set _ _ tNat _ _ _ (N_ty _ C) (NR_ty _ C) (N_ty _ (mot_ctx _ C)) (accB_ty _ C) (tmZero _ C) acc0_ty).
Qed.
Theorem accel_red : [ tAccElim set set tNat NR tNat accB tZero acc0 ⤳* tSucc tZero ].
Proof.
etransitivity; [exact (redalg_one_step accElimIntro)|]; unfold accRed.
etransitivity; [exact (redalg_app (redalg_app (redalg_one_step BRed)))|]; etransitivity; [exact (redalg_app (redalg_one_step BRed))|exact (redalg_one_step BRed)].
Qed.
Theorem accel_norm : exists v, inhabited (isNf (tAccElim set set tNat NR tNat accB tZero acc0) v). Proof. exact (norm_tm _ _ _ _ accel_ty). Qed.
Theorem acc0_norm : exists v, inhabited (isNf acc0 v). Proof. exact (norm_tm _ _ _ _ acc0_ty). Qed.
(* elimination of a variable: normalizing, but stuck *)
Definition accv := tLambda (tAcc set tNat NR tZero) prop (tAccElim set set tNat NR tNat accB tZero (tRel 0)).
Lemma accv_ty : [ ε ⊢ accv : tProd (tAcc set tNat NR tZero) prop tNat @ set ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; pose proof (acc_ty _ _ C (tmZero _ C)) as A; assert (C1 : [ ⊢ (ε ,, tAcc set tNat NR tZero @ prop) ]) by now constructor.
apply tmLam; [exact A|].
exact (tmAccElim _ set set _ _ tNat _ _ _ (N_ty _ C1) (NR_ty _ C1) (N_ty _ (mot_ctx _ C1)) (accB_ty _ C1) (tmZero _ C1) (tmVar _ 0 _ prop C1 (in_here ε (tAcc set tNat NR tZero) prop))).
Qed.
Theorem accv_norm : exists v, inhabited (isNf accv v). Proof. exact (norm_tm _ _ _ _ accv_ty). Qed.
(* a motive which depends on the proof: every proof of accessibility is equal to itself, by elimination *)
Definition accT x := tAcc set tNat NR x.
Definition accP := tId (accT (tRel 1)) (tRel 0) (tRel 0).
Definition accR := tLambda tNat set (tLambda (accInvTy set tNat NR (tRel 0)) prop (tLambda (accIhTy set tNat NR accP (tRel 1) (tRel 0)) prop
  (tRefl (accT (tRel 2)) (tAccIntro set tNat NR (tRel 2) (tRel 1))))).
Definition accd p := tAccElim set prop tNat NR accP accR tZero p.
Lemma id_ty Γ x p : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat @ set ] -> [ Γ ⊢ p : accT x @ prop ] -> [ Γ ⊢ tId (accT x) p p @ prop ].
Proof. intros C Hx Hp; apply tyUniv, (tmId _ prop); [now apply acc_ty|exact Hp|exact Hp]. Qed.
Lemma accP_ty Γ : [ ⊢ Γ ] -> [ (Γ ,, tNat @ set ,, accMotTy set tNat NR @ prop) ⊢ accP @ prop ].
Proof. intros C; pose proof (mot_ctx _ C) as C2; exact (id_ty _ (tRel 1) (tRel 0) C2 (v1 _ _ _ C2) (tmVar _ 0 _ prop C2 (in_here _ (accT (tRel 0)) prop))). Qed.
Lemma accR_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ accR : elimAccHypTy set prop tNat NR accP @ prop ].
Proof.
intros C; pose proof (N_ctx _ C) as C1; pose proof (N_ctx _ C1) as C1'.
assert (I1 : [ (Γ ,, tNat @ set) ⊢ accInvTy set tNat NR (tRel 0) @ prop ]) by exact (inv_ty _ (tRel 0) C1 (v0 _ C) (v1 _ _ _ C1')).
assert (C2 : [ ⊢ (Γ ,, tNat @ set ,, accInvTy set tNat NR (tRel 0) @ prop) ]) by now constructor.
pose proof (tmVar _ 2 tNat set (N_ctx _ C2) (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here Γ tNat set)))) as V2.
pose proof (rel_ctx _ (tRel 1) C2 (v1 _ _ _ C2) V2) as C4.
assert (I2 : [ (Γ ,, tNat @ set ,, accInvTy set tNat NR (tRel 0) @ prop) ⊢ accIhTy set tNat NR accP (tRel 1) (tRel 0) @ prop ]).
{ apply tyProd; [now apply N_ty|]; apply tyProd; [now inversion C4|]; pose proof (v1 _ _ _ C4) as W1.
  refine (id_ty _ (tRel 1) (tApp (tApp (tRel 2) (tRel 1) set) (tRel 0) prop) C4 W1 _).
  (* the type of the recursive argument *)
  set (Δ := (Γ ,, tNat @ set ,, accInvTy set tNat NR (tRel 0) @ prop ,, tNat @ set ,, accRel set NR (tRel 0) (tRel 2) @ prop)) in *.
  assert (W3 : [ Δ ⊢ tRel 3 : tNat @ set ]) by exact (tmVar _ 3 tNat set C4 (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here Γ tNat set))))).
  pose proof (rel_ctx _ (tRel 3) C4 W3 (tmVar _ 4 tNat set (N_ctx _ C4) (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here Γ tNat set))))))) as C6.
  assert (J1 : [ (Δ ,, tNat @ set) ⊢ tProd (accRel set NR (tRel 0) (tRel 4)) prop (accT (tRel 1)) @ prop ]).
  { apply tyProd; [now inversion C6|apply acc_ty; [exact C6|exact (v1 _ _ _ C6)]]. }
  pose proof (tmApp _ (tRel 2) (tRel 1) tNat set _ prop (N_ty _ C4) J1
    (tmVar _ 2 _ prop C4 (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here _ (accInvTy set tNat NR (tRel 0)) prop)))) W1) as K1.
  assert (Rl : [ Δ ⊢ accRel set NR (tRel 1) (tRel 3) @ prop ]) by (apply tyUniv, NRa_ty; [exact C4|exact W3|exact W1]).
  refine (tmApp _ _ (tRel 0) (accRel set NR (tRel 1) (tRel 3)) prop (accT (tRel 2)) prop Rl _ K1 (tmVar _ 0 _ prop C4 (in_here _ (accRel set NR (tRel 0) (tRel 2)) prop))).
  assert (C5 : [ ⊢ (Δ ,, accRel set NR (tRel 1) (tRel 3) @ prop) ]) by now constructor.
  exact (acc_ty _ (tRel 2) C5 (tmVar _ 2 tNat set C5 (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here _ tNat set))))). }
apply tmLam; [now apply N_ty|]; apply tmLam; [exact I1|]; apply tmLam; [exact I2|].
assert (C3 : [ ⊢ (Γ ,, tNat @ set ,, accInvTy set tNat NR (tRel 0) @ prop ,, accIhTy set tNat NR accP (tRel 1) (tRel 0) @ prop) ]) by now constructor.
pose proof (tmVar _ 2 tNat set C3 (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here Γ tNat set)))) as X2.
refine (tmRefl _ prop _ _ (acc_ty _ _ C3 X2) (tmAccIntro _ _ _ _ _ _ (N_ty _ C3) (NR_ty _ C3) X2 _)).
exact (tmVar _ 1 _ prop C3 (in_there _ _ _ _ _ (in_here _ (accInvTy set tNat NR (tRel 0)) prop))).
Qed.
Lemma accd_ty Γ p : [ ⊢ Γ ] -> [ Γ ⊢ p : accT tZero @ prop ] -> [ Γ ⊢ accd p : tId (accT tZero) p p @ prop ].
Proof. intros C Hp; exact (tmAccElim _ set prop _ _ accP _ _ _ (N_ty _ C) (NR_ty _ C) (accP_ty _ C) (accR_ty _ C) (tmZero _ C) Hp). Qed.
Theorem accd_red : [ accd acc0 ⤳* tRefl (accT tZero) acc0 ].
Proof.
etransitivity; [exact (redalg_one_step accElimIntro)|]; unfold accRed.
etransitivity; [exact (redalg_app (redalg_app (redalg_one_step BRed)))|]; etransitivity; [exact (redalg_app (redalg_one_step BRed))|exact (redalg_one_step BRed)].
Qed.
Theorem accd_norm : exists v, inhabited (isNf (accd acc0) v). Proof. exact (norm_tm _ _ _ _ (accd_ty _ _ cNil acc0_ty)). Qed.
Print Assumptions accel_norm. Print Assumptions accv_norm. Print Assumptions accd_norm.

(* Equality. It exists on the large type U, and eliminates into U: equal types are castable *)
Definition castT := tProd (tSort set) set (tProd (tSort set) set (tProd (tId (tSort set) (tRel 1) (tRel 0)) prop (tProd (tRel 2) set (tRel 2)))).
Definition castP := tProd (tRel 4) set (tRel 2).
Definition cast := tLambda (tSort set) set (tLambda (tSort set) set (tLambda (tId (tSort set) (tRel 1) (tRel 0)) prop
  (tIdElim (tSort set) (tRel 2) castP (tLambda (tRel 2) set (tRel 0)) (tRel 1) (tRel 0)))).
Lemma U_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ tSort set @ set ]. Proof. now constructor. Qed.
Lemma U_ctx Γ : [ ⊢ Γ ] -> [ ⊢ (Γ ,, tSort set @ set) ]. Proof. intros H; constructor; [exact H|now apply U_ty]. Qed.
Lemma cast_ty : [ ε ⊢ cast : castT @ set ].
Proof.
assert (C2 : [ ⊢ (ε ,, tSort set @ set ,, tSort set @ set) ]) by (do 2 apply U_ctx; constructor).
assert (I2 : [ (ε ,, tSort set @ set ,, tSort set @ set) ⊢ tId (tSort set) (tRel 1) (tRel 0) @ prop ]).
{ apply tyUniv; apply (tmId _ set); [now apply U_ty|exact (tmVar _ 1 _ _ C2 (in_there _ _ _ _ _ (in_here ε (tSort set) set)))|exact (tmVar _ 0 _ _ C2 (in_here _ (tSort set) set))]. }
assert (C3 : [ ⊢ (ε ,, tSort set @ set ,, tSort set @ set ,, tId (tSort set) (tRel 1) (tRel 0) @ prop) ]) by now constructor.
pose proof (tmVar _ 2 _ _ C3 (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here ε (tSort set) set)))) as VA.
pose proof (tmVar _ 1 _ _ C3 (in_there _ _ _ _ _ (in_here _ (tSort set) set))) as VB.
pose proof (tmVar _ 0 _ _ C3 (in_here _ (tId (tSort set) (tRel 1) (tRel 0)) prop)) as VE; pose proof (U_ctx _ C3) as C4.
do 2 (apply tmLam; [apply U_ty; try apply U_ctx; constructor|]); apply tmLam; [exact I2|].
refine (tmIdElim _ set set (tSort set) (tRel 2) castP _ (tRel 1) (tRel 0) (U_ty _ C3) VA _ _ VB VE).
- match goal with |- wfT ?D _ _ => assert (C5 : [ ⊢ D ]) end.
  { constructor; [exact C4|]; apply tyUniv; apply (tmId _ set); [now apply U_ty|exact (tmVar _ 3 _ _ C4 (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here ε (tSort set) set)))))|exact (tmVar _ 0 _ _ C4 (in_here _ (tSort set) set))]. }
  assert (A5 : [ (ε ,, tSort set @ set ,, tSort set @ set ,, tId (tSort set) (tRel 1) (tRel 0) @ prop ,, tSort set @ set ,, tId (tSort set) (tRel 3) (tRel 0) @ prop) ⊢ tRel 4 @ set ]).
  { apply tyUniv; exact (tmVar _ 4 _ _ C5 (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here ε (tSort set) set)))))). }
  apply tyProd; [exact A5|]; apply tyUniv; refine (tmVar _ 2 _ _ _ (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here _ (tSort set) set)))); constructor; [exact C5|exact A5].
- pose proof (tyUniv _ _ _ VA) as TA; refine (tmLam _ (tRel 2) set (tRel 3) set _ TA _).
  refine (tmVar _ 0 _ _ _ (in_here _ (tRel 2) set)); constructor; [exact C3|exact TA].
Qed.
Definition castN := tApp (tApp (tApp (tApp cast tNat set) tNat set) (tRefl (tSort set) tNat) prop) tZero set.
Theorem castN_red : [ castN ⤳* tZero ].
Proof.
unfold castN, cast.
etransitivity; [exact (redalg_app (redalg_app (redalg_app (redalg_one_step BRed))))|].
etransitivity; [exact (redalg_app (redalg_app (redalg_one_step BRed)))|].
etransitivity; [exact (redalg_app (redalg_one_step BRed))|].
etransitivity; [exact (redalg_app (redalg_one_step idElimRefl))|exact (redalg_one_step BRed)].
Qed.
Theorem cast_norm : exists v, inhabited (isNf cast v). Proof. exact (norm_tm _ _ _ _ cast_ty). Qed.
(* a motive which depends on the proof, for a variable: the eliminator is stuck but normalizes *)
Definition selfP := tId (tId tNat tZero (tRel 1)) (tRel 0) (tRel 0).
Definition selfe := tLambda tNat set (tLambda (tId tNat tZero (tRel 0)) prop
  (tIdElim tNat tZero selfP (tRefl (tId tNat tZero tZero) (tRefl tNat tZero)) (tRel 1) (tRel 0))).
Lemma IdN_ty Γ x y : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat @ set ] -> [ Γ ⊢ y : tNat @ set ] -> [ Γ ⊢ tId tNat x y @ prop ].
Proof. intros H Hx Hy; apply tyUniv; apply (tmId _ set); [now apply N_ty|exact Hx|exact Hy]. Qed.
Lemma selfe_ty : [ ε ⊢ selfe : tProd tNat set (tProd (tId tNat tZero (tRel 0)) prop (tId (tId tNat tZero (tRel 1)) (tRel 0) (tRel 0))) @ prop ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; pose proof (N_ctx _ C) as C1.
assert (I : forall Γ, [ ⊢ Γ ] -> [ (Γ ,, tNat @ set) ⊢ tId tNat tZero (tRel 0) @ prop ]) by (intros Γ H; apply IdN_ty; [now apply N_ctx|now apply tmZero, N_ctx|now apply v0]).
assert (C2 : forall Γ, [ ⊢ Γ ] -> [ ⊢ (Γ ,, tNat @ set ,, tId tNat tZero (tRel 0) @ prop) ]) by (intros Γ H; constructor; [now apply N_ctx|now apply I]).
assert (E : forall Γ, [ ⊢ Γ ] -> [ (Γ ,, tNat @ set ,, tId tNat tZero (tRel 0) @ prop) ⊢ tRel 0 : tId tNat tZero (tRel 1) @ prop ]).
{ intros Γ H; exact (tmVar _ 0 _ _ (C2 _ H) (in_here _ (tId tNat tZero (tRel 0)) prop)). }
apply tmLam; [now apply N_ty|]; apply tmLam; [now apply I|]; pose proof (C2 _ C) as D.
refine (tmIdElim _ set prop tNat tZero selfP _ (tRel 1) (tRel 0) (N_ty _ D) (tmZero _ D) _ _ (v1 _ _ _ D) (E _ C)).
- apply tyUniv; apply (tmId _ prop); [|exact (E _ D)|exact (E _ D)]; apply IdN_ty; [exact (C2 _ D)|exact (tmZero _ (C2 _ D))|exact (v1 _ _ _ (C2 _ D))].
- apply (tmRefl _ prop); [apply IdN_ty; [exact D|exact (tmZero _ D)|exact (tmZero _ D)]|]; apply (tmRefl _ set); [now apply N_ty|exact (tmZero _ D)].
Qed.
Theorem selfe_norm : exists v, inhabited (isNf selfe v). Proof. exact (norm_tm _ _ _ _ selfe_ty). Qed.
(* no closed proof that 0 is 1 *)
Theorem zero_one e : [ ε ⊢ e : tId tNat tZero (tSucc tZero) @ prop ] -> False.
Proof.
intros H; destruct (canonicity_id _ _ _ _ H) as [_ [K]]; apply eqNf_dnf in K; [discriminate K|constructor|do 2 constructor].
Qed.
Print Assumptions cast_norm. Print Assumptions selfe_norm. Print Assumptions zero_one.

(* Pairs. A type of U with a component in PROP: the natural numbers equal to 0, with its inhabitant *)
Definition Z0 := tSig tNat (tId tNat (tRel 0) tZero).
Definition z0 := tPair tNat (tId tNat (tRel 0) tZero) tZero (tRefl tNat tZero).
Lemma Z0_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ Z0 : tSort set @ set ].
Proof.
intros H; apply (tmSig _ _ set _ prop); [now apply tmNat|]; apply (tmId _ set); [now apply N_ty, N_ctx|now apply v0|now apply tmZero, N_ctx].
Qed.
Lemma P0_ty Γ : [ ⊢ Γ ] -> [ (Γ ,, tNat @ set) ⊢ tId tNat (tRel 0) tZero @ prop ].
Proof. intros H; apply IdN_ty; [now apply N_ctx|now apply v0|now apply tmZero, N_ctx]. Qed.
Lemma z0_ty : [ ε ⊢ z0 : Z0 @ set ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; refine (tmPair _ _ set _ prop _ _ (N_ty _ C) (P0_ty _ C) (tmZero _ C) _).
exact (tmRefl _ set _ _ (N_ty _ C) (tmZero _ C)).
Qed.
Theorem z0_norm : exists v, inhabited (isNf z0 v). Proof. exact (norm_tm _ _ _ _ z0_ty). Qed.
(* surjective pairing for a variable: the two functions have the same normal form, up to eta *)
Lemma Z0_eta : [ ε ⊢ tLambda Z0 set (tPair tNat (tId tNat (tRel 0) tZero) (tFst (tRel 0)) (tSnd (tRel 0))) ≡ tLambda Z0 set (tRel 0) : tProd Z0 set Z0 @ set ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; pose proof (tyUniv _ _ _ (Z0_ty _ C)) as HZ; assert (C1 : [ ⊢ (ε ,, Z0 @ set) ]) by now constructor.
apply (cqLam _ _ _ _ _ _ _ Z0 _ HZ (ceRefl _ _ _ HZ) (ceRefl _ _ _ HZ)).
exact (cqPairEta _ _ set _ prop _ (N_ty _ C1) (P0_ty _ C1) (tmVar _ 0 Z0 set C1 (in_here ε Z0 set))).
Qed.
Theorem Z0_eta_nf : cv (tLambda Z0 set (tPair tNat (tId tNat (tRel 0) tZero) (tFst (tRel 0)) (tSnd (tRel 0)))) (tLambda Z0 set (tRel 0)).
Proof. exact (conv_tm _ _ _ _ _ Z0_eta). Qed.
(* pointed types: a large type of pairs, whose second component has the first one as type *)
Definition Pt := tSig (tSort set) (tRel 0).
Definition ptN := tPair (tSort set) (tRel 0) tNat (tSucc tZero).
Lemma El_ty Γ : [ ⊢ Γ ] -> [ (Γ ,, tSort set @ set) ⊢ tRel 0 @ set ].
Proof. intros H; apply tyUniv; exact (tmVar _ 0 _ _ (U_ctx _ H) (in_here Γ (tSort set) set)). Qed.
Lemma ptN_ty : [ ε ⊢ ptN : Pt @ set ].
Proof. assert (C : [ ⊢ ε ]) by constructor; exact (tmPair _ _ set _ set _ _ (U_ty _ C) (El_ty _ C) (tmNat _ C) (tmSucc _ _ (tmZero _ C))). Qed.
(* the second projection is a natural number, by conversion with the first one *)
Lemma ptN_snd_ty : [ ε ⊢ tSnd ptN : tNat @ set ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; refine (tmConv _ _ _ _ _ (tmSnd _ _ set _ set _ (U_ty _ C) (El_ty _ C) ptN_ty) (ceUniv _ _ _ _ _)).
exact (cqFstBeta _ _ set _ set _ _ (U_ty _ C) (El_ty _ C) (tmNat _ C) (tmSucc _ _ (tmZero _ C))).
Qed.
Theorem ptN_snd_red : [ tSnd ptN ⤳* tSucc tZero ]. Proof. exact (redalg_one_step sndPair). Qed.
Theorem ptN_snd_nf : ∑ n, [ tSnd ptN ⇊ qNat n ]. Proof. exact (canonicity _ ptN_snd_ty). Qed.
Print Assumptions z0_norm. Print Assumptions Z0_eta_nf. Print Assumptions ptN_snd_nf.
