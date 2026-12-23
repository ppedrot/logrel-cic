(* Examples. An impredicative term: the polymorphic identity on PROP, applied to its own type. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Import Typing Main.
Import Pred (cv).
Notation Imp A := (tProd A (ren_term shift A)).
Definition IdT := tProd (tSort prop) (Imp (tRel 0)).
Definition idt := tLambda (tSort prop) (tLambda (tRel 0) (tRel 0)).
Lemma PROP_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ tSort prop ]. Proof. now constructor. Qed.
Lemma ctxP : [ ⊢ (ε ,, tSort prop) ]. Proof. constructor; [|apply PROP_ty]; constructor. Qed.
Lemma X_ty : [ (ε ,, tSort prop) ⊢ tRel 0 : tSort prop ].
Proof. exact (tmVar _ _ _ ctxP (ct_here ε (tSort prop))). Qed.
Lemma ctxX : [ ⊢ (ε ,, tSort prop ,, tRel 0) ]. Proof. constructor; [exact ctxP|eapply tyUniv, X_ty]. Qed.
(* its type quantifies over PROP and is in PROP *)
Lemma IdT_ty : [ ε ⊢ IdT : tSort prop ].
Proof.
apply tmProdProp; [apply PROP_ty; constructor|]; apply tmProdProp; [eapply tyUniv, X_ty|].
exact (tmVar _ _ _ ctxX (ct_there _ _ _ _ (ct_here ε (tSort prop)))).
Qed.
Lemma idt_ty : [ ε ⊢ idt : IdT ].
Proof. apply tmLam; [apply PROP_ty; constructor|]; apply tmLam; [eapply tyUniv, X_ty|]; exact (tmVar _ _ _ ctxX (ct_here _ (tRel 0))). Qed.
Lemma self_ty : [ ε ⊢ tApp (tApp idt IdT) idt : IdT ].
Proof.
assert (H : [ ε ⊢ tApp idt IdT : Imp IdT ]).
{ refine (tmApp _ _ _ (tSort prop) (Imp (tRel 0)) _ _ idt_ty IdT_ty); [apply PROP_ty; constructor|].
  eapply tyUniv; apply tmProdProp; [eapply tyUniv, X_ty|]; exact (tmVar _ _ _ ctxX (ct_there _ _ _ _ (ct_here ε (tSort prop)))). }
assert (K : [ ε ⊢ IdT ]) by exact (tyUniv _ _ _ IdT_ty).
refine (tmApp _ _ _ IdT (ren_term shift IdT) K _ H idt_ty).
assert (C : [ ⊢ (ε ,, IdT) ]) by (constructor; [constructor|exact K]).
eapply tyUniv; apply tmProdProp; [now apply PROP_ty|].
assert (C1 : [ ⊢ (ε ,, IdT ,, tSort prop) ]) by (constructor; [exact C|now apply PROP_ty]).
assert (V : [ (ε ,, IdT ,, tSort prop) ⊢ tRel 0 : tSort prop ]) by exact (tmVar _ _ _ C1 (ct_here _ (tSort prop))).
apply tmProdProp; [exact (tyUniv _ _ _ V)|]; refine (tmVar _ _ _ _ (ct_there _ _ _ _ (ct_here _ (tSort prop)))); constructor; [exact C1|eapply tyUniv; eassumption].
Qed.
Theorem self_norm : exists v, inhabited (isNf (tApp (tApp idt IdT) idt) v). Proof. exact (norm_tm _ _ _ self_ty). Qed.
Print Assumptions self_norm.

(* Cumulativity: a proposition is a type of U, including a product over PROP or U itself *)
Lemma IdT_U : [ ε ⊢ IdT : tSort set ]. Proof. exact (tmCum _ _ IdT_ty). Qed.
Lemma big_U : [ (ε ,, tSort prop) ⊢ tProd (tSort set) (tRel 1) : tSort set ].
Proof.
assert (H : [ (ε ,, tSort prop) ⊢ tSort set ]) by (constructor; exact ctxP).
apply tmCum, tmProdProp; [exact H|]; refine (tmVar _ 1 _ _ (ct_there _ _ _ _ (ct_here ε (tSort prop)))); constructor; [exact ctxP|exact H].
Qed.
(* the polymorphic identity on U, applied to that on PROP *)
Definition idU := tLambda (tSort set) (tLambda (tRel 0) (tRel 0)).
Lemma ctxS : [ ⊢ (ε ,, tSort set) ]. Proof. constructor; constructor; constructor. Qed.
Lemma XS_ty : [ (ε ,, tSort set) ⊢ tRel 0 ]. Proof. eapply tyUniv; exact (tmVar _ _ _ ctxS (ct_here ε (tSort set))). Qed.
Lemma idU_ty : [ ε ⊢ idU : tProd (tSort set) (Imp (tRel 0)) ].
Proof.
apply tmLam; [constructor; constructor|]; apply tmLam; [exact XS_ty|]; refine (tmVar _ 0 _ _ (ct_here _ (tRel 0))); constructor; [exact ctxS|exact XS_ty].
Qed.
Lemma cum_ty : [ ε ⊢ tApp (tApp idU IdT) idt : IdT ].
Proof.
assert (K : [ ε ⊢ IdT ]) by exact (tyUniv _ _ _ IdT_ty); assert (C : [ ⊢ (ε ,, IdT) ]) by (constructor; [constructor|exact K]).
refine (tmApp _ _ _ IdT (ren_term shift IdT) K _ (tmApp _ _ _ (tSort set) (Imp (tRel 0)) _ _ idU_ty IdT_U) idt_ty).
- exact (tyUniv _ _ _ (tmProdProp _ _ _ (PROP_ty _ C) (tmProdProp _ _ _ (tyUniv _ _ _ (tmVar _ 0 _ (cCons _ _ C (PROP_ty _ C)) (ct_here _ (tSort prop))))
    (tmVar _ 1 _ (cCons _ _ (cCons _ _ C (PROP_ty _ C)) (tyUniv _ _ _ (tmVar _ 0 _ (cCons _ _ C (PROP_ty _ C)) (ct_here _ (tSort prop))))) (ct_there _ _ _ _ (ct_here _ (tSort prop))))))).
- constructor; constructor.
- apply tyProd; [exact XS_ty|]; eapply tyUniv; refine (tmVar _ 1 _ _ (ct_there _ _ _ _ (ct_here ε (tSort set)))); constructor; [exact ctxS|exact XS_ty].
Qed.
Theorem cum_norm : exists v, inhabited (isNf (tApp (tApp idU IdT) idt) v). Proof. exact (norm_tm _ _ _ cum_ty). Qed.
Print Assumptions cum_norm.

(* a proof of False in PROP can be eliminated into U: ex falso, at a type which computes *)
Definition exf := tLambda (tEmpty prop) (tEmptyElim (tSort set) (tRel 0)).
Lemma exf_ty : [ ε ⊢ exf : tProd (tEmpty prop) (tSort set) ].
Proof.
assert (E : forall Γ, [ ⊢ Γ ] -> [ Γ ⊢ tEmpty prop ]) by (intros; now constructor).
assert (C : [ ⊢ (ε ,, tEmpty prop) ]) by (constructor; [constructor|apply E; constructor]).
apply tmLam; [apply E; constructor|].
refine (tmEmptyElim _ prop (tSort set) (tRel 0) _ (tmVar _ _ _ C (ct_here ε (tEmpty prop)))).
apply tySort; constructor; [exact C|now apply E].
Qed.
Theorem exf_norm : exists v, inhabited (isNf exf v). Proof. exact (norm_tm _ _ _ exf_ty). Qed.
Print Assumptions exf_norm.

(* Induction with a motive in PROP: forall n : N, False -> False, by recursion on n *)
Definition EE := tProd (tEmpty prop) (tEmpty prop).
Definition ide := tLambda (tEmpty prop) (tRel 0).
Definition ind := tLambda tNat (tNatElim EE ide (tLambda tNat (tLambda EE (tRel 0))) (tRel 0)).
Lemma EE_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ EE ].
Proof. intros H; assert (E : [ Γ ⊢ tEmpty prop ]) by (now constructor); apply tyProd; [exact E|constructor; now constructor]. Qed.
Lemma ide_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ ide : EE ].
Proof.
intros H; assert (E : [ Γ ⊢ tEmpty prop ]) by (now constructor); apply tmLam; [exact E|].
refine (tmVar _ 0 (tEmpty prop) _ (ct_here Γ (tEmpty prop))); now constructor.
Qed.
Lemma ind_ty : [ ε ⊢ ind : tProd tNat EE ].
Proof.
assert (C : [ ⊢ (ε ,, tNat) ]) by (constructor; [|apply tyNat]; constructor).
assert (C2 : [ ⊢ (ε ,, tNat ,, tNat) ]) by (constructor; [exact C|now apply tyNat]).
apply tmLam; [apply tyNat; constructor|].
refine (tmElim _ EE ide _ (tRel 0) (EE_ty _ C2) (ide_ty _ C) _ (tmVar _ 0 tNat C (ct_here ε tNat))).
apply tmLam; [now apply tyNat|]; apply tmLam; [now apply EE_ty|].
refine (tmVar _ 0 EE _ (ct_here _ EE)); constructor; [exact C2|now apply EE_ty].
Qed.
(* it computes: at 1, it reduces to the identity *)
Lemma ind_1 : [ ε ⊢ tNatElim EE ide (tLambda tNat (tLambda EE (tRel 0))) (tSucc tZero) : EE ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; assert (C1 : [ ⊢ (ε ,, tNat) ]) by (constructor; [exact C|now apply tyNat]).
refine (tmElim _ EE ide _ (tSucc tZero) (EE_ty _ C1) (ide_ty _ C) _ (tmSucc _ _ (tmZero _ C))).
apply tmLam; [now apply tyNat|]; apply tmLam; [now apply EE_ty|].
refine (tmVar _ 0 EE _ (ct_here _ EE)); constructor; [exact C1|now apply EE_ty].
Qed.
Theorem ind_norm : exists v, inhabited (isNf ind v). Proof. exact (norm_tm _ _ _ ind_ty). Qed.
Theorem ind_1_red : [ tNatElim EE ide (tLambda tNat (tLambda EE (tRel 0))) (tSucc tZero) ⤳* ide ].
Proof.
etransitivity; [exact (redalg_one_step natElimSucc)|]; etransitivity; [exact (redalg_app (redalg_one_step BRed))|].
etransitivity; [exact (redalg_one_step BRed)|]; exact (redalg_one_step natElimZero).
Qed.
Print Assumptions ind_norm. Print Assumptions ind_1.

(* Quantification over the large type U, in PROP: forall X : U, X -> False -> False *)
Definition BigT := tProd (tSort set) (tProd (tRel 0) EE).
Definition big := tLambda (tSort set) (tLambda (tRel 0) ide).
Lemma ctxU : [ ⊢ (ε ,, tSort set) ]. Proof. constructor; [|apply tySort]; constructor. Qed.
Lemma XU_ty : [ (ε ,, tSort set) ⊢ tRel 0 ].
Proof. eapply tyUniv; exact (tmVar _ _ _ ctxU (ct_here ε (tSort set))). Qed.
Lemma ctxUX : [ ⊢ (ε ,, tSort set ,, tRel 0) ]. Proof. constructor; [exact ctxU|exact XU_ty]. Qed.
Lemma BigT_ty : [ ε ⊢ BigT : tSort prop ].
Proof.
apply tmProdProp; [apply tySort; constructor|]; apply tmProdProp; [exact XU_ty|].
assert (E : [ (ε ,, tSort set ,, tRel 0) ⊢ tEmpty prop ]) by (constructor; exact ctxUX).
apply tmProdProp; [exact E|]; apply tmEmpty; constructor; [exact ctxUX|exact E].
Qed.
Lemma big_ty : [ ε ⊢ big : BigT ].
Proof. apply tmLam; [apply tySort; constructor|]; apply tmLam; [exact XU_ty|exact (ide_ty _ ctxUX)]. Qed.
Theorem BigT_norm : exists v, inhabited (isNf BigT v). Proof. exact (norm_tm _ _ _ BigT_ty). Qed.
Theorem big_norm : exists v, inhabited (isNf big v). Proof. exact (norm_tm _ _ _ big_ty). Qed.
Print Assumptions BigT_norm. Print Assumptions big_norm.

(* Accessibility: 0 is accessible for the empty order, and the proof can be eliminated into N *)
Definition NR := tLambda tNat (tLambda tNat (tEmpty prop)).
Definition acc0F := tLambda tNat (tLambda (accRel NR (tRel 0) tZero) (tEmptyElim (tAcc tNat NR (tRel 2)) (tRel 0))).
Definition acc0 := tAccIntro tNat NR tZero acc0F.
Definition accB := tLambda tNat (tLambda (accInvTy tNat NR (tRel 0)) (tLambda (accIhTy tNat NR tNat (tRel 1) (tRel 0)) (tSucc tZero))).
Lemma N_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ tNat ]. Proof. now constructor. Qed.
Lemma N_ctx Γ : [ ⊢ Γ ] -> [ ⊢ (Γ ,, tNat) ]. Proof. intros H; constructor; [exact H|now apply N_ty]. Qed.
Lemma NR1_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ tLambda tNat (tEmpty prop) : tProd tNat (tSort prop) ].
Proof. intros H; apply tmLam; [now apply N_ty|]; constructor; now apply N_ctx. Qed.
Lemma NR_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ NR : accRelTy tNat ].
Proof. intros H; refine (tmLam _ _ (tProd tNat (tSort prop)) _ _ _); [now apply N_ty|]; apply NR1_ty; now apply N_ctx. Qed.
Lemma NN_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ tProd tNat (tSort prop) ]. Proof. intros H; apply tyProd; [now apply N_ty|apply PROP_ty; now apply N_ctx]. Qed.
Lemma NRa_ty Γ x y : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat ] -> [ Γ ⊢ y : tNat ] -> [ Γ ⊢ accRel NR y x : tSort prop ].
Proof.
intros H Hx Hy; refine (tmApp _ _ _ tNat (tSort prop) (N_ty _ H) (PROP_ty _ (N_ctx _ H)) _ Hx).
exact (tmApp _ _ _ tNat (tProd tNat (tSort prop)) (N_ty _ H) (NN_ty _ (N_ctx _ H)) (NR_ty _ H) Hy).
Qed.
Lemma NRa_cv Γ x y : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat ] -> [ Γ ⊢ y : tNat ] -> [ Γ ⊢ accRel NR y x ≡ tEmpty prop ].
Proof.
intros H Hx Hy; apply (ceUniv _ _ _ prop); pose proof (N_ctx _ H) as H1.
refine (cqTrans _ _ (tApp (tLambda tNat (tEmpty prop)) x) _ _ _ _).
- refine (cqApp _ _ _ _ _ tNat (tSort prop) (N_ty _ H) (PROP_ty _ H1) _ (cqRefl _ _ _ Hx)).
  exact (cqBeta _ y (tLambda tNat (tEmpty prop)) tNat (tProd tNat (tSort prop)) (N_ty _ H) (NR1_ty _ H1) Hy).
- refine (cqBeta _ x (tEmpty prop) tNat (tSort prop) (N_ty _ H) _ Hx); now constructor.
Qed.
Lemma acc_ty Γ x : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat ] -> [ Γ ⊢ tAcc tNat NR x ].
Proof. intros H Hx; eapply tyUniv, tmAcc; [now apply N_ty|now apply NR_ty|exact Hx]. Qed.
Lemma v0 Γ : [ ⊢ Γ ] -> [ (Γ ,, tNat) ⊢ tRel 0 : tNat ]. Proof. intros H; exact (tmVar _ 0 tNat (N_ctx _ H) (ct_here Γ tNat)). Qed.
Lemma v1 Γ B : [ ⊢ (Γ ,, tNat ,, B) ] -> [ (Γ ,, tNat ,, B) ⊢ tRel 1 : tNat ].
Proof. intros H; exact (tmVar _ 1 tNat H (ct_there _ _ _ _ (ct_here Γ tNat))). Qed.
Lemma rel_ctx Γ x : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat ] -> [ (Γ ,, tNat) ⊢ ren_term shift x : tNat ] -> [ ⊢ (Γ ,, tNat ,, accRel NR (tRel 0) (ren_term shift x)) ].
Proof. intros H Hx Hx'; constructor; [now apply N_ctx|]; eapply tyUniv, NRa_ty; [now apply N_ctx|exact Hx'|now apply v0]. Qed.
Lemma inv_ty Γ x : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat ] -> [ (Γ ,, tNat) ⊢ ren_term shift x : tNat ] -> [ Γ ⊢ accInvTy tNat NR x ].
Proof.
intros H Hx Hx'; pose proof (rel_ctx _ _ H Hx Hx') as C; apply tyProd; [now apply N_ty|]; apply tyProd; [now inversion C|].
apply acc_ty; [exact C|now apply v1].
Qed.
Lemma ih_ty Γ x f : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat ] -> [ (Γ ,, tNat) ⊢ ren_term shift x : tNat ] -> [ Γ ⊢ accIhTy tNat NR tNat x f ].
Proof.
intros H Hx Hx'; pose proof (rel_ctx _ _ H Hx Hx') as C; apply tyProd; [now apply N_ty|]; apply tyProd; [now inversion C|now apply N_ty].
Qed.
Lemma acc0F_ty : [ ε ⊢ acc0F : accInvTy tNat NR tZero ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; pose proof (rel_ctx ε tZero C (tmZero _ C) (tmZero _ (N_ctx _ C))) as C2.
apply tmLam; [now apply N_ty|]; apply tmLam; [now inversion C2|].
assert (C3 : [ ⊢ (ε ,, tNat ,, accRel NR (tRel 0) tZero ,, tEmpty prop) ]) by (constructor; [exact C2|now constructor]).
refine (tmEmptyElim _ prop (tAcc tNat NR (tRel 2)) (tRel 0) (acc_ty _ _ C3 (tmVar _ 2 tNat C3 (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_here ε tNat))))) _).
refine (tmConv _ _ _ _ (tmVar _ 0 _ C2 (ct_here _ (accRel NR (tRel 0) tZero))) _).
exact (NRa_cv _ tZero (tRel 1) C2 (tmZero _ C2) (v1 _ _ C2)).
Qed.
Lemma acc0_ty : [ ε ⊢ acc0 : tAcc tNat NR tZero ].
Proof. assert (C : [ ⊢ ε ]) by constructor; exact (tmAccIntro _ _ _ _ _ (N_ty _ C) (NR_ty _ C) (tmZero _ C) acc0F_ty). Qed.
Lemma accB_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ accB : elimAccHypTy tNat NR tNat ].
Proof.
intros C; pose proof (N_ctx _ C) as C1; pose proof (N_ctx _ C1) as C1'.
apply tmLam; [now apply N_ty|].
assert (I1 : [ (Γ ,, tNat) ⊢ accInvTy tNat NR (tRel 0) ]) by exact (inv_ty _ (tRel 0) C1 (v0 _ C) (v1 _ _ C1')).
apply tmLam; [exact I1|]; assert (C2 : [ ⊢ (Γ ,, tNat ,, accInvTy tNat NR (tRel 0)) ]) by now constructor.
assert (I2 : [ (Γ ,, tNat ,, accInvTy tNat NR (tRel 0)) ⊢ accIhTy tNat NR tNat (tRel 1) (tRel 0) ]).
{ refine (ih_ty _ (tRel 1) (tRel 0) C2 (v1 _ _ C2) _); exact (tmVar _ 2 tNat (N_ctx _ C2) (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_here Γ tNat)))). }
apply tmLam; [exact I2|]; apply tmSucc, tmZero; now constructor.
Qed.
(* the context of motives *)
Lemma mot_ctx Γ : [ ⊢ Γ ] -> [ ⊢ (Γ ,, tNat ,, accMotTy tNat NR) ].
Proof. intros C; pose proof (N_ctx _ C) as C1; constructor; [exact C1|exact (acc_ty _ (tRel 0) C1 (v0 _ C))]. Qed.
Lemma accel_ty : [ ε ⊢ tAccElim tNat NR tNat accB tZero acc0 : tNat ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; exact (tmAccElim _ _ _ tNat _ _ _ (N_ty _ C) (NR_ty _ C) (N_ty _ (mot_ctx _ C)) (accB_ty _ C) (tmZero _ C) acc0_ty).
Qed.
Theorem accel_red : [ tAccElim tNat NR tNat accB tZero acc0 ⤳* tSucc tZero ].
Proof.
etransitivity; [exact (redalg_one_step accElimIntro)|]; unfold accRed.
etransitivity; [exact (redalg_app (redalg_app (redalg_one_step BRed)))|]; etransitivity; [exact (redalg_app (redalg_one_step BRed))|exact (redalg_one_step BRed)].
Qed.
Theorem accel_norm : exists v, inhabited (isNf (tAccElim tNat NR tNat accB tZero acc0) v). Proof. exact (norm_tm _ _ _ accel_ty). Qed.
Theorem acc0_norm : exists v, inhabited (isNf acc0 v). Proof. exact (norm_tm _ _ _ acc0_ty). Qed.
(* elimination of a variable: normalizing, but stuck *)
Definition accv := tLambda (tAcc tNat NR tZero) (tAccElim tNat NR tNat accB tZero (tRel 0)).
Lemma accv_ty : [ ε ⊢ accv : tProd (tAcc tNat NR tZero) tNat ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; pose proof (acc_ty _ _ C (tmZero _ C)) as A; assert (C1 : [ ⊢ (ε ,, tAcc tNat NR tZero) ]) by now constructor.
apply tmLam; [exact A|].
exact (tmAccElim _ _ _ tNat _ _ _ (N_ty _ C1) (NR_ty _ C1) (N_ty _ (mot_ctx _ C1)) (accB_ty _ C1) (tmZero _ C1) (tmVar _ 0 _ C1 (ct_here ε (tAcc tNat NR tZero)))).
Qed.
Theorem accv_norm : exists v, inhabited (isNf accv v). Proof. exact (norm_tm _ _ _ accv_ty). Qed.
(* a motive which depends on the proof: every proof of accessibility is equal to itself, by elimination *)
Definition accT x := tAcc tNat NR x.
Definition accP := tId (accT (tRel 1)) (tRel 0) (tRel 0).
Definition accR := tLambda tNat (tLambda (accInvTy tNat NR (tRel 0)) (tLambda (accIhTy tNat NR accP (tRel 1) (tRel 0))
  (tRefl (accT (tRel 2)) (tAccIntro tNat NR (tRel 2) (tRel 1))))).
Definition accd p := tAccElim tNat NR accP accR tZero p.
Lemma id_ty Γ x p : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat ] -> [ Γ ⊢ p : accT x ] -> [ Γ ⊢ tId (accT x) p p ].
Proof. intros C Hx Hp; eapply tyUniv, tmId; [now apply acc_ty|exact Hp|exact Hp]. Qed.
Lemma accP_ty Γ : [ ⊢ Γ ] -> [ (Γ ,, tNat ,, accMotTy tNat NR) ⊢ accP ].
Proof. intros C; pose proof (mot_ctx _ C) as C2; exact (id_ty _ (tRel 1) (tRel 0) C2 (v1 _ _ C2) (tmVar _ 0 _ C2 (ct_here _ (accT (tRel 0))))). Qed.
Lemma accR_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ accR : elimAccHypTy tNat NR accP ].
Proof.
intros C; pose proof (N_ctx _ C) as C1; pose proof (N_ctx _ C1) as C1'.
assert (I1 : [ (Γ ,, tNat) ⊢ accInvTy tNat NR (tRel 0) ]) by exact (inv_ty _ (tRel 0) C1 (v0 _ C) (v1 _ _ C1')).
assert (C2 : [ ⊢ (Γ ,, tNat ,, accInvTy tNat NR (tRel 0)) ]) by now constructor.
pose proof (tmVar _ 2 tNat (N_ctx _ C2) (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_here Γ tNat)))) as V2.
pose proof (rel_ctx _ (tRel 1) C2 (v1 _ _ C2) V2) as C4.
assert (I2 : [ (Γ ,, tNat ,, accInvTy tNat NR (tRel 0)) ⊢ accIhTy tNat NR accP (tRel 1) (tRel 0) ]).
{ apply tyProd; [now apply N_ty|]; apply tyProd; [now inversion C4|]; pose proof (v1 _ _ C4) as W1.
  refine (id_ty _ (tRel 1) (tApp (tApp (tRel 2) (tRel 1)) (tRel 0)) C4 W1 _).
  (* the type of the recursive argument *)
  set (Δ := (Γ ,, tNat ,, accInvTy tNat NR (tRel 0) ,, tNat ,, accRel NR (tRel 0) (tRel 2))%ctx) in *.
  assert (W3 : [ Δ ⊢ tRel 3 : tNat ]) by exact (tmVar _ 3 tNat C4 (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_here Γ tNat))))).
  pose proof (rel_ctx _ (tRel 3) C4 W3 (tmVar _ 4 tNat (N_ctx _ C4) (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_here Γ tNat))))))) as C6.
  assert (J1 : [ (Δ ,, tNat) ⊢ tProd (accRel NR (tRel 0) (tRel 4)) (accT (tRel 1)) ]).
  { apply tyProd; [now inversion C6|apply acc_ty; [exact C6|exact (v1 _ _ C6)]]. }
  pose proof (tmApp _ (tRel 2) (tRel 1) tNat _ (N_ty _ C4) J1
    (tmVar _ 2 _ C4 (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_here _ (accInvTy tNat NR (tRel 0)))))) W1) as K1.
  assert (Rl : [ Δ ⊢ accRel NR (tRel 1) (tRel 3) ]) by (eapply tyUniv, NRa_ty; [exact C4|exact W3|exact W1]).
  refine (tmApp _ _ (tRel 0) (accRel NR (tRel 1) (tRel 3)) (accT (tRel 2)) Rl _ K1 (tmVar _ 0 _ C4 (ct_here _ (accRel NR (tRel 0) (tRel 2))))).
  assert (C5 : [ ⊢ (Δ ,, accRel NR (tRel 1) (tRel 3)) ]) by now constructor.
  exact (acc_ty _ (tRel 2) C5 (tmVar _ 2 tNat C5 (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_here _ tNat))))). }
apply tmLam; [now apply N_ty|]; apply tmLam; [exact I1|]; apply tmLam; [exact I2|].
assert (C3 : [ ⊢ (Γ ,, tNat ,, accInvTy tNat NR (tRel 0) ,, accIhTy tNat NR accP (tRel 1) (tRel 0)) ]) by now constructor.
pose proof (tmVar _ 2 tNat C3 (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_here Γ tNat)))) as X2.
refine (tmRefl _ _ _ (acc_ty _ _ C3 X2) (tmAccIntro _ _ _ _ _ (N_ty _ C3) (NR_ty _ C3) X2 _)).
exact (tmVar _ 1 _ C3 (ct_there _ _ _ _ (ct_here _ (accInvTy tNat NR (tRel 0))))).
Qed.
Lemma accd_ty Γ p : [ ⊢ Γ ] -> [ Γ ⊢ p : accT tZero ] -> [ Γ ⊢ accd p : tId (accT tZero) p p ].
Proof. intros C Hp; exact (tmAccElim _ _ _ accP _ _ _ (N_ty _ C) (NR_ty _ C) (accP_ty _ C) (accR_ty _ C) (tmZero _ C) Hp). Qed.
Theorem accd_red : [ accd acc0 ⤳* tRefl (accT tZero) acc0 ].
Proof.
etransitivity; [exact (redalg_one_step accElimIntro)|]; unfold accRed.
etransitivity; [exact (redalg_app (redalg_app (redalg_one_step BRed)))|]; etransitivity; [exact (redalg_app (redalg_one_step BRed))|exact (redalg_one_step BRed)].
Qed.
Theorem accd_norm : exists v, inhabited (isNf (accd acc0) v). Proof. exact (norm_tm _ _ _ (accd_ty _ _ cNil acc0_ty)). Qed.
Print Assumptions accel_norm. Print Assumptions accv_norm. Print Assumptions accd_norm.

(* Equality. It exists on the large type U, and eliminates into U: equal types are castable *)
Definition castT := tProd (tSort set) (tProd (tSort set) (tProd (tId (tSort set) (tRel 1) (tRel 0)) (tProd (tRel 2) (tRel 2)))).
Definition castP := tProd (tRel 4) (tRel 2).
Definition cast := tLambda (tSort set) (tLambda (tSort set) (tLambda (tId (tSort set) (tRel 1) (tRel 0))
  (tIdElim (tSort set) (tRel 2) castP (tLambda (tRel 2) (tRel 0)) (tRel 1) (tRel 0)))).
Lemma U_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ tSort set ]. Proof. now constructor. Qed.
Lemma U_ctx Γ : [ ⊢ Γ ] -> [ ⊢ (Γ ,, tSort set) ]. Proof. intros H; constructor; [exact H|now apply U_ty]. Qed.
Lemma cast_ty : [ ε ⊢ cast : castT ].
Proof.
assert (C2 : [ ⊢ (ε ,, tSort set ,, tSort set) ]) by (do 2 apply U_ctx; constructor).
assert (I2 : [ (ε ,, tSort set ,, tSort set) ⊢ tId (tSort set) (tRel 1) (tRel 0) ]).
{ eapply tyUniv; apply tmId; [now apply U_ty|exact (tmVar _ 1 _ C2 (ct_there _ _ _ _ (ct_here ε (tSort set))))|exact (tmVar _ 0 _ C2 (ct_here _ (tSort set)))]. }
assert (C3 : [ ⊢ (ε ,, tSort set ,, tSort set ,, tId (tSort set) (tRel 1) (tRel 0)) ]) by now constructor.
pose proof (tmVar _ 2 _ C3 (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_here ε (tSort set))))) as VA.
pose proof (tmVar _ 1 _ C3 (ct_there _ _ _ _ (ct_here _ (tSort set)))) as VB.
pose proof (tmVar _ 0 _ C3 (ct_here _ (tId (tSort set) (tRel 1) (tRel 0)))) as VE; pose proof (U_ctx _ C3) as C4.
do 2 (apply tmLam; [apply U_ty; try apply U_ctx; constructor|]); apply tmLam; [exact I2|].
refine (tmIdElim _ (tSort set) (tRel 2) castP _ (tRel 1) (tRel 0) (U_ty _ C3) VA _ _ VB VE).
- match goal with |- wfT ?D _ => assert (C5 : [ ⊢ D ]) end.
  { constructor; [exact C4|]; eapply tyUniv; apply tmId; [now apply U_ty|exact (tmVar _ 3 _ C4 (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_here ε (tSort set))))))|exact (tmVar _ 0 _ C4 (ct_here _ (tSort set)))]. }
  assert (A5 : [ (ε ,, tSort set ,, tSort set ,, tId (tSort set) (tRel 1) (tRel 0) ,, tSort set ,, tId (tSort set) (tRel 3) (tRel 0)) ⊢ tRel 4 ]).
  { eapply tyUniv; exact (tmVar _ 4 _ C5 (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_here ε (tSort set))))))). }
  apply tyProd; [exact A5|]; eapply tyUniv; refine (tmVar _ 2 _ _ (ct_there _ _ _ _ (ct_there _ _ _ _ (ct_here _ (tSort set))))); constructor; [exact C5|exact A5].
- pose proof (tyUniv _ _ _ VA) as TA; refine (tmLam _ (tRel 2) (tRel 3) _ TA _).
  refine (tmVar _ 0 _ _ (ct_here _ (tRel 2))); constructor; [exact C3|exact TA].
Qed.
Definition castN := tApp (tApp (tApp (tApp cast tNat) tNat) (tRefl (tSort set) tNat)) tZero.
Theorem castN_red : [ castN ⤳* tZero ].
Proof.
unfold castN, cast.
etransitivity; [exact (redalg_app (redalg_app (redalg_app (redalg_one_step BRed))))|].
etransitivity; [exact (redalg_app (redalg_app (redalg_one_step BRed)))|].
etransitivity; [exact (redalg_app (redalg_one_step BRed))|].
etransitivity; [exact (redalg_app (redalg_one_step idElimRefl))|exact (redalg_one_step BRed)].
Qed.
Theorem cast_norm : exists v, inhabited (isNf cast v). Proof. exact (norm_tm _ _ _ cast_ty). Qed.
(* a motive which depends on the proof, for a variable: the eliminator is stuck but normalizes *)
Definition selfP := tId (tId tNat tZero (tRel 1)) (tRel 0) (tRel 0).
Definition selfe := tLambda tNat (tLambda (tId tNat tZero (tRel 0))
  (tIdElim tNat tZero selfP (tRefl (tId tNat tZero tZero) (tRefl tNat tZero)) (tRel 1) (tRel 0))).
Lemma IdN_ty Γ x y : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat ] -> [ Γ ⊢ y : tNat ] -> [ Γ ⊢ tId tNat x y ].
Proof. intros H Hx Hy; eapply tyUniv; apply tmId; [now apply N_ty|exact Hx|exact Hy]. Qed.
Lemma selfe_ty : [ ε ⊢ selfe : tProd tNat (tProd (tId tNat tZero (tRel 0)) (tId (tId tNat tZero (tRel 1)) (tRel 0) (tRel 0))) ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; pose proof (N_ctx _ C) as C1.
assert (I : forall Γ, [ ⊢ Γ ] -> [ (Γ ,, tNat) ⊢ tId tNat tZero (tRel 0) ]) by (intros Γ H; apply IdN_ty; [now apply N_ctx|now apply tmZero, N_ctx|now apply v0]).
assert (C2 : forall Γ, [ ⊢ Γ ] -> [ ⊢ (Γ ,, tNat ,, tId tNat tZero (tRel 0)) ]) by (intros Γ H; constructor; [now apply N_ctx|now apply I]).
assert (E : forall Γ, [ ⊢ Γ ] -> [ (Γ ,, tNat ,, tId tNat tZero (tRel 0)) ⊢ tRel 0 : tId tNat tZero (tRel 1) ]).
{ intros Γ H; exact (tmVar _ 0 _ (C2 _ H) (ct_here _ (tId tNat tZero (tRel 0)))). }
apply tmLam; [now apply N_ty|]; apply tmLam; [now apply I|]; pose proof (C2 _ C) as D.
refine (tmIdElim _ tNat tZero selfP _ (tRel 1) (tRel 0) (N_ty _ D) (tmZero _ D) _ _ (v1 _ _ D) (E _ C)).
- eapply tyUniv; apply tmId; [|exact (E _ D)|exact (E _ D)]; apply IdN_ty; [exact (C2 _ D)|exact (tmZero _ (C2 _ D))|exact (v1 _ _ (C2 _ D))].
- apply tmRefl; [apply IdN_ty; [exact D|exact (tmZero _ D)|exact (tmZero _ D)]|]; apply tmRefl; [now apply N_ty|exact (tmZero _ D)].
Qed.
Theorem selfe_norm : exists v, inhabited (isNf selfe v). Proof. exact (norm_tm _ _ _ selfe_ty). Qed.
(* no closed proof that 0 is 1 *)
Theorem zero_one e : [ ε ⊢ e : tId tNat tZero (tSucc tZero) ] -> False.
Proof.
intros H; destruct (canonicity_id _ _ _ _ H) as [_ [K]]; apply eqNf_dnf in K; [discriminate K|constructor|do 2 constructor].
Qed.
Print Assumptions cast_norm. Print Assumptions selfe_norm. Print Assumptions zero_one.

(* Pairs. A type of U with a component in PROP: the natural numbers equal to 0, with its inhabitant *)
Definition Z0 := tSig tNat (tId tNat (tRel 0) tZero).
Definition z0 := tPair tNat (tId tNat (tRel 0) tZero) tZero (tRefl tNat tZero).
Lemma Z0_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ Z0 : tSort set ].
Proof.
intros H; apply (tmSig _ _ set _ prop); [now apply tmNat|]; apply tmId; [now apply N_ty, N_ctx|now apply v0|now apply tmZero, N_ctx].
Qed.
Lemma P0_ty Γ : [ ⊢ Γ ] -> [ (Γ ,, tNat) ⊢ tId tNat (tRel 0) tZero ].
Proof. intros H; apply IdN_ty; [now apply N_ctx|now apply v0|now apply tmZero, N_ctx]. Qed.
Lemma z0_ty : [ ε ⊢ z0 : Z0 ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; refine (tmPair _ _ _ _ _ (N_ty _ C) (P0_ty _ C) (tmZero _ C) _).
exact (tmRefl _ _ _ (N_ty _ C) (tmZero _ C)).
Qed.
Theorem z0_norm : exists v, inhabited (isNf z0 v). Proof. exact (norm_tm _ _ _ z0_ty). Qed.
(* surjective pairing for a variable: the two functions have the same normal form, up to eta *)
Lemma Z0_eta : [ ε ⊢ tLambda Z0 (tPair tNat (tId tNat (tRel 0) tZero) (tFst (tRel 0)) (tSnd (tRel 0))) ≡ tLambda Z0 (tRel 0) : tProd Z0 Z0 ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; pose proof (tyUniv _ _ _ (Z0_ty _ C)) as HZ; assert (C1 : [ ⊢ (ε ,, Z0) ]) by now constructor.
apply (cqLam _ _ _ _ _ _ Z0 HZ (ceRefl _ _ HZ) (ceRefl _ _ HZ)).
exact (cqPairEta _ _ _ _ (N_ty _ C1) (P0_ty _ C1) (tmVar _ 0 Z0 C1 (ct_here ε Z0))).
Qed.
Theorem Z0_eta_nf : cv (tLambda Z0 (tPair tNat (tId tNat (tRel 0) tZero) (tFst (tRel 0)) (tSnd (tRel 0)))) (tLambda Z0 (tRel 0)).
Proof. exact (conv_tm _ _ _ _ Z0_eta). Qed.
(* pointed types: a large type of pairs, whose second component has the first one as type *)
Definition Pt := tSig (tSort set) (tRel 0).
Definition ptN := tPair (tSort set) (tRel 0) tNat (tSucc tZero).
Lemma El_ty Γ : [ ⊢ Γ ] -> [ (Γ ,, tSort set) ⊢ tRel 0 ].
Proof. intros H; eapply tyUniv; exact (tmVar _ 0 _ (U_ctx _ H) (ct_here Γ (tSort set))). Qed.
Lemma ptN_ty : [ ε ⊢ ptN : Pt ].
Proof. assert (C : [ ⊢ ε ]) by constructor; exact (tmPair _ _ _ _ _ (U_ty _ C) (El_ty _ C) (tmNat _ C) (tmSucc _ _ (tmZero _ C))). Qed.
(* the second projection is a natural number, by conversion with the first one *)
Lemma ptN_snd_ty : [ ε ⊢ tSnd ptN : tNat ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; refine (tmConv _ _ _ _ (tmSnd _ _ _ _ (U_ty _ C) (El_ty _ C) ptN_ty) (ceUniv _ _ _ _ _)).
exact (cqFstBeta _ _ _ _ _ (U_ty _ C) (El_ty _ C) (tmNat _ C) (tmSucc _ _ (tmZero _ C))).
Qed.
Theorem ptN_snd_red : [ tSnd ptN ⤳* tSucc tZero ]. Proof. exact (redalg_one_step sndPair). Qed.
Theorem ptN_snd_nf : ∑ n, [ tSnd ptN ⇊ qNat n ]. Proof. exact (canonicity _ ptN_snd_ty). Qed.
Print Assumptions z0_norm. Print Assumptions Z0_eta_nf. Print Assumptions ptN_snd_nf.
