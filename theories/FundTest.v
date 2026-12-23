(* Examples. Proofs are irrelevant, hence are not normalised by the model, but their types are.
   An impredicative term: the polymorphic identity on PROP, applied to its own type. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Import Typing Main.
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
(* it is convertible to the identity, as all proofs of the same proposition *)
Theorem self_cv : [ ε ⊢ tApp (tApp idt IdT set) idt prop ≡ idt : IdT @ prop ]. Proof. exact (cqIrr _ _ _ _ self_ty idt_ty). Qed.
Theorem IdT_norm : exists v, inhabited (isNf IdT v). Proof. exact (norm_tm _ _ _ IdT_ty). Qed.
Print Assumptions IdT_norm.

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
Theorem exf_norm : exists v, inhabited (isNf exf v). Proof. exact (norm_tm _ _ _ exf_ty). Qed.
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
Theorem ind_1_red : [ tNatElim prop EE ide (tLambda tNat set (tLambda EE prop (tRel 0))) (tSucc tZero) ⤳* ide ].
Proof.
etransitivity; [exact (redalg_one_step natElimSucc)|]; etransitivity; [exact (redalg_app (redalg_one_step BRed))|].
etransitivity; [exact (redalg_one_step BRed)|]; exact (redalg_one_step natElimZero).
Qed.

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
Theorem BigT_norm : exists v, inhabited (isNf BigT v). Proof. exact (norm_tm _ _ _ BigT_ty). Qed.
Print Assumptions BigT_norm.

Lemma N_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ tNat @ set ]. Proof. now constructor. Qed.
Lemma N_ctx Γ : [ ⊢ Γ ] -> [ ⊢ (Γ ,, tNat @ set) ]. Proof. intros H; constructor; [exact H|now apply N_ty]. Qed.
Lemma v0 Γ : [ ⊢ Γ ] -> [ (Γ ,, tNat @ set) ⊢ tRel 0 : tNat @ set ]. Proof. intros H; exact (tmVar _ 0 tNat set (N_ctx _ H) (in_here Γ tNat set)). Qed.
Lemma v1 Γ B s : [ ⊢ (Γ ,, tNat @ set ,, B @ s) ] -> [ (Γ ,, tNat @ set ,, B @ s) ⊢ tRel 1 : tNat @ set ].
Proof. intros H; exact (tmVar _ 1 tNat set H (in_there _ _ _ _ _ (in_here Γ tNat set))). Qed.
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
{ apply tyUniv; apply (tmId _); [now apply U_ty|exact (tmVar _ 1 _ _ C2 (in_there _ _ _ _ _ (in_here ε (tSort set) set)))|exact (tmVar _ 0 _ _ C2 (in_here _ (tSort set) set))]. }
assert (C3 : [ ⊢ (ε ,, tSort set @ set ,, tSort set @ set ,, tId (tSort set) (tRel 1) (tRel 0) @ prop) ]) by now constructor.
pose proof (tmVar _ 2 _ _ C3 (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here ε (tSort set) set)))) as VA.
pose proof (tmVar _ 1 _ _ C3 (in_there _ _ _ _ _ (in_here _ (tSort set) set))) as VB.
pose proof (tmVar _ 0 _ _ C3 (in_here _ (tId (tSort set) (tRel 1) (tRel 0)) prop)) as VE; pose proof (U_ctx _ C3) as C4.
do 2 (apply tmLam; [apply U_ty; try apply U_ctx; constructor|]); apply tmLam; [exact I2|].
refine (tmIdElim _ set (tSort set) (tRel 2) castP _ (tRel 1) (tRel 0) (U_ty _ C3) VA _ _ VB VE).
- match goal with |- wfT ?D _ _ => assert (C5 : [ ⊢ D ]) end.
  { constructor; [exact C4|]; apply tyUniv; apply (tmId _); [now apply U_ty|exact (tmVar _ 3 _ _ C4 (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here ε (tSort set) set)))))|exact (tmVar _ 0 _ _ C4 (in_here _ (tSort set) set))]. }
  assert (A5 : [ (ε ,, tSort set @ set ,, tSort set @ set ,, tId (tSort set) (tRel 1) (tRel 0) @ prop ,, tSort set @ set ,, tId (tSort set) (tRel 3) (tRel 0) @ prop) ⊢ tRel 4 @ set ]).
  { apply tyUniv; exact (tmVar _ 4 _ _ C5 (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here ε (tSort set) set)))))). }
  apply tyProd; [exact A5|]; apply tyUniv; refine (tmVar _ 2 _ _ _ (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here _ (tSort set) set)))); constructor; [exact C5|exact A5].
- pose proof (tyUniv _ _ _ VA) as TA; refine (tmLam _ (tRel 2) set (tRel 3) set _ TA _).
  refine (tmVar _ 0 _ _ _ (in_here _ (tRel 2) set)); constructor; [exact C3|exact TA].
Qed.
(* it computes as soon as both types are convertible, whatever the proof is: here, any term *)
Definition castN e := tApp (tApp (tApp (tApp cast tNat set) tNat set) e prop) tZero set.
Theorem castN_red e : [ castN e ⤳* tZero ].
Proof.
unfold castN, cast.
etransitivity; [exact (redalg_app (redalg_app (redalg_app (redalg_one_step BRed))))|].
etransitivity; [exact (redalg_app (redalg_app (redalg_one_step BRed)))|].
etransitivity; [exact (redalg_app (redalg_one_step BRed))|].
etransitivity; [exact (redalg_app (redalg_idElim_eval ltac:(reflexivity) dnf_tNat ltac:(reflexivity) dnf_tNat eq_refl))|exact (redalg_one_step BRed)].
Qed.
Theorem cast_norm : exists v, inhabited (isNf cast v). Proof. exact (norm_tm _ _ _ cast_ty). Qed.
Lemma IdN_ty Γ x y : [ ⊢ Γ ] -> [ Γ ⊢ x : tNat @ set ] -> [ Γ ⊢ y : tNat @ set ] -> [ Γ ⊢ tId tNat x y @ prop ].
Proof. intros H Hx Hy; apply tyUniv; apply tmId; [now apply N_ty|exact Hx|exact Hy]. Qed.
(* a relevant term which depends on a proof does not see it: transport along any two proofs, for variables *)
Definition fam := tProd (tId tNat tZero tZero) prop (tSort set).
Lemma fam_cv Γ F p q : [ Γ ⊢ F : fam @ set ] -> [ Γ ⊢ p : tId tNat tZero tZero @ prop ] -> [ Γ ⊢ q : tId tNat tZero tZero @ prop ] -> [ Γ ⊢ tApp F p prop ≡ tApp F q prop : tSort set @ set ].
Proof.
intros HF Hp Hq; assert (C : [ ⊢ Γ ]) by exact (Datatypes.fst (Datatypes.snd (Datatypes.snd wf_ctx)) _ _ _ _ HF).
pose proof (IdN_ty _ _ _ C (tmZero _ C) (tmZero _ C)) as I.
refine (cqApp _ _ _ _ _ _ prop (tSort set) set I _ (cqRefl _ _ _ _ HF) (cqIrr _ _ _ _ Hp Hq)); constructor; now constructor.
Qed.
(* transport along a variable e : 0 = 0 computes to the branch *)
Lemma varJ : [ (ε ,, tId tNat tZero tZero @ prop) ⊢ tIdElim tNat tZero tNat (tSucc tZero) tZero (tRel 0) ≡ tSucc tZero : tNat @ set ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; pose proof (IdN_ty _ _ _ C (tmZero _ C) (tmZero _ C)) as I.
assert (D : [ ⊢ (ε ,, tId tNat tZero tZero @ prop) ]) by (now constructor); pose proof (tmZero _ D) as Z.
refine (cqIdBeta _ set tNat tZero tNat _ tZero _ (N_ty _ D) Z Z (cqRefl _ _ _ _ Z) _ (tmSucc _ _ Z) (tmVar _ 0 _ _ D (in_here ε (tId tNat tZero tZero) prop))).
apply N_ty; constructor; [now apply N_ctx|]; apply IdN_ty; [now apply N_ctx|apply tmZero; now apply N_ctx|now apply v0].
Qed.
(* no closed proof that 0 is 1 *)
Theorem zero_one e : [ ε ⊢ e : tId tNat tZero (tSucc tZero) @ prop ] -> False.
Proof.
intros H; destruct (canonicity_id _ _ _ _ (tmZero _ cNil) (tmSucc _ _ (tmZero _ cNil)) H) as [K]; apply eqNf_dnf in K; [discriminate K|constructor|do 2 constructor].
Qed.
Print Assumptions cast_norm. Print Assumptions zero_one.

(* Pairs, with surjective pairing for a variable: the two functions have the same normal form, up to eta *)
Definition NN := tSig tNat tNat.
Lemma NN_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ NN @ set ]. Proof. intros H; apply tySig; [now apply N_ty|apply N_ty; now apply N_ctx]. Qed.
Lemma NN_eta : [ ε ⊢ tLambda NN set (tPair tNat tNat (tFst (tRel 0)) (tSnd (tRel 0))) ≡ tLambda NN set (tRel 0) : tProd NN set NN @ set ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; pose proof (NN_ty _ C) as HZ; assert (C1 : [ ⊢ (ε ,, NN @ set) ]) by now constructor.
apply (cqLam _ _ _ _ _ _ _ NN _ HZ (ceRefl _ _ _ HZ) (ceRefl _ _ _ HZ)).
exact (cqPairEta _ _ _ _ (N_ty _ C1) (N_ty _ (N_ctx _ C1)) (tmVar _ 0 NN set C1 (in_here ε NN set))).
Qed.
Theorem NN_eta_nf : inhabited (eqNf (tLambda NN set (tPair tNat tNat (tFst (tRel 0)) (tSnd (tRel 0)))) (tLambda NN set (tRel 0))).
Proof. exact (conv_tm _ _ _ _ NN_eta). Qed.
(* pointed types: a large type of pairs, whose second component has the first one as type *)
Definition Pt := tSig (tSort set) (tRel 0).
Definition ptN := tPair (tSort set) (tRel 0) tNat (tSucc tZero).
Lemma El_ty Γ : [ ⊢ Γ ] -> [ (Γ ,, tSort set @ set) ⊢ tRel 0 @ set ].
Proof. intros H; apply tyUniv; exact (tmVar _ 0 _ _ (U_ctx _ H) (in_here Γ (tSort set) set)). Qed.
Lemma ptN_ty : [ ε ⊢ ptN : Pt @ set ].
Proof. assert (C : [ ⊢ ε ]) by constructor; exact (tmPair _ _ _ _ _ (U_ty _ C) (El_ty _ C) (tmNat _ C) (tmSucc _ _ (tmZero _ C))). Qed.
(* the second projection is a natural number, by conversion with the first one *)
Lemma ptN_snd_ty : [ ε ⊢ tSnd ptN : tNat @ set ].
Proof.
assert (C : [ ⊢ ε ]) by constructor; refine (tmConv _ _ _ _ _ (tmSnd _ _ _ _ (U_ty _ C) (El_ty _ C) ptN_ty) (ceUniv _ _ _ _ _)).
exact (cqFstBeta _ _ _ _ _ (U_ty _ C) (El_ty _ C) (tmNat _ C) (tmSucc _ _ (tmZero _ C))).
Qed.
Theorem ptN_snd_red : [ tSnd ptN ⤳* tSucc tZero ]. Proof. exact (redalg_one_step sndPair). Qed.
Theorem ptN_snd_nf : ∑ n, [ tSnd ptN ⇊ qNat n ]. Proof. exact (canonicity _ ptN_snd_ty). Qed.
Print Assumptions NN_eta_nf. Print Assumptions ptN_snd_nf.

(* Proofs themselves need not normalise: the counterexample of Abel and Coquand (Failure of normalization in impredicative type
   theory with proof-irrelevant propositional equality). If all propositions are equal, transport gives a proof which reduces to itself. *)
Definition EqP := tProd (tSort prop) set (tProd (tSort prop) set (tId (tSort prop) (tRel 1) (tRel 0))).
Definition I2 := tProd IdT prop IdT.
Definition dl := tLambda IdT prop (tApp (tApp (tApp (tRel 0) I2 set) (tLambda IdT prop (tRel 0)) prop) (tRel 0) prop).
Definition om := tLambda (tSort prop) set (tLambda (tRel 0) prop (tIdElim (tSort prop) I2 (tRel 1) dl (tRel 1) (tApp (tApp (tRel 2) I2 set) (tRel 1) set))).
Definition Om := tApp dl om prop.
Definition CP := ε ,, EqP @ prop.
Section Loop.
Notation "Γ ,,p" := (Γ ,, tSort prop @ set) (at level 20).
Lemma P_ctx Γ : [ ⊢ Γ ] -> [ ⊢ Γ ,,p ]. Proof. intros H; constructor; [exact H|now apply PROP_ty]. Qed.
Lemma p0 Γ : [ ⊢ Γ ] -> [ Γ ,,p ⊢ tRel 0 : tSort prop @ set ]. Proof. intros H; exact (tmVar _ 0 _ _ (P_ctx _ H) (in_here Γ (tSort prop) set)). Qed.
(* the types above are propositions in any context *)
Lemma IdT_tyG Γ : [ ⊢ Γ ] -> [ Γ ⊢ IdT : tSort prop @ set ].
Proof.
intros H; pose proof (p0 _ H) as X; apply tmProdProp; [now apply PROP_ty|]; apply tmProdProp; [now apply tyUniv|].
refine (tmVar _ 1 _ _ _ (in_there _ _ _ _ _ (in_here Γ (tSort prop) set))); constructor; [now apply P_ctx|now apply tyUniv].
Qed.
Lemma IdT_ctx Γ : [ ⊢ Γ ] -> [ ⊢ (Γ ,, IdT @ prop) ]. Proof. intros H; constructor; [exact H|now apply tyUniv, IdT_tyG]. Qed.
Lemma I2_tyG Γ : [ ⊢ Γ ] -> [ Γ ⊢ I2 : tSort prop @ set ].
Proof. intros H; apply tmProdProp; [now apply tyUniv, IdT_tyG|now apply IdT_tyG, IdT_ctx]. Qed.
Lemma appT Γ z X : [ Γ ⊢ z : IdT @ prop ] -> [ Γ ⊢ X : tSort prop @ set ] -> [ Γ ⊢ tApp z X set : Imp X @ prop ].
Proof.
intros Hz HX; assert (C : [ ⊢ Γ ]) by exact (Datatypes.fst (Datatypes.snd (Datatypes.snd wf_ctx)) _ _ _ _ HX); pose proof (p0 _ C) as X0.
assert (E : (Imp (tRel 0))[X..] = Imp X) by (cbn; now rewrite (rinstInst'_term shift X)).
refine (eq_rect _ (fun T => [ Γ ⊢ tApp z X set : T @ prop ]) (tmApp _ z X (tSort prop) set (Imp (tRel 0)) prop (PROP_ty _ C) _ Hz HX) _ E).
apply tyUniv, tmProdProp; [now apply tyUniv|]; refine (tmVar _ 1 _ _ _ (in_there _ _ _ _ _ (in_here Γ (tSort prop) set))); constructor; [now apply P_ctx|now apply tyUniv].
Qed.
Lemma dl_ty Γ : [ ⊢ Γ ] -> [ Γ ⊢ dl : I2 @ prop ].
Proof.
intros H; pose proof (IdT_ctx _ H) as C1; pose proof (IdT_ctx _ C1) as C2; pose proof (tyUniv _ _ _ (IdT_tyG _ H)) as T0; pose proof (tyUniv _ _ _ (IdT_tyG _ C1)) as T1; pose proof (tyUniv _ _ _ (IdT_tyG _ C2)) as T2.
pose proof (tmVar _ 0 _ _ C1 (in_here Γ IdT prop)) as Z; pose proof (tyUniv _ _ _ (I2_tyG _ C1)) as J1; apply (tmLam _ IdT prop IdT prop); [exact T0|].
refine (tmApp _ _ _ IdT prop IdT prop T1 T2 _ Z); refine (tmApp _ _ _ I2 prop I2 prop J1 _ (appT _ _ I2 Z (I2_tyG _ C1)) (tmLam _ IdT prop IdT prop _ T1 (tmVar _ 0 _ _ C2 (in_here _ IdT prop)))).
apply tyUniv, I2_tyG; now constructor.
Qed.
Lemma EqI_ty Γ : [ ⊢ Γ ] -> [ Γ ,,p ,,p ⊢ tId (tSort prop) (tRel 1) (tRel 0) : tSort prop @ set ].
Proof.
intros H; pose proof (P_ctx _ H) as C1; pose proof (P_ctx _ C1) as C2; apply tmId; [now apply PROP_ty|exact (tmVar _ 1 _ _ C2 (in_there _ _ _ _ _ (in_here Γ (tSort prop) set)))|now apply p0].
Qed.
Lemma CP_ok : [ ⊢ CP ].
Proof. assert (C : [ ⊢ ε ]) by constructor; pose proof (P_ctx _ C) as C1; constructor; [exact C|]; apply tyProd; [now apply PROP_ty|]; apply tyProd; [now apply PROP_ty|]; apply tyUniv; now apply EqI_ty. Qed.
Lemma om_ty : [ CP ⊢ om : IdT @ prop ].
Proof.
pose proof CP_ok as C; pose proof (P_ctx _ C) as C1; pose proof (p0 _ C) as X0; assert (C2 : [ ⊢ (CP ,,p ,, tRel 0 @ prop) ]) by (constructor; [exact C1|now apply tyUniv]).
apply tmLam; [now apply PROP_ty|]; apply tmLam; [now apply tyUniv|].
pose proof (tmVar _ 1 _ _ C2 (in_there _ _ _ _ _ (in_here CP (tSort prop) set))) as A; pose proof (I2_tyG _ C2) as J; pose proof (PROP_ty _ C2) as PT; pose proof (P_ctx _ C2) as C3; pose proof (I2_tyG _ C3) as J3.
refine (tmIdElim _ prop (tSort prop) I2 (tRel 1) dl (tRel 1) _ PT J _ (dl_ty _ C2) A _).
- assert (C4 : [ ⊢ (CP ,,p ,, tRel 0 @ prop ,,p ,, tId (tSort prop) I2 (tRel 0) @ prop) ]) by (constructor; [exact C3|]; apply tyUniv, tmId; [now apply PROP_ty|exact J3|now apply p0]).
  apply tyUniv; exact (tmVar _ 1 _ _ C4 (in_there _ _ _ _ _ (in_here _ (tSort prop) set))).
- pose proof (tmVar _ 2 _ _ C2 (in_there _ _ _ _ _ (in_there _ _ _ _ _ (in_here ε EqP prop)))) as Hh.
  assert (F1 : [ (CP ,,p ,, tRel 0 @ prop ,,p) ⊢ tProd (tSort prop) set (tId (tSort prop) (tRel 1) (tRel 0)) @ prop ]) by (apply tyProd; [now apply PROP_ty|now apply tyUniv, EqI_ty]).
  refine (tmApp _ _ _ (tSort prop) set (tId (tSort prop) I2 (tRel 0)) prop PT _ (tmApp _ _ _ (tSort prop) set _ prop PT F1 Hh J) A).
  apply tyUniv, tmId; [now apply PROP_ty|exact J3|now apply p0].
Qed.
Theorem Om_ty : [ CP ⊢ Om : IdT @ prop ].
Proof.
pose proof CP_ok as C; exact (tmApp _ _ _ IdT prop IdT prop (tyUniv _ _ _ (IdT_tyG _ C)) (tyUniv _ _ _ (IdT_tyG _ (IdT_ctx _ C))) (dl_ty _ C) om_ty).
Qed.
End Loop.
Lemma I2_dnf : dnf I2. Proof. repeat constructor. Qed.
Theorem Om_loop : ∑ t, [ Om ⤳ t ] × [ t ⤳* Om ].
Proof.
eexists; split; [exact BRed|]; cbn.
etransitivity; [exact (redalg_app (redalg_app (redalg_one_step BRed)))|]; cbn.
etransitivity; [exact (redalg_app (redalg_one_step BRed))|]; cbn.
exact (redalg_app (redalg_idElim_eval ltac:(reflexivity) I2_dnf ltac:(reflexivity) I2_dnf eq_refl)).
Qed.
Print Assumptions Om_ty. Print Assumptions Om_loop.
