(* Subject reduction for declarative typing, for weak-head and for deep reduction: a well-typed term is convertible to its reducts.
   The proof is by induction on typing. Rules of computation use the injectivity of type formers; the typing of reducts comes from
   Presup.v; and transport computes on convertible endpoints because conversion is complete. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Import Typing Decl Strong Presup TypedFund Main.
Notation pr := Datatypes.pair.
Local Notation ex := inhabits.

(** * Inversion of typing, for constructors *)
Definition gen Γ s t T : Prop := match t with
  | tLambda A sA b => exists B, inhabited ([ Γ ⊢ A @ sA ] * [ (Γ ,, A @ sA) ⊢ b : B @ s ] * [ Γ ⊢ tProd A sA B ≡ T @ s ])
  | tPair A B a b => s = set /\ inhabited ([ Γ ⊢ A @ set ] * [ (Γ ,, A @ set) ⊢ B @ set ] * [ Γ ⊢ a : A @ set ] * [ Γ ⊢ b : B[a..] @ set ] * [ Γ ⊢ tSig A B ≡ T @ set ])
  | tSucc n => inhabited ([ Γ ⊢ n : tNat @ set ])
  | _ => True end.
Lemma typing_gen Γ s t T : [ Γ ⊢ t : T @ s ] -> gen Γ s t T.
Proof.
intros H; induction H; try exact I; cbn.
- match goal with HA : [ Γ ⊢ A @ _ ], Ht : [ _ ⊢ t : B @ _ ] |- _ => destruct (tm_ty Ht) as [HB]; exists B; constructor; exact (pr (pr HA Ht) (ceRefl _ _ _ (tyProd _ _ _ _ _ HA HB))) end.
- constructor; assumption.
- split; [reflexivity|]; constructor; repeat split; try assumption; apply ceRefl, tySig; assumption.
- match goal with E : [ Γ ⊢ A ≡ B @ _ ] |- _ => destruct t; try exact I; cbn in *; [destruct IHwfE as [C [(K&E')]]; exists C; constructor; exact (pr K (ceTrans _ _ _ _ _ E' E))|assumption|
    destruct IHwfE as [-> [(K&E')]]; split; [reflexivity|]; constructor; exact (pr K (ceTrans _ _ _ _ _ E' E))] end.
Qed.

(** * One step of reduction *)
Definition srT Γ s A : Prop := forall d A', OneRedAlg (deep := d) A A' -> inhabited ([ Γ ⊢ A ≡ A' @ s ]).
Definition srE Γ s t T : Prop := forall d u, OneRedAlg (deep := d) t u -> inhabited ([ Γ ⊢ t ≡ u : T @ s ]).
Lemma beta_app Γ A sA B sB A1 t a : [ Γ ⊢ tLambda A1 sA t : tProd A sA B @ sB ] -> [ Γ ⊢ a : A @ sA ] -> inhabited ([ Γ ⊢ tApp (tLambda A1 sA t) a sA ≡ t[a..] : B[a..] @ sB ]).
Proof.
intros Hf Ha; destruct (typing_gen _ _ _ _ Hf) as (B1&[((H1&Ht)&E)]); destruct (injectivity_prod E) as (_&[(_&EA)]&[(_&EB)]); constructor.
exact (cqBeta _ _ _ _ _ _ _ H1 (tmConv _ _ _ _ _ Ht EB) (tmConv _ _ _ _ _ Ha (ceSym _ _ _ _ EA))).
Qed.
Lemma beta_fst Γ A B A1 B1 a b : [ Γ ⊢ tPair A1 B1 a b : tSig A B @ set ] -> inhabited ([ Γ ⊢ tFst (tPair A1 B1 a b) ≡ a : A @ set ]).
Proof.
intros Hp; destruct (typing_gen _ _ _ _ Hp) as [_ [((((H1&H2)&Ha)&Hb)&E)]]; destruct (injectivity_sig E) as ([(_&EA)]&_); constructor.
exact (cqConv _ _ _ _ _ _ (cqFstBeta _ _ _ _ _ H1 H2 Ha Hb) EA).
Qed.
Lemma beta_snd Γ A B A1 B1 a b : [ Γ ⊢ tPair A1 B1 a b : tSig A B @ set ] -> inhabited ([ Γ ⊢ tSnd (tPair A1 B1 a b) ≡ b : B[(tFst (tPair A1 B1 a b))..] @ set ]).
Proof.
intros Hp; destruct (typing_gen _ _ _ _ Hp) as [_ [((((H1&H2)&Ha)&Hb)&E)]]; destruct (injectivity_sig E) as (_&EB).
destruct (cT_one EB (cE_refl (ex (tmFst _ _ _ _ H1 H2 (tmPair _ _ _ _ _ H1 H2 Ha Hb))))) as [(_&K)]; constructor.
exact (cqConv _ _ _ _ _ _ (cqSndBeta _ _ _ _ _ H1 H2 Ha Hb) K).
Qed.
Lemma beta_id Γ s A x P h y e : [ Γ ⊢ A @ set ] -> [ Γ ⊢ x : A @ set ] -> [ (Γ ,, A @ set ,, idMotTy A x @ prop) ⊢ P @ s ] -> [ Γ ⊢ h : P[(tRefl A x) .: x..] @ s ] ->
  [ Γ ⊢ y : A @ set ] -> [ Γ ⊢ e : tId A x y @ prop ] -> dnf x -> dnf y -> eqnf x y -> inhabited ([ Γ ⊢ tIdElim A x P h y e ≡ h : P[e .: y..] @ s ]).
Proof.
intros HA Hx HP Hh Hy He Nx Ny N; refine (idElim_red (ex HA) (strong_tm Hx) (strong_tm Hy) _ (ex HP) (ex Hh) (ex He)).
constructor; exists x y; [split; [reflexivity|assumption]|split; [reflexivity|assumption]|exact N].
Qed.

(* the use of an induction hypothesis on the subterm which is reduced *)
Ltac ih := match goal with
| IH : srT _ _ ?A, R : OneRedAlg ?A _ |- _ => destruct (IH _ _ R) as [?]; clear IH
| IH : srE _ _ ?A _, R : OneRedAlg ?A _ |- _ => destruct (IH _ _ R) as [?]; clear IH end.
Ltac rf := first [eassumption|eapply ceRefl; eassumption|eapply cqRefl; eassumption].
Theorem step_sr : (forall Γ, [ ⊢ Γ ] -> True) * ((forall Γ s A, [ Γ ⊢ A @ s ] -> srT Γ s A) * ((forall Γ s t A, [ Γ ⊢ t : A @ s ] -> srE Γ s t A) *
  ((forall Γ s A B, [ Γ ⊢ A ≡ B @ s ] -> True) * (forall Γ s t u A, [ Γ ⊢ t ≡ u : A @ s ] -> True)))).
Proof.
apply (typing_r (fun _ => True) srT srE (fun _ _ _ _ => True) (fun _ _ _ _ _ => True)); intros; try exact I; intros d u' Red.
(* conversion, and types in a universe *)
all: try solve [ih; constructor; first [eapply cqConv; eassumption|eapply ceUniv; eassumption]].
(* congruences *)
all: inversion Red; subst; try solve [ih; constructor; first
  [eapply ceProd; rf|eapply ceSig; rf|eapply cqProdSet; rf|eapply cqProdProp; rf|eapply cqLam; rf|eapply cqApp; rf|eapply cqSucc; rf|eapply cqElim; rf|eapply cqEmptyElim; rf
  |eapply cqId; rf|eapply cqIdRefl; rf|eapply cqIdElim; rf|eapply cqSig; rf|eapply cqPair; rf|eapply cqFst; rf|eapply cqSnd; rf]].
(* computation *)
- eapply beta_app; eassumption.
- constructor; now apply cqElimZ.
- match goal with H : [ _ ⊢ tSucc _ : _ @ _ ] |- _ => destruct (typing_gen _ _ _ _ H) as [Hn] end; constructor; now apply cqElimS.
- now apply beta_id.
- eapply beta_fst; eassumption.
- eapply beta_snd; eassumption.
Qed.

(** * Subject reduction *)
Theorem subject_reduction d Γ s t u A : [ Γ ⊢ t : A @ s ] -> RedClosureAlg (deep := d) t u -> inhabited ([ Γ ⊢ t ≡ u : A @ s ] * [ Γ ⊢ u : A @ s ]).
Proof.
intros H R; induction R as [t|t t' u R1 R IH]; [constructor; exact (pr (cqRefl _ _ _ _ H) H)|].
destruct (Datatypes.fst (Datatypes.snd (Datatypes.snd step_sr)) _ _ _ _ H _ _ R1) as [E]; destruct (cv_cE E) as [((_&H')&_)]; destruct (IH H') as [(E'&K)].
constructor; exact (pr (cqTrans _ _ _ _ _ _ E E') K).
Qed.
Theorem subject_reduction_ty d Γ s A B : [ Γ ⊢ A @ s ] -> RedClosureAlg (deep := d) A B -> inhabited ([ Γ ⊢ A ≡ B @ s ] * [ Γ ⊢ B @ s ]).
Proof.
intros H R; induction R as [t|t t' u R1 R IH]; [constructor; exact (pr (ceRefl _ _ _ H) H)|].
destruct (Datatypes.fst (Datatypes.snd step_sr) _ _ _ H _ _ R1) as [E]; destruct (cv_cT E) as [((_&H')&_)]; destruct (IH H') as [(E'&K)].
constructor; exact (pr (ceTrans _ _ _ _ _ E E') K).
Qed.
(* with normalisation: a relevant term is convertible to its normal form, which is well typed *)
Theorem nf_tm Γ t A : [ Γ ⊢ t : A @ set ] -> exists v, inhabited (dnf v * [t ⇶* v] * [ Γ ⊢ t ≡ v : A @ set ] * [ Γ ⊢ v : A @ set ]).
Proof.
intros H; destruct (norm_tm _ _ _ H) as [v [[R N]]]; exists v; destruct (subject_reduction _ _ _ _ _ _ H R) as [(E&K)]; constructor; exact (pr (pr (pr N R) E) K).
Qed.
Theorem nf_ty Γ s A : [ Γ ⊢ A @ s ] -> exists v, inhabited (dnf v * [A ⇶* v] * [ Γ ⊢ A ≡ v @ s ] * [ Γ ⊢ v @ s ]).
Proof.
intros H; destruct (norm_ty _ _ _ H) as [v [[R N]]]; exists v; destruct (subject_reduction_ty _ _ _ _ _ H R) as [(E&K)]; constructor; exact (pr (pr (pr N R) E) K).
Qed.
Definition results := (@subject_reduction, @subject_reduction_ty, @nf_tm, @nf_ty, @complete_tm, @complete_ty, @injectivity_prod, @injectivity_sig, @strong_tm, @presup).
Print Assumptions results.
