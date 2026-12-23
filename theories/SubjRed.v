(* Subject reduction for declarative typing, for weak-head and for deep reduction: a well-typed term is convertible to its reducts.
   The proof is by induction on typing. Rules of computation use the injectivity of type formers; the typing of reducts is a
   boundary condition; and the instances of convertible types are given by the model. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes LR Valid Sem Rules Nat Empty Id Prod Sig Acc AccElim Typing Fund Decl Inj Main.
Notation pr := Datatypes.pair.

(** * Boundary conditions, for all judgements *)
Lemma ty_wf {Γ A} : [ Γ ⊢ A ] -> [ ⊢ Γ ]. Proof. exact wf_T. Qed.
Lemma cE {Γ A t u} : [ Γ ⊢ t ≡ u : A ] -> inhabited (dE Γ A t u).
Proof. intros H; destruct (boundary_cv _ _ _ _ H) as [[K L]]; constructor; exact (mkE K L H). Qed.
Lemma cT {Γ A B} : [ Γ ⊢ A ≡ B ] -> inhabited (dT Γ A B).
Proof. intros H; destruct (boundary_ty _ _ _ H) as [[K L]]; constructor; exact (mkT K L H). Qed.

(** * Instances of convertible types *)
Notation cl_ty H := (Datatypes.fst (Datatypes.snd typing_closed) _ _ H).
Notation cl_tm H := (proj1 (Datatypes.fst (Datatypes.snd (Datatypes.snd typing_closed)) _ _ _ H)).
Notation f_ty H := (Datatypes.fst (Datatypes.snd fundamental) _ _ H).
Notation f_cv H := (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd fundamental))) _ _ _ H).
Notation f_eq H := (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd fundamental))) _ _ _ _ H).
Lemma sem_ty Γ A B : [ ⊢ Γ ] -> STy (GT := decl_typing) Γ A B -> closedn (length Γ) A -> closedn (length Γ) B -> inhabited ([ Γ ⊢ A ≡ B ]).
Proof. intros HG H C1 C2; destruct (complete_sty (GT := decl_typing) _ _ _ HG H C1 C2) as [(_&K)]; constructor; rewrite er_lift in K; exact K. Qed.
Lemma sub1 Γ A B B' a a' : [ (Γ ,, A)%ctx ⊢ B ≡ B' ] -> [ Γ ⊢ a ≡ a' : A ] -> inhabited ([ Γ ⊢ B[a..] ≡ B'[a'..] ]).
Proof.
intros HB Ha; destruct (cT HB) as [((K1&K2)&_)], (cE Ha) as [((L1&L2)&_)], (boundary_tm _ _ _ L1) as [HA].
apply (sem_ty _ _ _ (wf_T HA)); [|exact (closedn_beta _ _ _ (cl_ty K1) (cl_tm L1))|exact (closedn_beta _ _ _ (cl_ty K2) (cl_tm L2))].
pose (GT := decl_typing); exact (ty_sub (es_x (f_ty HA : ETy (lift Γ) set A A) (f_eq Ha)) (f_cv HB)).
Qed.
Lemma sub2 Γ A I P P' x x' p p' : [ (Γ ,, A ,, I)%ctx ⊢ P ≡ P' ] -> [ Γ ⊢ x ≡ x' : A ] -> [ Γ ⊢ p ≡ p' : I[x..] ] -> inhabited ([ Γ ⊢ P[p .: x..] ≡ P'[p' .: x'..] ]).
Proof.
intros HP Hx Hp; destruct (cT HP) as [((K1&K2)&_)], (cE Hx) as [((L1&L2)&_)], (cE Hp) as [((M1&M2)&_)], (boundary_tm _ _ _ L1) as [HA].
assert (HI : [ (Γ ,, A)%ctx ⊢ I ]) by (pose proof (wf_T K1) as W; inversion W; subst; assumption).
apply (sem_ty _ _ _ (wf_T HA)); [|exact (closedn_beta2 _ _ _ _ (cl_ty K1) (cl_tm M1) (cl_tm L1))|exact (closedn_beta2 _ _ _ _ (cl_ty K2) (cl_tm M2) (cl_tm L2))].
pose (GT := decl_typing); pose proof (f_ty HA : ETy (lift Γ) set A A) as eA; pose proof (f_eq Hx : ETm (lift Γ) set x x' A) as ex.
exact (ty_sub (es_cons (es_x eA ex) (f_ty HI : ETy (lift Γ ,, A @ set) set I I) (f_eq Hp)) (f_cv HP)).
Qed.
Lemma inv_cv Γ A A' R R' x x' : dT Γ A A' -> dE Γ (accRelTy A) R R' -> dE Γ A x x' -> inhabited (dT Γ (accInvTy A R x) (accInvTy A' R' x')).
Proof.
intros ((HA&HA')&EA) ((HR&HR')&ER) ((Hx&Hx')&Ex).
assert (K : inhabited ([ Γ ⊢ accInvTy A R x ≡ accInvTy A' R' x' ])); [|destruct K as [K]; exact (cT K)].
apply (sem_ty _ _ _ (wf_T HA)); [|exact (closedn_accInv _ _ _ _ (cl_ty HA) (cl_tm HR) (cl_tm Hx))|exact (closedn_accInv _ _ _ _ (cl_ty HA') (cl_tm HR') (cl_tm Hx'))].
pose (GT := decl_typing); pose proof (f_cv EA : ETy (lift Γ) set A A') as eA; exact (ty_set (ty_inv eA (f_eq ER) (f_eq Ex))).
Qed.

(** * Inversion of typing, for constructors *)
Definition gen Γ t T : Prop := match t with
  | tLambda A b => exists B, inhabited ([ Γ ⊢ A ] * [ (Γ ,, A)%ctx ⊢ b : B ] * [ Γ ⊢ tProd A B ≡ T ])
  | tPair A B a b => inhabited ([ Γ ⊢ A ] * [ (Γ ,, A)%ctx ⊢ B ] * [ Γ ⊢ a : A ] * [ Γ ⊢ b : B[a..] ] * [ Γ ⊢ tSig A B ≡ T ])
  | tSucc n => inhabited ([ Γ ⊢ n : tNat ])
  | tAccIntro A R x f => inhabited ([ Γ ⊢ f : accInvTy A R x ] * [ Γ ⊢ tAcc A R x ≡ T ])
  | tRefl A x => inhabited ([ Γ ⊢ tId A x x ≡ T ])
  | _ => True end.
(* cumulativity does not apply to constructors: their types are not universes *)
Lemma not_sort Γ T s : [ Γ ⊢ T ≡ tSort s ] -> whnf T -> (forall s', T <> tSort s') -> False.
Proof. intros H W N; destruct (sort_inv _ _ _ (ceSym _ _ _ H)) as [R]; exact (N _ (rd_eq _ _ W (inhabits R))). Qed.
Lemma typing_gen Γ t T : [ Γ ⊢ t : T ] -> gen Γ t T.
Proof.
intros H; induction H; try exact I; cbn.
- match goal with HA : [ Γ ⊢ A ], Ht : [ _ ⊢ t : B ] |- _ => destruct (boundary_tm _ _ _ Ht) as [HB]; exists B; constructor; exact (pr (pr HA Ht) (ceRefl _ _ (tyProd _ _ _ HA HB))) end.
- constructor; assumption.
- constructor; split; [assumption|apply ceRefl, (tyUniv _ _ prop), tmAcc; assumption].
- constructor; apply ceRefl, (tyUniv _ _ prop), tmId; assumption.
- constructor; repeat split; try assumption; apply ceRefl, tySig; assumption.
- match goal with E : [ Γ ⊢ A ≡ B ] |- _ => destruct t; try exact I; cbn in *; repeat match goal with H : exists _, _ |- _ => destruct H as [? H] | H : inhabited _ |- _ => destruct H as [H] end;
    try (eexists; constructor; match goal with K : (_ * _)%type |- _ => destruct K as (K&E'); exact (pr K (ceTrans _ _ _ _ E' E)) end);
    constructor; first [assumption|match goal with K : (_ * _)%type |- _ => destruct K as (K&E'); exact (pr K (ceTrans _ _ _ _ E' E)) end|eapply ceTrans; eassumption] end.
- destruct A; try exact I; cbn in *; repeat match goal with H : exists _, _ |- _ => destruct H as [? H] | H : inhabited _ |- _ => destruct H as [H] end;
    try (constructor; assumption); exfalso; repeat match goal with K : (_ * _)%type |- _ => destruct K end;
    match goal with E : [ _ ⊢ _ ≡ tSort _ ] |- _ => refine (not_sort _ _ _ E _ _); [constructor|discriminate] end.
Qed.

(** * One step of reduction *)
Definition srT Γ A : Prop := forall d A', OneRedAlg (deep := d) A A' -> inhabited ([ Γ ⊢ A ≡ A' ]).
Definition srE Γ t T : Prop := forall d u, OneRedAlg (deep := d) t u -> inhabited ([ Γ ⊢ t ≡ u : T ]).
Lemma beta_app Γ A B A1 t a : [ Γ ⊢ tLambda A1 t : tProd A B ] -> [ Γ ⊢ a : A ] -> inhabited ([ Γ ⊢ tApp (tLambda A1 t) a ≡ t[a..] : B[a..] ]).
Proof.
intros Hf Ha; destruct (typing_gen _ _ _ Hf) as (B1&[((H1&Ht)&E)]); destruct (prod_inj _ _ _ _ _ E) as [(EA&EB)]; constructor.
exact (cqBeta _ _ _ _ _ H1 (tmConv _ _ _ _ Ht EB) (tmConv _ _ _ _ Ha (ceSym _ _ _ EA))).
Qed.
Lemma beta_fst Γ A B A1 B1 a b : [ Γ ⊢ tPair A1 B1 a b : tSig A B ] -> inhabited ([ Γ ⊢ tFst (tPair A1 B1 a b) ≡ a : A ]).
Proof.
intros Hp; destruct (typing_gen _ _ _ Hp) as [((((H1&H2)&Ha)&Hb)&E)]; destruct (sig_inj _ _ _ _ _ E) as [(EA&EB)]; constructor.
exact (cqConv _ _ _ _ _ (cqFstBeta _ _ _ _ _ H1 H2 Ha Hb) EA).
Qed.
Lemma beta_snd Γ A B A1 B1 a b : [ Γ ⊢ tPair A1 B1 a b : tSig A B ] -> inhabited ([ Γ ⊢ tSnd (tPair A1 B1 a b) ≡ b : B[(tFst (tPair A1 B1 a b))..] ]).
Proof.
intros Hp; destruct (typing_gen _ _ _ Hp) as [((((H1&H2)&Ha)&Hb)&E)]; destruct (sig_inj _ _ _ _ _ E) as [(EA&EB)].
destruct (sub1 _ _ _ _ _ _ EB (cqRefl _ _ _ (tmFst _ _ _ _ H1 H2 (tmPair _ _ _ _ _ H1 H2 Ha Hb)))) as [K]; constructor.
exact (cqConv _ _ _ _ _ (cqSndBeta _ _ _ _ _ H1 H2 Ha Hb) K).
Qed.
Lemma beta_acc Γ A R P F x A1 R1 x1 f : [ Γ ⊢ A ] -> [ Γ ⊢ R : accRelTy A ] -> [ (Γ ,, A ,, accMotTy A R)%ctx ⊢ P ] -> [ Γ ⊢ F : elimAccHypTy A R P ] ->
  [ Γ ⊢ x : A ] -> [ Γ ⊢ tAccIntro A1 R1 x1 f : tAcc A R x ] ->
  inhabited ([ Γ ⊢ tAccElim A R P F x (tAccIntro A1 R1 x1 f) ≡ accRed A R P F x f : P[(tAccIntro A1 R1 x1 f) .: x..] ]).
Proof.
intros HA HR HP HF Hx Hp; destruct (typing_gen _ _ _ Hp) as [(Hf&E)]; destruct (acc_inj _ _ _ _ _ _ _ (ceSym _ _ _ E)) as [((EA&ER)&Ex)].
destruct (cT EA) as [KA], (cE ER) as [KR], (cE Ex) as [Kx]; destruct (inv_cv _ _ _ _ _ _ _ KA KR Kx) as [KI]; pose proof KI as (_&EI); pose proof (tmConv _ _ _ _ Hf (ceSym _ _ _ EI)) as Hf'.
pose proof (dE_intro KA KR Kx _ _ KI (rE Hf')) as (_&Ei).
assert (e : tAcc A R x = (accMotTy A R)[x..]) by (change (tAcc A R x = tAcc (subst_term (x..) (shf A)) (subst_term (x..) (shf R)) x); now rewrite !shf_x).
destruct (sub2 _ _ _ _ _ _ _ _ _ (ceRefl _ _ HP) (cqRefl _ _ _ Hx) (eq_rect _ (fun T => [ Γ ⊢ _ ≡ _ : T ]) Ei _ e)) as [EP]; destruct (cT EP) as [KP].
destruct (boundary_cv _ _ _ _ (cqAccBeta _ _ _ _ _ _ _ HA HR HP HF Hx Hf')) as [(_&Hr)].
constructor; exact (Datatypes.snd (accRed_step _ _ _ _ _ _ _ _ _ _ KA KR Kx (rT HP) HF Hf' KI KP Hr)).
Qed.
Lemma beta_id Γ A x P h y A1 z : [ Γ ⊢ A ] -> [ (Γ ,, A ,, idMotTy A x)%ctx ⊢ P ] -> [ Γ ⊢ h : P[(tRefl A x) .: x..] ] ->
  [ Γ ⊢ tRefl A1 z : tId A x y ] -> inhabited ([ Γ ⊢ tIdElim A x P h y (tRefl A1 z) ≡ h : P[(tRefl A1 z) .: y..] ]).
Proof.
intros HA HP Hh Hp; destruct (typing_gen _ _ _ Hp) as [E]; destruct (id_inj _ _ _ _ _ _ _ (ceSym _ _ _ E)) as [((EA&Ex)&Ey)].
destruct (cT EA) as [KA], (cE Ex) as [Kx], (cE (cqTrans _ _ _ _ _ Ex (cqSym _ _ _ _ Ey))) as [Ky]; pose proof (dE_rfl KA Kx) as (_&Er).
assert (e : tId A x x = (idMotTy A x)[x..]) by (change (tId A x x = tId (subst_term (x..) (shf A)) (subst_term (x..) (shf x)) x); now rewrite !shf_x).
destruct (sub2 _ _ _ _ _ _ _ _ _ (ceRefl _ _ HP) (Datatypes.snd Ky) (eq_rect _ (fun T => [ Γ ⊢ _ ≡ _ : T ]) Er _ e)) as [EP]; destruct (cT EP) as [KP].
constructor; exact (Datatypes.snd (idBeta_step _ _ _ _ _ _ _ _ KA Kx Ky (rT HP) Hh KP)).
Qed.

(* the use of an induction hypothesis on the subterm which is reduced *)
Ltac ih := match goal with
| IH : srT _ ?A, R : OneRedAlg ?A _ |- _ => destruct (IH _ _ R) as [?]; clear IH
| IH : srE _ ?A _, R : OneRedAlg ?A _ |- _ => destruct (IH _ _ R) as [?]; clear IH end.
Ltac rf := first [eassumption|eapply ceRefl; eassumption|eapply cqRefl; eassumption].
Theorem step_sr : (forall Γ, [ ⊢ Γ ] -> True) * ((forall Γ A, [ Γ ⊢ A ] -> srT Γ A) * ((forall Γ t A, [ Γ ⊢ t : A ] -> srE Γ t A) *
  ((forall Γ A B, [ Γ ⊢ A ≡ B ] -> True) * (forall Γ t u A, [ Γ ⊢ t ≡ u : A ] -> True)))).
Proof.
apply (typing_r (fun _ => True) srT srE (fun _ _ _ => True) (fun _ _ _ _ => True)); intros; try exact I; intros d u' Red.
(* conversion, and types in a universe *)
all: try solve [ih; constructor; first [eapply cqConv; eassumption|eapply cqCum; eassumption|eapply ceUniv; eassumption]].
(* congruences *)
all: inversion Red; subst; try solve [ih; constructor; first
  [eapply ceProd; rf|eapply ceSig; rf|eapply cqProdSet; rf|eapply cqProdProp; rf|eapply cqLam; rf|eapply cqApp; rf|eapply cqSucc; rf|eapply cqElim; rf|eapply cqEmptyElim; rf
  |eapply cqAcc; rf|eapply cqAccIntro; rf|eapply cqAccElim; rf|eapply cqId; rf|eapply cqIdRefl; rf|eapply cqIdElim; rf|eapply cqSig; rf|eapply cqPair; rf|eapply cqFst; rf|eapply cqSnd; rf]].
(* computation *)
- eapply beta_app; eassumption.
- constructor; now apply cqElimZ.
- match goal with H : [ _ ⊢ tSucc _ : _ ] |- _ => destruct (typing_gen _ _ _ H) as [Hn] end; constructor; now apply cqElimS.
- now apply beta_acc.
- now apply beta_id.
- eapply beta_fst; eassumption.
- eapply beta_snd; eassumption.
Qed.

(** * Subject reduction *)
Theorem subject_reduction d Γ t u A : [ Γ ⊢ t : A ] -> RedClosureAlg (deep := d) t u -> inhabited ([ Γ ⊢ t ≡ u : A ] * [ Γ ⊢ u : A ]).
Proof.
intros H R; induction R as [t|t t' u R1 R IH]; [constructor; exact (pr (cqRefl _ _ _ H) H)|].
destruct (Datatypes.fst (Datatypes.snd (Datatypes.snd step_sr)) _ _ _ H _ _ R1) as [E]; destruct (cE E) as [((_&H')&_)]; destruct (IH H') as [(E'&K)].
constructor; exact (pr (cqTrans _ _ _ _ _ E E') K).
Qed.
Theorem subject_reduction_ty d Γ A B : [ Γ ⊢ A ] -> RedClosureAlg (deep := d) A B -> inhabited ([ Γ ⊢ A ≡ B ] * [ Γ ⊢ B ]).
Proof.
intros H R; induction R as [t|t t' u R1 R IH]; [constructor; exact (pr (ceRefl _ _ H) H)|].
destruct (Datatypes.fst (Datatypes.snd step_sr) _ _ H _ _ R1) as [E]; destruct (cT E) as [((_&H')&_)]; destruct (IH H') as [(E'&K)].
constructor; exact (pr (ceTrans _ _ _ _ E E') K).
Qed.
(* with normalisation: a term is convertible to its normal form, which is well typed *)
Theorem nf_tm Γ t A : [ Γ ⊢ t : A ] -> exists v, inhabited (dnf v * [t ⇶* v] * [ Γ ⊢ t ≡ v : A ] * [ Γ ⊢ v : A ]).
Proof.
intros H; destruct (norm_tm _ _ _ H) as [v [[R N]]]; exists v; destruct (subject_reduction _ _ _ _ _ H R) as [(E&K)]; constructor; exact (pr (pr (pr N R) E) K).
Qed.
Theorem nf_ty Γ A : [ Γ ⊢ A ] -> exists v, inhabited (dnf v * [A ⇶* v] * [ Γ ⊢ A ≡ v ] * [ Γ ⊢ v ]).
Proof.
intros H; destruct (norm_ty _ _ H) as [v [[R N]]]; exists v; destruct (subject_reduction_ty _ _ _ _ H R) as [(E&K)]; constructor; exact (pr (pr (pr N R) E) K).
Qed.
Definition results := (@subject_reduction, @subject_reduction_ty, @nf_tm, @nf_ty).
Print Assumptions results.
