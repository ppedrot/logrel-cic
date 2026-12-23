(* Decidability of typing. Types are inferred by structural recursion on terms, which have enough annotations for that, and
   they are compared with [conv_ty_iff]. A failure of inference is a proof that the term has no type: types are unique up to
   conversion, and the shape of the type of a neutral term is that of its normal form. Contexts, types, and then
   conversion between arbitrary terms are decidable too. *)
From Stdlib Require Import Lia.
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes LR Valid Sem Rules Nat Empty Id Prod Sig Acc AccElim Typing Fund Decl Inj Main SubjRed Conv.
Import Pred (cv).
Notation inh := inhabited.
Notation dec P := ({P} + {~ P}).

(** * Uniqueness of types *)
Lemma sort_conv Γ s s' : [ Γ ⊢ tSort s ≡ tSort s' ] -> s = s'.
Proof. intros H; pose proof (whnf_sort _ _ _ whnf_tSort H) as e; now injection e. Qed.
Theorem type_uniq Γ t T T' : [ Γ ⊢ t : T ] -> [ Γ ⊢ t : T' ] -> inh ([ Γ ⊢ T ≡ T' ]).
Proof.
revert Γ T T'; induction t; intros Γ T T' H H'; destruct (tm_inv _ _ _ H) as (T0&K&[e]), (tm_inv _ _ _ H') as (T0'&K'&[e']).
all: assert (G : inh ([ Γ ⊢ T0 ≡ T0' ])); [|destruct G as [G]; constructor; exact (ceTrans _ _ _ _ (ceSym _ _ _ e) (ceTrans _ _ _ _ G e'))].
all: destruct (boundary_ty _ _ _ e) as [(W&_)], (boundary_ty _ _ _ e') as [(W'&_)]; cbn in K, K'; try contradiction; op.
all: try (constructor; exact (ceRefl _ _ W)).
- rewrite (in_ct_det _ _ _ _ K K'); constructor; exact (ceRefl _ _ W').
- destruct K as [K|K], K' as [K'|K']; op; try (constructor; exact (ceRefl _ _ W));
    match goal with H1 : [ (_ ,, _)%ctx ⊢ t2 : U ], H2 : [ _ ⊢ t2 : PROP ] |- _ => destruct (IHt2 _ _ _ H1 H2) as [E]; apply sort_conv in E; discriminate end.
- match goal with HA : [ Γ ⊢ t1 ], H1 : [ _ ⊢ t2 : ?B ], H2 : [ _ ⊢ t2 : ?B' ] |- inh ([ _ ⊢ tProd _ ?B ≡ _ ]) => destruct (IHt2 _ _ _ H1 H2) as [E]; constructor; exact (ceProd _ _ _ _ _ HA (ceRefl _ _ HA) E) end.
- match goal with H1 : [ _ ⊢ t1 : ?B ], H2 : [ _ ⊢ t1 : ?B' ], Ha : [ _ ⊢ t2 : _ ] |- inh ([ _ ⊢ ?C[_] ≡ _ ]) => destruct (IHt1 _ _ _ H1 H2) as [E] end.
  destruct (prod_inj _ _ _ _ _ E) as [(EA&EB)]; match goal with |- inh ([ _ ⊢ ?C[_] ≡ _ ]) => eapply sub1; [exact EB|apply cqRefl; assumption] end.
- match goal with H1 : [ _ ⊢ t : ?B ], H2 : [ _ ⊢ t : ?B' ] |- _ => destruct (IHt _ _ _ H1 H2) as [E] end; destruct (sig_inj _ _ _ _ _ E) as [(EA&EB)]; now constructor.
- match goal with H1 : [ _ ⊢ t : ?B ], H2 : [ _ ⊢ t : ?B' ] |- _ => destruct (IHt _ _ _ H1 H2) as [E] end; destruct (sig_inj _ _ _ _ _ E) as [(EA&EB)].
  eapply sub1; [exact EB|apply cqRefl; eapply tmFst; eassumption].
Qed.

(** * Formation of the types of branches *)
Notation csb := (closedn_subst _ _ _ _). Notation crn := (closedn_ren _ _ _ _).
Lemma closedn_succ n P : closedn (S n) P -> closedn n (elimSuccHypTy P).
Proof.
intros H; unfold elimSuccHypTy; apply closedn_prod; split; [reflexivity|]; apply closedn_prod; split; [exact H|]; apply closedn_shift.
refine (csb _ H); intros [|m] Hm; [reflexivity|]; cbn; apply closedn_var; unfold shift; lia.
Qed.
Lemma closedn_hyp n A R P : closedn n A -> closedn n R -> closedn (S (S n)) P -> closedn n (elimAccHypTy A R P).
Proof.
intros HA HR HP; pose proof (closedn_shift _ _ HA) as A1; pose proof (closedn_shift _ _ HR) as R1; pose proof (closedn_shift _ _ A1) as A2; pose proof (closedn_shift _ _ R1) as R2; pose proof (closedn_shift _ _ R2) as R3.
pose proof (closedn_shift _ _ A2) as A3.
rewrite hyp_eq; unfold hypT; apply closedn_prod; split; [exact HA|]; apply closedn_prod; split; [apply closedn_accInv; try assumption; apply closedn_var; lia|]; apply closedn_prod; split.
- unfold ihT; apply closedn_prod; split; [exact A2|]; apply closedn_prod; split.
  + unfold relT, closedn, is_true; cbn [is_closedn]; rewrite !Bool.andb_true_iff; split; [split; [exact R3|]|]; reflexivity.
  + refine (csb _ HP); intros [|[|m]] Hm; cbn; [reflexivity|reflexivity|apply closedn_var; lia].
- apply closedn_shift; refine (csb _ HP); intros [|[|m]] Hm; cbn; [|reflexivity|apply closedn_var; lia].
  unfold closedn, is_true in *; cbn [is_closedn]; rewrite !Bool.andb_true_iff; repeat split; first [exact A2|exact R2|reflexivity].
Qed.
Lemma succ_ty Γ P : [ Γ ⊢ tNat ] -> [ (Γ ,, tNat)%ctx ⊢ P ] -> inh ([ Γ ⊢ elimSuccHypTy P ]).
Proof.
intros HN HP; pose proof (closedn_succ _ _ (cl_ty HP)) as C.
assert (K : inh ([ Γ ⊢ elimSuccHypTy P ≡ elimSuccHypTy P ])); [|destruct K as [K]; destruct (boundary_ty _ _ _ K) as [(K'&_)]; now constructor].
apply (sem_ty _ _ _ (wf_T HN)); [|exact C|exact C].
intros Δ e I; subst; destruct (f_ty HP (Δ ,, tNat @ set) eq_refl (id_cons I (ty_nat Δ))) as [s eP]; exists s; exact (Hesh eP).
Qed.
Lemma hyp_ty Γ A R P : [ Γ ⊢ A ] -> [ Γ ⊢ R : accRelTy A ] -> [ (Γ ,, A ,, accMotTy A R)%ctx ⊢ P ] -> inh ([ Γ ⊢ elimAccHypTy A R P ]).
Proof.
intros HA HR HP; pose proof (closedn_hyp _ _ _ _ (cl_ty HA) (cl_tm HR) (cl_ty HP)) as C.
assert (K : inh ([ Γ ⊢ elimAccHypTy A R P ≡ elimAccHypTy A R P ])); [|destruct K as [K]; destruct (boundary_ty _ _ _ K) as [(K'&_)]; now constructor].
apply (sem_ty _ _ _ (wf_T HA)); [|exact C|exact C].
intros Δ e I; subst; destruct (f_ty HA Δ eq_refl I) as [sA eA], (f_eq (cqRefl _ _ _ HR) Δ eq_refl I) as [s1 eR]; pose proof (hs_uniq I (hs_rel eA) (hs_t eR)); subst.
pose proof (id_cons I eA) as I1; destruct (f_ty HP (Δ ,, A @ sA ,, accMotTy A R @ prop) eq_refl (id_cons I1 (ty_l (eI eA eR)))) as [s eP].
exists s; rewrite !hyp_eq; exact (eH eA eR eP).
Qed.
Lemma rel_ty Γ A : [ Γ ⊢ A ] -> inh ([ Γ ⊢ accRelTy A ]).
Proof. intros HA; destruct (boundary_ty _ _ _ (cv_rel _ _ _ HA (ceRefl _ _ HA))) as [(K&_)]; now constructor. Qed.
Lemma invT_ty Γ A R x : [ Γ ⊢ A ] -> [ Γ ⊢ R : accRelTy A ] -> [ Γ ⊢ x : A ] -> inh ([ Γ ⊢ accInvTy A R x ]).
Proof. intros HA HR Hx; destruct (inv_cv _ _ _ _ _ _ _ (rT HA) (rE HR) (rE Hx)) as [((K&_)&_)]; now constructor. Qed.
Lemma sub_ty Γ A B a : [ (Γ ,, A)%ctx ⊢ B ] -> [ Γ ⊢ a : A ] -> inh ([ Γ ⊢ B[a..] ]).
Proof. intros HB Ha; destruct (sub1 _ _ _ _ _ _ (ceRefl _ _ HB) (cqRefl _ _ _ Ha)) as [K]; destruct (boundary_ty _ _ _ K) as [(K'&_)]; now constructor. Qed.
Lemma motid_ty Γ A x : [ Γ ⊢ A ] -> [ Γ ⊢ x : A ] -> [ (Γ ,, A)%ctx ⊢ idMotTy A x ].
Proof. intros HA Hx; exact (tyUniv _ _ prop (tmId _ _ _ _ (sh_ty _ _ _ HA HA) (sh_tm HA Hx) (v0 HA))). Qed.
Lemma motacc_ty Γ A R : [ Γ ⊢ A ] -> [ Γ ⊢ R : accRelTy A ] -> [ (Γ ,, A)%ctx ⊢ accMotTy A R ].
Proof. intros HA HR; pose proof (sh_tm HA HR) as HR1; rewrite rn_rel in HR1; exact (tyUniv _ _ prop (tmAcc _ _ _ _ (sh_ty _ _ _ HA HA) HR1 (v0 HA))). Qed.
Lemma refl_ty Γ A x P : [ Γ ⊢ A ] -> [ Γ ⊢ x : A ] -> [ (Γ ,, A ,, idMotTy A x)%ctx ⊢ P ] -> inh ([ Γ ⊢ P[(tRefl A x) .: x..] ]).
Proof.
intros HA Hx HP; destruct (sub_id _ _ _ _ _ _ _ _ _ (ceRefl _ _ HP) (cqRefl _ _ _ Hx) (cqRefl _ _ _ (tmRefl _ _ _ HA Hx))) as [K]; destruct (boundary_ty _ _ _ K) as [(K'&_)]; now constructor.
Qed.

(** * Deciding judgements from an inferred type *)
Definition infer Γ t : Type := { T | inh ([ Γ ⊢ t : T ]) } + {forall T, ~ inh ([ Γ ⊢ t : T ])}.
(* the same as [conv_ty_dec], for types whose derivations are only known to exist *)
Definition ty_dec Γ A B : inh ([ Γ ⊢ A ]) -> inh ([ Γ ⊢ B ]) -> dec (inh ([ Γ ⊢ A ≡ B ])).
Proof.
intros H H'; assert (N : forall T, inh ([ Γ ⊢ T ]) -> exists v, inh (isNf T v)) by (intros T [K]; exact (norm_ty _ _ K)).
destruct (cv_dec A B (N _ H) (N _ H')) as [K|K]; [left|right]; destruct H as [H], H' as [H']; rewrite (conv_ty_iff _ _ _ H H'); exact K.
Defined.
Definition tm_dec Γ t u A : inh ([ Γ ⊢ t : A ]) -> inh ([ Γ ⊢ u : A ]) -> dec (inh ([ Γ ⊢ t ≡ u : A ])).
Proof.
intros H H'; assert (N : forall t, inh ([ Γ ⊢ t : A ]) -> exists v, inh (isNf t v)) by (intros v [K]; exact (norm_tm _ _ _ K)).
destruct (cv_dec t u (N _ H) (N _ H')) as [K|K]; [left|right]; destruct H as [H], H' as [H']; rewrite (conv_iff _ _ _ _ H H'); exact K.
Defined.
(* checking against a type *)
Definition check Γ t A : infer Γ t -> inh ([ Γ ⊢ A ]) -> dec (inh ([ Γ ⊢ t : A ])).
Proof.
intros [[T HT]|N] HA; [|right; exact (N A)].
destruct (ty_dec Γ T A ltac:(destruct HT as [HT]; exact (boundary_tm _ _ _ HT)) HA) as [E|E]; [left|right].
- destruct HT as [HT], E as [E]; constructor; exact (tmConv _ _ _ _ HT E).
- destruct HT as [HT]; intros [H]; exact (E (type_uniq _ _ _ _ HT H)).
Defined.
(* the normal form of a type *)
Definition nfT Γ T : inh ([ Γ ⊢ T ]) -> { v & (whnf v * inh ([ Γ ⊢ T ≡ v ] * [ Γ ⊢ v ]))%type }.
Proof.
intros H; destruct (nf_of T) as [v [R D]]; [destruct H as [H]; exact (norm_ty _ _ H)|]; exists v; split; [exact (dnf_whnf _ D)|].
destruct H as [H]; exact (subject_reduction_ty _ _ _ _ H R).
Defined.
Definition sortT Γ T : inh ([ Γ ⊢ T ]) -> { s | inh ([ Γ ⊢ T ≡ tSort s ]) } + {forall s, ~ inh ([ Γ ⊢ T ≡ tSort s ])}.
Proof.
intros H; destruct (nfT _ _ H) as [v [W E]]; assert (K : forall s, inh ([ Γ ⊢ T ≡ tSort s ]) -> v = tSort s) by (intros s [K]; destruct E as [(E&_)]; exact (whnf_sort _ _ _ W (ceTrans _ _ _ _ (ceSym _ _ _ E) K))).
destruct v; try (right; intros s' L; discriminate (K _ L)); left; eexists; destruct E as [(E&_)]; constructor; exact E.
Defined.
Definition prodT Γ T : inh ([ Γ ⊢ T ]) -> { p | inh ([ Γ ⊢ T ≡ tProd (fst p) (snd p) ] * [ Γ ⊢ tProd (fst p) (snd p) ]) } + {forall A B, ~ inh ([ Γ ⊢ T ≡ tProd A B ])}.
Proof.
intros H; destruct (nfT _ _ H) as [v [W E]]; assert (K : forall A B, inh ([ Γ ⊢ T ≡ tProd A B ]) -> exists A' B', v = tProd A' B').
{ intros A B [K]; destruct E as [(E&_)]; destruct (prod_inv _ _ _ _ (ceTrans _ _ _ _ (ceSym _ _ _ K) E)) as (A'&B'&R&_); exists A', B'; exact (rd_eq _ _ W R). }
destruct v; try (right; intros A B L; destruct (K _ _ L) as (?&?&?); discriminate); left; match type of E with context [tProd ?A ?B] => exists (A, B) end; exact E.
Defined.
Definition sigT' Γ T : inh ([ Γ ⊢ T ]) -> { p | inh ([ Γ ⊢ T ≡ tSig (fst p) (snd p) ] * [ Γ ⊢ tSig (fst p) (snd p) ]) } + {forall A B, ~ inh ([ Γ ⊢ T ≡ tSig A B ])}.
Proof.
intros H; destruct (nfT _ _ H) as [v [W E]]; assert (K : forall A B, inh ([ Γ ⊢ T ≡ tSig A B ]) -> exists A' B', v = tSig A' B').
{ intros A B [K]; destruct E as [(E&_)]; destruct (sig_inv _ _ _ _ (ceTrans _ _ _ _ (ceSym _ _ _ K) E)) as (A'&B'&R&_); exists A', B'; exact (rd_eq _ _ W R). }
destruct v; try (right; intros A B L; destruct (K _ _ L) as (?&?&?); discriminate); left; match type of E with context [tSig ?A ?B] => exists (A, B) end; exact E.
Defined.
(* inference of a sort *)
Definition inferS Γ A : infer Γ A -> { s | inh ([ Γ ⊢ A : tSort s ]) } + {forall s, ~ inh ([ Γ ⊢ A : tSort s ])}.
Proof.
intros [[T HT]|N]; [|right; intros s; exact (N _)]; destruct (sortT Γ T ltac:(destruct HT as [HT]; exact (boundary_tm _ _ _ HT))) as [[s E]|N]; [left; exists s|right; intros s [H]; apply (N s)].
- destruct HT as [HT], E as [E]; constructor; exact (tmConv _ _ _ _ HT E).
- destruct HT as [HT]; exact (type_uniq _ _ _ _ HT H).
Defined.
Definition small_dec Γ A : infer Γ A -> (inh ([ Γ ⊢ A ]) -> exists s, inh ([ Γ ⊢ A : tSort s ])) -> dec (inh ([ Γ ⊢ A ])).
Proof.
intros I K; destruct (inferS _ _ I) as [[s H]|N]; [left; destruct H as [H]; constructor; exact (tyUniv _ _ _ H)|right; intros H; destruct (K H) as [s H']; exact (N _ H')].
Defined.
Fixpoint lookup Γ n : { A | inh (in_ct Γ n A) } + {forall A, ~ inh (in_ct Γ n A)}.
Proof.
destruct Γ as [|A Γ]; [right; intros A [H]; inversion H|]; destruct n as [|n]; [left; eexists; constructor; constructor|].
destruct (lookup Γ n) as [[B H]|N]; [left; exists (B⟨↑⟩); destruct H as [H]; constructor; now constructor|right; intros B [H]; inversion H; subst; eapply N; constructor; eassumption].
Defined.

(** * Inference *)
Definition D t : Type := forall Γ, inh ([ ⊢ Γ ]) -> infer Γ t * dec (inh ([ Γ ⊢ t ])).
Lemma ext_wf {Γ A} : inh ([ Γ ⊢ A ]) -> inh ([ ⊢ (Γ ,, A)%ctx ]). Proof. intros [H]; constructor; exact (cCons _ _ (wf_T H) H). Qed.
Definition chk {Γ t} (H : D t) (HG : inh ([ ⊢ Γ ])) A (HA : inh ([ Γ ⊢ A ])) : dec (inh ([ Γ ⊢ t : A ])) := check Γ t A (Datatypes.fst (H Γ HG)) HA.
(* the term has no type, since a premise of its rule fails *)
Ltac no := let K := fresh in let Q := fresh in right; intros ? [K]; destruct (tm_inv _ _ _ K) as (?&Q&_); cbn in Q; op;
  match goal with N : ~ inh _ |- _ => apply N; constructor; eassumption | N : forall _, _ |- _ => eapply N; constructor; eassumption end.
Tactic Notation "yes" constr(T) := left; exists T; op; constructor.
(* the formation of a type, from hypotheses which are only known to exist *)
Ltac fm := op; first [assumption|constructor; assumption|eapply succ_ty; eassumption|eapply hyp_ty; eassumption|eapply rel_ty; eassumption|eapply invT_ty; eassumption|eapply sub_ty; eassumption|eapply refl_ty; eassumption
  |constructor; eapply motid_ty; eassumption|constructor; eapply motacc_ty; eassumption|constructor; eapply tyUniv; first [eapply tmAcc|eapply tmId]; eassumption].
Tactic Notation "ck" constr(d) constr(A) "as" ident(H) := let HA := fresh in
  match goal with HG : inh ([ ⊢ ?Γ ]) |- infer ?Γ _ => assert (HA : inh ([ Γ ⊢ A ])) by fm; destruct (chk d HG A HA) as [H|H]; clear HA; [|no] end.
Tactic Notation "ct" constr(d) constr(HG) "as" ident(H) := destruct (Datatypes.snd (d _ HG)) as [H|H]; [|no].
(* terms which are types only when they belong to a universe *)
Ltac small I := split; [exact I|refine (small_dec _ _ I _); intros [H]; exact (ty_inv' _ _ H)].

Lemma D_rel n : D (tRel n).
Proof.
intros Γ HG; assert (I : infer Γ (tRel n)); [|small I]; destruct (lookup Γ n) as [[A H]|N]; [yes A; now constructor|no].
Defined.
Lemma D_sort s : D (tSort s).
Proof.
intros Γ HG; split; [|left; op; constructor; now constructor]; destruct s; [right; intros T [K]; destruct (tm_inv _ _ _ K) as (?&(e&_)&_); discriminate|yes U; now constructor].
Defined.
Lemma D_prod A B : D A -> D B -> D (tProd A B).
Proof.
intros dA dB Γ HG; destruct (dA Γ HG) as [IA [HA|NA]].
2: { split; [right; intros T [K]; destruct (tm_inv _ _ _ K) as (?&P&_); cbn in P; destruct P as [P|P]; op; apply NA; constructor; [eapply tyUniv; eassumption|assumption]|].
     right; intros [K]; pose proof (ty_inv' _ _ K) as P; cbn in P; op; apply NA; now constructor. }
destruct (dB _ (ext_wf HA)) as [IB TB]; split.
2: { destruct TB as [HB|NB]; [left; op; constructor; now constructor|right; intros [K]; pose proof (ty_inv' _ _ K) as P; cbn in P; op; apply NB; now constructor]. }
destruct (inferS _ _ IB) as [[[|] HB]|NB].
- destruct (inferS _ _ IA) as [[s Hs]|N]; [yes U; eapply tmProdSet; eassumption|].
  right; intros T [K]; destruct (tm_inv _ _ _ K) as (?&P&_); cbn in P; destruct P as [P|P]; op; [eapply N; constructor; eassumption|].
  match goal with H1 : [ _ ⊢ B : U ], H2 : [ _ ⊢ B : PROP ] |- _ => destruct (type_uniq _ _ _ _ H1 H2) as [E]; apply sort_conv in E; discriminate end.
- yes PROP; now apply tmProdProp.
- right; intros T [K]; destruct (tm_inv _ _ _ K) as (?&P&_); cbn in P; destruct P as [P|P]; op; eapply NB; constructor; eassumption.
Defined.
Lemma D_sig A B : D A -> D B -> D (tSig A B).
Proof.
intros dA dB Γ HG; destruct (dA Γ HG) as [IA [HA|NA]].
2: { split; [right; intros T [K]; destruct (tm_inv _ _ _ K) as (?&P&_); cbn in P; op; apply NA; constructor; eapply tyUniv; eassumption|].
     right; intros [K]; pose proof (ty_inv' _ _ K) as P; cbn in P; op; apply NA; now constructor. }
destruct (dB _ (ext_wf HA)) as [IB TB]; split.
2: { destruct TB as [HB|NB]; [left; op; constructor; now constructor|right; intros [K]; pose proof (ty_inv' _ _ K) as P; cbn in P; op; apply NB; now constructor]. }
destruct (inferS _ _ IA) as [[sA H1]|N]; [|no]; destruct (inferS _ _ IB) as [[sB H2]|N]; [|no]; yes U; eapply tmSig; eassumption.
Defined.
Lemma D_lam A t : D A -> D t -> D (tLambda A t).
Proof.
intros dA dt Γ HG; split; [|right; intros [K]; destruct (ty_inv' _ _ K)].
ct dA HG as HA; destruct (Datatypes.fst (dt _ (ext_wf HA))) as [[B H]|N]; [yes (tProd A B); now constructor|no].
Defined.
Lemma D_app f a : D f -> D a -> D (tApp f a).
Proof.
intros df da Γ HG; assert (I : infer Γ (tApp f a)); [|small I].
destruct (Datatypes.fst (df Γ HG)) as [[T HT]|N]; [|no].
destruct (prodT Γ T ltac:(destruct HT as [HT]; exact (boundary_tm _ _ _ HT))) as [[[A B] E]|N]; cbn [fst snd] in *.
2: { right; intros T' [K]; destruct (tm_inv _ _ _ K) as (?&P&_); cbn in P; op; match goal with H1 : [ Γ ⊢ f : T ], H2 : [ _ ⊢ f : tProd _ _ ] |- _ => exact (N _ _ (type_uniq _ _ _ _ H1 H2)) end. }
assert (F : inh ([ Γ ⊢ A ] * [ (Γ ,, A)%ctx ⊢ B ])) by (op; match goal with H : [ _ ⊢ tProd A B ] |- _ => exact (ty_inv' _ _ H) end).
destruct (chk da HG A ltac:(op; now constructor)) as [Ha|Na].
- yes (B[a..]); eapply tmApp; try eassumption; eapply tmConv; eassumption.
- right; intros T' [K]; destruct (tm_inv _ _ _ K) as (?&P&_); cbn in P; op; match goal with H1 : [ Γ ⊢ f : T ], H2 : [ _ ⊢ f : tProd _ _ ] |- _ => destruct (type_uniq _ _ _ _ H1 H2) as [E'] end.
  match goal with E : [ _ ⊢ T ≡ tProd A B ] |- _ => destruct (prod_inj _ _ _ _ _ (ceTrans _ _ _ _ (ceSym _ _ _ E') E)) as [(EA&_)] end; apply Na; constructor; eapply tmConv; eassumption.
Defined.
Lemma D_nat : D tNat.
Proof. intros Γ HG; split; [yes U; now constructor|left; op; constructor; now constructor]. Defined.
Lemma D_zero : D tZero.
Proof. intros Γ HG; split; [yes tNat; now constructor|right; intros [K]; destruct (ty_inv' _ _ K)]. Defined.
Lemma nat_ty {Γ} : inh ([ ⊢ Γ ]) -> inh ([ Γ ⊢ tNat ]). Proof. intros [H]; constructor; now constructor. Qed.
Lemma empty_ty {Γ} s : inh ([ ⊢ Γ ]) -> inh ([ Γ ⊢ tEmpty s ]). Proof. intros [H]; constructor; now constructor. Qed.
Lemma D_succ n : D n -> D (tSucc n).
Proof.
intros dn Γ HG; split; [|right; intros [K]; destruct (ty_inv' _ _ K)]; pose proof (nat_ty HG) as HN; ck dn tNat as Hn; yes tNat; now constructor.
Defined.
Lemma D_natElim P a b n : D P -> D a -> D b -> D n -> D (tNatElim P a b n).
Proof.
intros dP da db dn Γ HG; assert (I : infer Γ (tNatElim P a b n)); [|small I]; pose proof (nat_ty HG) as HN; pose proof (ext_wf HN) as HG'.
assert (HZ : inh ([ Γ ⊢ tZero : tNat ])) by (op; constructor; now constructor).
ct dP HG' as HP; ck da (P[tZero..]) as Ha; ck db (elimSuccHypTy P) as Hb; ck dn tNat as Hn; yes (P[n..]); now constructor.
Defined.
Lemma D_empty s : D (tEmpty s).
Proof. intros Γ HG; split; [yes (tSort s); now constructor|left; op; constructor; now constructor]. Defined.
Lemma D_emptyElim P e : D P -> D e -> D (tEmptyElim P e).
Proof.
intros dP de Γ HG; assert (I : infer Γ (tEmptyElim P e)); [|small I].
assert (K : { s | inh ([ Γ ⊢ e : tEmpty s ]) } + {forall s, ~ inh ([ Γ ⊢ e : tEmpty s ])}).
{ destruct (chk de HG _ (empty_ty set HG)) as [H|N]; [left; now exists set|]; destruct (chk de HG _ (empty_ty prop HG)) as [H|N']; [left; now exists prop|right; intros [|]; assumption]. }
destruct K as [[s He]|N]; [|no]; destruct (Datatypes.snd (dP _ (ext_wf (empty_ty s HG)))) as [HP|N]; [yes (P[e..]); econstructor; eassumption|].
right; intros T [K]; destruct (tm_inv _ _ _ K) as (?&Q&_); cbn in Q; op.
match goal with H1 : [ _ ⊢ e : tEmpty s ], H2 : [ _ ⊢ e : tEmpty _ ] |- _ => destruct (type_uniq _ _ _ _ H1 H2) as [E]; apply empty_inj in E; subst end; apply N; now constructor.
Defined.
Lemma D_id A x y : D A -> D x -> D y -> D (tId A x y).
Proof.
intros dA dx dy Γ HG; assert (I : infer Γ (tId A x y)); [|small I]; ct dA HG as HA; ck dx A as Hx; ck dy A as Hy; yes PROP; now constructor.
Defined.
Lemma D_refl A x : D A -> D x -> D (tRefl A x).
Proof.
intros dA dx Γ HG; split; [|right; intros [K]; destruct (ty_inv' _ _ K)]; ct dA HG as HA; ck dx A as Hx; yes (tId A x x); now constructor.
Defined.
Lemma D_idElim A x P h y e : D A -> D x -> D P -> D h -> D y -> D e -> D (tIdElim A x P h y e).
Proof.
intros dA dx dP dh dy de Γ HG; assert (I : infer Γ (tIdElim A x P h y e)); [|small I]; ct dA HG as HA; ck dx A as Hx.
assert (HG2 : inh ([ ⊢ (Γ ,, A ,, idMotTy A x)%ctx ])) by (apply ext_wf; fm).
ct dP HG2 as HP; ck dh (P[(tRefl A x) .: x..]) as Hh; ck dy A as Hy; ck de (tId A x y) as He; yes (P[e .: y..]); now constructor.
Defined.
Lemma D_acc A R x : D A -> D R -> D x -> D (tAcc A R x).
Proof.
intros dA dR dx Γ HG; assert (I : infer Γ (tAcc A R x)); [|small I]; ct dA HG as HA; ck dR (accRelTy A) as HR; ck dx A as Hx; yes PROP; now constructor.
Defined.
Lemma D_accIntro A R x f : D A -> D R -> D x -> D f -> D (tAccIntro A R x f).
Proof.
intros dA dR dx df Γ HG; split; [|right; intros [K]; destruct (ty_inv' _ _ K)]; ct dA HG as HA; ck dR (accRelTy A) as HR; ck dx A as Hx; ck df (accInvTy A R x) as Hf; yes (tAcc A R x); now constructor.
Defined.
Lemma D_accElim A R P F x p : D A -> D R -> D P -> D F -> D x -> D p -> D (tAccElim A R P F x p).
Proof.
intros dA dR dP dF dx dp Γ HG; assert (I : infer Γ (tAccElim A R P F x p)); [|small I]; ct dA HG as HA; ck dR (accRelTy A) as HR.
assert (HG2 : inh ([ ⊢ (Γ ,, A ,, accMotTy A R)%ctx ])) by (apply ext_wf; fm).
ct dP HG2 as HP; ck dF (elimAccHypTy A R P) as HF; ck dx A as Hx; ck dp (tAcc A R x) as Hp; yes (P[p .: x..]); now constructor.
Defined.
Lemma D_pair A B a b : D A -> D B -> D a -> D b -> D (tPair A B a b).
Proof.
intros dA dB da db Γ HG; split; [|right; intros [K]; destruct (ty_inv' _ _ K)]; ct dA HG as HA; pose proof (ext_wf HA) as HG'; ct dB HG' as HB; ck da A as Ha; ck db (B[a..]) as Hb; yes (tSig A B); now constructor.
Defined.
(* both projections *)
Lemma sig_of p Γ : D p -> inh ([ ⊢ Γ ]) -> { q | inh ([ Γ ⊢ fst q ] * [ (Γ ,, fst q)%ctx ⊢ snd q ] * [ Γ ⊢ p : tSig (fst q) (snd q) ]) } + {forall A B, ~ inh ([ Γ ⊢ p : tSig A B ])}.
Proof.
intros dp HG; destruct (Datatypes.fst (dp Γ HG)) as [[T HT]|N]; [|right; intros A B; exact (N _)].
destruct (sigT' Γ T ltac:(destruct HT as [HT]; exact (boundary_tm _ _ _ HT))) as [[q E]|N].
- left; exists q; destruct HT as [HT], E as [(E&F)]; destruct (ty_inv' _ _ F) as [G]; constructor; exact (pr G (tmConv _ _ _ _ HT E)).
- right; intros A B [H]; destruct HT as [HT]; exact (N _ _ (type_uniq _ _ _ _ HT H)).
Defined.
Lemma D_fst p : D p -> D (tFst p).
Proof.
intros dp Γ HG; assert (I : infer Γ (tFst p)); [|small I]; destruct (sig_of p Γ dp HG) as [[[A B] H]|N]; cbn [fst snd] in *; [yes A; eapply tmFst; eassumption|].
no.
Defined.
Lemma D_snd p : D p -> D (tSnd p).
Proof.
intros dp Γ HG; assert (I : infer Γ (tSnd p)); [|small I]; destruct (sig_of p Γ dp HG) as [[[A B] H]|N]; cbn [fst snd] in *; [yes (B[(tFst p)..]); eapply tmSnd; eassumption|].
no.
Defined.
Ltac none := intros Γ HG; split; [right; intros T [K]; destruct (tm_inv _ _ _ K) as (?&[]&_)|right; intros [K]; destruct (ty_inv' _ _ K)].
Definition typing t : D t.
Proof.
induction t.
all: first [apply D_rel|apply D_sort|now apply D_prod|now apply D_lam|now apply D_app|apply D_nat|apply D_zero|now apply D_succ|now apply D_natElim|apply D_empty|now apply D_emptyElim|now apply D_sig|now apply D_pair|now apply D_fst|now apply D_snd
  |now apply D_id|now apply D_refl|now apply D_idElim|now apply D_acc|now apply D_accIntro|now apply D_accElim|none].
Defined.

(** * Decidability of all judgements *)
Fixpoint ctx_dec Γ : dec (inh ([ ⊢ Γ ])).
Proof.
destruct Γ as [|A Γ]; [left; constructor; constructor|]; destruct (ctx_dec Γ) as [HG|N]; [|right; intros [H]; inversion H; subst; apply N; now constructor].
destruct (Datatypes.snd (typing A Γ HG)) as [HA|N]; [left; exact (ext_wf HA)|right; intros [H]; inversion H; subst; apply N; now constructor].
Defined.
(* the type of a term, unique up to conversion by [type_uniq], or the proof that it has none *)
Theorem type_infer Γ t : infer Γ t.
Proof.
destruct (ctx_dec Γ) as [HG|N]; [exact (Datatypes.fst (typing t Γ HG))|right; intros T [H]; apply N; constructor; exact (wf_E H)].
Defined.
Theorem type_dec Γ A : dec (inh ([ Γ ⊢ A ])).
Proof.
destruct (ctx_dec Γ) as [HG|N]; [exact (Datatypes.snd (typing A Γ HG))|right; intros [H]; apply N; constructor; exact (wf_T H)].
Defined.
Theorem typing_dec Γ t A : dec (inh ([ Γ ⊢ t : A ])).
Proof.
destruct (type_dec Γ A) as [HA|N]; [exact (check _ _ _ (type_infer Γ t) HA)|right; intros [H]; exact (N (boundary_tm _ _ _ H))].
Defined.
(* conversion, without assuming that both sides are well typed *)
Theorem convT_dec Γ A B : dec (inh ([ Γ ⊢ A ≡ B ])).
Proof.
destruct (type_dec Γ A) as [HA|N]; [|right; intros [H]; destruct (boundary_ty _ _ _ H) as [(K&_)]; apply N; now constructor].
destruct (type_dec Γ B) as [HB|N]; [exact (ty_dec _ _ _ HA HB)|right; intros [H]; destruct (boundary_ty _ _ _ H) as [(_&K)]; apply N; now constructor].
Defined.
Theorem convE_dec Γ t u A : dec (inh ([ Γ ⊢ t ≡ u : A ])).
Proof.
destruct (typing_dec Γ t A) as [Ht|N]; [|right; intros [H]; destruct (boundary_cv _ _ _ _ H) as [(K&_)]; apply N; now constructor].
destruct (typing_dec Γ u A) as [Hu|N]; [exact (tm_dec _ _ _ _ Ht Hu)|right; intros [H]; destruct (boundary_cv _ _ _ _ H) as [(_&K)]; apply N; now constructor].
Defined.
Definition results := (@type_uniq, @ctx_dec, @type_infer, @type_dec, @typing_dec, @convT_dec, @convE_dec).
Print Assumptions results.
