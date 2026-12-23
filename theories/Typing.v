(* Declarative typing for the toy: products over both sorts, natural numbers and empty
   types with elimination into both sorts, equality, a proposition, with elimination into both sorts,
   dependent pairs, with eta, and two universes, U, predicative, and PROP, impredicative, with PROP : U.
   Propositions are definitionally irrelevant: any two proofs are convertible. Accordingly, the elimination
   of equality computes as soon as both sides are convertible, whatever the proof is
   (Gilbert, Cockx, Sozeau and Tabareau, Definitional proof-irrelevance without K). The rules follow LogRel.DeclarativeTyping, except that
   application and eta also have the formation of the product as premises, and likewise for projections. *)
From LogRel Require Import Utils Syntax.All.

Reserved Notation "[ ⊢ Γ ]" (at level 0, Γ at level 50).
Reserved Notation "[ Γ ⊢ A @ s ]" (at level 0, Γ, A, s at level 50).
Reserved Notation "[ Γ ⊢ t : A @ s ]" (at level 0, Γ, t, A, s at level 50).
Reserved Notation "[ Γ ⊢ A ≡ B @ s ]" (at level 0, Γ, A, B, s at level 50).
Reserved Notation "[ Γ ⊢ t ≡ u : A @ s ]" (at level 0, Γ, t, u, A, s at level 50).

(* the type of the proof in the context of a motive of [tIdElim]: the equality of [x] and the last variable *)
Notation idMotTy A x := (tId (ren_term shift A) (ren_term shift x) (tRel 0)).
Inductive wfC : context -> Type :=
| cNil : [ ⊢ ε ]
| cCons Γ A s : [ ⊢ Γ ] -> [ Γ ⊢ A @ s ] -> [ ⊢ (Γ ,, A @ s) ]
with wfT : context -> sort -> term -> Type :=
| tySort Γ s : [ ⊢ Γ ] -> [ Γ ⊢ tSort s @ set ]
| tyNat Γ : [ ⊢ Γ ] -> [ Γ ⊢ tNat @ set ]
| tyEmpty Γ s : [ ⊢ Γ ] -> [ Γ ⊢ tEmpty s @ s ]
| tyProd Γ A sA B sB : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ B @ sB ] -> [ Γ ⊢ tProd A sA B @ sB ]
| tySig Γ A B : [ Γ ⊢ A @ set ] -> [ (Γ ,, A @ set) ⊢ B @ set ] -> [ Γ ⊢ tSig A B @ set ]
| tyUniv Γ A s : [ Γ ⊢ A : tSort s @ set ] -> [ Γ ⊢ A @ s ]
with wfE : context -> sort -> term -> term -> Type :=
| tmVar Γ n A s : [ ⊢ Γ ] -> in_ctx Γ n A s -> [ Γ ⊢ tRel n : A @ s ]
| tmProp Γ : [ ⊢ Γ ] -> [ Γ ⊢ tSort prop : tSort set @ set ]
| tmNat Γ : [ ⊢ Γ ] -> [ Γ ⊢ tNat : tSort set @ set ]
(* U is predicative: the domain must be small *)
| tmProdSet Γ A sA B : [ Γ ⊢ A : tSort sA @ set ] -> [ (Γ ,, A @ sA) ⊢ B : tSort set @ set ] -> [ Γ ⊢ tProd A sA B : tSort set @ set ]
(* PROP is impredicative: the domain is any type, possibly large *)
| tmProdProp Γ A sA B : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ B : tSort prop @ set ] -> [ Γ ⊢ tProd A sA B : tSort prop @ set ]
| tmLam Γ A sA B sB t : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ t : B @ sB ] -> [ Γ ⊢ tLambda A sA t : tProd A sA B @ sB ]
| tmApp Γ f a A sA B sB : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ B @ sB ] ->
    [ Γ ⊢ f : tProd A sA B @ sB ] -> [ Γ ⊢ a : A @ sA ] -> [ Γ ⊢ tApp f a sA : B[a..] @ sB ]
| tmZero Γ : [ ⊢ Γ ] -> [ Γ ⊢ tZero : tNat @ set ]
| tmSucc Γ n : [ Γ ⊢ n : tNat @ set ] -> [ Γ ⊢ tSucc n : tNat @ set ]
| tmElim Γ s P a b n : [ (Γ ,, tNat @ set) ⊢ P @ s ] -> [ Γ ⊢ a : P[tZero..] @ s ] -> [ Γ ⊢ b : elimSuccHypTy s P @ s ] ->
    [ Γ ⊢ n : tNat @ set ] -> [ Γ ⊢ tNatElim s P a b n : P[n..] @ s ]
| tmEmpty Γ s : [ ⊢ Γ ] -> [ Γ ⊢ tEmpty s : tSort s @ set ]
| tmEmptyElim Γ s P e s' : [ (Γ ,, tEmpty s @ s) ⊢ P @ s' ] -> [ Γ ⊢ e : tEmpty s @ s ] -> [ Γ ⊢ tEmptyElim s P e : P[e..] @ s' ]
(* equality is a proposition, whatever the size of its type, which is relevant; the motive of its eliminator has any sort, and depends on the proof *)
| tmId Γ A x y : [ Γ ⊢ A @ set ] -> [ Γ ⊢ x : A @ set ] -> [ Γ ⊢ y : A @ set ] -> [ Γ ⊢ tId A x y : tSort prop @ set ]
| tmRefl Γ A x : [ Γ ⊢ A @ set ] -> [ Γ ⊢ x : A @ set ] -> [ Γ ⊢ tRefl A x : tId A x x @ prop ]
| tmIdElim Γ s A x P hr y e : [ Γ ⊢ A @ set ] -> [ Γ ⊢ x : A @ set ] -> [ (Γ ,, A @ set ,, idMotTy A x @ prop) ⊢ P @ s ] -> [ Γ ⊢ hr : P[(tRefl A x) .: x..] @ s ] ->
    [ Γ ⊢ y : A @ set ] -> [ Γ ⊢ e : tId A x y @ prop ] -> [ Γ ⊢ tIdElim A x P hr y e : P[e .: y..] @ s ]
(* pairs: both components are relevant; the type of pairs is in U when both components are small *)
| tmSig Γ A B : [ Γ ⊢ A : tSort set @ set ] -> [ (Γ ,, A @ set) ⊢ B : tSort set @ set ] -> [ Γ ⊢ tSig A B : tSort set @ set ]
| tmPair Γ A B a b : [ Γ ⊢ A @ set ] -> [ (Γ ,, A @ set) ⊢ B @ set ] -> [ Γ ⊢ a : A @ set ] -> [ Γ ⊢ b : B[a..] @ set ] -> [ Γ ⊢ tPair A B a b : tSig A B @ set ]
| tmFst Γ A B p : [ Γ ⊢ A @ set ] -> [ (Γ ,, A @ set) ⊢ B @ set ] -> [ Γ ⊢ p : tSig A B @ set ] -> [ Γ ⊢ tFst p : A @ set ]
| tmSnd Γ A B p : [ Γ ⊢ A @ set ] -> [ (Γ ,, A @ set) ⊢ B @ set ] -> [ Γ ⊢ p : tSig A B @ set ] -> [ Γ ⊢ tSnd p : B[(tFst p)..] @ set ]
| tmConv Γ t A B s : [ Γ ⊢ t : A @ s ] -> [ Γ ⊢ A ≡ B @ s ] -> [ Γ ⊢ t : B @ s ]
with cvT : context -> sort -> term -> term -> Type :=
| ceProd Γ A B C D sA sB : [ Γ ⊢ A @ sA ] -> [ Γ ⊢ A ≡ B @ sA ] -> [ (Γ ,, A @ sA) ⊢ C ≡ D @ sB ] -> [ Γ ⊢ tProd A sA C ≡ tProd B sA D @ sB ]
| ceSig Γ A A' B B' : [ Γ ⊢ A ≡ A' @ set ] -> [ (Γ ,, A @ set) ⊢ B ≡ B' @ set ] -> [ Γ ⊢ tSig A B ≡ tSig A' B' @ set ]
| ceRefl Γ A s : [ Γ ⊢ A @ s ] -> [ Γ ⊢ A ≡ A @ s ]
| ceUniv Γ A B s : [ Γ ⊢ A ≡ B : tSort s @ set ] -> [ Γ ⊢ A ≡ B @ s ]
| ceSym Γ A B s : [ Γ ⊢ A ≡ B @ s ] -> [ Γ ⊢ B ≡ A @ s ]
| ceTrans Γ A B C s : [ Γ ⊢ A ≡ B @ s ] -> [ Γ ⊢ B ≡ C @ s ] -> [ Γ ⊢ A ≡ C @ s ]
with cvE : context -> sort -> term -> term -> term -> Type :=
| cqBeta Γ a t A sA B sB : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ t : B @ sB ] -> [ Γ ⊢ a : A @ sA ] ->
    [ Γ ⊢ tApp (tLambda A sA t) a sA ≡ t[a..] : B[a..] @ sB ]
| cqEta Γ f A sA B sB : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ B @ sB ] -> [ Γ ⊢ f : tProd A sA B @ sB ] ->
    [ Γ ⊢ tLambda A sA (tApp (ren_term shift f) (tRel 0) sA) ≡ f : tProd A sA B @ sB ]
| cqProdSet Γ A B C D sA : [ Γ ⊢ A : tSort sA @ set ] -> [ Γ ⊢ A ≡ B : tSort sA @ set ] -> [ (Γ ,, A @ sA) ⊢ C ≡ D : tSort set @ set ] ->
    [ Γ ⊢ tProd A sA C ≡ tProd B sA D : tSort set @ set ]
| cqProdProp Γ A B C D sA : [ Γ ⊢ A @ sA ] -> [ Γ ⊢ A ≡ B @ sA ] -> [ (Γ ,, A @ sA) ⊢ C ≡ D : tSort prop @ set ] ->
    [ Γ ⊢ tProd A sA C ≡ tProd B sA D : tSort prop @ set ]
| cqApp Γ f g a b A sA B sB : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ B @ sB ] ->
    [ Γ ⊢ f ≡ g : tProd A sA B @ sB ] -> [ Γ ⊢ a ≡ b : A @ sA ] -> [ Γ ⊢ tApp f a sA ≡ tApp g b sA : B[a..] @ sB ]
| cqLam Γ t u A A' A'' sA B sB : [ Γ ⊢ A @ sA ] -> [ Γ ⊢ A ≡ A' @ sA ] -> [ Γ ⊢ A ≡ A'' @ sA ] -> [ (Γ ,, A @ sA) ⊢ t ≡ u : B @ sB ] ->
    [ Γ ⊢ tLambda A' sA t ≡ tLambda A'' sA u : tProd A sA B @ sB ]
| cqSucc Γ n n' : [ Γ ⊢ n ≡ n' : tNat @ set ] -> [ Γ ⊢ tSucc n ≡ tSucc n' : tNat @ set ]
| cqElim Γ s P P' a a' b b' n n' : [ (Γ ,, tNat @ set) ⊢ P ≡ P' @ s ] -> [ Γ ⊢ a ≡ a' : P[tZero..] @ s ] -> [ Γ ⊢ b ≡ b' : elimSuccHypTy s P @ s ] ->
    [ Γ ⊢ n ≡ n' : tNat @ set ] -> [ Γ ⊢ tNatElim s P a b n ≡ tNatElim s P' a' b' n' : P[n..] @ s ]
| cqElimZ Γ s P a b : [ (Γ ,, tNat @ set) ⊢ P @ s ] -> [ Γ ⊢ a : P[tZero..] @ s ] -> [ Γ ⊢ b : elimSuccHypTy s P @ s ] ->
    [ Γ ⊢ tNatElim s P a b tZero ≡ a : P[tZero..] @ s ]
| cqElimS Γ s P a b n : [ (Γ ,, tNat @ set) ⊢ P @ s ] -> [ Γ ⊢ a : P[tZero..] @ s ] -> [ Γ ⊢ b : elimSuccHypTy s P @ s ] -> [ Γ ⊢ n : tNat @ set ] ->
    [ Γ ⊢ tNatElim s P a b (tSucc n) ≡ tApp (tApp b n set) (tNatElim s P a b n) s : P[(tSucc n)..] @ s ]
| cqEmptyElim Γ s P P' e e' s' : [ (Γ ,, tEmpty s @ s) ⊢ P ≡ P' @ s' ] -> [ Γ ⊢ e ≡ e' : tEmpty s @ s ] ->
    [ Γ ⊢ tEmptyElim s P e ≡ tEmptyElim s P' e' : P[e..] @ s' ]
| cqId Γ A A' x x' y y' : [ Γ ⊢ A ≡ A' @ set ] -> [ Γ ⊢ x ≡ x' : A @ set ] -> [ Γ ⊢ y ≡ y' : A @ set ] -> [ Γ ⊢ tId A x y ≡ tId A' x' y' : tSort prop @ set ]
| cqIdRefl Γ A A' x x' : [ Γ ⊢ A ≡ A' @ set ] -> [ Γ ⊢ x ≡ x' : A @ set ] -> [ Γ ⊢ tRefl A x ≡ tRefl A' x' : tId A x x @ prop ]
| cqIdElim Γ s A A' x x' P P' hr hr' y y' e e' : [ Γ ⊢ A ≡ A' @ set ] -> [ Γ ⊢ x ≡ x' : A @ set ] -> [ (Γ ,, A @ set ,, idMotTy A x @ prop) ⊢ P ≡ P' @ s ] ->
    [ Γ ⊢ hr ≡ hr' : P[(tRefl A x) .: x..] @ s ] -> [ Γ ⊢ y ≡ y' : A @ set ] -> [ Γ ⊢ e ≡ e' : tId A x y @ prop ] ->
    [ Γ ⊢ tIdElim A x P hr y e ≡ tIdElim A' x' P' hr' y' e' : P[e .: y..] @ s ]
(* transport computes when both sides are convertible, without looking at the proof *)
| cqIdBeta Γ s A x P hr y e : [ Γ ⊢ A @ set ] -> [ Γ ⊢ x : A @ set ] -> [ Γ ⊢ y : A @ set ] -> [ Γ ⊢ x ≡ y : A @ set ] -> [ (Γ ,, A @ set ,, idMotTy A x @ prop) ⊢ P @ s ] ->
    [ Γ ⊢ hr : P[(tRefl A x) .: x..] @ s ] -> [ Γ ⊢ e : tId A x y @ prop ] -> [ Γ ⊢ tIdElim A x P hr y e ≡ hr : P[e .: y..] @ s ]
| cqSig Γ A A' B B' : [ Γ ⊢ A ≡ A' : tSort set @ set ] -> [ (Γ ,, A @ set) ⊢ B ≡ B' : tSort set @ set ] -> [ Γ ⊢ tSig A B ≡ tSig A' B' : tSort set @ set ]
| cqPair Γ A A' A'' B B' B'' a a' b b' : [ Γ ⊢ A ≡ A' @ set ] -> [ Γ ⊢ A ≡ A'' @ set ] -> [ (Γ ,, A @ set) ⊢ B ≡ B' @ set ] -> [ (Γ ,, A @ set) ⊢ B ≡ B'' @ set ] ->
    [ Γ ⊢ a ≡ a' : A @ set ] -> [ Γ ⊢ b ≡ b' : B[a..] @ set ] -> [ Γ ⊢ tPair A' B' a b ≡ tPair A'' B'' a' b' : tSig A B @ set ]
| cqFst Γ A B p p' : [ Γ ⊢ A @ set ] -> [ (Γ ,, A @ set) ⊢ B @ set ] -> [ Γ ⊢ p ≡ p' : tSig A B @ set ] -> [ Γ ⊢ tFst p ≡ tFst p' : A @ set ]
| cqSnd Γ A B p p' : [ Γ ⊢ A @ set ] -> [ (Γ ,, A @ set) ⊢ B @ set ] -> [ Γ ⊢ p ≡ p' : tSig A B @ set ] -> [ Γ ⊢ tSnd p ≡ tSnd p' : B[(tFst p)..] @ set ]
| cqPairEta Γ A B p : [ Γ ⊢ A @ set ] -> [ (Γ ,, A @ set) ⊢ B @ set ] -> [ Γ ⊢ p : tSig A B @ set ] -> [ Γ ⊢ tPair A B (tFst p) (tSnd p) ≡ p : tSig A B @ set ]
| cqFstBeta Γ A B a b : [ Γ ⊢ A @ set ] -> [ (Γ ,, A @ set) ⊢ B @ set ] -> [ Γ ⊢ a : A @ set ] -> [ Γ ⊢ b : B[a..] @ set ] -> [ Γ ⊢ tFst (tPair A B a b) ≡ a : A @ set ]
| cqSndBeta Γ A B a b : [ Γ ⊢ A @ set ] -> [ (Γ ,, A @ set) ⊢ B @ set ] -> [ Γ ⊢ a : A @ set ] -> [ Γ ⊢ b : B[a..] @ set ] ->
    [ Γ ⊢ tSnd (tPair A B a b) ≡ b : B[(tFst (tPair A B a b))..] @ set ]
(* proof irrelevance *)
| cqIrr Γ A t u : [ Γ ⊢ t : A @ prop ] -> [ Γ ⊢ u : A @ prop ] -> [ Γ ⊢ t ≡ u : A @ prop ]
| cqRefl Γ t A s : [ Γ ⊢ t : A @ s ] -> [ Γ ⊢ t ≡ t : A @ s ]
| cqConv Γ t u A B s : [ Γ ⊢ t ≡ u : A @ s ] -> [ Γ ⊢ A ≡ B @ s ] -> [ Γ ⊢ t ≡ u : B @ s ]
| cqSym Γ t u A s : [ Γ ⊢ t ≡ u : A @ s ] -> [ Γ ⊢ u ≡ t : A @ s ]
| cqTrans Γ t u v A s : [ Γ ⊢ t ≡ u : A @ s ] -> [ Γ ⊢ u ≡ v : A @ s ] -> [ Γ ⊢ t ≡ v : A @ s ]
where "[ ⊢ Γ ]" := (wfC Γ) and "[ Γ ⊢ A @ s ]" := (wfT Γ s A) and "[ Γ ⊢ t : A @ s ]" := (wfE Γ s t A)
and "[ Γ ⊢ A ≡ B @ s ]" := (cvT Γ s A B) and "[ Γ ⊢ t ≡ u : A @ s ]" := (cvE Γ s t u A).

Scheme wfC_r := Minimality for wfC Sort Type with wfT_r := Minimality for wfT Sort Type with wfE_r := Minimality for wfE Sort Type
with cvT_r := Minimality for cvT Sort Type with cvE_r := Minimality for cvE Sort Type.
Combined Scheme typing_r from wfC_r, wfT_r, wfE_r, cvT_r, cvE_r.

(* judgements are only derivable in well-formed contexts *)
Lemma wf_ctx : (forall Γ, [ ⊢ Γ ] -> [ ⊢ Γ ]) * ((forall Γ s A, [ Γ ⊢ A @ s ] -> [ ⊢ Γ ]) * ((forall Γ s t A, [ Γ ⊢ t : A @ s ] -> [ ⊢ Γ ]) *
  ((forall Γ s A B, [ Γ ⊢ A ≡ B @ s ] -> [ ⊢ Γ ]) * (forall Γ s t u A, [ Γ ⊢ t ≡ u : A @ s ] -> [ ⊢ Γ ])))).
Proof.
apply (typing_r (fun Γ => [ ⊢ Γ ]) (fun Γ _ _ => [ ⊢ Γ ]) (fun Γ _ _ _ => [ ⊢ Γ ]) (fun Γ _ _ _ => [ ⊢ Γ ]) (fun Γ _ _ _ _ => [ ⊢ Γ ])); intros; try assumption; now constructor.
Qed.

(* well-typed terms are well scoped: they only depend on the variables of their context *)
Definition scoped n t := forall σ, (forall m, m < n -> σ m = tRel m) -> t[σ] = t.
Lemma in_ctx_length Γ n A s : in_ctx Γ n A s -> n < length Γ.
Proof. induction 1; cbn; [apply PeanoNat.Nat.lt_0_succ|now apply -> PeanoNat.Nat.succ_lt_mono]. Qed.
Lemma up_id n σ : (forall m, m < n -> σ m = tRel m) -> forall m, m < S n -> up_term_term σ m = tRel m.
Proof. intros H [|m] Hm; [reflexivity|]; unfold up_term_term; cbn; unfold core.funcomp; rewrite (H m) by (now apply PeanoNat.Nat.succ_lt_mono); reflexivity. Qed.
Lemma scoped_ext n t : scoped n t -> forall σ τ, (forall m, m < n -> σ m = τ m) -> t[σ] = t[τ].
Proof.
intros H σ τ E; pose (δ := fun m => if PeanoNat.Nat.ltb m n then tRel m else tZero).
assert (Hd : t[δ] = t) by (apply H; intros m Hm; unfold δ; now rewrite (proj2 (PeanoNat.Nat.ltb_lt _ _) Hm)).
rewrite <- Hd, !substSubst_term; apply ext_term; intros m; unfold δ, core.funcomp; destruct (PeanoNat.Nat.ltb m n) eqn:e; [|reflexivity]; exact (E m (proj1 (PeanoNat.Nat.ltb_lt _ _) e)).
Qed.
Lemma scoped_shift n t : scoped n t -> scoped (S n) t⟨↑⟩.
Proof.
intros H σ E; rewrite renSubst_term, rinstInst'_term; apply (scoped_ext _ _ H); intros m Hm; unfold core.funcomp; apply E; now apply -> PeanoNat.Nat.succ_lt_mono.
Qed.
Lemma scoped_beta n t u : scoped (S n) t -> scoped n u -> scoped n t[u..].
Proof.
intros H K σ E; rewrite substSubst_term; apply (scoped_ext _ _ H); intros [|m] Hm; unfold core.funcomp; cbn; [exact (K _ E)|]; apply E; now apply PeanoNat.Nat.succ_lt_mono.
Qed.
Lemma typing_scoped : (forall Γ, [ ⊢ Γ ] -> True) * ((forall Γ s A, [ Γ ⊢ A @ s ] -> scoped (length Γ) A) * ((forall Γ s t A, [ Γ ⊢ t : A @ s ] -> scoped (length Γ) t) *
  ((forall Γ s A B, [ Γ ⊢ A ≡ B @ s ] -> scoped (length Γ) A /\ scoped (length Γ) B) * (forall Γ s t u A, [ Γ ⊢ t ≡ u : A @ s ] -> scoped (length Γ) t /\ scoped (length Γ) u)))).
Proof.
apply (typing_r (fun Γ => True) (fun Γ _ A => scoped (length Γ) A) (fun Γ _ t _ => scoped (length Γ) t) (fun Γ _ A B => scoped (length Γ) A /\ scoped (length Γ) B) (fun Γ _ t u _ => scoped (length Γ) t /\ scoped (length Γ) u));
  intros; repeat match goal with H : _ /\ _ |- _ => destruct H end; try exact I; try assumption; repeat split; try assumption; try (now apply scoped_beta);
  intros σ E; cbn; pose proof (up_id _ _ E) as E1; pose proof (up_id _ _ E1) as E2; repeat f_equal; auto.
- intros _; exact (E _ (in_ctx_length _ _ _ _ H1)).
- apply (scoped_shift _ _ H4); exact E1.
Qed.
