(* Declarative typing for the toy: products over both sorts, natural numbers and empty
   types with elimination into both sorts, accessibility, a proposition, with elimination
   into both sorts, equality, likewise, dependent pairs, with eta, and two universes, U, predicative,
   and PROP, impredicative, with PROP : U, and PROP included in U. The rules follow LogRel.DeclarativeTyping, except that
   application and eta also have the formation of the product as premises, and likewise for projections. *)
From LogRel Require Import Utils Syntax.All.

(* Contexts are lists of types. No judgement mentions the sort of a type. By cumulativity, all types are types of sort [set],
   which is how the fundamental lemma interprets them. In contrast, the contexts of [LogRel], written
   [Γ ,, A @ s], assign a sort to each variable. The model uses them for valid environments. *)
Definition ctx := list term.
Declare Scope ctx_scope.
Delimit Scope ctx_scope with ctx.
Bind Scope ctx_scope with ctx.
Notation "'ε'" := (@nil term) : ctx_scope.
Definition cext (Γ : ctx) (A : term) : ctx := cons A Γ.
Notation "Γ ,, A" := (cext Γ A) (at level 20, A at next level, left associativity) : ctx_scope.
Inductive in_ct : ctx -> nat -> term -> Type :=
| ct_here (Γ : ctx) A : in_ct (Γ ,, A) 0 A⟨↑⟩
| ct_there (Γ : ctx) A B n : in_ct Γ n A -> in_ct (Γ ,, B) (S n) A⟨↑⟩.

(* the context of a list of declarations with sorts *)
Fixpoint er (Δ : context) : ctx := match Δ with nil => nil | Datatypes.cons d Δ => cext (er Δ) (decl_type d) end.
Lemma er_in G n A s : in_ctx G n A s -> in_ct (er G) n A.
Proof. induction 1; cbn; [apply ct_here|now apply ct_there]. Qed.
Lemma in_ct_er Δ n A : in_ct (er Δ) n A -> { s & in_ctx Δ n A s }.
Proof.
remember (er Δ) as Γ eqn:e; intros H; revert Δ e; induction H as [Γ A|Γ A B n H IH]; intros [|[A' s'] Δ] e; try discriminate; injection e; intros; subst.
- exists s'; constructor.
- destruct (IH _ eq_refl) as [s K]; exists s; now constructor.
Qed.

Reserved Notation "[ ⊢ Γ ]" (at level 0, Γ at level 50).
Reserved Notation "[ Γ ⊢ A ]" (at level 0, Γ, A at level 50).
Reserved Notation "[ Γ ⊢ t : A ]" (at level 0, Γ, t, A at level 50).
Reserved Notation "[ Γ ⊢ A ≡ B ]" (at level 0, Γ, A, B at level 50).
Reserved Notation "[ Γ ⊢ t ≡ u : A ]" (at level 0, Γ, t, u, A at level 50).

Inductive wfC : ctx -> Type :=
| cNil : [ ⊢ ε ]
| cCons Γ A : [ ⊢ Γ ] -> [ Γ ⊢ A ] -> [ ⊢ (Γ ,, A) ]
with wfT : ctx -> term -> Type :=
| tySort Γ s : [ ⊢ Γ ] -> [ Γ ⊢ tSort s ]
| tyNat Γ : [ ⊢ Γ ] -> [ Γ ⊢ tNat ]
| tyEmpty Γ s : [ ⊢ Γ ] -> [ Γ ⊢ tEmpty s ]
| tyProd Γ A B : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ B ] -> [ Γ ⊢ tProd A B ]
| tySig Γ A B : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ B ] -> [ Γ ⊢ tSig A B ]
| tyUniv Γ A s : [ Γ ⊢ A : tSort s ] -> [ Γ ⊢ A ]
with wfE : ctx -> term -> term -> Type :=
| tmVar Γ n A : [ ⊢ Γ ] -> in_ct Γ n A -> [ Γ ⊢ tRel n : A ]
| tmProp Γ : [ ⊢ Γ ] -> [ Γ ⊢ tSort prop : tSort set ]
| tmNat Γ : [ ⊢ Γ ] -> [ Γ ⊢ tNat : tSort set ]
(* U is predicative: the domain must be small *)
| tmProdSet Γ A sA B : [ Γ ⊢ A : tSort sA ] -> [ (Γ ,, A) ⊢ B : tSort set ] -> [ Γ ⊢ tProd A B : tSort set ]
(* PROP is impredicative: the domain is any type, possibly large *)
| tmProdProp Γ A B : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ B : tSort prop ] -> [ Γ ⊢ tProd A B : tSort prop ]
| tmLam Γ A B t : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ t : B ] -> [ Γ ⊢ tLambda A t : tProd A B ]
| tmApp Γ f a A B : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ B ] ->
    [ Γ ⊢ f : tProd A B ] -> [ Γ ⊢ a : A ] -> [ Γ ⊢ tApp f a : B[a..] ]
| tmZero Γ : [ ⊢ Γ ] -> [ Γ ⊢ tZero : tNat ]
| tmSucc Γ n : [ Γ ⊢ n : tNat ] -> [ Γ ⊢ tSucc n : tNat ]
| tmElim Γ P a b n : [ (Γ ,, tNat) ⊢ P ] -> [ Γ ⊢ a : P[tZero..] ] -> [ Γ ⊢ b : elimSuccHypTy P ] ->
    [ Γ ⊢ n : tNat ] -> [ Γ ⊢ tNatElim P a b n : P[n..] ]
| tmEmpty Γ s : [ ⊢ Γ ] -> [ Γ ⊢ tEmpty s : tSort s ]
| tmEmptyElim Γ s P e : [ (Γ ,, tEmpty s) ⊢ P ] -> [ Γ ⊢ e : tEmpty s ] -> [ Γ ⊢ tEmptyElim P e : P[e..] ]
(* accessibility is a proposition, whatever the size of its type; its arguments are parameters,
   and as in Rocq it can be eliminated into any sort *)
| tmAcc Γ A R x : [ Γ ⊢ A ] -> [ Γ ⊢ R : accRelTy A ] -> [ Γ ⊢ x : A ] -> [ Γ ⊢ tAcc A R x : tSort prop ]
| tmAccIntro Γ A R x f : [ Γ ⊢ A ] -> [ Γ ⊢ R : accRelTy A ] -> [ Γ ⊢ x : A ] -> [ Γ ⊢ f : accInvTy A R x ] ->
    [ Γ ⊢ tAccIntro A R x f : tAcc A R x ]
| tmAccElim Γ A R P F x p : [ Γ ⊢ A ] -> [ Γ ⊢ R : accRelTy A ] -> [ (Γ ,, A ,, accMotTy A R) ⊢ P ] -> [ Γ ⊢ F : elimAccHypTy A R P ] ->
    [ Γ ⊢ x : A ] -> [ Γ ⊢ p : tAcc A R x ] -> [ Γ ⊢ tAccElim A R P F x p : P[p .: x..] ]
(* equality is a proposition too, whatever the size of its type; the motive of its eliminator has any sort, and depends on the proof *)
| tmId Γ A x y : [ Γ ⊢ A ] -> [ Γ ⊢ x : A ] -> [ Γ ⊢ y : A ] -> [ Γ ⊢ tId A x y : tSort prop ]
| tmRefl Γ A x : [ Γ ⊢ A ] -> [ Γ ⊢ x : A ] -> [ Γ ⊢ tRefl A x : tId A x x ]
| tmIdElim Γ A x P hr y e : [ Γ ⊢ A ] -> [ Γ ⊢ x : A ] -> [ (Γ ,, A ,, idMotTy A x) ⊢ P ] -> [ Γ ⊢ hr : P[(tRefl A x) .: x..] ] ->
    [ Γ ⊢ y : A ] -> [ Γ ⊢ e : tId A x y ] -> [ Γ ⊢ tIdElim A x P hr y e : P[e .: y..] ]
(* pairs: the components have any sort, which the term does not mention; the type of pairs is in U when both components are small *)
| tmSig Γ A sA B sB : [ Γ ⊢ A : tSort sA ] -> [ (Γ ,, A) ⊢ B : tSort sB ] -> [ Γ ⊢ tSig A B : tSort set ]
| tmPair Γ A B a b : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ B ] -> [ Γ ⊢ a : A ] -> [ Γ ⊢ b : B[a..] ] -> [ Γ ⊢ tPair A B a b : tSig A B ]
| tmFst Γ A B p : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ B ] -> [ Γ ⊢ p : tSig A B ] -> [ Γ ⊢ tFst p : A ]
| tmSnd Γ A B p : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ B ] -> [ Γ ⊢ p : tSig A B ] -> [ Γ ⊢ tSnd p : B[(tFst p)..] ]
| tmConv Γ t A B : [ Γ ⊢ t : A ] -> [ Γ ⊢ A ≡ B ] -> [ Γ ⊢ t : B ]
(* cumulativity: a proposition is a small type *)
| tmCum Γ A : [ Γ ⊢ A : tSort prop ] -> [ Γ ⊢ A : tSort set ]
with cvT : ctx -> term -> term -> Type :=
| ceProd Γ A B C D : [ Γ ⊢ A ] -> [ Γ ⊢ A ≡ B ] -> [ (Γ ,, A) ⊢ C ≡ D ] -> [ Γ ⊢ tProd A C ≡ tProd B D ]
| ceSig Γ A A' B B' : [ Γ ⊢ A ≡ A' ] -> [ (Γ ,, A) ⊢ B ≡ B' ] -> [ Γ ⊢ tSig A B ≡ tSig A' B' ]
| ceRefl Γ A : [ Γ ⊢ A ] -> [ Γ ⊢ A ≡ A ]
| ceUniv Γ A B s : [ Γ ⊢ A ≡ B : tSort s ] -> [ Γ ⊢ A ≡ B ]
| ceSym Γ A B : [ Γ ⊢ A ≡ B ] -> [ Γ ⊢ B ≡ A ]
| ceTrans Γ A B C : [ Γ ⊢ A ≡ B ] -> [ Γ ⊢ B ≡ C ] -> [ Γ ⊢ A ≡ C ]
with cvE : ctx -> term -> term -> term -> Type :=
| cqBeta Γ a t A B : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ t : B ] -> [ Γ ⊢ a : A ] ->
    [ Γ ⊢ tApp (tLambda A t) a ≡ t[a..] : B[a..] ]
| cqEta Γ f A B : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ B ] -> [ Γ ⊢ f : tProd A B ] ->
    [ Γ ⊢ tLambda A (tApp (ren_term shift f) (tRel 0)) ≡ f : tProd A B ]
| cqProdSet Γ A B C D sA : [ Γ ⊢ A : tSort sA ] -> [ Γ ⊢ A ≡ B : tSort sA ] -> [ (Γ ,, A) ⊢ C ≡ D : tSort set ] ->
    [ Γ ⊢ tProd A C ≡ tProd B D : tSort set ]
| cqProdProp Γ A B C D : [ Γ ⊢ A ] -> [ Γ ⊢ A ≡ B ] -> [ (Γ ,, A) ⊢ C ≡ D : tSort prop ] ->
    [ Γ ⊢ tProd A C ≡ tProd B D : tSort prop ]
| cqApp Γ f g a b A B : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ B ] ->
    [ Γ ⊢ f ≡ g : tProd A B ] -> [ Γ ⊢ a ≡ b : A ] -> [ Γ ⊢ tApp f a ≡ tApp g b : B[a..] ]
| cqLam Γ t u A A' A'' B : [ Γ ⊢ A ] -> [ Γ ⊢ A ≡ A' ] -> [ Γ ⊢ A ≡ A'' ] -> [ (Γ ,, A) ⊢ t ≡ u : B ] ->
    [ Γ ⊢ tLambda A' t ≡ tLambda A'' u : tProd A B ]
| cqSucc Γ n n' : [ Γ ⊢ n ≡ n' : tNat ] -> [ Γ ⊢ tSucc n ≡ tSucc n' : tNat ]
| cqElim Γ P P' a a' b b' n n' : [ (Γ ,, tNat) ⊢ P ≡ P' ] -> [ Γ ⊢ a ≡ a' : P[tZero..] ] -> [ Γ ⊢ b ≡ b' : elimSuccHypTy P ] ->
    [ Γ ⊢ n ≡ n' : tNat ] -> [ Γ ⊢ tNatElim P a b n ≡ tNatElim P' a' b' n' : P[n..] ]
| cqElimZ Γ P a b : [ (Γ ,, tNat) ⊢ P ] -> [ Γ ⊢ a : P[tZero..] ] -> [ Γ ⊢ b : elimSuccHypTy P ] ->
    [ Γ ⊢ tNatElim P a b tZero ≡ a : P[tZero..] ]
| cqElimS Γ P a b n : [ (Γ ,, tNat) ⊢ P ] -> [ Γ ⊢ a : P[tZero..] ] -> [ Γ ⊢ b : elimSuccHypTy P ] -> [ Γ ⊢ n : tNat ] ->
    [ Γ ⊢ tNatElim P a b (tSucc n) ≡ tApp (tApp b n) (tNatElim P a b n) : P[(tSucc n)..] ]
| cqEmptyElim Γ s P P' e e' : [ (Γ ,, tEmpty s) ⊢ P ≡ P' ] -> [ Γ ⊢ e ≡ e' : tEmpty s ] ->
    [ Γ ⊢ tEmptyElim P e ≡ tEmptyElim P' e' : P[e..] ]
| cqAcc Γ A A' R R' x x' : [ Γ ⊢ A ≡ A' ] -> [ Γ ⊢ R ≡ R' : accRelTy A ] -> [ Γ ⊢ x ≡ x' : A ] ->
    [ Γ ⊢ tAcc A R x ≡ tAcc A' R' x' : tSort prop ]
| cqAccIntro Γ A A' R R' x x' f f' : [ Γ ⊢ A ≡ A' ] -> [ Γ ⊢ R ≡ R' : accRelTy A ] -> [ Γ ⊢ x ≡ x' : A ] -> [ Γ ⊢ f ≡ f' : accInvTy A R x ] ->
    [ Γ ⊢ tAccIntro A R x f ≡ tAccIntro A' R' x' f' : tAcc A R x ]
| cqAccElim Γ A A' R R' P P' F F' x x' p p' : [ Γ ⊢ A ≡ A' ] -> [ Γ ⊢ R ≡ R' : accRelTy A ] -> [ (Γ ,, A ,, accMotTy A R) ⊢ P ≡ P' ] ->
    [ Γ ⊢ F ≡ F' : elimAccHypTy A R P ] -> [ Γ ⊢ x ≡ x' : A ] -> [ Γ ⊢ p ≡ p' : tAcc A R x ] ->
    [ Γ ⊢ tAccElim A R P F x p ≡ tAccElim A' R' P' F' x' p' : P[p .: x..] ]
| cqAccBeta Γ A R P F x f : [ Γ ⊢ A ] -> [ Γ ⊢ R : accRelTy A ] -> [ (Γ ,, A ,, accMotTy A R) ⊢ P ] -> [ Γ ⊢ F : elimAccHypTy A R P ] ->
    [ Γ ⊢ x : A ] -> [ Γ ⊢ f : accInvTy A R x ] -> [ Γ ⊢ tAccElim A R P F x (tAccIntro A R x f) ≡ accRed A R P F x f : P[(tAccIntro A R x f) .: x..] ]
| cqId Γ A A' x x' y y' : [ Γ ⊢ A ≡ A' ] -> [ Γ ⊢ x ≡ x' : A ] -> [ Γ ⊢ y ≡ y' : A ] -> [ Γ ⊢ tId A x y ≡ tId A' x' y' : tSort prop ]
| cqIdRefl Γ A A' x x' : [ Γ ⊢ A ≡ A' ] -> [ Γ ⊢ x ≡ x' : A ] -> [ Γ ⊢ tRefl A x ≡ tRefl A' x' : tId A x x ]
| cqIdElim Γ A A' x x' P P' hr hr' y y' e e' : [ Γ ⊢ A ≡ A' ] -> [ Γ ⊢ x ≡ x' : A ] -> [ (Γ ,, A ,, idMotTy A x) ⊢ P ≡ P' ] ->
    [ Γ ⊢ hr ≡ hr' : P[(tRefl A x) .: x..] ] -> [ Γ ⊢ y ≡ y' : A ] -> [ Γ ⊢ e ≡ e' : tId A x y ] ->
    [ Γ ⊢ tIdElim A x P hr y e ≡ tIdElim A' x' P' hr' y' e' : P[e .: y..] ]
| cqIdBeta Γ A x P hr : [ Γ ⊢ A ] -> [ Γ ⊢ x : A ] -> [ (Γ ,, A ,, idMotTy A x) ⊢ P ] -> [ Γ ⊢ hr : P[(tRefl A x) .: x..] ] ->
    [ Γ ⊢ tIdElim A x P hr x (tRefl A x) ≡ hr : P[(tRefl A x) .: x..] ]
| cqSig Γ A A' B B' sA sB : [ Γ ⊢ A ≡ A' : tSort sA ] -> [ (Γ ,, A) ⊢ B ≡ B' : tSort sB ] -> [ Γ ⊢ tSig A B ≡ tSig A' B' : tSort set ]
| cqPair Γ A A' A'' B B' B'' a a' b b' : [ Γ ⊢ A ≡ A' ] -> [ Γ ⊢ A ≡ A'' ] -> [ (Γ ,, A) ⊢ B ≡ B' ] -> [ (Γ ,, A) ⊢ B ≡ B'' ] ->
    [ Γ ⊢ a ≡ a' : A ] -> [ Γ ⊢ b ≡ b' : B[a..] ] -> [ Γ ⊢ tPair A' B' a b ≡ tPair A'' B'' a' b' : tSig A B ]
| cqFst Γ A B p p' : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ B ] -> [ Γ ⊢ p ≡ p' : tSig A B ] -> [ Γ ⊢ tFst p ≡ tFst p' : A ]
| cqSnd Γ A B p p' : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ B ] -> [ Γ ⊢ p ≡ p' : tSig A B ] -> [ Γ ⊢ tSnd p ≡ tSnd p' : B[(tFst p)..] ]
| cqPairEta Γ A B p : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ B ] -> [ Γ ⊢ p : tSig A B ] -> [ Γ ⊢ tPair A B (tFst p) (tSnd p) ≡ p : tSig A B ]
| cqFstBeta Γ A B a b : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ B ] -> [ Γ ⊢ a : A ] -> [ Γ ⊢ b : B[a..] ] -> [ Γ ⊢ tFst (tPair A B a b) ≡ a : A ]
| cqSndBeta Γ A B a b : [ Γ ⊢ A ] -> [ (Γ ,, A) ⊢ B ] -> [ Γ ⊢ a : A ] -> [ Γ ⊢ b : B[a..] ] ->
    [ Γ ⊢ tSnd (tPair A B a b) ≡ b : B[(tFst (tPair A B a b))..] ]
| cqRefl Γ t A : [ Γ ⊢ t : A ] -> [ Γ ⊢ t ≡ t : A ]
| cqConv Γ t u A B : [ Γ ⊢ t ≡ u : A ] -> [ Γ ⊢ A ≡ B ] -> [ Γ ⊢ t ≡ u : B ]
| cqSym Γ t u A : [ Γ ⊢ t ≡ u : A ] -> [ Γ ⊢ u ≡ t : A ]
| cqTrans Γ t u v A : [ Γ ⊢ t ≡ u : A ] -> [ Γ ⊢ u ≡ v : A ] -> [ Γ ⊢ t ≡ v : A ]
| cqCum Γ A B : [ Γ ⊢ A ≡ B : tSort prop ] -> [ Γ ⊢ A ≡ B : tSort set ]
where "[ ⊢ Γ ]" := (wfC Γ) and "[ Γ ⊢ A ]" := (wfT Γ A) and "[ Γ ⊢ t : A ]" := (wfE Γ t A)
and "[ Γ ⊢ A ≡ B ]" := (cvT Γ A B) and "[ Γ ⊢ t ≡ u : A ]" := (cvE Γ t u A).

Scheme wfC_r := Minimality for wfC Sort Type with wfT_r := Minimality for wfT Sort Type with wfE_r := Minimality for wfE Sort Type
with cvT_r := Minimality for cvT Sort Type with cvE_r := Minimality for cvE Sort Type.
Combined Scheme typing_r from wfC_r, wfT_r, wfE_r, cvT_r, cvE_r.

(* judgements are only derivable in well-formed contexts *)
Lemma wf_ctx : (forall Γ, [ ⊢ Γ ] -> [ ⊢ Γ ]) * ((forall Γ A, [ Γ ⊢ A ] -> [ ⊢ Γ ]) * ((forall Γ t A, [ Γ ⊢ t : A ] -> [ ⊢ Γ ]) *
  ((forall Γ A B, [ Γ ⊢ A ≡ B ] -> [ ⊢ Γ ]) * (forall Γ t u A, [ Γ ⊢ t ≡ u : A ] -> [ ⊢ Γ ])))).
Proof.
apply (typing_r (fun Γ => [ ⊢ Γ ]) (fun Γ _ => [ ⊢ Γ ]) (fun Γ _ _ => [ ⊢ Γ ]) (fun Γ _ _ => [ ⊢ Γ ]) (fun Γ _ _ _ => [ ⊢ Γ ])); intros; try assumption; now constructor.
Qed.

(* judgements are well scoped *)
Lemma in_ct_length Γ n A : in_ct Γ n A -> n < length Γ.
Proof. induction 1; cbn; [apply PeanoNat.Nat.lt_0_succ|now apply -> PeanoNat.Nat.succ_lt_mono]. Qed.
Definition closedc (Γ : ctx) : Prop := forall n A, in_ct Γ n A -> closedn (length Γ) A.
Lemma closedn_var n m : m < n -> closedn n (tRel m). Proof. apply PeanoNat.Nat.ltb_lt. Qed.
Lemma closedn_prod n A B : closedn n (tProd A B) <-> closedn n A /\ closedn (S n) B.
Proof. unfold closedn, is_true; cbn; now rewrite Bool.andb_true_iff. Qed.
Lemma closedn_sig n A B : closedn n (tSig A B) <-> closedn n A /\ closedn (S n) B.
Proof. unfold closedn, is_true; cbn; now rewrite Bool.andb_true_iff. Qed.
Lemma closedn_acc n A R x : closedn n (tAcc A R x) <-> closedn n A /\ closedn n R /\ closedn n x.
Proof. unfold closedn, is_true; cbn; now rewrite !Bool.andb_true_iff. Qed.
Lemma closedn_id n A x y : closedn n (tId A x y) <-> closedn n A /\ closedn n x /\ closedn n y.
Proof. unfold closedn, is_true; cbn; now rewrite !Bool.andb_true_iff. Qed.
Lemma closedn_up2 k t : closedn (S (S k)) t -> closedn (S (S (S k))) t⟨upRen_term_term (upRen_term_term ↑)⟩.
Proof. apply closedn_ren; intros [|[|m]] Hm; cbn; unfold shift; Lia.lia. Qed.
Lemma accRed_closed n A R P F x f : closedn n A -> closedn n R -> closedn (S (S n)) P -> closedn n F -> closedn n x -> closedn n f -> closedn n (accRed A R P F x f).
Proof.
intros HA HR HP HF Hx Hf; pose proof (closedn_up2 _ _ (closedn_up2 _ _ HP)) as HP2; pose proof (closedn_shift _ _ HR) as R1; pose proof (closedn_shift _ _ Hx) as x1.
pose proof (closedn_shift _ _ (closedn_shift _ _ HA)) as A2; pose proof (closedn_shift _ _ R1) as R2; pose proof (closedn_shift _ _ (closedn_shift _ _ HF)) as F2; pose proof (closedn_shift _ _ (closedn_shift _ _ Hf)) as f2.
unfold closedn, is_true in *; unfold accRed, accIh; cbn; rewrite HF, Hx, Hf, HA, R1, x1, A2, R2, HP2, F2, f2; reflexivity.
Qed.
Lemma closedn_accRel n A : closedn n A -> closedn n (accRelTy A).
Proof. intros H; pose proof (closedn_shift _ _ H) as H'; unfold accRelTy; apply closedn_prod; split; [exact H|]; apply closedn_prod; split; [exact H'|reflexivity]. Qed.
Lemma closedn_accInv n A R x : closedn n A -> closedn n R -> closedn n x -> closedn n (accInvTy A R x).
Proof.
intros HA HR Hx; pose proof (closedn_shift _ _ HR) as R1; pose proof (closedn_shift _ _ Hx) as x1; pose proof (closedn_shift _ _ (closedn_shift _ _ HA)) as A2; pose proof (closedn_shift _ _ R1) as R2.
unfold closedn, is_true in *; unfold accInvTy; cbn; rewrite HA, R1, x1, A2, R2; reflexivity.
Qed.
Ltac cl_split := unfold closedn, is_true in *; cbn [is_closedn length] in *; repeat match goal with
  | H : context [andb _ _ = true] |- _ => rewrite Bool.andb_true_iff in H | H : _ /\ _ |- _ => destruct H | |- context [andb _ _ = true] => rewrite Bool.andb_true_iff | |- _ /\ _ => split end.
Lemma typing_closed : (forall Γ, [ ⊢ Γ ] -> closedc Γ) * ((forall Γ A, [ Γ ⊢ A ] -> closedn (length Γ) A) * ((forall Γ t A, [ Γ ⊢ t : A ] -> closedn (length Γ) t /\ closedn (length Γ) A) *
  ((forall Γ A B, [ Γ ⊢ A ≡ B ] -> closedn (length Γ) A /\ closedn (length Γ) B) * (forall Γ t u A, [ Γ ⊢ t ≡ u : A ] -> closedn (length Γ) t /\ closedn (length Γ) u /\ closedn (length Γ) A)))).
Proof.
apply (typing_r closedc (fun Γ A => closedn (length Γ) A) (fun Γ t A => closedn (length Γ) t /\ closedn (length Γ) A) (fun Γ A B => closedn (length Γ) A /\ closedn (length Γ) B)
  (fun Γ t u A => closedn (length Γ) t /\ closedn (length Γ) u /\ closedn (length Γ) A)); intros.
1: intros n A H; inversion H.
1: match goal with HC : closedc ?G, HA : closedn _ ?A |- _ => intros n B H'; remember (cext G A) as G' eqn:e; destruct H' as [G0 A0|G0 A0 B0 n H']; injection e; intros; subst; cbn; apply closedn_shift; [exact HA|exact (HC _ _ H')] end.
all: cl_split; try reflexivity; try assumption.
all: try solve [apply (closedn_beta _ _ _); unfold closedn, is_true; cbn; cl_split; assumption || reflexivity].
all: try solve [apply (closedn_beta2 _ _ _ _); unfold closedn, is_true; cbn; cl_split; assumption].
all: try solve [apply (closedn_shift _ _); assumption].
all: try solve [apply accRed_closed; assumption].
all: try solve [apply closedn_accRel; assumption|apply closedn_accInv; assumption].
all: try solve [apply PeanoNat.Nat.ltb_lt; eapply in_ct_length; eassumption|match goal with H : closedc _ |- _ => eapply H; eassumption end].
Qed.
