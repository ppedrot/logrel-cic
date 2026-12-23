(* Declarative typing for the toy: products over both sorts, natural numbers and empty
   types with elimination into both sorts, accessibility, a proposition, with elimination
   into both sorts, equality, likewise, dependent pairs, with eta, and two universes, U, predicative, and PROP, impredicative, with PROP : U. The rules follow LogRel.DeclarativeTyping, except that
   application and eta also have the formation of the product as premises, and likewise for projections. *)
From LogRel Require Import Utils Syntax.All.

Reserved Notation "[ ⊢ Γ ]" (at level 0, Γ at level 50).
Reserved Notation "[ Γ ⊢ A @ s ]" (at level 0, Γ, A, s at level 50).
Reserved Notation "[ Γ ⊢ t : A @ s ]" (at level 0, Γ, t, A, s at level 50).
Reserved Notation "[ Γ ⊢ A ≡ B @ s ]" (at level 0, Γ, A, B, s at level 50).
Reserved Notation "[ Γ ⊢ t ≡ u : A @ s ]" (at level 0, Γ, t, u, A, s at level 50).

(* the type of the proof in the context of a motive of [tIdElim]: the equality of [x] and the last variable *)
Notation idMotTy A x := (tId (ren_term shift A) (ren_term shift x) (tRel 0)).
(* the type of the proof in the context of a motive of [tAccElim]: the accessibility of the last variable *)
Notation accMotTy sA A R := (tAcc sA (ren_term shift A) (ren_term shift R) (tRel 0)).
Inductive wfC : context -> Type :=
| cNil : [ ⊢ ε ]
| cCons Γ A s : [ ⊢ Γ ] -> [ Γ ⊢ A @ s ] -> [ ⊢ (Γ ,, A @ s) ]
with wfT : context -> sort -> term -> Type :=
| tySort Γ s : [ ⊢ Γ ] -> [ Γ ⊢ tSort s @ set ]
| tyNat Γ : [ ⊢ Γ ] -> [ Γ ⊢ tNat @ set ]
| tyEmpty Γ s : [ ⊢ Γ ] -> [ Γ ⊢ tEmpty s @ s ]
| tyProd Γ A sA B sB : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ B @ sB ] -> [ Γ ⊢ tProd A sA B @ sB ]
| tySig Γ A sA B sB : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ B @ sB ] -> [ Γ ⊢ tSig A B @ set ]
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
(* accessibility is a proposition, whatever the size of its type; its arguments are parameters,
   and as in Rocq it can be eliminated into any sort *)
| tmAcc Γ sA A R x : [ Γ ⊢ A @ sA ] -> [ Γ ⊢ R : accRelTy sA A @ set ] -> [ Γ ⊢ x : A @ sA ] -> [ Γ ⊢ tAcc sA A R x : tSort prop @ set ]
| tmAccIntro Γ sA A R x f : [ Γ ⊢ A @ sA ] -> [ Γ ⊢ R : accRelTy sA A @ set ] -> [ Γ ⊢ x : A @ sA ] -> [ Γ ⊢ f : accInvTy sA A R x @ prop ] ->
    [ Γ ⊢ tAccIntro sA A R x f : tAcc sA A R x @ prop ]
| tmAccElim Γ sA s A R P F x p : [ Γ ⊢ A @ sA ] -> [ Γ ⊢ R : accRelTy sA A @ set ] -> [ (Γ ,, A @ sA ,, accMotTy sA A R @ prop) ⊢ P @ s ] -> [ Γ ⊢ F : elimAccHypTy sA s A R P @ s ] ->
    [ Γ ⊢ x : A @ sA ] -> [ Γ ⊢ p : tAcc sA A R x @ prop ] -> [ Γ ⊢ tAccElim sA s A R P F x p : P[p .: x..] @ s ]
(* equality is a proposition too, whatever the size of its type; the motive of its eliminator has any sort, and depends on the proof *)
| tmId Γ sA A x y : [ Γ ⊢ A @ sA ] -> [ Γ ⊢ x : A @ sA ] -> [ Γ ⊢ y : A @ sA ] -> [ Γ ⊢ tId A x y : tSort prop @ set ]
| tmRefl Γ sA A x : [ Γ ⊢ A @ sA ] -> [ Γ ⊢ x : A @ sA ] -> [ Γ ⊢ tRefl A x : tId A x x @ prop ]
| tmIdElim Γ sA s A x P hr y e : [ Γ ⊢ A @ sA ] -> [ Γ ⊢ x : A @ sA ] -> [ (Γ ,, A @ sA ,, idMotTy A x @ prop) ⊢ P @ s ] -> [ Γ ⊢ hr : P[(tRefl A x) .: x..] @ s ] ->
    [ Γ ⊢ y : A @ sA ] -> [ Γ ⊢ e : tId A x y @ prop ] -> [ Γ ⊢ tIdElim A x P hr y e : P[e .: y..] @ s ]
(* pairs: the components have any sort, which the term does not mention; the type of pairs is in U when both components are small *)
| tmSig Γ A sA B sB : [ Γ ⊢ A : tSort sA @ set ] -> [ (Γ ,, A @ sA) ⊢ B : tSort sB @ set ] -> [ Γ ⊢ tSig A B : tSort set @ set ]
| tmPair Γ A sA B sB a b : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ B @ sB ] -> [ Γ ⊢ a : A @ sA ] -> [ Γ ⊢ b : B[a..] @ sB ] -> [ Γ ⊢ tPair A B a b : tSig A B @ set ]
| tmFst Γ A sA B sB p : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ B @ sB ] -> [ Γ ⊢ p : tSig A B @ set ] -> [ Γ ⊢ tFst p : A @ sA ]
| tmSnd Γ A sA B sB p : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ B @ sB ] -> [ Γ ⊢ p : tSig A B @ set ] -> [ Γ ⊢ tSnd p : B[(tFst p)..] @ sB ]
| tmConv Γ t A B s : [ Γ ⊢ t : A @ s ] -> [ Γ ⊢ A ≡ B @ s ] -> [ Γ ⊢ t : B @ s ]
with cvT : context -> sort -> term -> term -> Type :=
| ceProd Γ A B C D sA sB : [ Γ ⊢ A @ sA ] -> [ Γ ⊢ A ≡ B @ sA ] -> [ (Γ ,, A @ sA) ⊢ C ≡ D @ sB ] -> [ Γ ⊢ tProd A sA C ≡ tProd B sA D @ sB ]
| ceSig Γ A A' B B' sA sB : [ Γ ⊢ A ≡ A' @ sA ] -> [ (Γ ,, A @ sA) ⊢ B ≡ B' @ sB ] -> [ Γ ⊢ tSig A B ≡ tSig A' B' @ set ]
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
| cqAcc Γ sA A A' R R' x x' : [ Γ ⊢ A ≡ A' @ sA ] -> [ Γ ⊢ R ≡ R' : accRelTy sA A @ set ] -> [ Γ ⊢ x ≡ x' : A @ sA ] ->
    [ Γ ⊢ tAcc sA A R x ≡ tAcc sA A' R' x' : tSort prop @ set ]
| cqAccIntro Γ sA A A' R R' x x' f f' : [ Γ ⊢ A ≡ A' @ sA ] -> [ Γ ⊢ R ≡ R' : accRelTy sA A @ set ] -> [ Γ ⊢ x ≡ x' : A @ sA ] -> [ Γ ⊢ f ≡ f' : accInvTy sA A R x @ prop ] ->
    [ Γ ⊢ tAccIntro sA A R x f ≡ tAccIntro sA A' R' x' f' : tAcc sA A R x @ prop ]
| cqAccElim Γ sA s A A' R R' P P' F F' x x' p p' : [ Γ ⊢ A ≡ A' @ sA ] -> [ Γ ⊢ R ≡ R' : accRelTy sA A @ set ] -> [ (Γ ,, A @ sA ,, accMotTy sA A R @ prop) ⊢ P ≡ P' @ s ] ->
    [ Γ ⊢ F ≡ F' : elimAccHypTy sA s A R P @ s ] -> [ Γ ⊢ x ≡ x' : A @ sA ] -> [ Γ ⊢ p ≡ p' : tAcc sA A R x @ prop ] ->
    [ Γ ⊢ tAccElim sA s A R P F x p ≡ tAccElim sA s A' R' P' F' x' p' : P[p .: x..] @ s ]
| cqAccBeta Γ sA s A R P F x f : [ Γ ⊢ A @ sA ] -> [ Γ ⊢ R : accRelTy sA A @ set ] -> [ (Γ ,, A @ sA ,, accMotTy sA A R @ prop) ⊢ P @ s ] -> [ Γ ⊢ F : elimAccHypTy sA s A R P @ s ] ->
    [ Γ ⊢ x : A @ sA ] -> [ Γ ⊢ f : accInvTy sA A R x @ prop ] -> [ Γ ⊢ tAccElim sA s A R P F x (tAccIntro sA A R x f) ≡ accRed sA s A R P F x f : P[(tAccIntro sA A R x f) .: x..] @ s ]
| cqId Γ sA A A' x x' y y' : [ Γ ⊢ A ≡ A' @ sA ] -> [ Γ ⊢ x ≡ x' : A @ sA ] -> [ Γ ⊢ y ≡ y' : A @ sA ] -> [ Γ ⊢ tId A x y ≡ tId A' x' y' : tSort prop @ set ]
| cqIdRefl Γ sA A A' x x' : [ Γ ⊢ A ≡ A' @ sA ] -> [ Γ ⊢ x ≡ x' : A @ sA ] -> [ Γ ⊢ tRefl A x ≡ tRefl A' x' : tId A x x @ prop ]
| cqIdElim Γ sA s A A' x x' P P' hr hr' y y' e e' : [ Γ ⊢ A ≡ A' @ sA ] -> [ Γ ⊢ x ≡ x' : A @ sA ] -> [ (Γ ,, A @ sA ,, idMotTy A x @ prop) ⊢ P ≡ P' @ s ] ->
    [ Γ ⊢ hr ≡ hr' : P[(tRefl A x) .: x..] @ s ] -> [ Γ ⊢ y ≡ y' : A @ sA ] -> [ Γ ⊢ e ≡ e' : tId A x y @ prop ] ->
    [ Γ ⊢ tIdElim A x P hr y e ≡ tIdElim A' x' P' hr' y' e' : P[e .: y..] @ s ]
| cqIdBeta Γ sA s A x P hr : [ Γ ⊢ A @ sA ] -> [ Γ ⊢ x : A @ sA ] -> [ (Γ ,, A @ sA ,, idMotTy A x @ prop) ⊢ P @ s ] -> [ Γ ⊢ hr : P[(tRefl A x) .: x..] @ s ] ->
    [ Γ ⊢ tIdElim A x P hr x (tRefl A x) ≡ hr : P[(tRefl A x) .: x..] @ s ]
| cqSig Γ A A' B B' sA sB : [ Γ ⊢ A ≡ A' : tSort sA @ set ] -> [ (Γ ,, A @ sA) ⊢ B ≡ B' : tSort sB @ set ] -> [ Γ ⊢ tSig A B ≡ tSig A' B' : tSort set @ set ]
| cqPair Γ A A' A'' B B' B'' a a' b b' sA sB : [ Γ ⊢ A ≡ A' @ sA ] -> [ Γ ⊢ A ≡ A'' @ sA ] -> [ (Γ ,, A @ sA) ⊢ B ≡ B' @ sB ] -> [ (Γ ,, A @ sA) ⊢ B ≡ B'' @ sB ] ->
    [ Γ ⊢ a ≡ a' : A @ sA ] -> [ Γ ⊢ b ≡ b' : B[a..] @ sB ] -> [ Γ ⊢ tPair A' B' a b ≡ tPair A'' B'' a' b' : tSig A B @ set ]
| cqFst Γ A sA B sB p p' : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ B @ sB ] -> [ Γ ⊢ p ≡ p' : tSig A B @ set ] -> [ Γ ⊢ tFst p ≡ tFst p' : A @ sA ]
| cqSnd Γ A sA B sB p p' : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ B @ sB ] -> [ Γ ⊢ p ≡ p' : tSig A B @ set ] -> [ Γ ⊢ tSnd p ≡ tSnd p' : B[(tFst p)..] @ sB ]
| cqPairEta Γ A sA B sB p : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ B @ sB ] -> [ Γ ⊢ p : tSig A B @ set ] -> [ Γ ⊢ tPair A B (tFst p) (tSnd p) ≡ p : tSig A B @ set ]
| cqFstBeta Γ A sA B sB a b : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ B @ sB ] -> [ Γ ⊢ a : A @ sA ] -> [ Γ ⊢ b : B[a..] @ sB ] -> [ Γ ⊢ tFst (tPair A B a b) ≡ a : A @ sA ]
| cqSndBeta Γ A sA B sB a b : [ Γ ⊢ A @ sA ] -> [ (Γ ,, A @ sA) ⊢ B @ sB ] -> [ Γ ⊢ a : A @ sA ] -> [ Γ ⊢ b : B[a..] @ sB ] ->
    [ Γ ⊢ tSnd (tPair A B a b) ≡ b : B[(tFst (tPair A B a b))..] @ sB ]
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

(* well-typed terms are well scoped *)
Lemma in_ctx_length Γ n A s : in_ctx Γ n A s -> n < length Γ.
Proof. induction 1; cbn; [apply PeanoNat.Nat.lt_0_succ|now apply -> PeanoNat.Nat.succ_lt_mono]. Qed.
Lemma typing_closed : (forall Γ, [ ⊢ Γ ] -> True) * ((forall Γ s A, [ Γ ⊢ A @ s ] -> closedn (length Γ) A) * ((forall Γ s t A, [ Γ ⊢ t : A @ s ] -> closedn (length Γ) t) *
  ((forall Γ s A B, [ Γ ⊢ A ≡ B @ s ] -> True) * (forall Γ s t u A, [ Γ ⊢ t ≡ u : A @ s ] -> True)))).
Proof.
apply (typing_r (fun Γ => True) (fun Γ _ A => closedn (length Γ) A) (fun Γ _ t _ => closedn (length Γ) t) (fun _ _ _ _ => True) (fun _ _ _ _ _ => True)); intros; try exact I;
  unfold closedn, is_true in *; cbn in *; rewrite ?Bool.andb_true_iff; repeat split; try assumption.
eapply PeanoNat.Nat.ltb_lt, in_ctx_length; eassumption.
Qed.
