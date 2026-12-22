(** * LogRel.Syntax.Context: definition of contexts and operations on them.*)
From Stdlib Require Import ssreflect Morphisms Setoid.
From Equations Require Import Equations.
From LogRel Require Import Utils BasicAst AutoSubst.Extra.

(** ** Context declaration *)
(** Declaration: a type together with the sort it lives in. *)

Record decl := mk_decl { decl_type : term ; decl_sort : sort }.

Equations Derive NoConfusion EqDec for decl.

(** Context: list of declarations *)
(** Terms use de Bruijn indices to refer to context entries.*)

Definition context := list decl.

Notation "'ε'" := (@nil decl).
Notation " Γ ,, A @ s " := (@cons decl (mk_decl A s) Γ) (at level 20, A, s at next level, left associativity).
Notation " Γ ,,, Δ " := (@app decl Δ Γ) (at level 25, Δ at next level, left associativity).

(** States that a declaration, correctly weakened, is in a context. *)
Inductive in_ctx : context -> nat -> term -> sort -> Type :=
  | in_here (Γ : context) A s : in_ctx (Γ,, A @ s) 0 (A⟨↑⟩) s
  | in_there (Γ : context) A s d n : in_ctx Γ n A s -> in_ctx (cons d Γ) (S n) (ren_term shift A) s.

Lemma in_ctx_inj Γ n A s A' s' :
  in_ctx Γ n A s -> in_ctx Γ n A' s' -> A = A' × s = s'.
Proof.
  induction 1 in A', s' |- * ; inversion 1 ; subst.
  1: now split.
  edestruct IHin_ctx; tea; now subst.
Qed.
