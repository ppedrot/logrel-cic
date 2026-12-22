(** * LogRel.Syntax.BasicAst: definitions preceding those of the AST of terms: sorts, binder annotations… *)

Inductive sort : Set :=
  | set : sort
  | prop : sort.


(** Case analysis on the sorts that block the computation *)
Ltac case_sorts := repeat match goal with
| H : context [match ?s with set => _ | prop => _ end] |- _ => is_var s; destruct s
| |- context [match ?s with set => _ | prop => _ end] => is_var s; destruct s
end.
