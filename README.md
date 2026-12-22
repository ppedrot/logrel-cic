# Impredicative PROP in a logical relation: toy model

A `Prop`-valued logical relation with an impredicative `PROP` and a predicative
`U`, on the syntax and weak-head reduction of `logrel-quote`. No axioms.

## Build

Expects a built checkout of `logrel-quote` in `../logrel-quote` (tested with
commit `c49ed15`, branch `hack-impred`, Rocq 9.0.1). Then run `make`.

## Contents

- `theories/Pred.v`: the model.
  - `LR G r A k s` is an inductive graph: in the environment `r`, the type `A`
    has kind `k` and semantics `s`. Environments give each variable a term and a
    value; the value of `X : PROP` is any candidate.
  - Candidates are Kripke PERs on terms, closed under weak-head expansion,
    containing convertible neutrals, and implying equal deep normal forms.
  - Elements of `U` must be `small`, an inductive predicate that mentions
    neither `U` nor `LR`.
  - Main results: `renaming`, `LR_sim` (transport to a related environment),
    `irr` / `irr_sim` (irrelevance), `LR_escape` (reducible types normalize),
    `substitution`, `prop_pi`, `set_pi`, `set_pred`.
- `theories/PredTest.v`: examples and sanity checks.
- `theories/Codes.v`: groundwork for `PROP : U`, used by `LR.v`. Dependent
  codes for semantic types (small induction-recursion, encoded by indexing codes
  by their values), casts, and the relation between the values of two codes.
  - `laws`: equivalence, symmetry, transitivity and coherence of casts.
  - `esc_neu`, `E_exp`: escape, neutrals, closure under weak-head expansion.
  - `El_iff`: decoding small codes into large ones preserves the relations.
  - `PROP_U`, `PiUX_ok`, `PiNT_ok`: `PROP : U`, and products whose codomain has
    no fixed kind.
- `theories/LR.v`: the logical relation over dependent codes. `LR so G r A V c`
  is a graph in `Prop`: the type `A` of sort `so` has code `c`. At sort `prop` a
  product is collapsed to a code without values.
  - `renaming`, `LR_sim`: transport along weakenings, renamings, equivalent codes
    and related environments.
  - `irr`, `irr_sim`: two codes of the same type are equivalent.
  - `lrPi_free`, `LR_escape`.
- `theories/LRTest.v`: `PROP_in_U`, `pi_PROP`, `pi_U`, `pi_elim` (a codomain
  defined by large elimination), `U_pred`, `U_not_in_U`.
- `theories/Subst.v`: the substitution lemma for `LR.v`.
  - `HS`: codes at which a variable may be substituted, hereditarily; `HS_wf`:
    all well-formed codes are such, by induction on the code.
  - `substitution`, `substitution_VAL`, `substitution_iff`, `application`.
  - `reflect`, `VAL_var`: neutral terms, hence variables, are valid.
- `theories/SubstTest.v`: `app_PROP` (`x PROP` for `x : forall (X : U), X`),
  `elim_zero`.

## Limits

- Types covered: `tSort`, `tNat`, `tProd`, and neutrals (variables,
  applications, `tNatElim`).
- No fundamental lemma yet. It has to provide the stability premises (`STB`) of
  the rules.
- `PROP : U` is not supported by `Pred.v`: kinds are simple types, while it needs
  the kind of a codomain to depend on the value of the argument. `Codes.v`,
  `LR.v` and `Subst.v` address this.
- In `LR.v` there is no cumulativity: a type of sort `prop` is not one of sort `set`.
