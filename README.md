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
- `theories/Codes.v`: groundwork for `PROP : U`, not yet used by `LR`. Dependent
  codes for semantic types (small induction-recursion, encoded by indexing codes
  by their values), casts, and the relation between the values of two codes.
  - `laws`: equivalence, symmetry, transitivity and coherence of casts.
  - `esc_neu`, `E_exp`: escape, neutrals, closure under weak-head expansion.
  - `El_iff`: decoding small codes into large ones preserves the relations.
  - `PROP_U`, `PiUX_ok`, `PiNT_ok`: `PROP : U`, and products whose codomain has
    no fixed kind.

## Limits

- Types covered: `tSort`, `tNat`, `tProd`, and neutrals (variables,
  applications, `tNatElim`).
- No fundamental lemma yet. It has to provide the stability premises (`STB`) of
  the rules.
- `PROP : U` is not supported by `Pred.v`: kinds are simple types, while it needs
  the kind of a codomain to depend on the value of the argument. `Codes.v`
  addresses this, but `LR` and substitution remain to be done
  on top of it.
