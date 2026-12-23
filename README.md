# Impredicative PROP in a logical relation: toy model

A `Prop`-valued logical relation with an impredicative `PROP` and a predicative
`U`, on the syntax and weak-head reduction of `logrel-quote`, of which a copy is
included. No result depends on an axiom: `logrel/Utils.v` declares one, `fixme`, inherited from
`logrel-quote`, which nothing uses.

## Build

Needs Rocq 9.0 (tested with 9.0.1) with `rocq-stdlib`, `rocq-equations` and
`rocq-smpl`. Then run `make`.

`make autosubst` regenerates `logrel/AutoSubst/Ast.v` from the signature `Ast.sig`,
using `autosubst-ocaml` (>= 1.1). It then applies `Ast.patch`, which fixes the
generated `allfv` lemmas for binders of two variables.

## Contents

- `logrel/`: the syntax, reduction and normal forms of `logrel-quote`, under the
  logical name `LogRel`. Copy of the 18 files needed, from commit `c49ed15` (branch
  `hack-impred`); see `logrel/LICENSE` (MIT). Three changes:
  - `tNatElim` and `elimSuccHypTy` take the sort of the motive as first argument, as
    the successor rule applies the step to a recursive call, and applications carry a sort.
  - Accessibility: `tAcc sA A R x`, `tAccIntro sA A R x f` and
    `tAccElim sA s A R P F x p`, with their types and reduct (`accInvTy`, `elimAccHypTy`,
    `accRed`) in `Extra.v`. Equality of normal forms ignores the annotations `A`, `R` and
    `x` of `tAccIntro`, and `A` and `R` of `tAccElim`. The motive `P` binds two variables, an
    element and its proof of accessibility.
  - Equality of normal forms also ignores both annotations of `tRefl`.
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
  - The codomain of a product and its elements take a proof that their argument is
    valid. Validity is defined after codes, so a product stores an arbitrary
    predicate `K` instead, and equivalence of codes (`Ks`) forces it to be validity.
  - The value of a pair (`sgv`) is a presheaf of first components, and a second component. The type
    of the latter depends on a term for the first projection, which the value does not determine:
    it is defined on any representative, among those allowed by a predicate (`gR`) stored in the value.
  - Casts take a proof that the two codes are equivalent.
  - `laws`: equivalence, symmetry, transitivity and coherence of casts.
  - `esc_neu`, `E_exp`: escape, neutrals, closure under weak-head expansion.
  - `El_iff`: decoding small codes into large ones preserves the relations.
  - `PROP_U`, `PiUX_ok`, `PiNT_ok`: `PROP : U`, and products whose codomain has
    no fixed kind.
- `theories/AccRel.v`: the relation of accessibility proofs (`AccC`), an inductive
  predicate: neutral proofs, or introductions whose arguments are related.
  - `AccC_eq`: it depends on the type, the order and the index only up to equivalence;
    `AccRel_cand`: it is a candidate.
  - `dom`: the domain of the recursion on a proof. It is a proposition with a single
    constructor, hence can be eliminated into `Type`. `AccC_dom`: it contains all related proofs.
- `theories/IdRel.v`: the relation of equality proofs: neutral proofs, or proofs that both
  reduce to `tRefl`, when the two sides are related. `IdRel_cand`, `IdRel_eq` as above;
  `isR_dec`: reducing to `tRefl` is decidable for a term with a weak-head normal form.
- `theories/LR.v`: the logical relation over dependent codes. `LR so G r A V c`
  is a graph in `Prop`: the type `A` of sort `so` has code `c`. At sort `prop` a
  product is collapsed to a code without values.
  - `renaming`, `LR_sim`: transport along weakenings, renamings, equivalent codes
    and related environments.
  - The code of `tEmpty`, at both sorts, is the relation of neutral terms; that of
    `tAcc` is `AccRel`, for the order and the index given by their values.
    That of `tId` is `IdRel`, for the values of the two sides.
  - Reducing `tAccElim` on an introduction binds its argument in the environment,
    with a candidate which contains it (`accE`). This candidate is not unique, so
    reduction is only deterministic up to its choice.
  - `LR_escape`.
- `theories/LRTest.v`: `PROP_in_U`, `pi_PROP`, `pi_U`, `pi_elim` (a codomain
  defined by large elimination), `U_pred`, `U_not_in_U`.
- `theories/Subst.v`: the substitution lemma for `LR.v`.
  - `HS`: codes at which a variable may be substituted, hereditarily; `HS_wf`:
    all well-formed codes are such, by induction on the code.
  - `substitution`, `substitution_VAL`, `application`.
  - `reflect`, `VAL_var`: neutral terms, hence variables, are valid.
- `theories/Irr.v`: irrelevance.
  - `irr`, `irr_sim`: two codes of the same type are equivalent. `irr_sort` also
    shows that the sort of a type is unique. This is needed as some terms do not mention it:
    `tEmptyElim` and `tIdElim` for their motive, `tId` and `tSig` for their components.
  - `SH`, `LR_sh`: the candidates bound by reduction can be shrunk. Two derivations
    that choose different ones are compared at their intersection.
  - `lrPi_free`, `substitution_iff`.
- `theories/SubstTest.v`: `app_PROP` (`x PROP` for `x : forall (X : U), X`),
  `elim_zero`.
- `theories/Valid.v`: valid terms (`Vd`), pairs of convertible valid terms
  (`V2`), casts between codes, closure under anti-reduction.
- `theories/Sem.v`, `theories/Rules.v`, `theories/Nat.v`: valid environments
  (`VE`), semantic types and terms (`ETy`, `ETm`: families of codes and values
  over valid environments), and semantic versions of the typing rules. Those for
  functions, universes and conversion, among others, are in `Fund.v`.
  - Families take the proof that the environment is valid. `fam_Q`, `tm_irr`: the
    result does not depend on it, up to equivalence.
  - The motive of `tNatElim` has any sort.
  - The value of `tNatElim` is by recursion on the numeral, together with its
    correctness (`KK`), as the step is only defined on valid values. The predecessor
    is given by a term, `prd`.
- `theories/Empty.v`: the same for `tEmpty`, whose eliminator has a motive of any
  sort.
- `theories/Id.v`: the same for `tId`, a proposition for any type, with a motive of any
  sort which also depends on the proof.
  - `J_Q`: when the proof reduces to `tRefl`, the motive has equivalent codes at both ends.
    The value of the eliminator (`Jv`) is then that of the branch, cast along this equivalence.
- `theories/Sig.v`: the same for `tSig`, with surjective pairing.
  - `pv`: the value of a pair, from the values of its components; `pair_E`, `pair_Vd`: it is valid.
  - `sg_exp`, `sg_eta`: the relation is closed under expansion of both projections, whence eta.
  - The components have any sort, which the terms do not mention.
- `theories/Acc.v`, `theories/AccElim.v`, `theories/AccRules.v`: the same for `tAcc`,
  a proposition for any type `A`, with a motive of any sort.
  - `inv_LR`, `br_LR`: codes of the type of the argument of `tAccIntro`, and of the
    branch of `tAccElim`. `ll_V2`: validity of a `tLambda` in a given environment.
  - `PK`, `PK_sub`: the code of the motive (`Cn`) is indexed by the element and by the proof, up to
    the relation of proofs (`Cn_Q`). At an introduction it is taken at a representative without
    annotations (`itr`), and the value of the branch is cast to the code at the given proof.
  - `KA_ex`: every related proof has a correct value for its elimination, by recursion
    on `dom`. As for `tNatElim`, values are built together with their correctness
    (`KA`), as the branch is only defined on valid values.
  - `KB`, `tm_accBeta`: it is also the value of the reduct.
- `theories/Typing.v`: declarative typing and conversion, with `PROP : U`.
  - Products in `U` need a small domain (`tmProdSet`), those in `PROP` accept any
    type as domain, for instance `U` itself (`tmProdProp`).
  - `tAcc` has the rules of `Acc` in Rocq: it is in `PROP`, and its eliminator has a
    motive of any sort, which depends on the index and on the proof.
  - `tId` has the rules of `eq` in Rocq: it is in `PROP`, and its eliminator has a motive of
    any sort, which depends on the right-hand side and on the proof. It has no eta nor K.
  - `tSig` has components of any sort, and eta. It is of sort `set`, and in `U` when both components
    are small.
  - `typing_closed`: well-typed terms are well scoped.
- `theories/Fund.v`: `fundamental`, the fundamental lemma.
- `theories/Main.v`: its consequences.
  - `norm_tm`, `norm_ty`: well-typed terms and types have a deep normal form, at
    both sorts; `conv_tm`, `conv_ty`: convertible ones have equal normal forms, up
    to eta and annotations (`eqNf`).
  - `consistency`, `consistency_set`: `forall X : PROP, X` and `forall X : U, X`
    are not inhabited in the empty context. `consistency_empty`: neither is
    `tEmpty s`, at both sorts.
  - `canonicity`: a closed natural number has a numeral as deep normal form.
  - `canonicity_id`: a closed proof of `tId A x y` reduces to `tRefl`, and `x` and `y` are
    convertible.
  - `canonicity_sig`: a closed element of `tSig A B` reduces to a `tPair`.
- `theories/FundTest.v`: the polymorphic identity on `PROP`, applied to its own
  type; `False` in `PROP` eliminated into `U`; an induction on
  `tNat` with a motive in `PROP`; a proposition quantifying over `U`; an accessibility
  proof for the empty order on `tNat`, eliminated into `tNat`, then into `PROP` with a motive that
  depends on the proof; a variable eliminated into `tNat`;
  a cast between equal types of `U`; an elimination of equality with a motive that depends
  on the proof; `zero_one`: 0 and 1 are not equal; the natural numbers equal to 0, as pairs; eta
  for a variable; pointed types, with a second projection typed by conversion.

## Limits

- Types covered: `tSort`, `tNat`, `tEmpty`, `tProd`, `tSig`, `tAcc`, `tId`, and neutrals (variables,
  applications, `tNatElim`, `tEmptyElim`, `tAccElim`, `tIdElim`, projections). `Pred.v` does not cover
  `tEmpty`, `tAcc`, `tId` and `tSig`, nor motives of `tNatElim` in `PROP`. The syntax also has
  `tBox`, `tReturn` and `tBoxElim`, which are neither typed nor interpreted.
- In `Typing.v`, application, projections and eta have the formation of the type as extra
  premises, unlike in `logrel-quote`. The equivalence with the rules without them
  is not proved.
- No typing-level results: subject reduction, injectivity of products and
  decidability are not addressed.
- `PROP : U` is not supported by `Pred.v`: kinds are simple types, while it needs
  the kind of a codomain to depend on the value of the argument. `Codes.v`,
  `LR.v` and `Subst.v` address this.
- In `LR.v` there is no cumulativity: a type of sort `prop` is not one of sort `set`.

## License

WTFPL, see `LICENSE`, except for `logrel/`, which is under the MIT license, see `logrel/LICENSE`.
