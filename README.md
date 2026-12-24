# Impredicative PROP in a logical relation: toy model

This is a mechanized logical relation for a system which is basically a variant
of CIC with a single universe `U` and an impredicative `PROP : U`, whose
propositions are definitionally irrelevant: any two proofs of the same proposition
are convertible. Instead of general inductive types it has a fixed set of them:
natural numbers, the empty type, dependent pairs of relevant types, and equality. The latter
is in `PROP` and can be eliminated into any type. Its eliminator computes as soon as
both sides are convertible, without looking at the proof, as in *Definitional
proof-irrelevance without K* (Gilbert, Cockx, Sozeau, Tabareau). There is no cumulativity
and, unlike on the other branches, no accessibility predicate.

We prove canonicity and consistency, and that relevant terms and all types have deep normal
forms, in any context. Conversion is exactly equality of these normal forms, products and pairs are injective, and
typing is preserved by reduction. So conversion and typing are decidable. Proofs need not normalize: `FundTest.v` has the counterexample
of Abel and Coquand.

This repository has been heavily slopped from its original CoqHott/logrel-coq
implementation and is not meant to reflect the good practices of Rocq
formalization. Rather it is a proof of concept to quickly put an end to a lot of
scientific gossip about the lack of actual proof of the strong normalization of
CIC. Don't do that at home, kids.

## Build

Needs Rocq 9.0 (tested with 9.0.1) with `rocq-stdlib`, `rocq-equations` and
`rocq-smpl`. Then run `make`.

`make autosubst` regenerates `logrel/AutoSubst/Ast.v` from the signature `Ast.sig`,
using `autosubst-ocaml` (>= 1.1). It then applies `Ast.patch`, which fixes the
generated `allfv` lemmas for binders of two variables.

## The construction, in two tiers

The usual definition of a logical relation is inductive-recursive: reducibility of a type is
defined together with the relation on its elements. With an impredicative `PROP` this does not
work directly. The relation at `forall X : PROP, B` quantifies over all the possible meanings of
`X`, including that of the product itself, so it cannot be built from the reducibility
of smaller types. We separate the two parts instead.

**1. Codes** (`Codes.v`) say what a semantic type can be, without mentioning any type of the syntax.

- A code `c : code s G V` is a tree, indexed by its sort and by the presheaf `V` of its *values*: what must be
  known of an element, besides the term, to interpret the types that depend on it.

  | Code | Semantic type | Values |
  |------|---------------|--------|
  | `cS P` | a proposition, given by a truth value `P` | `unit` |
  | `cE` | the relevant empty type | `unit` |
  | `cN` | natural numbers | numerals, or "neutral" |
  | `cT` | `PROP` | truth values |
  | `cL l` | a leaf, which is a parameter; used for `U` | small codes |
  | `cP a f` | product, with a relevant codomain | functions from terms with a valid value to values |
  | `cG a f` | dependent pairs | pairs of values |

- Two functions are defined by recursion on codes: the equivalence of two codes (`Eq`), and the
  relation between their elements (`E`), which are terms with a value. Escape, inclusion of neutrals
  and closure under expansion are proved here, by induction on codes, once and for all.
- A proposition is not a relation on proofs: it is only true or false in each world, and all proofs of a true
  proposition are related. So nothing is known of the normal forms of proofs.
- Impredicativity is in `cT`: a value of `X : PROP` is *any* truth value, not required to come from a
  type. They are in `Prop`, so quantifying over all of them gives a truth value again.
- Predicativity is in `cL`: the construction is done twice, first without leaves (small codes), then
  with one leaf for `U`, whose values are small codes. `El` maps small codes to large ones.
- Worlds are contexts. In the empty one there are no neutral terms, and absurdity is false. In the others,
  which we call open (`bot`), absurdity is assumed to be true, so that all propositions are. This is what gives
  normalization of open terms.

**2. The logical relation** (`LR.v`) says which code a type has. `LR s G r A V c` is an inductive
predicate in `Prop`, that is, the graph of a partial function from types to codes.

- It follows the weak-head reduction of `A`, in an environment `r` that gives each variable a term, a
  code and a value. It is mutual with `VAL`, which gives the value of a term at a code, and `NE`, which
  does it for neutrals: the code of a variable `X : PROP` is `cS` of its value.
- The relation on elements is not part of the induction: it is read off the code. This is why
  the graph can be a plain inductive predicate, without induction-recursion.
- At sort `prop`, the code of a product is `cS` of the truth of its codomain at all arguments. So every proposition has a code `cS P`, and `P` is a legitimate value for a variable of
  type `PROP`, which closes the loop.
- As a graph need not be functional, irrelevance (`irr`) is a theorem: two codes of the same type are
  equivalent. It is what makes the relation usable.

**Transport.** The eliminator of equality compares the normal forms of both sides, not the proof. So in an open world,
where any equality is true, the model must relate two terms with the same normal form,
although their proof of equality says nothing. This is weak completeness (`cpl`): at any code, in an open world, two elements
with the same normal form are related. Without it, equal sides would give motives with unrelated codes. In particular, the
relation at `U` ties each code to the normal forms of the types that it encodes (`Ty`). If the normal forms differ,
the eliminator is neutral. In the empty world, a true equality gives related sides, hence the same normal form, so it always computes.

The fundamental lemma then says that a well-typed type has a code, and a well-typed term a value which
relates it to itself, in all valid environments.

**Comparison with Barras's shapes.** Codes play a role similar to that of shapes (or skeletons) in
models of the Calculus of Constructions, such as Barras's. There, a type is first given a shape, which
determines the set where its elements are interpreted: propositions have a trivial one, `PROP` that of
candidates, and products a function space. The interpretation proper comes next. Here `V` is that set.
Codes differ in two ways:

- Shapes are computed from the syntax, before the interpretation, as they do not depend on terms. This
  fails with large elimination and `PROP : U`: the shape of `if b then PROP else tNat` depends on the
  value of `b`, and that of `X : U` on the value of `X`. So codes are dependent (`f` takes the value of
  the argument), and are assigned by the logical relation itself, using values.
- A code is more than a shape: it also contains the relations, in `cS`, so it determines
  the semantic type entirely.

## Contents

- `logrel/`: the syntax, reduction and normal forms, under the logical name `LogRel`. Adapted from the branch
  `elem-model-uip` of `logrel-quote`; see `logrel/LICENSE` (MIT). Applications, `tNatElim` and `tEmptyElim` carry sorts.
  - `Syntax/UntypedReduction.v`: weak-head and deep reduction. `tIdElim` evaluates both sides and fires if they are equal.
    Proofs in argument position are not reduced.
  - `Syntax/NormalEq.v`, `Syntax/Nf.v`: equality of normal forms (`eqnf`, `eqNf`), up to eta, annotations and proofs.
  - `Syntax/Scoping.v`, `Syntax/Simulation.v`: irrelevant data does not matter for reduction, and normalization is stable
    under conversion of subterms.
- `theories/Basics.v`: weakenings, scoping of relevant variables (`sc`), convertibility (`cv`: equality of normal forms of scoped terms),
  neutral terms (`N0r`), open worlds (`bot`).
- `theories/Values.v`: truth values (`prp`), numerals and their relation (`nrel`).
- `theories/Codes.v`: codes, casts (dependent codes by small induction-recursion, encoded by indexing codes by their
  values), and the relation between the values of two codes.
  - The codomain of a product and its elements take a proof that their argument is
    valid. Validity is defined after codes, so a product stores an arbitrary
    predicate `K` instead, and equivalence of codes forces it to be validity.
  - The value of a pair (`sgv`) is a presheaf of first components, and a second component. The type
    of the latter depends on a term for the first projection, which the value does not determine:
    it is defined on any representative, among those allowed by a predicate (`gR`) stored in the value.
  - `laws`: equivalence, symmetry, transitivity and coherence of casts.
- `theories/Escape.v`: `esc_neu` (escape, neutrals), `cpl` (weak completeness).
- `theories/Levels.v`: small codes and `U`; `El_iff`: decoding preserves the relations; `PROP_U`: `PROP : U`.
- `theories/Env.v`: environments, and stable terms.
- `theories/LR.v`: the logical relation. `LR so G r A V c` is a graph in `Prop`: the type `A` of sort `so` has code `c`.
  - `renaming`, `LR_sim`: transport along weakenings, renamings, equivalent codes and related environments.
  - `cE0`: the code of `tEmpty`, at both sorts; `IdP`: the truth value of `tId`; `PiP`: that of impredicative products.
  - `LR_escape`: reducible types normalize.
- `theories/LRTest.v`: `PROP_in_U`, `U_pred`, `U_not_in_U`.
- `theories/Subst.v`: the substitution lemma; `reflect`: neutral terms are valid.
- `theories/Irr.v`: irrelevance, `irr` and `irr_sim`: two codes of the same type are equivalent.
- `theories/Valid.v`: valid terms (`Vd`), pairs of convertible valid terms (`V2`), casts between codes, closure under
  anti-reduction. `V2_holds`: at a proposition which holds, any two terms are valid and convertible.
- `theories/Sem.v`, `theories/Rules.v`, `theories/Nat.v`, `theories/Empty.v`, `theories/Id.v`, `theories/Sig.v`: valid
  environments (`VE`), semantic types and terms (`ETy`, `ETm`: families of codes and values over valid environments),
  and semantic versions of the typing rules.
  - `tm_pf`, `tm_pi`: only the truth of a proposition matters, whence proof irrelevance.
  - `J_Q`: when both sides are related, the motive of `tIdElim` has equivalent codes at both ends. `Jv`: the
    value of the eliminator is that of the branch, cast along this equivalence, if both sides are convertible (`cv_dec`), and
    neutral otherwise.
  - `sg_exp`, `sg_eta`: the relation at pairs is closed under expansion of both projections, whence eta.
- `theories/Typing.v`: declarative typing and conversion, with `PROP : U`.
  - Products in `U` need a small domain (`tmProdSet`), those in `PROP` accept any
    type as domain, for instance `U` itself (`tmProdProp`).
  - `cqIrr`: proof irrelevance. `cqIdBeta`: transport computes when both sides are convertible, whatever the proof is.
  - `tId` is in `PROP`, over relevant types of any size, and its eliminator has a motive of any sort, which also depends on the proof.
  - `tSig` has relevant components, and eta.
  - `typing_scoped`: well-typed terms are well scoped.
- `theories/Fund.v`: `fundamental`, the fundamental lemma.
- `theories/Main.v`: its consequences.
  - `norm_tm`, `norm_ty`: well-typed relevant terms, and types of both sorts, have a deep normal form in any context;
    `conv_tm`, `conv_ty`: convertible ones have equal normal forms, up to eta, annotations and proofs (`eqNf`).
  - `consistency`, `consistency_set`: `forall X : PROP, X` and `forall X : U, X`
    are not inhabited in the empty context. `consistency_empty`: neither is
    `tEmpty s`, at both sorts.
  - `canonicity`: a closed natural number has a numeral as deep normal form.
  - `canonicity_id`: if `tId A x y` has a closed proof, then `x` and `y` are convertible.
- `theories/Decl.v`: declarative conversion of well-typed terms (`cT`, `cE`), renaming and substitution for typing.
- `theories/Strong.v`: strong typing. `WT`, `WE` and `WN` are typing derivations for types, terms and neutrals, defined along weak-head reduction.
  `soundness`: strongly typed terms with equal normal forms are convertible; `prod_inj`, `sig_inj`, `idElim_red`.
- `theories/Presup.v`: `presup`, the boundary conditions: both sides of a conversion are well typed, and the type of a term is one.
- `theories/Typed.v`: typed reducibility, by recursion on the existing codes (`TY` for types, `TR` for terms), with `TR_rr` (escape, neutrals)
  and `TR_red` (expansion). It is a predicate on top of the model, which does not mention typing.
- `theories/TypedFund.v`: `typed_all`, a second fundamental lemma: well-typed terms are strongly typed (`strong_ty`, `strong_tm`).
  - `complete_ty`, `complete_tm`: well-typed types, or relevant terms, are convertible iff their normal forms are equal.
  - `injectivity_prod`, `injectivity_sig`: for declarative conversion.
- `theories/SubjRed.v`: `subject_reduction`, `subject_reduction_ty`, for weak-head and deep reduction, at both sorts;
  `nf_tm`, `nf_ty`: normal forms are well typed, and convertible to the term they come from.
- `theories/Normalize.v`: computation of deep normal forms. `step`: one step of reduction, or a proof that there is none, by recursion on the term.
  `nf_of`: the normal form of a term, when one exists, by recursion on the accessibility of reduction.
- `theories/Conv.v`: `conv_dec`, `conv_ty_dec`: conversion of well-typed terms, at both sorts, and of well-typed types is decidable.
  Relevant terms and types are compared by their normal forms; proofs are not normalized.
- `theories/Infer.v`: decidability of typing, by inference, structurally on terms.
  - `type_uniq`, `sort_uniq`: a term has a unique sort, and a unique type up to conversion; a type has a unique sort.
  - `type_infer`: a term has a sort and a type, which are computed, or it has none; `sort_infer`: the same for the sort of a type.
    `typing_dec`, `type_dec`, `ctx_dec`: typing, formation of types and formation of contexts are decidable.
  - `convE_dec`, `convT_dec`: conversion is decidable for arbitrary terms and types, not only well-typed ones.
- `theories/FundTest.v`: the polymorphic identity on `PROP`, applied to its own
  type; `False` in `PROP` eliminated into `U`; an induction on `tNat` with a motive in `PROP`; a proposition
  quantifying over `U`; a cast between equal types of `U`, which computes for any proof, even a variable;
  `zero_one`: 0 and 1 are not equal; eta for pairs; pointed types, with a second projection typed by
  conversion; `Om_ty`, `Om_loop`: a well-typed proof which reduces to itself, if all propositions are assumed to be equal.

## Limits

- Types covered: `tSort`, `tNat`, `tEmpty`, `tProd`, `tSig`, `tId`, and neutrals (variables, applications, `tNatElim`,
  `tEmptyElim`, `tIdElim`, projections). The syntax also has `tBox`, `tReturn` and `tBoxElim`, which are neither typed nor interpreted.
- `tId` is over relevant types only, and so are both components of `tSig`.
- The normalization results are about relevant terms and types. Nothing is said of proofs, by design.
- A closed pair is only known to have canonical projections, not to reduce to a `tPair`.
- In `Typing.v`, application, projections and eta have the formation of the type as extra
  premises, unlike in `logrel-quote`. The equivalence with the rules without them
  is not proved.
- The decision procedures of `Conv.v` and `Infer.v` state that a derivation exists (`inhabited`), without computing it.
- There is no cumulativity: a type of sort `prop` is not one of sort `set`.

## License

WTFPL, see `LICENSE`, except for `logrel/`, which is under the MIT license, see `logrel/LICENSE`.
