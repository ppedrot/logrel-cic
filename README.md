# Impredicative PROP in a logical relation: toy model

This is a mechanized logical relation for a system which is basically a variant
of CIC with a single universe `U`, an impredicative `PROP : U` and, more
importantly, an accessibility predicate in `PROP` which can be eliminated into
any type, as `Acc` in Rocq. Instead of general inductive types it has a fixed
set of them: natural numbers, the empty type, dependent pairs, equality (in
`PROP`, also eliminated into any type) and accessibility. `PROP` is included in
`U`: if `A : PROP` then `A : U`, without coercion. We prove normalization, consistency and
canonicity for it. The relation is defined over a generic typing interface, as in logrel-coq, so
that it is also complete with respect to declarative typing: see below.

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
of smaller types. We separate the two parts instead. (This describes `Codes.v` and `LR.v`;
`Pred.v` is a first version, see below.)

**1. Codes** (`Codes.v`) say what a semantic type can be, without mentioning any type of the syntax.

- A code `c : code G V` is a tree, indexed by the presheaf `V` of its *values*: what must be
  known of an element, besides the term, to interpret the types that depend on it.

  | Code | Semantic type | Values |
  |------|---------------|--------|
  | `cS P` | the relation `P` itself: propositions, neutral types | `unit` |
  | `cN` | natural numbers | numerals, or "neutral" |
  | `cT s` | a universe whose elements are given by relations; used for `PROP` | relations on terms |
  | `cL l` | a leaf, which is a parameter; used for `U` | small codes |
  | `cP a f` | product | functions from terms with a valid value to values |
  | `cG a f` | dependent pairs | pairs of values |

- Two functions are defined by recursion on codes: the equivalence of two codes (`Eq`), and the
  relation between their elements (`E`), which are terms with a value. Escape, inclusion of neutrals
  and closure under expansion are proved here, by induction on codes, once and for all.
- Impredicativity is in `cT`: a value of `X : PROP` is *any* relation, and a candidate when it is
  valid. It is not required to come from a type. These relations are in `Prop`, so quantifying over
  all of them gives a relation in `Prop` again.
- Cumulativity is in the equivalence of codes. A proposition has two possible codes: a product seen as a
  small type, `cP a f`, and the bare relation, `cS P`. A code is *propositional* (`pl`) when it is `cS`, or a product whose
  codomains are propositional. Two such codes are equivalent as soon as they have the same relation on terms (`Mq`),
  whatever their domains; the values are then irrelevant. Other products are compared componentwise. This is the semantic
  counterpart of `↑(Πx : A. B) ≡ Πx : A. ↑B`, for an implicit coercion `↑` from `PROP` to `U`.
- Predicativity is in `cL`: the construction is done twice, first without leaves (small codes), then
  with one leaf for `U`, whose values are small codes. `El` maps small codes to large ones.

**2. The logical relation** (`LR.v`) says which code a type has. `LR s G r A V c` is an inductive
predicate in `Prop`, that is, the graph of a partial function from types to codes.

- It follows the weak-head reduction of `A`, in an environment `r` that gives each variable a term, a
  code and a value. It is mutual with `VAL`, which gives the value of a term at a code, and `NE`, which
  does it for neutrals: the code of a variable `X : PROP` is `cS` of its value.
- The relation on elements is not part of the induction: it is read off the code. This is why
  the graph can be a plain inductive predicate, without induction-recursion.
- At sort `prop`, the code of a product is collapsed to `cS`, keeping the relation and forgetting the
  values. So every proposition has a code `cS P`, and `P` is a legitimate value for a variable of
  type `PROP`, which closes the loop.
- As a graph need not be functional, irrelevance (`irr`) is a theorem: two codes of the same type are
  equivalent. It is what makes the relation usable.
- Cumulativity is a constructor (`lrCum`): a type of sort `prop` has the same code at sort `set`. So `forall x : A, B`,
  with `B : PROP`, has both a collapsed code and the code of a product at sort `set`, and `irr_sort` says that they are equivalent.

The fundamental lemma then says that a well-typed type has a code, and a well-typed term a value which
relates it to itself, in all valid environments.

**Typing.** Both tiers are parameterized by an instance of a typing interface (`GenTyping`, in `Gen.v`), made of
well-formed contexts, typed conversions of types, terms and neutral terms, and typed weak-head reduction. For that,
codes carry the types of their elements: `cS` has a presheaf `A` of types, and products and pairs the
presheaf `Bf` of their bodies. Semantic types and terms then satisfy the judgements of the interface (escape). The
interface is that of logrel-coq, except for two points:

- Judgements are propositions, as `LR` is.
- A conversion includes the typing of both sides, and the rules take as premises the conversions between instances
  that a syntactic proof would get by substitution. The model provides them, so that an instance only has to be stable
  by weakening: no substitution lemma, nor any boundary condition, is proved syntactically.

It also has a rule for cumulativity, `tcv_cum`: a conversion at `PROP` is one at `U`.

There are three instances. Declarative typing (`Decl.v`) gives the boundary conditions and typed canonicity. In
the untyped one (`Untyped.v`), conversion is equality of deep normal forms and typing is trivial; it gives normalization.
The last one (`Inj.v`) is declarative typing where convertible types also have the same head and convertible
components; it gives injectivity of type formers, hence subject reduction.

**Comparison with Barras's shapes.** Codes play a role similar to that of shapes (or skeletons) in
models of the Calculus of Constructions, such as Barras's. There, a type is first given a shape, which
determines the set where its elements are interpreted: propositions have a trivial one, `PROP` that of
candidates, and products a function space. The interpretation proper comes next. Here `V` is that set. In
`Pred.v` the first tier is indeed a simple type, `kind`: `kS`, `kT` and `kA`. `Codes.v` differs in two ways:

- Shapes are computed from the syntax, before the interpretation, as they do not depend on terms. This
  fails with large elimination and `PROP : U`: the shape of `if b then PROP else tNat` depends on the
  value of `b`, and that of `X : U` on the value of `X`. So codes are dependent (`f` takes the value of
  the argument), and are assigned by the logical relation itself, using values.
- A code is more than a shape: it also contains the relations, in `cS`, so it determines
  the semantic type entirely. In `Pred.v`, the kind and the semantics are separate indices of `LR`.

## Contents

- `logrel/`: the syntax, reduction and normal forms of `logrel-quote`, under the
  logical name `LogRel`. Copy of the 18 files needed, from commit `c49ed15` (branch
  `hack-impred`); see `logrel/LICENSE` (MIT). Three changes:
  - Terms carry no sort: those of `logrel-quote` on products, abstractions, applications and
    `tEmptyElim` are removed. Only `tSort s` and `tEmpty s` mention one.
  - Accessibility: `tAcc A R x`, `tAccIntro A R x f` and
    `tAccElim A R P F x p`, with their types and reduct (`accInvTy`, `elimAccHypTy`,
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
- `theories/Gen.v`: the interface, `GenTyping`, and what is derived from it: terms which reduce to neutral ones (`N0r`),
  numerals (`num`, `nrel`).
- `theories/Codes.v`: groundwork for `PROP : U`, used by `LR.v`. Dependent
  codes for semantic types (small induction-recursion, encoded by indexing codes
  by their values), casts, and the relation between the values of two codes.
  - The codomain of a product and its elements take a proof that their argument is
    valid. Validity is defined after codes, so a product stores an arbitrary
    relation `K` instead, and equivalence of codes (`Ks`) forces it to be the relation on arguments, hence validity on the diagonal.
  - `Eq` identifies propositional codes with the same relation; `srl` is its structural version, which compares products
    componentwise. They define the same relation on elements (`Se`).
  - The value of a pair (`sgv`) is a presheaf of first components, and a second component. The type
    of the latter depends on a term for the first projection, which the value does not determine:
    it is defined on any representative, among those allowed by a predicate (`gR`) stored in the value.
  - Casts take a proof that the two codes are equivalent.
  - `laws`: equivalence, symmetry, transitivity and coherence of casts.
  - `escape`, `neu`, `E_exp`: escape, neutrals, closure under weak-head expansion.
  - `El_iff`: decoding small codes into large ones preserves the relations.
  - `PROP_U`, `PiUX_ok`: `PROP : U`, and a product whose codomain has no fixed kind.
- `theories/AccRel.v`: the relation of accessibility proofs (`AccC`), an inductive
  predicate: neutral proofs, or introductions whose arguments are related.
  - `AccC_eq`: it depends on the type, the order and the index only up to equivalence;
    `AccRel_cand`: it is a candidate.
- `theories/IdRel.v`: the relation of equality proofs: neutral proofs, or proofs that both
  reduce to `tRefl`, when the two sides are related. `IdRel_cand`, `IdRel_eq` as above;
  `isRu_dec`: reducing to `tRefl` is decidable for a term with a weak-head normal form.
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
- `theories/Subst.v`: the substitution lemma for `LR.v`.
  - `HS`: codes at which a variable may be substituted, hereditarily; `HS_wf`:
    all well-formed codes are such, by induction on the code.
  - `substitution`, `substitution_VAL`, `application`.
  - `reflect`, `VAL_var`: neutral terms, hence variables, are valid.
- `theories/Irr.v`: irrelevance.
  - `irr`, `irr_sim`: two codes of the same type are equivalent. `irr_sort`: this
    holds even when the type is taken at two different sorts, which cumulativity allows.
  - `SH`, `LR_sh`: the candidates bound by reduction can be shrunk. Two derivations
    that choose different ones are compared at their intersection.
  - `lrPi_free`, `substitution_iff`.
- `theories/Valid.v`: valid terms (`Vd`), pairs of convertible valid terms
  (`V2`), casts between codes, closure under anti-reduction.
- `theories/Sem.v`, `theories/Rules.v`, `theories/Nat.v`: valid environments
  (`VE`), semantic types and terms (`ETy`, `ETm`: families of codes and values
  over valid environments), and semantic versions of the typing rules. Those for universes are in `Fund.v`.
  - `LR_Tcv`, `Vd_ttm`, `V2_tcv`: escape, for the instances of types and terms in a valid environment.
  - `fresh`: a valid environment can be extended with a variable, which gives the instances of terms under a binder.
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
- `theories/Prod.v`: the same for products, with conversion and structural rules, and valid substitutions
  (`ESub`, `ty_sub`, `tm_sub`).
- `theories/Sig.v`: the same for `tSig`, with surjective pairing.
  - `pv`: the value of a pair, from the values of its components; `pair_E`, `pair_Vd`: it is valid.
  - `sg_exp`, `sg_eta`: the relation is closed under expansion of both projections, whence eta.
  - The components have any sort, which the terms do not mention.
- `theories/Acc.v`, `theories/AccElim.v`: the same for `tAcc`, a proposition for any type `A`, with a motive of any sort.
  - `acc_LR`, `inv_LR`: codes of `tAcc` and of the type of the argument of `tAccIntro`. `ll_V2`: validity of a
    `tLambda` in a given environment.
  - The eliminator is first defined on variables, in the context of its motive (`elT`): the general rules follow by valid
    substitutions. Its value is by recursion on the environments of this context.
  - `Dm`: the domain of this recursion, a proposition with a single constructor, hence which can be eliminated into
    `Type`. `Dm_all`: it contains all valid environments.
  - `KA_ex`: the value of the eliminator, by recursion on `Dm`. As for `tNatElim`, values are built together
    with their correctness (`KV`), as the branch is only defined on valid values. `KB`: it is also the value of the reduct.
  - `tm_accElim`, `tm_accBeta`: the rules.
- `theories/Typing.v`: declarative typing and conversion, with `PROP : U`.
  - `tmCum`, `cqCum`: cumulativity, for types and for their conversion.
  - Judgements do not mention the sort of types, and contexts (`ctx`) are lists of types. The rules
    which restrict a sort have premises of the form `A : tSort s`.
  - Products in `U` need a small domain (`tmProdSet`), those in `PROP` accept any
    type as domain, for instance `U` itself (`tmProdProp`).
  - `tAcc` has the rules of `Acc` in Rocq: it is in `PROP`, and its eliminator has a
    motive of any sort, which depends on the index and on the proof.
  - `tId` has the rules of `eq` in Rocq: it is in `PROP`, and its eliminator has a motive of
    any sort, which depends on the right-hand side and on the proof. It has no eta nor K.
  - `tSig` has components of any sort, and eta. It is of sort `set`, and in `U` when both components
    are small.
  - `typing_closed`: judgements are well scoped.
- `theories/Fund.v`: `fundamental`, the fundamental lemma.
  - Everything is interpreted at sort `set` (`lift`, `STy`, `STm`), which contains all types by cumulativity. The rules
    about proofs need the sort `prop`: `tm_at` goes back to it, by `irr_sort`.
  - `tm_cum`: the rule of cumulativity.
- `theories/LRTest.v`: `PROP_in_U`, `pi_all` (`forall X : s, X`), `pi_elim` (a codomain
  defined by large elimination), `U_pred`, `U_not_in_U`.
- `theories/SubstTest.v`: `app_PROP` (`x PROP` for `x : forall (X : U), X`), `elim_zero_ty`.
- `theories/Decl.v`: `weakening` for declarative typing, and the instance `decl_typing`.
  `renaming` is the common proof of `weakening` and of the conversion of contexts, `ctx_cv`.
- `theories/Inj.v`: the instance `inj_typing`. Heads of terms are only compared at universes, because of eta.
- `theories/Untyped.v`: the instance `nf_typing`.
- `theories/Main.v`: its consequences.
  - `id_env`: the identity is a valid environment, in the context at hand. Hence `complete_tm`, `complete_ty`, `complete_type`:
    declarative judgements imply those of any instance.
  - `boundary_tm`, `boundary_ty`, `boundary_cv`: the type of a term is a type, and both sides of a conversion are well typed.
  - `prod_inj`, `sig_inj`, `acc_inj`, `id_inj`: injectivity of `tProd`, `tSig`, `tAcc` and `tId`, whatever the sort. `prod_inv`, `sig_inv`, `sort_inv`: a type
    convertible to a product, a type of pairs or a universe reduces to one.
  - `norm_tm`, `norm_ty`: well-typed terms and types have a deep normal form, at
    both sorts; `conv_tm`, `conv_ty`: convertible ones have equal normal forms, up
    to eta and annotations (`eqNf`).
  - `consistency`, `consistency_set`: `forall X : PROP, X` and `forall X : U, X`
    are not inhabited in the empty context. `consistency_empty`: neither is
    `tEmpty s`, at both sorts.
  - `canonicity`: a closed natural number has a numeral as deep normal form. `canonicity_conv`: it is also
    convertible to it in the declarative system.
  - `canonicity_id`: a closed proof of `tId A x y` reduces to `tRefl`, and `x` and `y` are
    convertible in the declarative system.
  - `canonicity_sig`: a closed element of `tSig A B` reduces to a `tPair`.
- `theories/SubjRed.v`: subject reduction, by induction on typing.
  - `sub1`, `sub2`: instances of convertible types are convertible, by validity of substitutions in the model.
  - `subject_reduction`, `subject_reduction_ty`: a term or a type is convertible to its reducts, for weak-head and deep reduction.
  - `nf_tm`, `nf_ty`: it is thus convertible to its deep normal form, which is well typed.
- `theories/Conv.v`: decidability of conversion.
  - `nf_sound`, `nf_sound_ty`: well-typed deep normal forms with the same erasure, that is equal up to eta and annotations, are
    convertible. The proof is by induction on their size, together with that for neutral terms (`SN`), whose types are
    convertible too, unless they are two universes, because of cumulativity.
  - `step_U`: a type with the same normal form as an element of a universe is also one of its elements. It replaces the
    uniqueness of the sort of a type, which cumulativity breaks.
  - `conv_iff`, `conv_ty_iff`: conversion of well-typed terms and types is equality of normal forms. `conv_dec`, `conv_ty_dec`: it is decidable.
- `theories/Infer.v`: decidability of typing, by inference of types, structurally on terms.
  - Types are not unique up to conversion, and there may be no least one: `fun x : tNat => tEmpty prop` has types `tNat -> PROP` and
    `tNat -> U` (`two_types`), but a variable of the first type does not have the second one (`no_least`).
  - `type_infer`: a term has finitely many types up to conversion, and their list is computed; it is empty when the term has none. `typing_dec`, `type_dec`, `ctx_dec`: typing, formation of
    types and formation of contexts are decidable.
  - `convE_dec`, `convT_dec`: conversion is decidable for arbitrary terms and types, not only well-typed ones.
- `theories/FundTest.v`: the polymorphic identity on `PROP`, applied to its own
  type; `False` in `PROP` eliminated into `U`; an induction on
  `tNat` with a motive in `PROP`; a proposition quantifying over `U`, also as an element of `U`; the identity on `U`
  applied to that on `PROP`, by cumulativity; an accessibility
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
- The decision procedures of `Conv.v` and `Infer.v` state that a derivation exists (`inhabited`), without computing it.
- `PROP : U` is not supported by `Pred.v`: kinds are simple types, while it needs
  the kind of a codomain to depend on the value of the argument. `Codes.v`,
  `LR.v` and `Subst.v` address this.
- In `Pred.v`, `set_pi` only allows products in `U` whose domain is in `U`, not in `PROP`: candidates are
  arbitrary there, so they do not tell that a type is a proposition. `LR.v` has both cases.
- Cumulativity is only at universes: `A : PROP` gives `A : U`, but `PROP` is not a subtype of `U` under products, so a
  function `f : A -> PROP` has to be eta-expanded to be one in `A -> U`.

## License

WTFPL, see `LICENSE`, except for `logrel/`, which is under the MIT license, see `logrel/LICENSE`.
