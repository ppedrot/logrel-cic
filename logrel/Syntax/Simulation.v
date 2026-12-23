(** * LogRel.Syntax.Simulation: normalization is invariant under untyped parallel reduction. *)
From Stdlib Require Import CRelationClasses ssrbool List.
From LogRel.AutoSubst Require Import core unscoped Ast.
From LogRel Require Import Utils AutoSubst.Extra Notations.
From LogRel.Syntax Require Import BasicAst Computation Context Closed NormalForms NormalEq Weakening UntypedReduction Nf Scoping.

(** The reduction of [UntypedReduction] follows a deterministic strategy. Here we relate it to a
  liberal parallel reduction, which furthermore performs η-contractions. In particular, on terms
  whose irrelevant data has been removed by [strip], it contains erasure.

  IdElim fires when its endpoints have the same normal form, a property of open terms that is
  not stable by substitution. In the parallel reduction we hence only ask that the endpoints have a
  common reduct, which is stable.

  Ignoring irrelevant arguments is not compatible with the β-reduction of arbitrary terms, since
  nothing prevents a bound variable living in a proposition from appearing in a relevant position,
  as in [tApp (tLambda A prop (tRel 0)) u prop]. This is ruled out by typing, but all we need to
  retain from it is sort-scoping. We thus work with [relevant] terms, and go back to the original
  ones in the end using the fact that [strip] commutes with reduction. *)

Reserved Notation "[ t ⇉ u ]" (at level 0, t, u at level 50).

Inductive sim : term -> term -> Set :=
| sim_rel {n} : [tRel n ⇉ tRel n]
| sim_sort {s} : [tSort s ⇉ tSort s]
| sim_prod {s A A' B B'} : [A ⇉ A'] -> [B ⇉ B'] -> [tProd A s B ⇉ tProd A' s B']
| sim_lambda {s A t t'} : [t ⇉ t'] -> [tLambda A s t ⇉ tLambda A s t']
| sim_eta_fun {s A t n} : [t ⇉ tApp n⟨↑⟩ (eta_arg s) s] -> [tLambda A s t ⇉ n]
| sim_app {t t' u u'} : [t ⇉ t'] -> [u ⇉ u'] -> [tApp t u set ⇉ tApp t' u' set]
| sim_prop_app {t t' u} : [t ⇉ t'] -> [tApp t u prop ⇉ tApp t' u prop]
| sim_beta {s A t t' u u'} : [t ⇉ t'] -> [u ⇉ u'] -> [tApp (tLambda A s t) u s ⇉ t'[u'..]]
| sim_nat : [tNat ⇉ tNat]
| sim_zero : [tZero ⇉ tZero]
| sim_succ {t t'} : [t ⇉ t'] -> [tSucc t ⇉ tSucc t']
| sim_natelim {s P P' hz hz' hs hs' t t'} :
  [P ⇉ P'] -> [hz ⇉ hz'] -> [hs ⇉ hs'] -> [t ⇉ t'] -> [tNatElim s P hz hs t ⇉ tNatElim s P' hz' hs' t']
| sim_natelimzero {s P hz hz' hs} : [hz ⇉ hz'] -> [tNatElim s P hz hs tZero ⇉ hz']
(* In [prop] the recursive call is irrelevant, but relevant terms only eliminate into [set]. *)
| sim_natelimsucc {P P' hz hz' hs hs' t t'} : [P ⇉ P'] -> [hz ⇉ hz'] -> [hs ⇉ hs'] -> [t ⇉ t'] ->
  [tNatElim set P hz hs (tSucc t) ⇉ tApp (tApp hs' t' set) (tNatElim set P' hz' hs' t') set]
| sim_empty {s} : [tEmpty s ⇉ tEmpty s]
| sim_emptyelim {P P' t t'} : [P ⇉ P'] -> [t ⇉ t'] -> [tEmptyElim set P t ⇉ tEmptyElim set P' t']
| sim_emptypropelim {P P' t} : [P ⇉ P'] -> [tEmptyElim prop P t ⇉ tEmptyElim prop P' t]
| sim_sig {A A' B B'} : [A ⇉ A'] -> [B ⇉ B'] -> [tSig A B ⇉ tSig A' B']
| sim_pair {A B a a' b b'} : [a ⇉ a'] -> [b ⇉ b'] -> [tPair A B a b ⇉ tPair A B a' b']
| sim_eta_pair {A B a b n} : [a ⇉ tFst n] -> [b ⇉ tSnd n] -> [tPair A B a b ⇉ n]
| sim_fst {t t'} : [t ⇉ t'] -> [tFst t ⇉ tFst t']
| sim_fst_beta {A B a a' b} : [a ⇉ a'] -> [tFst (tPair A B a b) ⇉ a']
| sim_snd {t t'} : [t ⇉ t'] -> [tSnd t ⇉ tSnd t']
| sim_snd_beta {A B a b b'} : [b ⇉ b'] -> [tSnd (tPair A B a b) ⇉ b']
| sim_id {A A' t t' u u'} : [A ⇉ A'] -> [t ⇉ t'] -> [u ⇉ u'] -> [tId A t u ⇉ tId A' t' u']
| sim_idElim {A A' x x' P P' hr hr' y y' e} :
  [A ⇉ A'] -> [x ⇉ x'] -> [P ⇉ P'] -> [hr ⇉ hr'] -> [y ⇉ y'] ->
  [tIdElim A x P hr y e ⇉ tIdElim A' x' P' hr' y' e]
| sim_idElimeval {A x P hr hr' y e z} :
  [x ⇉ z] -> [y ⇉ z] -> [hr ⇉ hr'] -> [tIdElim A x P hr y e ⇉ hr']
(* This term is always irrelevant, so there is no need to reduce it. *)
| sim_idrefl {A t} : [tRefl A t ⇉ tRefl A t]
| sim_box {A A'} : [A ⇉ A'] -> [tBox A ⇉ tBox A']
| sim_return {A A' t} : [A ⇉ A'] -> [tReturn A t ⇉ tReturn A' t]
| sim_boxelim {A A' P P' h h' t t'} :
  [A ⇉ A'] -> [P ⇉ P'] -> [h ⇉ h'] -> [t ⇉ t'] -> [tBoxElim A P h t ⇉ tBoxElim A' P' h' t']
| sim_boxelimreturn {A P h h' B t} : [h ⇉ h'] -> [tBoxElim A P h (tReturn B t) ⇉ tApp h' t prop]
where "[ t ⇉ u ]" := (sim t u).

Lemma sim_refl_term : forall t, [t ⇉ t].
Proof.
induction t; try eauto using sim.
all: destruct s; eauto using sim.
Qed.

Lemma sim_erase : forall t γ, relevant γ t -> [t ⇉ erase t].
Proof.
induction t; intros γ Ht; cbn in *.
all: repeat match goal with H : _ /\ _ |- _ => destruct H end; subst; eauto 10 using sim.
+ specialize (IHt2 _ H0); destruct (eta_fun_intro s (erase t2)); eauto using sim.
+ destruct s; subst; eauto using sim.
+ destruct s; subst; eauto using sim.
+ specialize (IHt3 _ H1); specialize (IHt4 _ H2).
  destruct (eta_pair_intro (erase t3) (erase t4)); eauto using sim.
+ contradiction.
Qed.

Lemma dred_sim : forall deep t u, @OneRedAlg deep t u -> forall γ, relevant γ t -> [t ⇉ u].
Proof.
intros deep t u Hr; induction Hr; intros γ Ht; cbn in *.
all: repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; subst; eauto 10 using sim, sim_refl_term.
+ destruct s; eauto using sim, sim_refl_term.
+ (* The common reduct of the endpoints is their erasure *)
  eapply sim_idElimeval; [eapply sim_erase; tea| |apply sim_refl_term].
  match goal with H : eqnf _ _ |- _ => rewrite H end; now eapply sim_erase.
+ destruct s; eauto using sim, sim_refl_term.
Qed.

Lemma relevant_sim : forall t t' γ, [t ⇉ t'] -> relevant γ t -> relevant γ t'.
Proof.
intros t t' γ Ht; revert γ; induction Ht; intros γ Hγ; cbn in *.
all: repeat match goal with H : _ /\ _ |- _ => destruct H | |- _ /\ _ => split end; try contradiction; subst; eauto.
+ eapply (relevant_shift _ _ s); now eapply (IHHt (s :: γ)).
+ eapply relevant_subst1; [now eapply IHHt1|intros; subst; eauto].
Qed.

Lemma sim_ren : forall t t' ρ, ren_inj ρ -> [t ⇉ t'] -> [t⟨ρ⟩ ⇉ t'⟨ρ⟩].
Proof.
intros t t' ρ Hρ Ht; revert ρ Hρ; induction Ht; cbn; eauto 10 using sim, upRen_term_term_inj; intros ρ Hρ.
+ constructor.
  rewrite shift_upRen, <- (eta_arg_ren s ρ); eapply (IHHt (upRen_term_term ρ)); eauto using upRen_term_term_inj.
+ replace t'[u'..]⟨ρ⟩ with t'⟨upRen_term_term ρ⟩[u'⟨ρ⟩..] by now bsimpl.
  eauto using sim, upRen_term_term_inj.
Qed.

(* Irrelevant data is not reduced, so we need it to be closed *)
Lemma sim_subst : forall t t' γ σ σ', [t ⇉ t'] -> relevant γ t -> (forall n, [σ n ⇉ σ' n]) -> [t[σ] ⇉ t'[σ']].
Proof.
assert (Hup : forall σ σ', (forall n, [σ n ⇉ σ' n]) -> (forall n, [up_term_term σ n ⇉ up_term_term σ' n])).
{ intros σ σ' Hσ []; cbn; [now constructor|].
  apply sim_ren, Hσ. apply shift_inj. }
intros t t' γ σ σ' Ht; revert γ σ σ'; induction Ht; intros γ σ σ' Hγ Hσ; cbn in *.
all: repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; subst; cbn; eauto 10 using sim.
+ constructor.
  replace (n[σ']⟨↑⟩) with (n⟨↑⟩[up_term_term σ']) by now asimpl.
  replace (eta_arg s) with (eta_arg s)[up_term_term σ'] by now destruct s.
  eapply (IHHt _ (up_term_term σ) (up_term_term σ')); [tea|]; now apply Hup.
+ replace t'[u'..][σ'] with t'[up_term_term σ'][u'[σ']..] by now bsimpl.
  constructor; [eauto|].
  destruct s; [eauto|subst]; inversion Ht2; subst; constructor.
Qed.

Lemma sim_subst1 : forall t t' u u' γ, [t ⇉ t'] -> relevant γ t -> [u ⇉ u'] -> [t[u..] ⇉ t'[u'..]].
Proof.
intros; eapply sim_subst; tea.
intros []; cbn; [tea|constructor].
Qed.

(** ** The main result *)

(** Evaluation is preserved by the parallel reduction. Weak-head normal forms are related by it,
  with the proviso that a constructor can be η-contracted on the right. Deep normal forms are
  moreover equal up to erasure. *)

Definition simNf (deep : bool) (r t' : term) : Set :=
  if deep then ∑ r', isNf t' r' × eqnf r r' × [r ⇉ r']
  else ∑ r', [t' ⤳* r'] × (whne r -> whne r') × [r ⇉ r'].

Lemma simNf_exp : forall deep r t u, [t ⤳* u] -> simNf deep r u -> simNf deep r t.
Proof.
intros [] r t u Hr; cbn; intros (r'&?&?&?); exists r'; prod_splitter; tea.
+ now eapply isNf_exp.
+ now etransitivity.
Qed.

Lemma isNf_whne_dne : forall t t₀, isNf t t₀ -> whne t -> dne t₀.
Proof.
intros t t₀ [] ?; eauto using dne_dnf_whne, dredalg_whne.
Qed.

(** Redexes: these lemmas are shared between weak-head and deep evaluation. *)

Notation simAt deep t r := (forall t', [t ⇉ t'] -> simNf deep r t').

#[local] Ltac simred IH H :=
  apply IH in H; cbn in H;
  let r := fresh "r" in
  let Hr := fresh "Hr" in
  let He := fresh "He" in
  let Hs := fresh "Hs" in
  destruct H as (r&Hr&He&Hs).

Section Redexes.

Context {deep : bool}.

Lemma simNf_tApp_lambda : forall γ s A t t₀ u r t',
  relevant (s :: γ) t₀ -> (s = prop -> u = U) ->
  [t ↓ tLambda A s t₀] -> simAt false t (tLambda A s t₀) -> simAt deep t₀[u..] r ->
  [tApp t u s ⇉ t'] -> simNf deep r t'.
Proof.
intros * Hγ Hu Ht IHt IHr H.
assert (Happ : forall t' u', [t ⇉ t'] -> [u ⇉ u'] -> simNf deep r (tApp t' u' s)).
{ clear t' H; intros t' u' Ht' Hu'; simred IHt Ht'.
  eapply simNf_exp; [eapply redalg_app; exact Hr|].
  inversion Hs; subst.
  - eapply simNf_exp; [apply redalg_one_step, BRed|].
    eapply IHr, sim_subst1; tea.
  - apply IHr.
    assert (Hrw : (tApp r0⟨↑⟩ (eta_arg s) s)[u'..] = tApp r0 u' s).
    { destruct s; [now bsimpl|]; rewrite Hu in Hu'; [|reflexivity].
      inversion Hu'; subst; now bsimpl. }
    rewrite <- Hrw; eapply sim_subst1; tea. }
inversion H; subst; eauto using sim_refl_term.
inversion Ht; subst.
eapply IHr, sim_subst1; tea.
Qed.

Lemma simNf_tNatElim_zero : forall s P hz hs t r t',
  [t ↓ tZero] -> simAt false t tZero -> simAt deep hz r ->
  [tNatElim s P hz hs t ⇉ t'] -> simNf deep r t'.
Proof.
intros * Ht IHt IHr H; inversion H; subst.
+ match goal with Ht : [t ⇉ _] |- _ => simred IHt Ht end.
  eapply simNf_exp; [eapply redalg_natElim; exact Hr|].
  inversion Hs; subst.
  eapply simNf_exp; [apply redalg_one_step, natElimZero|]; eauto.
+ eauto.
+ inversion Ht.
Qed.

Lemma simNf_tNatElim_succ : forall P hz hs t t₀ r t',
  [t ↓ tSucc t₀] -> simAt false t (tSucc t₀) -> simAt deep (tApp (tApp hs t₀ set) (tNatElim set P hz hs t₀) set) r ->
  [tNatElim set P hz hs t ⇉ t'] -> simNf deep r t'.
Proof.
intros * Ht IHt IHr H; inversion H; subst.
+ match goal with Ht : [t ⇉ _] |- _ => simred IHt Ht end.
  eapply simNf_exp; [eapply redalg_natElim; exact Hr|].
  inversion Hs; subst.
  eapply simNf_exp; [apply redalg_one_step, natElimSucc|]; eauto using sim.
+ inversion Ht.
+ inversion Ht; subst; eauto using sim.
Qed.

Lemma simNf_tFst_pair : forall t A B a b r t',
  [t ↓ tPair A B a b] -> simAt false t (tPair A B a b) -> simAt deep a r ->
  [tFst t ⇉ t'] -> simNf deep r t'.
Proof.
intros * Ht IHt IHr H; inversion H; subst.
+ match goal with Ht : [t ⇉ _] |- _ => simred IHt Ht end.
  eapply simNf_exp; [eapply redalg_fst; exact Hr|].
  inversion Hs; subst; [|eauto].
  eapply simNf_exp; [apply redalg_one_step, fstPair|]; eauto.
+ inversion Ht; subst; eauto.
Qed.

Lemma simNf_tSnd_pair : forall t A B a b r t',
  [t ↓ tPair A B a b] -> simAt false t (tPair A B a b) -> simAt deep b r ->
  [tSnd t ⇉ t'] -> simNf deep r t'.
Proof.
intros * Ht IHt IHr H; inversion H; subst.
+ match goal with Ht : [t ⇉ _] |- _ => simred IHt Ht end.
  eapply simNf_exp; [eapply redalg_snd; exact Hr|].
  inversion Hs; subst; [|eauto].
  eapply simNf_exp; [apply redalg_one_step, sndPair|]; eauto.
+ inversion Ht; subst; eauto.
Qed.

Lemma simNf_tBoxElim_return : forall A A₀ P h t t₀ r t',
  t₀ = U -> [t ↓ tReturn A₀ t₀] -> simAt false t (tReturn A₀ t₀) -> simAt deep (tApp h t₀ prop) r ->
  [tBoxElim A P h t ⇉ t'] -> simNf deep r t'.
Proof.
intros * -> Ht IHt IHr H; inversion H; subst.
+ match goal with Ht : [t ⇉ _] |- _ => simred IHt Ht end.
  eapply simNf_exp; [eapply redalg_boxElim; exact Hr|].
  inversion Hs; subst.
  eapply simNf_exp; [apply redalg_one_step, boxElimReturn|]; eauto using sim.
+ inversion Ht; subst; eauto using sim.
Qed.

Lemma simNf_tIdElim_eval : forall A x x₀ P hr y y₀ e r t',
  simAt true x x₀ -> simAt true y y₀ -> eqnf x₀ y₀ -> simAt deep hr r ->
  [tIdElim A x P hr y e ⇉ t'] -> simNf deep r t'.
Proof.
intros * IHx IHy Heq IHr H; inversion H; subst; [|eauto].
match goal with Hx : [x ⇉ _], Hy : [y ⇉ _] |- _ => simred IHx Hx; simred IHy Hy end.
destruct Hr, Hr0.
eapply simNf_exp; [eapply redalg_idElim_eval; tea|eauto].
unfold eqnf in *; congruence.
Qed.

Lemma simNf_qNat : forall n, simNf deep (qNat n) (qNat n).
Proof.
intros n; destruct deep; exists (qNat n); prod_splitter; try reflexivity; eauto using sim_refl_term.
apply dnf_isNf, dnf_qNat.
Qed.

End Redexes.

Lemma simNf_tRefl : forall A t, simAt false (tRefl A t) (tRefl A t).
Proof.
intros; exists t'; prod_splitter; tea; [reflexivity|]; intros; inv_whne.
Qed.

(** Two terms with a common reduct have the same normal forms *)

Lemma simNf_common : forall x y z x₀ y₀, simAt true x x₀ -> simAt true y y₀ ->
  [x ⇉ z] -> [y ⇉ z] -> eqnf x₀ y₀.
Proof.
intros * IHx IHy Hx Hy.
simred IHx Hx; simred IHy Hy.
assert (r = r0) by (now eapply isNf_irr); subst.
etransitivity; [tea|now symmetry].
Qed.

#[local] Ltac simall := repeat match goal with
| IH : forall t', [?t ⇉ t'] -> simNf _ _ t', H : [?t ⇉ ?u] |- _ =>
  assert_fails (is_evar u); simred IH H
end.

#[local] Ltac splits := repeat match goal with
| H : _ /\ _ |- _ => destruct H
| |- _ /\ _ => split
end.

Lemma bigstep_relevant : forall deep t r γ, bigstep deep t r -> relevant γ t -> relevant γ r.
Proof.
intros * Ht Hγ; eapply relevant_red; [now apply bigstep_dredalg|tea].
Qed.

Lemma bigstep_sim : forall deep t r, bigstep deep t r -> forall γ, relevant γ t -> simAt deep t r.
Proof.
induction 1; intros γ Hγ t' Ht'.
all: cbn in Hγ; splits; try contradiction.
all: try match goal with H : ?s = set |- _ => is_var s; subst s end.
(* Instantiate the induction hypotheses *)
all: repeat match goal with
| H : bigstep _ ?t ?r, Hγ : relevant ?γ ?t |- _ =>
  lazymatch goal with H : relevant γ r |- _ => fail | _ => idtac end;
  let Hr := fresh "Hrel" in
  pose proof (Hr := bigstep_relevant _ _ _ _ H Hγ)
end.
all: repeat match goal with H : relevant _ _ |- _ => progress cbn in H end; splits.
all: repeat match goal with
| IH : forall γ, relevant γ ?t -> _, H : relevant ?γ ?t |- _ => specialize (IH _ H)
| IH : forall γ, relevant γ _ -> _ |- _ =>
  specialize (IH γ ltac:(first [solve [cbn; splits; subst; eauto]|eapply relevant_subst1; [tea|intros; now subst]]))
end.
(* Weak-head normal forms *)
all: try (
  match goal with |- simNf false ?t _ =>
    match type of Ht' with [t ⇉ _] => idtac end
  end;
  exists t'; prod_splitter; tea; [reflexivity|];
  inversion 1; subst; inversion Ht'; subst; now constructor).
(* Redexes *)
all: try match type of Ht' with
| [tApp _ _ _ ⇉ _] => solve [eapply simNf_tApp_lambda; [..|exact Ht']; tea; intros ->; cbn in *; tea]
| [tNatElim _ _ _ _ _ ⇉ _] => solve [eapply simNf_tNatElim_zero; [..|exact Ht']; tea|eapply simNf_tNatElim_succ; [..|exact Ht']; tea]
| [tFst _ ⇉ _] => solve [eapply simNf_tFst_pair; [..|exact Ht']; tea]
| [tSnd _ ⇉ _] => solve [eapply simNf_tSnd_pair; [..|exact Ht']; tea]
| [tIdElim _ _ _ _ _ _ ⇉ _] => solve [eapply simNf_tIdElim_eval; [..|exact Ht']; tea]
| [tBoxElim _ _ _ _ ⇉ _] => solve [eapply simNf_tBoxElim_return; [..|exact Ht']; tea]
end.
all: inversion Ht'; subst.
(* Impossible combinations of a neutral and a redex *)
all: try match goal with
| H : [?t ↓ ?n], Hn : whne ?n |- _ => inversion H; subst; now inv_whne
end.
all: try match goal with
| H : ~ eqnf ?x₀ ?y₀ |- _ => elim H; eapply simNf_common; tea; fail
end.
all: simall.
all: repeat match goal with H : whne ?t -> whne _, H' : whne ?t |- _ => specialize (H H') end.
(* Weak-head neutral terms *)
all: try match goal with |- simNf false _ _ => eexists; prod_splitter; [first [
    eapply redalg_app; tea|eapply redalg_natElim; tea|eapply redalg_natEmpty; tea
  | eapply redalg_fst; tea|eapply redalg_snd; tea|eapply redalg_boxElim; tea
  | eapply redalg_idElim; eauto using isnf_red, isnf_dnf]
  |intros _; constructor; eauto using isnf_dnf|constructor; tea] end.
(* Deep constructors and neutral terms *)
all: try match goal with |- simNf true _ _ => eexists; prod_splitter; [solve [
    eauto using dnf_isNf, dnf, dne, isNf_tProd, isNf_tLambda, isNf_tSig, isNf_tId, isNf_tBox, isNf_tReturn, isNf_tSucc, isNf_tEmptyPropElim, isNf_tPair
  | eapply isNf_exp; [eapply redalg_app; tea|]; eapply isNf_tApp; tea
  | eapply isNf_exp; [eapply redalg_app; tea|]; eapply isNf_tAppProp; tea
  | eapply isNf_exp; [eapply redalg_natElim; tea|]; eapply isNf_tNatElim; tea
  | eapply isNf_exp; [eapply redalg_natEmpty; tea|]; eapply isNf_tEmptyElim; tea
  | eapply isNf_exp; [eapply redalg_fst; tea|]; eapply isNf_tFst; tea
  | eapply isNf_exp; [eapply redalg_snd; tea|]; eapply isNf_tSnd; tea
  | eapply isNf_exp; [eapply redalg_boxElim; tea|]; eapply isNf_tBoxElim; tea]
  |unfold eqnf in *; cbn; repeat match goal with H : erase _ = erase _ |- _ => rewrite H; clear H end; reflexivity
  |constructor; tea] end.
(* Weak-head equality eliminator *)
+ match goal with H : ~ eqnf _ _ |- _ => intros Heq; apply H; unfold eqnf in *; congruence end.
(* η-contraction of functions *)
+ assert (Hn : relevant γ t') by (apply (relevant_sim _ _ _ Ht'); cbn; eauto).
  edestruct isNf_eta_tLambda_gen as (r₀&?&Hr₀); [..|exact Hr|].
  { intros A₀ v Hv.
    destruct s; [now bsimpl|].
    eapply relevant_red in Hv; [|tea]; cbn in Hv; destruct Hv as [_ Hv].
    transitivity v[(tRel 0) .: (↑ >> tRel)]; [|now bsimpl].
    asimpl; eapply relevant_ext; [tea|].
    intros []; cbn; [discriminate|reflexivity]. }
  { intros ->; cbn; eauto using dnf, dne. }
  assert (He' : eqnf (tLambda U s t₀) r₀).
  { destruct Hr₀ as [[B ->]|<-]; [now apply eqnf_tLambda|].
    apply eqnf_tLambda_whne; etransitivity; [tea|].
    destruct s; [reflexivity|now apply eqnf_tAppProp]. }
  eexists; prod_splitter; [tea|tea|].
  destruct Hr₀ as [[B ->]|<-]; [|now constructor].
  match goal with H : isNf t' _ |- _ => destruct H as [Hr'] end.
  eapply relevant_red in Hr'; [|tea]; cbn in Hr'; destruct Hr' as [-> _].
  now constructor.
(* η-contraction of pairs *)
+ assert (Hn : relevant γ t') by (apply (relevant_sim _ _ _ Ht'); cbn; eauto).
  destruct (isNf_eta_tPair _ _ _ Hr0 Hr) as (r₀&Hr₀&[(A'&B'&?)|[]]); subst; (eexists; prod_splitter; [tea|..]).
  - now apply eqnf_tPair.
  - destruct Hr₀ as [Hr'].
    eapply relevant_red in Hr'; [|tea]; cbn in Hr'; destruct Hr' as (->&->&_).
    now constructor.
  - now apply eqnf_tPair_whne.
  - now constructor.
(* IdElim *)
+ assert (~ eqnf r2 r).
  { match goal with H : ~ eqnf _ _ |- _ => intros Heq; apply H; unfold eqnf in *; congruence end. }
  eexists; prod_splitter.
  - eapply isNf_exp; [eapply redalg_idElim; eauto using isnf_red, isnf_dnf|].
    apply isNf_tIdElim; eauto using isnf_dnf.
  - now apply eqnf_tIdElim.
  - now constructor.
Qed.

(** ** Consequences *)

Corollary isNf_sim : forall γ t u t₀, relevant γ t -> [t ⇉ u] -> isNf t t₀ -> ∑ u₀, isNf u u₀ × eqnf t₀ u₀.
Proof.
intros * Hγ H [].
edestruct (bigstep_sim true t t₀) as (u₀&?&?&?); [now apply dredalg_bigstep|tea|tea|].
now exists u₀.
Qed.

Inductive sim_clos : term -> term -> Set :=
| sim_clos_refl : forall t, sim_clos t t
| sim_clos_step : forall t u r, [t ⇉ u] -> sim_clos u r -> sim_clos t r.

Notation "[ t ⇉* u ]" := (sim_clos t u) (at level 0, t, u at level 50).

Lemma sim_clos_trans : forall t u r, [t ⇉* u] -> [u ⇉* r] -> [t ⇉* r].
Proof.
intros t u r Hl; revert r; induction Hl; eauto using sim_clos.
Qed.

#[export] Instance PreOrder_sim_clos : CRelationClasses.PreOrder sim_clos.
Proof.
split.
+ intros ?; constructor.
+ intros ??? **; now eapply sim_clos_trans.
Qed.

Lemma sim_one : forall t u, [t ⇉ u] -> [t ⇉* u].
Proof.
eauto using sim_clos.
Qed.

Lemma relevant_sim_clos : forall t t' γ, [t ⇉* t'] -> relevant γ t -> relevant γ t'.
Proof.
induction 1; eauto using relevant_sim.
Qed.

Lemma dredalg_sim_clos : forall deep t u γ, relevant γ t -> @RedClosureAlg deep t u -> [t ⇉* u].
Proof.
intros deep t u γ Hγ Hr; induction Hr; eauto using sim_clos, dred_sim, relevant_red1.
Qed.

Lemma sim_clos_app_head : forall t t' u s, [t ⇉* t'] -> [tApp t u s ⇉* tApp t' u s].
Proof.
intros * Ht; induction Ht; [constructor|].
econstructor; [|tea]; destruct s; eauto using sim, sim_refl_term.
Qed.

Lemma sim_clos_app : forall t t' u u', [t ⇉* t'] -> [u ⇉* u'] -> [tApp t u set ⇉* tApp t' u' set].
Proof.
intros * Ht Hu; transitivity (tApp t' u set); [now apply sim_clos_app_head|].
clear Ht; induction Hu; eauto using sim_clos, sim, sim_refl_term.
Qed.

Lemma isNf_sim_clos : forall γ t u t₀, relevant γ t -> [t ⇉* u] -> isNf t t₀ -> ∑ u₀, isNf u u₀ × eqnf t₀ u₀.
Proof.
intros γ t u t₀ Hγ H; revert t₀ Hγ; induction H as [|t u r Hr _ IH]; intros t₀ Hγ Ht.
+ exists t₀; split; [tea|reflexivity].
+ destruct (isNf_sim _ _ _ _ Hγ Hr Ht) as (u₀&Hu&?).
  destruct (IH u₀) as (r₀&?&?); [now eapply relevant_sim|tea|].
  exists r₀; split; [tea|]; eapply Transitive_eqnf; tea.
Qed.

(** Normal forms only depend on the erasure of reducts *)
Lemma eqnf_isNf_sim_clos : forall γ t u p q t₀ u₀, relevant γ t -> relevant γ u ->
  [t ⇉* p] -> [u ⇉* q] -> eqnf p q -> isNf t t₀ -> isNf u u₀ -> eqnf t₀ u₀.
Proof.
intros γ t u p q t₀ u₀ Hγt Hγu Ht Hu Heq Ht₀ Hu₀.
assert (Hp : [t ⇉* erase p]).
{ transitivity p; [tea|eapply sim_one, sim_erase, relevant_sim_clos; tea]. }
assert (Hq : [u ⇉* erase p]).
{ rewrite Heq; transitivity q; [tea|eapply sim_one, sim_erase, relevant_sim_clos; tea]. }
destruct (isNf_sim_clos _ _ _ _ Hγt Hp Ht₀) as (r₀&?&?).
destruct (isNf_sim_clos _ _ _ _ Hγu Hq Hu₀) as (r₁&?&?).
assert (r₀ = r₁) by (now eapply isNf_irr); subst.
eapply Transitive_eqnf; [tea|now apply Symmetric_eqnf].
Qed.

Lemma isNf_strip : forall γ t t₀, rscoped γ t -> isNf t t₀ -> isNf (strip t) (strip t₀).
Proof.
intros * ? []; split; [now eapply strip_red|now apply dnf_strip].
Qed.

Lemma strip_sim_clos : forall γ t t₀, rscoped γ t -> isNf t t₀ -> [strip t ⇉* strip t₀].
Proof.
intros * ? []; eapply dredalg_sim_clos; [tea|now eapply strip_red].
Qed.

(** Application is compatible with equality of normal forms for relevant terms. *)
Lemma eqnf_isNf_app : forall γ s f g a b v₀ w₀,
  rscoped γ (tApp f a s) -> rscoped γ (tApp g b s) ->
  eqNf f g -> (s = set -> eqNf a b) ->
  isNf (tApp f a s) v₀ -> isNf (tApp g b s) w₀ ->
  eqnf v₀ w₀.
Proof.
intros γ s f g a b v₀ w₀ Hfa Hgb [f₀ g₀] Hab Hv Hw.
apply eqnf_strip_rev.
assert (∑ p q, [strip (tApp f a s) ⇉* p] × [strip (tApp g b s) ⇉* q] × eqnf p q) as (p&q&?&?&?).
{ unfold rscoped in *; cbn in Hfa, Hgb; destruct Hfa, Hgb; destruct s; cbn.
  + destruct Hab as [a₀ b₀]; [reflexivity|].
    exists (tApp (strip f₀) (strip a₀) set), (tApp (strip g₀) (strip b₀) set); prod_splitter.
    - eapply sim_clos_app; now eapply strip_sim_clos.
    - eapply sim_clos_app; now eapply strip_sim_clos.
    - now apply eqnf_tApp; apply eqnf_strip.
  + exists (tApp (strip f₀) U prop), (tApp (strip g₀) U prop); prod_splitter.
    - eapply sim_clos_app_head; now eapply strip_sim_clos.
    - eapply sim_clos_app_head; now eapply strip_sim_clos.
    - now apply eqnf_tAppProp, eqnf_strip. }
eapply (eqnf_isNf_sim_clos γ (strip (tApp f a s)) (strip (tApp g b s))); eauto using isNf_strip.
Qed.

(** Likewise for projections *)
Lemma sim_clos_fst : forall t t', [t ⇉* t'] -> [tFst t ⇉* tFst t'].
Proof.
intros * Ht; induction Ht; [constructor|econstructor; [|tea]; eauto using sim].
Qed.

Lemma eqnf_isNf_fst : forall γ f g v₀ w₀, rscoped γ (tFst f) -> rscoped γ (tFst g) ->
  eqNf f g -> isNf (tFst f) v₀ -> isNf (tFst g) w₀ -> eqnf v₀ w₀.
Proof.
intros γ f g v₀ w₀ Hf Hg [f₀ g₀] Hv Hw; apply eqnf_strip_rev.
eapply (eqnf_isNf_sim_clos γ (strip (tFst f)) (strip (tFst g)) (tFst (strip f₀)) (tFst (strip g₀))); eauto using isNf_strip.
+ cbn; apply sim_clos_fst; apply (strip_sim_clos γ); [exact Hf|assumption].
+ cbn; apply sim_clos_fst; apply (strip_sim_clos γ); [exact Hg|assumption].
+ now apply eqnf_tFst, eqnf_strip.
Qed.

Lemma sim_clos_snd : forall t t', [t ⇉* t'] -> [tSnd t ⇉* tSnd t'].
Proof.
intros * Ht; induction Ht; [constructor|econstructor; [|tea]; eauto using sim].
Qed.

Lemma eqnf_isNf_snd : forall γ f g v₀ w₀, rscoped γ (tSnd f) -> rscoped γ (tSnd g) ->
  eqNf f g -> isNf (tSnd f) v₀ -> isNf (tSnd g) w₀ -> eqnf v₀ w₀.
Proof.
intros γ f g v₀ w₀ Hf Hg [f₀ g₀] Hv Hw; apply eqnf_strip_rev.
eapply (eqnf_isNf_sim_clos γ (strip (tSnd f)) (strip (tSnd g)) (tSnd (strip f₀)) (tSnd (strip g₀))); eauto using isNf_strip.
+ cbn; apply sim_clos_snd; apply (strip_sim_clos γ); [exact Hf|assumption].
+ cbn; apply sim_clos_snd; apply (strip_sim_clos γ); [exact Hg|assumption].
+ now apply eqnf_tSnd, eqnf_strip.
Qed.

(** Likewise for substitution *)
Lemma sim_clos_subst1 : forall γ s t t' u u', relevant (s :: γ) t -> [t ⇉* t'] -> [u ⇉* u'] -> [t[u..] ⇉* t'[u'..]].
Proof.
intros * Ht Hr Hu; transitivity (t'[u..]).
+ clear Hu; induction Hr; [reflexivity|].
  econstructor; [eapply sim_subst1; [tea|exact Ht|apply sim_refl_term]|].
  apply IHHr; now eapply relevant_sim.
+ pose proof (Ht' := relevant_sim_clos _ _ _ Hr Ht); clear Hr Ht; induction Hu; [reflexivity|].
  econstructor; [eapply sim_subst1; [apply sim_refl_term|exact Ht'|tea]|tea].
Qed.

Lemma eqnf_isNf_subst1 : forall γ s t u a b v₀ w₀,
  rscoped (s :: γ) t -> rscoped (s :: γ) u -> (s = set -> rscoped γ a) -> (s = set -> rscoped γ b) ->
  eqNf t u -> (s = set -> eqNf a b) ->
  isNf t[a..] v₀ -> isNf u[b..] w₀ -> eqnf v₀ w₀.
Proof.
intros γ s t u a b v₀ w₀ Ht Hu Ha Hb [t₀ u₀] Hab Hv Hw.
apply eqnf_strip_rev.
assert (Hta : rscoped γ t[a..]) by now eapply rscoped_subst1.
assert (Hub : rscoped γ u[b..]) by now eapply rscoped_subst1.
assert (∑ p q, [strip t[a..] ⇉* p] × [strip u[b..] ⇉* q] × eqnf p q) as (p&q&?&?&?).
{ assert (E : forall f f' g g', eqnf f f' -> eqnf g g' -> eqnf f[g..] f'[g'..]).
  { intros * Hf Hg; unfold eqnf in *; rewrite (erase_subst f), (erase_subst f'), Hf.
    f_equal; apply ext_term; intros []; cbn; eauto. }
  rewrite (strip_beta t a s γ), (strip_beta u b s γ); tea; destruct s; cbn.
  + destruct Hab as [a₀ b₀]; [reflexivity|].
    exists (strip t₀)[(strip a₀)..], (strip u₀)[(strip b₀)..]; prod_splitter.
    - eapply sim_clos_subst1; [exact Ht|now eapply strip_sim_clos|now eapply strip_sim_clos; eauto].
    - eapply sim_clos_subst1; [exact Hu|now eapply strip_sim_clos|now eapply strip_sim_clos; eauto].
    - now apply E; apply eqnf_strip.
  + exists (strip t₀)[U..], (strip u₀)[U..]; prod_splitter.
    - eapply sim_clos_subst1; [exact Ht|now eapply strip_sim_clos|reflexivity].
    - eapply sim_clos_subst1; [exact Hu|now eapply strip_sim_clos|reflexivity].
    - now apply E; [apply eqnf_strip|]. }
eapply (eqnf_isNf_sim_clos γ (strip t[a..]) (strip u[b..])); eauto using isNf_strip.
Qed.
