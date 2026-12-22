From Coq Require Import ssreflect.
From smpl Require Import Smpl.
From LogRel Require Import Utils AutoSubst.Extra Notations.
From LogRel.Syntax Require Import BasicAst Context Closed NormalForms Erasure NormalEq Weakening UntypedReduction.

Set Primitive Projections.

Record isNf (t t₀ : term) := {
  isnf_red : [t ⇶* t₀];
  isnf_dnf : dnf t₀;
}.

Lemma isNf_irr : forall t t₀ t'₀,
  isNf t t₀ -> isNf t t'₀ -> t₀ = t'₀.
Proof.
intros * [] []; now eapply dredalg_det.
Qed.

Record eqNf (t u : term) := {
  eqnf_lhs : term;
  eqnf_rhs : term;
  eqnf_lnf : isNf t eqnf_lhs;
  eqnf_rnf : isNf u eqnf_rhs;
  eqnf_eqn : eqnf eqnf_lhs eqnf_rhs;
}.

Instance PER_eqNf : CRelationClasses.PER eqNf.
Proof.
split.
+ intros t u []; econstructor; tea.
  now symmetry.
+ intros t u v [t₀ u₀] [w₀ v₀]; econstructor; tea.
  assert (u₀ = w₀); [|subst].
  { eapply dredalg_det; eauto using isnf_red, isnf_dnf. }
  etransitivity; tea.
Qed.

Lemma isNf_wk : forall {Γ Δ} t t₀ (ρ : Δ ≤ Γ), isNf t t₀ -> isNf t⟨ρ⟩ t₀⟨ρ⟩.
Proof.
intros * []; split.
+ eauto using gcredalg_wk, wk_inj.
+ now apply dnf_ren; [apply wk_inj|].
Qed.

Lemma isNf_wk_rev : forall {Γ Δ} t t₀ (ρ : Δ ≤ Γ), isNf t⟨ρ⟩ t₀⟨ρ⟩ -> isNf t t₀.
Proof.
intros * []; split.
+ eauto using redalg_ren_inv, wk_inj.
+ now eapply dnf_ren_rev.
Qed.

Lemma eqNf_wk : forall {Γ Δ} t u (ρ : Δ ≤ Γ), eqNf t u -> eqNf t⟨ρ⟩ u⟨ρ⟩.
Proof.
intros * []; econstructor; try now apply isNf_wk.
apply eqnf_ren; eauto using wk_inj.
Qed.

Lemma isNf_exp : forall t t' t₀, [t ⤳* t'] -> isNf t' t₀ -> isNf t t₀.
Proof.
intros * H []; split; tea.
etransitivity; tea.
now apply dred_red.
Qed.

Lemma isNf_red : forall t t' t₀, [t ⤳* t'] -> isNf t t₀ -> isNf t' t₀.
Proof.
intros * H []; split; tea.
eapply dred_red_det; eauto using dred_red.
Qed.

Lemma isNf_U : isNf U U.
Proof.
constructor; eauto using dnf; reflexivity.
Qed.

Lemma eqNf_exp : forall t t' u u', [t ⤳* t'] -> [u ⤳* u'] -> eqNf t' u' -> eqNf t u.
Proof.
intros * Ht Hu []; econstructor; try (now eapply isNf_exp); tea.
Qed.

Lemma eqNf_red : forall t t' u u', [t ⤳* t'] -> [u ⤳* u'] -> eqNf t u -> eqNf t' u'.
Proof.
intros * Ht Hu []; econstructor; try (now eapply isNf_red); tea.
Qed.

Lemma dnf_isNf : forall t, dnf t -> isNf t t.
Proof.
intros; econstructor; tea; reflexivity.
Qed.

Lemma isNf_dnf_det : forall t t₀, dnf t -> isNf t t₀ -> t = t₀.
Proof.
intros.
eapply isNf_irr; eauto using dnf_isNf.
Qed.

Lemma isNf_dred_exp : forall t t' t₀, [t ⇶* t'] -> isNf t t₀ -> isNf t' t₀.
Proof.
intros * ? []; split; tea.
now eapply dred_red_det.
Qed.

Lemma isNf_eqNf : forall t t₀, isNf t t₀ -> eqNf t t₀.
Proof.
intros * []; exists t₀ t₀; now econstructor.
Qed.

Lemma eqNf_dnf : forall t u, dnf t -> dnf u -> eqNf t u -> eqnf t u.
Proof.
intros t u ?? [t₀ u₀ Ht Hu Heq].
apply isNf_dnf_det in Ht; [|tea]; apply isNf_dnf_det in Hu; [|tea]; now subst.
Qed.

Lemma isNf_tProd : forall s A A₀ B B₀, isNf A A₀ -> isNf B B₀ -> isNf (tProd A s B) (tProd A₀ s B₀).
Proof.
intros * [] []; split; eauto using dredalg_prod, dnf.
Qed.

Lemma isNf_tLambda : forall s A t t₀, isNf t t₀ -> isNf (tLambda A s t) (tLambda A s t₀).
Proof.
intros * []; split; eauto using dredalg_lambda, dnf.
Qed.

Lemma isNf_tSig : forall A A₀ B B₀, isNf A A₀ -> isNf B B₀ -> isNf (tSig A B) (tSig A₀ B₀).
Proof.
intros * [] []; split; eauto using dredalg_sig, dnf.
Qed.

Lemma isNf_tPair : forall A B a a₀ b b₀, isNf a a₀ -> isNf b b₀ -> isNf (tPair A B a b) (tPair A B a₀ b₀).
Proof.
intros * [] []; split; eauto using dredalg_pair, dnf.
Qed.

Lemma isNf_tId : forall A A₀ t t₀ u u₀, isNf A A₀ -> isNf t t₀ -> isNf u u₀ -> isNf (tId A t u) (tId A₀ t₀ u₀).
Proof.
intros * [] [] []; split; eauto using dredalg_id, dnf.
Qed.

Lemma isNf_tRefl : forall A A₀ t t₀, isNf A A₀ -> isNf t t₀ -> isNf (tRefl A t) (tRefl A₀ t₀).
Proof.
intros * [] []; split; eauto using dredalg_refl, dnf.
Qed.

Lemma isNf_tSucc : forall t t₀, isNf t t₀ -> isNf (tSucc t) (tSucc t₀).
Proof.
intros * []; split; eauto using dredalg_succ, dnf.
Qed.

Lemma isNf_tApp : forall s t t₀ u u₀, whne t -> isNf t t₀ -> isNf u u₀ -> isNf (tApp t u s) (tApp t₀ u₀ s).
Proof.
intros * ? [] []; split; eauto using dredalg_app, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_tFst : forall t t₀, whne t -> isNf t t₀ -> isNf (tFst t) (tFst t₀).
Proof.
intros * ? []; split; eauto using dredalg_fst, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_tSnd : forall t t₀, whne t -> isNf t t₀ -> isNf (tSnd t) (tSnd t₀).
Proof.
intros * ? []; split; eauto using dredalg_snd, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_tEmptyElim : forall s P P₀ t t₀, whne t -> isNf P P₀ -> isNf t t₀ -> isNf (tEmptyElim s P t) (tEmptyElim s P₀ t₀).
Proof.
intros * ? [] []; split; eauto using dredalg_emptyElim, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_tNatElim : forall s P P₀ hz hz₀ hs hs₀ t t₀,
  whne t -> isNf P P₀ -> isNf hz hz₀ -> isNf hs hs₀ -> isNf t t₀ -> isNf (tNatElim s P hs hz t) (tNatElim s P₀ hs₀ hz₀ t₀).
Proof.
intros * ? [] [] [] []; split; eauto using dredalg_natElim, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_tIdElim : forall A A₀ x x₀ P P₀ hr hr₀ y y₀ e e₀,
  whne e -> isNf A A₀ -> isNf x x₀ -> isNf P P₀ -> isNf hr hr₀ -> isNf y y₀ -> isNf e e₀ -> isNf (tIdElim A x P hr y e) (tIdElim A₀ x₀ P₀ hr₀ y₀ e₀).
Proof.
intros * ? [] [] [] [] [] []; split; eauto using dredalg_idElim, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_tBox : forall A A₀, isNf A A₀ -> isNf (tBox A) (tBox A₀).
Proof.
intros * []; split; eauto using dredalg_box, dnf.
Qed.

Lemma isNf_tReturn : forall A A₀ t t₀, isNf A A₀ -> isNf t t₀ -> isNf (tReturn A t) (tReturn A₀ t₀).
Proof.
intros * [] []; split; eauto using dredalg_return, dnf.
Qed.

Lemma isNf_tBoxElim : forall A A₀ P P₀ h h₀ t t₀,
  whne t -> isNf A A₀ -> isNf P P₀ -> isNf h h₀ -> isNf t t₀ ->
  isNf (tBoxElim A P h t) (tBoxElim A₀ P₀ h₀ t₀).
Proof.
intros * ? [] [] [] []; split; eauto using dredalg_boxElim, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_tAcc : forall sA A A₀ R R₀ x x₀, isNf A A₀ -> isNf R R₀ -> isNf x x₀ -> isNf (tAcc sA A R x) (tAcc sA A₀ R₀ x₀).
Proof.
intros * [] [] []; split; eauto using dredalg_acc, dnf.
Qed.

Lemma isNf_tAccIntro : forall sA A R x f f₀, isNf f f₀ -> isNf (tAccIntro sA A R x f) (tAccIntro sA A R x f₀).
Proof.
intros * []; split; eauto using dredalg_accIntro, dnf.
Qed.

Lemma isNf_tAccElim : forall sA s A R P P₀ F F₀ x x₀ p p₀,
  whne p -> isNf P P₀ -> isNf F F₀ -> isNf x x₀ -> isNf p p₀ ->
  isNf (tAccElim sA s A R P F x p) (tAccElim sA s A R P₀ F₀ x₀ p₀).
Proof.
intros * ? [] [] [] []; split; eauto using dredalg_accElim, dnf, dne, dne_dnf_whne, dredalg_whne.
Qed.

Lemma isNf_eta_tLambda : forall s t t₀,
  isNf (eta_expand s t) t₀ -> ∑ r₀, isNf t r₀ × ((∑ A, r₀ = tLambda A s t₀) + (eta_expand s r₀ = t₀)).
Proof.
intros s t t₀ [? Hnf].
assert (Hr : [eta_expand s t ⇊ t₀]) by eauto using dredalg_bigstep.
inversion Hr; subst; clear Hr;
repeat match goal with [ H : bigstep _ _ _ |- _ ] => apply bigstep_dredalg in H end.
+ let H := match goal with [H : [ _ ⤳* _ ] |- _] => H end in
  destruct (dredalg_ren_adj _ _ _ _ shift_inj H) as [u₀ Hu₀];
  destruct u₀; cbn in *; try congruence; injection Hu₀; intros; subst; clear Hu₀.
  match goal with [H : [t⟨↑⟩ ⤳* tLambda ?A⟨↑⟩ _ ?v⟨_⟩] |- _] => rename A into A₀, v into v₀ end.
  match goal with s' : sort |- _ => rename s' into s end.
  assert [t ⤳* tLambda A₀ s v₀].
  { eapply redalg_ren_inv; [apply shift_inj|tea]. }
  assert (Hrw : v₀⟨upRen_term_term ↑⟩[(tRel 0)..] = v₀) by now bsimpl.
  assert [v₀ ⇶* t₀] by now rewrite <- Hrw.
  exists (tLambda A₀ s t₀); split; [split|]; [|eauto using dnf|].
  - etransitivity; [now eapply dred_red|].
    now apply dredalg_lambda.
  - left; eexists; reflexivity.
+ let H := match goal with [H : [ _ ⤳* _ ] |- _] => H end in
  destruct (dredalg_ren_adj _ _ _ _ shift_inj H) as [v₀ Hv]; subst.
  assert [t ⤳* v₀].
  { eapply redalg_ren_inv; [apply shift_inj|tea]. }
  let H := match goal with [H : [ _⟨_⟩ ⇶* _ ] |- _] => H end in
  destruct (dredalg_ren_adj _ _ _ _ shift_inj H) as [w₀ Hw]; subst.
  assert [v₀ ⇶* w₀].
  { eapply redalg_ren_inv; [apply shift_inj|tea]. }
  match goal with [H : [ tRel 0 ⇶* ?v ] |- _] =>
    assert (tRel 0 = v) by eauto using dred_dnf, dnf, dne; subst v
  end.
  inversion Hnf as [| | | | | | | | | | | | | | |? Hne]; subst; inversion Hne; subst.
  assert (dne w₀) by eauto using dne_ren_rev.
  exists w₀; split; [split|]; [|eauto using dnf|right; reflexivity].
  etransitivity; [|tea].
  now eapply dred_red.
Qed.

Lemma isNf_eta_tPair : forall t p₀ q₀,
  isNf (tFst t) p₀ -> isNf (tSnd t) q₀ -> ∑ r₀, isNf t r₀ × ((∑ A B, r₀ = tPair A B p₀ q₀) + (p₀ = tFst r₀ × q₀ = tSnd r₀)).
Proof.
intros * [? Hnf] [].
assert (Hr : [tFst t ⇊ p₀]) by eauto using dredalg_bigstep.
inversion Hr; subst; clear Hr;
repeat match goal with [ H : bigstep _ _ _ |- _ ] => apply bigstep_dredalg in H end.
+ assert [b ⇶* q₀].
  { assert (Hr : [tSnd t ⇊ q₀]) by eauto using dredalg_bigstep.
    inversion Hr; subst; clear Hr;
    repeat match goal with [ H : bigstep _ _ _ |- _ ] => apply bigstep_dredalg in H end.
    + match goal with [ H : [t ⤳* ?p], H' : [t ⤳* ?q] |- _ ] => assert (Heq : p = q) end.
      { eapply whred_det; eauto using whnf. }
      injection Heq; intros; subst; tea.
    + assert (tPair A B a b = n); [|subst].
      { eapply whred_det; eauto using whnf, whne. }
      inversion H3. }
  exists (tPair A B p₀ q₀); split; [split|].
  - etransitivity; [now apply dred_red|].
    now eapply dredalg_pair.
  - eauto using dnf.
  - left; now eexists.
+ assert [t ⇶* t₀].
  { etransitivity; [now eapply dred_red|tea]. }
  exists t₀; split; [split|].
  - tea.
  - inversion Hnf; subst; inversion H3; subst.
    eauto using dnf.
  - right; split; [reflexivity|].
    assert (Hr : [tSnd t ⇊ q₀]) by eauto using dredalg_bigstep.
    inversion Hr; subst; clear Hr;
    repeat match goal with [ H : bigstep _ _ _ |- _ ] => apply bigstep_dredalg in H end.
    * assert (tPair A B a b = n); [|subst].
      { eapply whred_det; eauto using whnf, whne. }
      inversion H1.
    * eapply dredalg_det; eauto using dredalg_snd, gred_trans, redalg_snd, dred_red.
      inversion Hnf; subst; inversion H3; subst; eauto using dnf, dne.
Qed.

Lemma eqNf_U : eqNf U U.
Proof.
econstructor; try eapply isNf_U.
reflexivity.
Qed.

Lemma eqNf_tProd : forall s A A' B B', eqNf A A' -> eqNf B B' -> eqNf (tProd A s B) (tProd A' s B').
Proof.
intros * [A₀ A₁] [B₀ B₁]; exists (tProd A₀ s B₀) (tProd A₁ s B₁);
eauto using isNf_tProd, eqnf_tProd.
Qed.

Lemma eqNf_tLambda : forall s A A' t t', eqNf t t' -> eqNf (tLambda A s t) (tLambda A' s t').
Proof.
intros * [t₀ t₁]; exists (tLambda A s t₀) (tLambda A' s t₁);
eauto using isNf_tLambda, eqnf_tLambda.
Qed.

Lemma eqNf_eta_tLambda : forall s t t',
  eqNf (tApp t⟨↑⟩ (tRel 0) s) (tApp t'⟨↑⟩ (tRel 0) s) -> eqNf t t'.
Proof.
intros * [t₀ t₁ H₀ H₁ Heq].
destruct (isNf_eta_tLambda _ _ _ H₀) as (v₀&?&Heq₀).
destruct (isNf_eta_tLambda _ _ _ H₁) as (v₁&?&Heq₁).
exists v₀ v₁; tea.
destruct Heq₀ as [[A₀ ?]|]; destruct Heq₁ as [[A₁ ?]|]; subst.
+ now apply eqnf_tLambda.
+ now apply eqnf_tLambda_whne.
+ now apply eqnf_whne_tLambda.
+ unfold eqnf in Heq; cbn in Heq.
  injection Heq; intros Heq'.
  eapply eqnf_ren_rev; eauto using shift_inj.
Qed.

Lemma eqNf_tSig : forall A A' B B', eqNf A A' -> eqNf B B' -> eqNf (tSig A B) (tSig A' B').
Proof.
intros * [A₀ A₁] [B₀ B₁]; exists (tSig A₀ B₀) (tSig A₁ B₁);
eauto using isNf_tSig, eqnf_tSig.
Qed.

Lemma eqNf_eta_tPair : forall t t', eqNf (tFst t) (tFst t') -> eqNf (tSnd t) (tSnd t') -> eqNf t t'.
Proof.
intros * [p₀ p₁ Hp₀ Hp₁ Heqp] [q₀ q₁ Hq₀ Hq₁ Heqq].
destruct (isNf_eta_tPair _ _ _ Hp₀ Hq₀) as (v₀&?&Heq₀).
destruct (isNf_eta_tPair _ _ _ Hp₁ Hq₁) as (v₁&?&Heq₁).
exists v₀ v₁; tea.
destruct Heq₀ as [(A₀&B₀&?)|[]]; destruct Heq₁ as [(A₁&B₁&?)|[]]; subst.
+ now apply eqnf_tPair.
+ now apply eqnf_tPair_whne.
+ now apply eqnf_whne_tPair.
+ unfold eqnf in Heqp; cbn in Heqp; congruence.
Qed.

Lemma eqNf_tId : forall A A' t t' u u', eqNf A A' -> eqNf t t' -> eqNf u u' -> eqNf (tId A t u) (tId A' t' u').
Proof.
intros * [A₀ A₁] [t₀ t₁] [u₀ u₁]; exists (tId A₀ t₀ u₀) (tId A₁ t₁ u₁);
eauto using isNf_tId, eqnf_tId.
Qed.

Lemma eqNf_tRefl : forall A A' t t', eqNf A A -> eqNf A' A' -> eqNf t t -> eqNf t' t' -> eqNf (tRefl A t) (tRefl A' t').
Proof.
intros * [A₀ ? ?] [A₁ ? ?] [t₀ ? ?] [t₁ ? ?]; exists (tRefl A₀ t₀) (tRefl A₁ t₁);
eauto using isNf_tRefl, eqnf_tRefl.
Qed.

Lemma eqNf_tSucc : forall t t', eqNf t t' -> eqNf (tSucc t) (tSucc t').
Proof.
intros * [t₀ t₁]; exists (tSucc t₀) (tSucc t₁);
eauto using isNf_tSucc, eqnf_tSucc.
Qed.

Lemma eqNf_tApp : forall s t t' u u', whne t -> whne t' -> eqNf t t' -> eqNf u u' -> eqNf (tApp t u s) (tApp t' u' s).
Proof.
intros * ?? [t₀ t₁] [u₀ u₁]; exists (tApp t₀ u₀ s) (tApp t₁ u₁ s);
eauto using isNf_tApp, eqnf_tApp.
Qed.

Lemma eqNf_tFst : forall t t', whne t -> whne t' -> eqNf t t' -> eqNf (tFst t) (tFst t').
Proof.
intros * ?? [t₀ t₁]; exists (tFst t₀) (tFst t₁);
eauto using isNf_tFst, eqnf_tFst.
Qed.

Lemma eqNf_tSnd : forall t t', whne t -> whne t' -> eqNf t t' -> eqNf (tSnd t) (tSnd t').
Proof.
intros * ?? [t₀ t₁]; exists (tSnd t₀) (tSnd t₁);
eauto using isNf_tSnd, eqnf_tSnd.
Qed.

Lemma eqNf_tEmptyElim : forall s P P' t t', whne t -> whne t' -> eqNf P P' -> eqNf t t' -> eqNf (tEmptyElim s P t) (tEmptyElim s P' t').
Proof.
intros * ?? [P₀ P₁] [t₀ t₁]; exists (tEmptyElim s P₀ t₀) (tEmptyElim s P₁ t₁);
eauto using isNf_tEmptyElim, eqnf_tEmptyElim.
Qed.

Lemma eqNf_tNatElim : forall s P P' hz hz' hs hs' t t', whne t -> whne t' ->
  eqNf P P' -> eqNf hz hz' -> eqNf hs hs' -> eqNf t t' -> eqNf (tNatElim s P hz hs t) (tNatElim s P' hz' hs' t').
Proof.
intros * ?? [P₀ P₁] [hz₀ hz₁] [hs₀ hs₁] [t₀ t₁]; exists (tNatElim s P₀ hz₀ hs₀ t₀) (tNatElim s P₁ hz₁ hs₁ t₁);
eauto using isNf_tNatElim, eqnf_tNatElim.
Qed.

Lemma eqNf_tIdElim : forall A A' x x' P P' hr hr' y y' e e',
  whne e -> whne e' ->
  eqNf A A' -> eqNf x x' -> eqNf P P' -> eqNf hr hr' -> eqNf y y' -> eqNf e e' -> eqNf (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e').
Proof.
intros * ?? [A₀ A₁] [x₀ x₁] [P₀ P₁] [hr₀ hr₁] [y₀ y₁] [e₀ e₁]; exists (tIdElim A₀ x₀ P₀ hr₀ y₀ e₀) (tIdElim A₁ x₁ P₁ hr₁ y₁ e₁);
eauto using isNf_tIdElim, eqnf_tIdElim.
Qed.

Lemma eqNf_tBox : forall A A', eqNf A A' -> eqNf (tBox A) (tBox A').
Proof.
intros * [A₀ A₁]; exists (tBox A₀) (tBox A₁);
eauto using isNf_tBox, eqnf_tBox.
Qed.

Lemma eqNf_tReturn : forall A A' t t', eqNf A A' -> eqNf t t' -> eqNf (tReturn A t) (tReturn A' t').
Proof.
intros * [A₀ A₁] [t₀ t₁]; exists (tReturn A₀ t₀) (tReturn A₁ t₁);
eauto using isNf_tReturn, eqnf_tReturn.
Qed.

Lemma eqNf_tBoxElim : forall A A' P P' h h' t t', whne t -> whne t' ->
  eqNf A A' -> eqNf P P' -> eqNf h h' -> eqNf t t' -> eqNf (tBoxElim A P h t) (tBoxElim A' P' h' t').
Proof.
intros * ?? [A₀ A₁] [P₀ P₁] [h₀ h₁] [t₀ t₁]; exists (tBoxElim A₀ P₀ h₀ t₀) (tBoxElim A₁ P₁ h₁ t₁);
eauto using isNf_tBoxElim, eqnf_tBoxElim.
Qed.

Lemma eqNf_tAcc : forall sA A A' R R' x x', eqNf A A' -> eqNf R R' -> eqNf x x' -> eqNf (tAcc sA A R x) (tAcc sA A' R' x').
Proof.
intros * [A₀ A₁] [R₀ R₁] [x₀ x₁]; exists (tAcc sA A₀ R₀ x₀) (tAcc sA A₁ R₁ x₁);
eauto using isNf_tAcc, eqnf_tAcc.
Qed.

Lemma eqNf_tAccIntro : forall sA A A' R R' x x' f f', eqNf f f' -> eqNf (tAccIntro sA A R x f) (tAccIntro sA A' R' x' f').
Proof.
intros * [f₀ f₁]; exists (tAccIntro sA A R x f₀) (tAccIntro sA A' R' x' f₁);
eauto using isNf_tAccIntro, eqnf_tAccIntro.
Qed.

Lemma eqNf_tAccElim : forall sA s A A' R R' P P' F F' x x' p p', whne p -> whne p' ->
  eqNf P P' -> eqNf F F' -> eqNf x x' -> eqNf p p' -> eqNf (tAccElim sA s A R P F x p) (tAccElim sA s A' R' P' F' x' p').
Proof.
intros * ?? [P₀ P₁] [F₀ F₁] [x₀ x₁] [p₀ p₁]; exists (tAccElim sA s A R P₀ F₀ x₀ p₀) (tAccElim sA s A' R' P₁ F₁ x₁ p₁);
eauto using isNf_tAccElim, eqnf_tAccElim.
Qed.

Lemma eqNf_refl_l : forall t u, eqNf t u -> eqNf t t.
Proof.
intros; etransitivity; [tea|now symmetry].
Qed.

Lemma eqNf_refl_r : forall t u, eqNf t u -> eqNf u u.
Proof.
intros; etransitivity; [now symmetry|tea].
Qed.
