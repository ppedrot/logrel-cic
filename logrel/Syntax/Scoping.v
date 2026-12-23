(** * LogRel.Syntax.Scoping: sort-aware scoping, and irrelevance of the variables living in propositions. *)
From Stdlib Require Import ssrbool List.
From LogRel.AutoSubst Require Import core unscoped Ast.
From LogRel Require Import Utils AutoSubst.Extra Notations.
From LogRel.Syntax Require Import BasicAst Computation Context Closed NormalForms NormalEq Weakening UntypedReduction.

#[local] Ltac splits := repeat match goal with
| H : _ /\ _ |- _ => destruct H
| |- _ /\ _ => split
end.

(** ** Removal of irrelevant data *)

(** Replace annotations and irrelevant arguments by a dummy term. This commutes with the reduction of
  relevant terms. Contrarily to [erase], we do not perform η-contraction. *)

Fixpoint strip (t : term) := match t with
| tRel _ | tSort _ | tNat | tZero | tEmpty _ => t
| tProd A s B => tProd (strip A) s (strip B)
| tSig A B => tSig (strip A) (strip B)
| tLambda A s t => tLambda U s (strip t)
| tApp t u s => tApp (strip t) (erase_arg s (strip u)) s
| tSucc t => tSucc (strip t)
| tNatElim s P hz hs t => tNatElim s (strip P) (strip hz) (strip hs) (strip t)
| tEmptyElim s P t => tEmptyElim s (strip P) (erase_arg s (strip t))
| tPair A B a b => tPair U U (strip a) (strip b)
| tFst t => tFst (strip t)
| tSnd t => tSnd (strip t)
| tId A t u => tId (strip A) (strip t) (strip u)
| tRefl A t => tRefl (strip A) (strip t)
| tIdElim A x P hr y _ => tIdElim (strip A) (strip x) (strip P) (strip hr) (strip y) U
| tBox A => tBox (strip A)
| tReturn A _ => tReturn (strip A) U
| tBoxElim A P h t => tBoxElim (strip A) (strip P) (strip h) (strip t)
end.

Lemma erase_strip : forall t, erase (strip t) = erase t.
Proof.
induction t; cbn in *; try congruence.
+ now rewrite IHt2.
+ destruct s; cbn; congruence.
+ destruct s; cbn; congruence.
+ now rewrite IHt3, IHt4.
Qed.

Lemma eqnf_strip : forall t u, eqnf t u -> eqnf (strip t) (strip u).
Proof.
intros t u; unfold eqnf; now rewrite !erase_strip.
Qed.

Lemma eqnf_strip_rev : forall t u, eqnf (strip t) (strip u) -> eqnf t u.
Proof.
intros t u; unfold eqnf; now rewrite !erase_strip.
Qed.

Lemma closedn_strip : forall t n, is_closedn n (strip t) = is_closedn n t.
Proof.
intros; now rewrite <- erase_is_closedn, erase_strip, erase_is_closedn.
Qed.

Lemma closed0_strip : forall t, closed0 t -> closed0 (strip t).
Proof.
intros t; unfold closed0; now rewrite closedn_strip.
Qed.

Lemma closed0_strip_rev : forall t, closed0 (strip t) -> closed0 t.
Proof.
intros t; unfold closed0; now rewrite closedn_strip.
Qed.

Lemma strip_ren : forall t ρ, strip t⟨ρ⟩ = (strip t)⟨ρ⟩.
Proof.
induction t; intros ρ; cbn in *; try destruct s; cbn; f_equal; eauto.
Qed.

Lemma strip_subst : forall t σ, strip t[σ] = (strip t)[fun n => strip (σ n)].
Proof.
assert (Hup : forall t σ, t[fun n => strip (up_term_term σ n)] = t[up_term_term (fun n => strip (σ n))]).
{ intros; apply ext_term; intros []; cbn; [reflexivity|]; apply strip_ren. }
induction t; intros σ; cbn in *; try destruct s; cbn; f_equal; eauto.
all: etransitivity; eauto.
etransitivity; [apply Hup|].
apply ext_term; intros [|[]]; cbn; [reflexivity..|].
unfold funcomp; now rewrite !strip_ren.
Qed.

Lemma strip_subst1 : forall t u, strip t[u..] = (strip t)[(strip u)..].
Proof.
intros; etransitivity; [apply strip_subst|].
apply ext_term; intros []; reflexivity.
Qed.

Lemma dnf_dne_strip : (forall t, dnf t -> dnf (strip t)) × (forall t, dne t -> dne (strip t)).
Proof.
apply dnf_dne_rect; cbn in *; intros; try now constructor.
+ constructor; eauto; now intros ?%eqnf_strip_rev.
Qed.

Lemma dnf_strip : forall t, dnf t -> dnf (strip t).
Proof.
apply dnf_dne_strip.
Qed.

Lemma dne_strip : forall t, dne t -> dne (strip t).
Proof.
apply dnf_dne_strip.
Qed.

Lemma whne_strip : forall t, whne t -> whne (strip t).
Proof.
induction 1; cbn; constructor; eauto using dnf_strip.
+ now intros ?%eqnf_strip_rev.
Qed.

(** ** Stripped relevant terms *)

(** These do not mention irrelevant variables at all. We could define them as the stripping of relevant
  terms, but it is simpler to define them directly. Proofs of
  equality never occur in there. *)

Fixpoint relevant (γ : list sort) (t : term) {struct t} : Prop := match t with
| tRel n => nth_error γ n = Some set
| tSort _ | tNat | tZero | tEmpty _ => True
| tProd A s B => relevant γ A /\ relevant (s :: γ) B
| tLambda A s t => A = U /\ relevant (s :: γ) t
| tApp t u s => relevant γ t /\ match s with set => relevant γ u | prop => u = U end
| tSucc t => relevant γ t
| tNatElim s P hz hs t => s = set /\ relevant (set :: γ) P /\ relevant γ hz /\ relevant γ hs /\ relevant γ t
| tEmptyElim s P t => relevant (s :: γ) P /\ match s with set => relevant γ t | prop => t = U end
| tSig A B => relevant γ A /\ relevant (set :: γ) B
| tPair A B a b => A = U /\ B = U /\ relevant γ a /\ relevant γ b
| tFst t | tSnd t => relevant γ t
| tId A t u => relevant γ A /\ relevant γ t /\ relevant γ u
| tRefl _ _ => False
| tIdElim A x P hr y e =>
  relevant γ A /\ relevant γ x /\ relevant (prop :: set :: γ) P /\ relevant γ hr /\ relevant γ y /\ e = U
| tBox A => relevant γ A
| tReturn A t => relevant γ A /\ t = U
| tBoxElim A P h t => relevant γ A /\ relevant (set :: γ) P /\ relevant γ h /\ relevant γ t
end.

Lemma strip_relevant : forall t γ, relevant γ t -> strip t = t.
Proof.
induction t; intros γ Ht; cbn in *; try destruct s; cbn in *; splits; try contradiction; subst; f_equal; eauto.
Qed.

Lemma relevant_ren : forall t γ δ ρ,
  (forall n, nth_error γ n = Some set -> nth_error δ (ρ n) = Some set) ->
  relevant γ t -> relevant δ t⟨ρ⟩.
Proof.
assert (Hup : forall (γ δ : list sort) ρ s₀, (forall n, nth_error γ n = Some set -> nth_error δ (ρ n) = Some set) ->
  (forall n, nth_error (s₀ :: γ) n = Some set -> nth_error (s₀ :: δ) (upRen_term_term ρ n) = Some set)).
{ intros * Hρ []; cbn; eauto. }
induction t; intros γ δ ρ Hρ Ht; cbn in *; try destruct s; splits; subst; eauto 10.
Qed.

Lemma relevant_ren_rev : forall t γ δ ρ,
  (forall n, nth_error δ (ρ n) = Some set -> nth_error γ n = Some set) ->
  relevant δ t⟨ρ⟩ -> relevant γ t.
Proof.
assert (Hup : forall (γ δ : list sort) ρ s₀, (forall n, nth_error δ (ρ n) = Some set -> nth_error γ n = Some set) ->
  (forall n, nth_error (s₀ :: δ) (upRen_term_term ρ n) = Some set -> nth_error (s₀ :: γ) n = Some set)).
{ intros * Hρ []; cbn; eauto. }
assert (HU : forall t ρ, t⟨ρ⟩ = U -> t = U).
{ intros [] ρ; cbn; congruence. }
induction t; intros γ δ ρ Hρ Ht; cbn in *; try destruct s; splits; eauto 10.
Qed.

Lemma relevant_shift : forall t γ s, relevant (s :: γ) t⟨↑⟩ <-> relevant γ t.
Proof.
intros; split; [eapply relevant_ren_rev|eapply relevant_ren]; eauto.
Qed.

Lemma relevant_subst : forall t γ δ σ,
  (forall n, nth_error γ n = Some set -> relevant δ (σ n)) ->
  relevant γ t -> relevant δ t[σ].
Proof.
assert (Hup : forall (γ δ : list sort) σ s₀, (forall n, nth_error γ n = Some set -> relevant δ (σ n)) ->
  (forall n, nth_error (s₀ :: γ) n = Some set -> relevant (s₀ :: δ) (up_term_term σ n))).
{ intros * Hσ []; cbn; [eauto|]; intros; now apply relevant_shift, Hσ. }
induction t; intros γ δ σ Hσ Ht; cbn in *; try destruct s; splits; subst; eauto 10.
Qed.

Lemma relevant_subst1 : forall t u γ s,
  relevant (s :: γ) t -> (s = set -> relevant γ u) -> relevant γ t[u..].
Proof.
intros * Ht Hu; eapply relevant_subst; [|exact Ht].
intros []; cbn; [intros [= ->]|]; eauto.
Qed.

(** Substitutions need only agree on relevant variables *)
Lemma relevant_ext : forall t γ σ τ,
  relevant γ t -> (forall n, nth_error γ n = Some set -> σ n = τ n) -> t[σ] = t[τ].
Proof.
assert (Hup : forall (γ : list sort) σ τ s₀, (forall n, nth_error γ n = Some set -> σ n = τ n) ->
  (forall n, nth_error (s₀ :: γ) n = Some set -> up_term_term σ n = up_term_term τ n)).
{ intros * Hσ []; cbn; [eauto|]; intros; unfold funcomp; f_equal; eauto. }
induction t; intros γ σ τ Ht Hσ; cbn in *; try destruct s; splits; try contradiction; subst; f_equal; eauto 10.
Qed.

Lemma relevant_subst1_irr : forall t u u' γ, relevant (prop :: γ) t -> t[u..] = t[u'..].
Proof.
intros; eapply relevant_ext; [tea|].
intros []; cbn; [discriminate|reflexivity].
Qed.

(** This is the crucial property: the contents of irrelevant arguments do not matter. *)
Lemma strip_beta : forall t u s γ, relevant (s :: γ) (strip t) ->
  strip t[u..] = (strip t)[(erase_arg s (strip u))..].
Proof.
intros t u [] γ Ht; rewrite strip_subst1; [reflexivity|].
now eapply relevant_subst1_irr.
Qed.

(** ** Stripping commutes with reduction *)

Lemma strip_red1 : forall deep t u, @OneRedAlg deep t u ->
  forall γ, relevant γ (strip t) -> @OneRedAlg deep (strip t) (strip u).
Proof.
intros deep t u Hr; induction Hr; intros γ Ht; cbn in *; splits; try discriminate; subst; cbn.
all: try now (constructor; eauto using dnf_strip, dne_strip, whne_strip).
all: try now (constructor; eauto using dnf_strip, dne_strip, whne_strip; now intros ?%eqnf_strip_rev).
+ erewrite strip_beta; [constructor|tea].
+ constructor; eauto using dnf_strip; now apply eqnf_strip.
Qed.

(** ** Relevant terms are stable by reduction *)

Lemma relevant_red1 : forall deep t u, @OneRedAlg deep t u -> forall γ, relevant γ t -> relevant γ u.
Proof.
intros deep t u Hr; induction Hr; intros γ Ht; cbn in *; splits; try contradiction; subst; eauto.
eapply relevant_subst1; [tea|]; intros; subst; tea.
Qed.

Lemma relevant_red : forall deep t u, @RedClosureAlg deep t u -> forall γ, relevant γ t -> relevant γ u.
Proof.
intros deep t u Hr; induction Hr; eauto using relevant_red1.
Qed.

Lemma strip_red : forall deep t u, @RedClosureAlg deep t u ->
  forall γ, relevant γ (strip t) -> @RedClosureAlg deep (strip t) (strip u).
Proof.
intros deep t u Hr; induction Hr; intros; [reflexivity|].
econstructor; eauto using strip_red1, relevant_red1.
Qed.

(** ** Scoping in a context *)

Definition ctx_sorts (Γ : context) : list sort := List.map decl_sort Γ.

Lemma length_ctx_sorts : forall Γ, #|ctx_sorts Γ| = #|Γ|.
Proof.
intros; apply List.length_map.
Qed.

Lemma in_ctx_sorts : forall Γ n decl s, in_ctx Γ n decl s -> nth_error (ctx_sorts Γ) n = Some s.
Proof.
induction 1; cbn; [reflexivity|tea].
Qed.

(** ** Relevant scoping *)

(** The variables of [t] in relevant position live in types. We do not say anything of its irrelevant
  arguments. This is a very weak form of typing which only remembers the sort of variables. *)
Definition rscoped (γ : list sort) (t : term) := relevant γ (strip t).

Lemma rscoped_ren : forall t γ δ ρ,
  (forall n, nth_error γ n = Some set -> nth_error δ (ρ n) = Some set) -> rscoped γ t -> rscoped δ t⟨ρ⟩.
Proof.
unfold rscoped; intros; rewrite strip_ren; now eapply relevant_ren.
Qed.

Lemma rscoped_ren_rev : forall t γ δ ρ,
  (forall n, nth_error δ (ρ n) = Some set -> nth_error γ n = Some set) -> rscoped δ t⟨ρ⟩ -> rscoped γ t.
Proof.
unfold rscoped; intros * ?; rewrite strip_ren; now eapply relevant_ren_rev.
Qed.

Lemma rscoped_shift : forall t γ s, rscoped (s :: γ) t⟨↑⟩ <-> rscoped γ t.
Proof.
unfold rscoped; intros; rewrite strip_ren; apply relevant_shift.
Qed.

Lemma rscoped_subst : forall t γ δ σ,
  (forall n, nth_error γ n = Some set -> rscoped δ (σ n)) -> rscoped γ t -> rscoped δ t[σ].
Proof.
unfold rscoped; intros * ? ?; rewrite strip_subst; now eapply relevant_subst.
Qed.

Lemma rscoped_subst1 : forall t u γ s,
  rscoped (s :: γ) t -> (s = set -> rscoped γ u) -> rscoped γ t[u..].
Proof.
unfold rscoped; intros * ? ?; rewrite strip_subst1; now eapply relevant_subst1.
Qed.

Lemma rscoped_red : forall deep t u, @RedClosureAlg deep t u -> forall γ, rscoped γ t -> rscoped γ u.
Proof.
intros deep t u Hr γ Ht; eapply relevant_red; [now eapply strip_red|exact Ht].
Qed.

Lemma ctx_sorts_wk {Γ Δ} (ρ : Δ ≤ Γ) : forall n s, nth_error (ctx_sorts Γ) n = Some s -> nth_error (ctx_sorts Δ) (ρ n) = Some s.
Proof.
destruct ρ as [ρ Hρ]; cbn; induction Hρ; cbn; intros n s' Hn; [tea|now apply IHHρ|].
destruct n; cbn in *; [tea|now apply IHHρ].
Qed.

Lemma rscoped_wk {Γ Δ} t (ρ : Δ ≤ Γ) : rscoped (ctx_sorts Γ) t -> rscoped (ctx_sorts Δ) t⟨ρ⟩.
Proof.
apply rscoped_ren; intros; now apply ctx_sorts_wk.
Qed.
