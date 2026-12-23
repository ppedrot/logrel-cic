From Stdlib Require Import ssrbool.
From LogRel.AutoSubst Require Import core unscoped Ast Extra.
From LogRel Require Import AutoSubst.Extra Utils.
From LogRel.Syntax Require Import BasicAst Closed Computation Context NormalForms.
From LogRel.Syntax Require Export Erasure.

Lemma dnf_dne_erase : (forall t, dnf t -> dnf (erase t)) × (forall t, dne t -> dne (erase t)).
Proof.
apply dnf_dne_rect; intros; cbn in *.
all: try now (constructor; eauto).
+ destruct (eta_fun_intro s (erase t)).
  - constructor; tea; constructor.
  - inversion H; subst; inversion H0; subst.
    all: constructor; now eapply dne_ren_rev.
+ destruct (eta_pair_intro (erase a) (erase b)).
  - constructor; tea; constructor.
  - inversion H; subst; inversion H1; subst.
    now constructor.
+ constructor; eauto.
  now intros ?%eqnf_erase.
Qed.

Lemma dnf_erase : forall t, dnf t -> dnf (erase t).
Proof.
apply dnf_dne_erase.
Qed.

Lemma dne_erase : forall t, dne t -> dne (erase t).
Proof.
apply dnf_dne_erase.
Qed.

(** Equality of normal forms *)

Lemma eqnf_is_closedn : forall t u n,
  eqnf t u -> is_closedn n t = is_closedn n u.
Proof.
intros * He.
rewrite <- (erase_is_closedn _ t), <- (erase_is_closedn _ u).
now rewrite He.
Qed.

Lemma eqnf_tSort {s} : eqnf (tSort s) (tSort s).
Proof.
reflexivity.
Qed.

Lemma eqnf_tProd {s A A' B B'} : eqnf A A' -> eqnf B B' -> eqnf (tProd A s B) (tProd A' s B').
Proof.
unfold eqnf; cbn; now intros -> ->.
Qed.

Lemma eqnf_tLambda {s A A' t t'} : eqnf t t' -> eqnf (tLambda A s t) (tLambda A' s t').
Proof.
unfold eqnf; cbn; now intros ->.
Qed.

Lemma eqnf_tLambda_whne {s A t n} :
  eqnf t (eta_expand s n) -> eqnf (tLambda A s t) n.
Proof.
unfold eqnf; cbn; intros ->; cbn.
rewrite <- erase_ren; [|apply shift_inj].
change (erase_arg s (tRel 0)) with (eta_arg s); now rewrite get_eta_fun_eta.
Qed.

Lemma eqnf_whne_tLambda {s A t n} :
  eqnf (eta_expand s n) t -> eqnf n (tLambda A s t).
Proof.
intros; symmetry; apply eqnf_tLambda_whne; now symmetry.
Qed.

Lemma eqnf_tNat : eqnf tNat tNat.
Proof.
reflexivity.
Qed.

Lemma eqnf_tZero : eqnf tZero tZero.
Proof.
reflexivity.
Qed.

Lemma eqnf_tSucc {t u} : eqnf t u -> eqnf (tSucc t) (tSucc u).
Proof.
unfold eqnf; cbn; now intros ->.
Qed.

Lemma eqnf_tEmpty {s} : eqnf (tEmpty s) (tEmpty s).
Proof.
reflexivity.
Qed.

Lemma eqnf_tSig {A A' B B'} : eqnf A A' -> eqnf B B' -> eqnf (tSig A B) (tSig A' B').
Proof.
unfold eqnf; cbn; now intros -> ->.
Qed.

Lemma eqnf_tPair {A A' B B' a a' b b'} :
  eqnf a a' -> eqnf b b' -> eqnf (tPair A B a b) (tPair A' B' a' b').
Proof.
unfold eqnf; cbn; now intros -> ->.
Qed.

Lemma eqnf_tPair_whne {A B a b n} :
 eqnf a (tFst n) -> eqnf b (tSnd n) -> eqnf (tPair A B a b) n.
Proof.
unfold eqnf; cbn; intros -> ->; cbn.
now rewrite term_eq_beq.
Qed.

Lemma eqnf_whne_tPair {A B a b n} :
 eqnf (tFst n) a -> eqnf (tSnd n) b -> eqnf n (tPair A B a b).
Proof.
unfold eqnf; cbn; intros <- <-; cbn.
now rewrite term_eq_beq.
Qed.

Lemma eqnf_tId {A A' x x' y y'} : eqnf A A' -> eqnf x x' -> eqnf y y' -> eqnf (tId A x y) (tId A' x' y').
Proof.
unfold eqnf; cbn; now intros -> -> ->.
Qed.

Lemma eqnf_tRefl {A A' x x'} : eqnf A A' -> eqnf x x' -> eqnf (tRefl A x) (tRefl A' x').
Proof.
unfold eqnf; cbn; now intros -> ->.
Qed.

Lemma eqnf_tRel {v} : eqnf (tRel v) (tRel v).
Proof.
reflexivity.
Qed.

Lemma eqnf_tApp {s n n' t t'} : eqnf n n' -> eqnf t t' -> eqnf (tApp n t s) (tApp n' t' s).
Proof.
unfold eqnf; cbn; now intros -> ->.
Qed.

(** The argument of a function whose domain is a proposition is irrelevant *)
Lemma eqnf_tAppProp {n n' t t'} : eqnf n n' -> eqnf (tApp n t prop) (tApp n' t' prop).
Proof.
unfold eqnf; cbn; now intros ->.
Qed.

Lemma eqnf_tNatElim {s P P' hz hz' hs hs' n n'} :
  eqnf P P' -> eqnf hz hz' -> eqnf hs hs' -> eqnf n n' -> eqnf (tNatElim s P hz hs n) (tNatElim s P' hz' hs' n').
Proof.
unfold eqnf; cbn; now intros -> -> -> ->.
Qed.

Lemma eqnf_tEmptyElim {s P P' n n'} :
  eqnf P P' -> eqnf n n' -> eqnf (tEmptyElim s P n) (tEmptyElim s P' n').
Proof.
unfold eqnf; cbn; now intros -> ->.
Qed.

(** The argument of [tEmptyElim prop] is irrelevant *)
Lemma eqnf_tEmptyPropElim {P P' n n'} :
  eqnf P P' -> eqnf (tEmptyElim prop P n) (tEmptyElim prop P' n').
Proof.
unfold eqnf; cbn; now intros ->.
Qed.

Lemma eqnf_tFst {n n'} :
  eqnf n n' -> eqnf (tFst n) (tFst n').
Proof.
unfold eqnf; cbn; now intros ->.
Qed.

Lemma eqnf_tSnd {n n'} :
  eqnf n n' -> eqnf (tSnd n) (tSnd n').
Proof.
unfold eqnf; cbn; now intros ->.
Qed.

(** The proof argument of [tIdElim] is irrelevant *)
Lemma eqnf_tIdElim {A A' x x' P P' hr hr' y y' e e'} :
  eqnf A A' -> eqnf x x' -> eqnf P P' -> eqnf hr hr' -> eqnf y y' ->
  eqnf (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e').
Proof.
unfold eqnf; cbn; now intros -> -> -> -> ->.
Qed.

Lemma eqnf_tBox {A A'} : eqnf A A' -> eqnf (tBox A) (tBox A').
Proof.
unfold eqnf; cbn; now intros ->.
Qed.

Lemma eqnf_tReturn {A A' t t'} : eqnf A A' -> eqnf (tReturn A t) (tReturn A' t').
Proof.
unfold eqnf; cbn; now intros ->.
Qed.

Lemma eqnf_tBoxElim {A A' P P' h h' t t'} :
  eqnf A A' -> eqnf P P' -> eqnf h h' -> eqnf t t' ->
  eqnf (tBoxElim A P h t) (tBoxElim A' P' h' t').
Proof.
unfold eqnf; cbn; now intros -> -> -> ->.
Qed.

Lemma Symmetric_eqnf : forall t u, eqnf t u -> eqnf u t.
Proof.
intros; now symmetry.
Qed.

Lemma Transitive_eqnf : forall t u r, eqnf t u -> eqnf u r -> eqnf t r.
Proof.
intros; now transitivity (erase u).
Qed.

#[export] Instance PER_eqnf : CRelationClasses.PER eqnf.
Proof.
split.
+ repeat intro; now apply Symmetric_eqnf.
+ repeat intro; now eapply Transitive_eqnf.
Qed.
