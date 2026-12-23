(* The untyped instance of the interface: conversion is the equality of normal forms, up to eta and annotations, and typing is trivial.
   It has all of the content of the model about reduction: it gives normalisation, and the uniqueness of normal forms. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen.
Import Pred (cv, cv_sym, cv_trans, cv_l, cv_exp, cv_dnf).

Definition uN (t u : term) : Prop := inhabited (whne t) /\ inhabited (whne u) /\ cv t u.
Lemma cv_r t u : cv t u -> cv u u. Proof. intros H; exact (cv_l _ _ (cv_sym _ _ H)). Qed.
Ltac un := repeat match goal with H : uN _ _ |- _ => destruct H as (?&?&?) | H : _ /\ _ |- _ => destruct H | H : inhabited _ |- _ => destruct H end.
Lemma one t u : [t ⤳ u] -> inhabited ([t ⤳* u]). Proof. intros H; constructor; exact (redSuccAlg H redIdAlg). Qed.
Definition nf_typing : GenTyping.
Proof.
refine {|
  wfc _ := True;
  Tcv _ A B := cv A B;
  ttm _ _ _ := True;
  tcv _ _ t u := cv t u;
  ncv _ _ t u := uN t u;
  trd _ _ t u := inhabited ([t ⤳* u]) |}; try (intros; exact I).
all: try solve [intros; apply one; constructor].
all: try solve [intros; apply cv_dnf; repeat constructor].
all: try solve [intros; un; constructor; first [reflexivity|assumption|now apply redalg_app|now apply redalg_fst|now apply redalg_snd|now apply redalg_natElim|now apply redalg_natEmpty|now apply redalg_idElim|now apply redalg_accElim|eapply gred_trans; eassumption]].
all: intros; try assumption.
all: try solve [now apply Pred.cv_ren|now apply cv_sym|eapply cv_trans; eassumption].
all: unfold uN, cv in *; un.
all: try (split; [constructor; first [assumption|now apply whne_ren|now constructor]|split; [constructor; first [assumption|now apply whne_ren|now constructor]|]]).
all: try (constructor; first
  [assumption|now apply eqNf_wk|apply credalg_wk; [apply wk_inj|assumption]|now symmetry|etransitivity; eassumption|eapply eqNf_exp; eassumption|now apply eqNf_tSucc|now apply eqNf_tProd|now apply eqNf_eta_tLambda|now apply eqNf_tApp
  |now apply eqNf_tSig|now apply eqNf_eta_tPair|now apply eqNf_tFst|now apply eqNf_tSnd|now apply eqNf_tNatElim|now apply eqNf_tEmptyElim|now apply eqNf_tAcc|now apply eqNf_tAccIntro|now apply eqNf_tAccElim|now apply eqNf_tId
  |now apply eqNf_tIdElim|apply eqNf_tRefl; first [eapply eqNf_refl_l; eassumption|eapply eqNf_refl_r; eassumption]|now apply isNf_eqNf, dnf_isNf; repeat constructor]).

Defined.
