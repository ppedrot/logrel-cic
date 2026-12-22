(** * LogRel.Syntax.Erasure: erasure of type annotations and η-expansions. *)
From Coq Require Import ssrbool.
From LogRel.AutoSubst Require Import core unscoped Ast Extra.
From LogRel Require Import AutoSubst.Extra Utils.
From LogRel.Syntax Require Import BasicAst Closed Computation.

(** Lossy equality on normal forms *)

Scheme Equality for term.

Lemma term_beq_spec : forall t u, reflect (t = u) (term_beq t u).
Proof.
intros; remember (term_beq t u) as b eqn:Hb; symmetry in Hb; destruct b; constructor.
+ now apply internal_term_dec_bl.
+ intros ?%internal_term_dec_lb; congruence.
Qed.

Lemma term_beq_eq : forall t u, term_beq t u -> t = u.
Proof.
intros; destruct (term_beq_spec t u); tea; discriminate.
Qed.

Lemma term_eq_beq : forall t u, t = u -> term_beq t u.
Proof.
intros; destruct (term_beq_spec t u); tea; congruence.
Qed.

Lemma term_beq_ren : forall t u ρ, term_beq t u -> term_beq t⟨ρ⟩ u⟨ρ⟩.
Proof.
intros; apply term_eq_beq; apply term_beq_eq in H; congruence.
Qed.

Fixpoint noccurn (n : nat) (t : term) : bool :=
match t with
| tRel m => negb (Nat.eqb m n)
| tSort _ | tNat | tZero | tEmpty _ => true
| tProd A s B => (noccurn n A) && (noccurn (S n) B)
| tLambda A s t => (noccurn n A) && (noccurn (S n) t)
| tApp t u s => noccurn n t && noccurn n u
| tSucc t => noccurn n t
| tNatElim s P hz hs t => noccurn (S n) P && noccurn n hz && noccurn n hs && noccurn n t
| tEmptyElim _ P t => noccurn (S n) P && noccurn n t
| tSig A B => (noccurn n A) && (noccurn (S n) B)
| tPair A B a b => noccurn n A && noccurn (S n) B && noccurn n a && noccurn n b
| tFst t => noccurn n t
| tSnd t => noccurn n t
| tId A t u => noccurn n A && noccurn n t && noccurn n u
| tRefl A t => noccurn n A && noccurn n t
| tIdElim A x P hr y t => noccurn n A && noccurn n x && noccurn (S (S n)) P && noccurn n hr && noccurn n y && noccurn n t
| tBox A => noccurn n A
| tReturn A t => noccurn n A && noccurn n t
| tBoxElim A P h t => noccurn n A && noccurn (S n) P && noccurn n h && noccurn n t
| tAcc _ A R x => noccurn n A && noccurn n R && noccurn n x
| tAccIntro _ A R x f => noccurn n A && noccurn n R && noccurn n x && noccurn n f
| tAccElim _ _ A R P F x p => noccurn n A && noccurn n R && noccurn (S n) P && noccurn n F && noccurn n x && noccurn n p
end.

Lemma noccurn_ren_id : forall n t ρ, (forall m, m <> n -> ρ m = m) -> noccurn n t -> t⟨ρ⟩ = t.
Proof.
assert (Hup : forall n ρ, (forall m, m <> n -> ρ m = m) -> (forall m : nat, m <> S n -> upRen_term_term ρ m = m)).
{ intros n ρ Hρ m Hm.
  destruct m as [|m]; compute; [reflexivity|f_equal; apply Hρ; Lia.lia]. }
intros n t; revert n; induction t; cbn in *; intros.
all: repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end.
all: repeat match goal with H : _ |- _ => erewrite H end; eauto.
intros ?%PeanoNat.Nat.eqb_eq; rewrite H1 in H0; cbn in *; eauto.
Qed.

Lemma noccurn_subst_id : forall n t σ, (forall m, m <> n -> σ m = tRel m) -> noccurn n t -> t[σ] = t.
Proof.
assert (Hup : forall n σ, (forall m, m <> n -> σ m = tRel m) -> (forall m : nat, m <> S n -> up_term_term σ m = tRel m)).
{ intros n σ Hσ m Hm.
  destruct m as [|m]; [reflexivity|].
  cbn; unfold funcomp; rewrite Hσ by Lia.lia.
  reflexivity. }
intros n t; revert n; induction t; cbn in *; intros.
all: repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end.
all: repeat match goal with H : _ |- _ => erewrite H end; eauto.
intros ?%PeanoNat.Nat.eqb_eq; rewrite H1 in H0; cbn in *; eauto.
Qed.

Lemma noccur_ren : forall n t ρ, ren_inj ρ -> noccurn n t = noccurn (ρ n) t⟨ρ⟩.
Proof.
intros n t; revert n; induction t; cbn in *; intros k ρ Hρ.
all: repeat match goal with |- _ && _ = _ && _ => f_equal end.
all: try replace (S (S (ρ k))) with (upRen_term_term (upRen_term_term ρ) (S (S k))) by reflexivity.
all: try replace (S (ρ k)) with (upRen_term_term ρ (S k)) by reflexivity.
all: eauto using upRen_term_term_inj.
+ f_equal; apply Bool.eq_true_iff_eq; split.
  - intros ?%PeanoNat.Nat.eqb_eq; subst; apply PeanoNat.Nat.eqb_eq; eauto.
  - intros ?%PeanoNat.Nat.eqb_eq%Hρ%PeanoNat.Nat.eqb_eq; eauto.
Qed.

Lemma noccurn_ren_rev : forall n t ρ, ρ n = n -> noccurn (ρ n) t⟨ρ⟩ -> noccurn n t.
Proof.
intros n t; revert n; induction t; cbn in *; intros k ρ Hρ Ht.
all: repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end.
all: repeat (apply andb_true_intro; split); unfold is_true in *.
all: try match goal with
| |- true = true => reflexivity
| H : forall (n : nat) (ρ : nat -> nat), _ |- noccurn (S (S ?k)) _ = true => eapply (H (S (S k)) (upRen_term_term (upRen_term_term ρ))); [|tea]; compute; congruence
| H : forall (n : nat) (ρ : nat -> nat), _ |- noccurn (S ?k) _ = true => eapply (H (S k) (upRen_term_term ρ)); [|tea]; compute; congruence
| H : forall (n : nat) (ρ : nat -> nat), _ |- noccurn ?k _ = true => eapply (H k ρ); [|tea]; compute; congruence
end.
+ eapply contraNN; [|tea].
  intros ?%PeanoNat.Nat.eqb_eq; subst; now apply PeanoNat.Nat.eqb_eq.
Qed.

Lemma noccurn_ren_ignore : forall n t ρ,
  (forall m, ρ m <> n) -> noccurn n t⟨ρ⟩ = true.
Proof.
assert (Hup : forall n ρ, (forall m, ρ m <> n) -> (forall m : nat, upRen_term_term ρ m <> S n)).
{ intros n ρ Hρ []; compute; [Lia.lia|].
  intros [=]; now eelim Hρ. }
intros n t; revert n; induction t; cbn in *; intros k ρ Hρ.
all: repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end.
all: repeat (apply andb_true_intro; split); f_equal; eauto.
apply negbT; apply PeanoNat.Nat.eqb_neq, Hρ.
Qed.

Lemma noccurn_shift_ignore : forall t, noccurn 0 t⟨↑⟩ = true.
Proof.
intros; apply noccurn_ren_ignore.
intros; compute; Lia.lia.
Qed.

Definition get_eta_fun (s : sort) t := match s, t with
| set, tApp t (tRel 0) set | prop, tApp t (tRel 0) prop =>
  if noccurn 0 t then Some t[U..] else None
| _, _ => None
end.

Definition get_eta_pair a b := match a with
| tFst a =>
  match b with
  | tSnd b => if term_beq a b then Some a else None
  | _ => None
  end
| _ => None
end.

Fixpoint erase (t : term) := match t with
| tRel _ | tSort _ | tNat | tZero | tEmpty _ => t
| tProd A s B => tProd (erase A) s (erase B)
| tSig A B => tSig (erase A) (erase B)
| tLambda A s t =>
  let t := erase t in
  match get_eta_fun s t with
  | None => tLambda U s t
  | Some n => n
  end
| tApp t u s => tApp (erase t) (erase u) s
| tSucc t => tSucc (erase t)
| tNatElim s P hz hs t => tNatElim s (erase P) (erase hz) (erase hs) (erase t)
| tEmptyElim s P t => tEmptyElim s (erase P) (erase t)
| tPair A B a b =>
  let a := erase a in
  let b := erase b in
  match get_eta_pair a b with
  | None => tPair U U a b
  | Some n => n
  end
| tFst t => tFst (erase t)
| tSnd t => tSnd (erase t)
| tId A t u => tId (erase A) (erase t) (erase u)
| tRefl A t => tRefl (erase A) (erase t)
| tIdElim A x P hr y t => tIdElim (erase A) (erase x) (erase P) (erase hr) (erase y) (erase t)
| tBox A => tBox (erase A)
| tReturn A t => tReturn (erase A) (erase t)
| tBoxElim A P h t => tBoxElim (erase A) (erase P) (erase h) (erase t)
| tAcc sA A R x => tAcc sA (erase A) (erase R) (erase x)
| tAccIntro sA A R x f => tAccIntro sA U U U (erase f)
| tAccElim sA s A R P F x p => tAccElim sA s U U (erase P) (erase F) (erase x) (erase p)
end.

Definition eqnf t u := erase t = erase u.

Inductive eta_fun_spec s : term -> option term -> Set :=
| eta_fun_none : forall t, get_eta_fun s t = None -> eta_fun_spec s t None
| eta_fun_some : forall t, eta_fun_spec s (tApp t⟨↑⟩ (tRel 0) s) (Some t).

Inductive eta_pair_spec : term -> term -> option term -> Set :=
| eta_pair_none : forall t u, get_eta_pair t u = None -> eta_pair_spec t u None
| eta_pair_some : forall t, eta_pair_spec (tFst t) (tSnd t) (Some t).

Lemma noccurn_unshift : forall t, noccurn 0 t = true -> t = (t[U..])⟨↑⟩.
Proof.
intros t Ht; asimpl; symmetry; eapply noccurn_subst_id; [|exact Ht].
intros [|] ?; [Lia.lia|reflexivity].
Qed.

Lemma eta_fun_intro : forall s t, eta_fun_spec s t (get_eta_fun s t).
Proof.
intros s t.
remember (get_eta_fun s t) as o eqn:Ho; symmetry in Ho; rewrite <- Ho.
destruct s, t; cbn; try now apply eta_fun_none.
all: destruct t2; cbn; try now apply eta_fun_none.
all: destruct n; cbn; try now apply eta_fun_none.
all: destruct s; cbn; try now apply eta_fun_none.
all: remember (noccurn 0 t1) as b eqn:Hb; destruct b; [|apply eta_fun_none; cbn; now rewrite <- Hb].
all: set (t' := t1[U..]); rewrite (noccurn_unshift t1); [|now symmetry].
+ apply (eta_fun_some set).
+ apply (eta_fun_some prop).
Qed.

Lemma get_eta_fun_eta : forall s t, get_eta_fun s (tApp t⟨↑⟩ (tRel 0) s) = Some t.
Proof.
intros [] t; cbn; rewrite noccurn_shift_ignore; f_equal; now asimpl.
Qed.

Lemma eta_pair_intro : forall t u, eta_pair_spec t u (get_eta_pair t u).
Proof.
intros t u.
remember (get_eta_pair t u) as o eqn:Ho; symmetry in Ho; rewrite <- Ho.
destruct t; cbn; try now apply eta_pair_none.
destruct u; cbn; try now apply eta_pair_none.
edestruct (term_beq_spec t u).
+ subst; now constructor.
+ constructor; cbn in *.
  edestruct (term_beq_spec t u); congruence.
Qed.

Lemma get_eta_fun_ren_None : forall s t ρ,
   get_eta_fun s t = None -> get_eta_fun s t⟨upRen_term_term ρ⟩ = None.
Proof.
assert (Hn : forall t ρ, noccurn 0 t = false -> noccurn 0 t⟨upRen_term_term ρ⟩ = false).
{ intros t ρ Hb; eapply contraFF; [|exact Hb].
  apply (noccurn_ren_rev 0 t (upRen_term_term ρ)); reflexivity. }
intros [] [] ρ H; cbn in *; try reflexivity.
all: destruct t0; cbn in *; try reflexivity.
all: destruct n; cbn; [|reflexivity].
all: match goal with s : sort |- _ => destruct s end; try reflexivity.
all: destruct (noccurn 0 t) eqn:Hb; [discriminate H|]; now rewrite Hn.
Qed.

Lemma get_eta_pair_ren_None : forall t u ρ, ren_inj ρ ->
   get_eta_pair t u = None -> get_eta_pair t⟨ρ⟩ u⟨ρ⟩ = None.
Proof.
intros [] [] ρ **; cbn in *; try reflexivity.
remember (term_beq t t0) as b eqn:Hb; symmetry in Hb; destruct b.
+ exfalso; congruence.
+ enough (Hrw : term_beq t⟨ρ⟩ t0⟨ρ⟩ = false) by now rewrite Hrw.
  revert Hb; apply contraFF.
  intros ?%term_beq_eq%ren_inj_inv; tea.
  now apply term_eq_beq.
Qed.

Lemma shift_upRen_gen : forall t ρ, t⟨ρ⟩⟨↑⟩ = t⟨↑⟩⟨upRen_term_term ρ⟩.
Proof.
intros; now asimpl.
Qed.

Lemma erase_ren : forall t ρ, ren_inj ρ -> (erase t)⟨ρ⟩ = erase t⟨ρ⟩.
Proof.
induction t; intros ρ Hρ; cbn.
all: repeat match goal with H : forall (ρ : nat -> nat), _ |- _ => rewrite H end; eauto using upRen_term_term_inj.
+ remember (erase t2) as u.
  destruct (eta_fun_intro s u); cbn.
  - rewrite <- IHt2; [|now apply upRen_term_term_inj].
    now rewrite (get_eta_fun_ren_None _ _ ρ e).
  - rewrite <- IHt2; [|now apply upRen_term_term_inj]; cbn.
    rewrite <- shift_upRen_gen.
    change (tRel (upRen_term_term ρ 0)) with (tRel 0).
    now rewrite get_eta_fun_eta.
+ remember (erase t3) as u; remember (erase t4) as v.
  destruct (eta_pair_intro u v); cbn.
  - eapply get_eta_pair_ren_None in e; [|tea].
    rewrite <- IHt3, <- IHt4, e; now tea.
  - rewrite <- IHt3, <- IHt4; tea; cbn.
    now rewrite term_eq_beq.
Qed.

(** Equality up to erasure is stable by renaming *)

Lemma eqnf_ren : forall t u ρ, ren_inj ρ -> eqnf t u -> eqnf t⟨ρ⟩ u⟨ρ⟩.
Proof.
unfold eqnf; intros t u ρ Hρ H.
rewrite <- !erase_ren; tea; now rewrite H.
Qed.

Lemma eqnf_ren_rev : forall t u ρ, ren_inj ρ -> eqnf t⟨ρ⟩ u⟨ρ⟩ -> eqnf t u.
Proof.
intros t u ρ H He; unfold eqnf in *.
eapply ren_inj_inv; [tea|].
repeat rewrite erase_ren; tea.
Qed.
