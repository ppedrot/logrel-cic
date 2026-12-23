(** * LogRel.Syntax.Closed: closed terms. *)
From Coq Require Import ssrbool Lia.
From LogRel.AutoSubst Require Import core unscoped Ast Extra.
From LogRel Require Import Utils BasicAst.

(** [is_closedn n t] holds when all the free variables of [t] are smaller than [n]. *)

Fixpoint is_closedn (n : nat) (t : term) {struct t} :=
match t with
| tRel m => PeanoNat.Nat.ltb m n
| tSort _ => true
| tProd A _ B => andb (is_closedn n A) (is_closedn (S n) B)
| tLambda A _ t => andb (is_closedn n A) (is_closedn (S n) t)
| tApp t u _ => andb (is_closedn n t) (is_closedn n u)
| tNat => true
| tZero => true
| tSucc t => is_closedn n t
| tNatElim s P hz hs t =>
  andb (is_closedn (S n) P)
    (andb (is_closedn n hz) (andb (is_closedn n hs) (is_closedn n t)))
| tEmpty _ => true
| tEmptyElim _ P t => andb (is_closedn (S n) P) (is_closedn n t)
| tSig A B => andb (is_closedn n A) (is_closedn (S n) B)
| tPair A B a b =>
  andb (is_closedn n A)
    (andb (is_closedn (S n) B) (andb (is_closedn n a) (is_closedn n b)))
| tFst t => is_closedn n t
| tSnd t => is_closedn n t
| tId A t u => andb (is_closedn n A) (andb (is_closedn n t) (is_closedn n u))
| tRefl A t => andb (is_closedn n A) (is_closedn n t)
| tIdElim A x P hr y e =>
  andb (is_closedn n A)
  (andb (is_closedn n x)
  (andb (is_closedn (S (S n)) P)
    (andb (is_closedn n hr) (andb (is_closedn n y) (is_closedn n e)))))
| tBox A => is_closedn n A
| tReturn A t => andb (is_closedn n A) (is_closedn n t)
| tBoxElim A P h t =>
  andb (is_closedn n A)
    (andb (is_closedn (S n) P) (andb (is_closedn n h) (is_closedn n t)))
| tAcc _ A R x => andb (is_closedn n A) (andb (is_closedn n R) (is_closedn n x))
| tAccIntro _ A R x f => andb (is_closedn n A) (andb (is_closedn n R) (andb (is_closedn n x) (is_closedn n f)))
| tAccElim _ _ A R P F x p =>
  andb (is_closedn n A) (andb (is_closedn n R) (andb (is_closedn (S (S n)) P)
    (andb (is_closedn n F) (andb (is_closedn n x) (is_closedn n p)))))
end.

Definition closedn n (t : term) := is_true (is_closedn n t).
Definition closed0 (t : term) := is_true (is_closedn 0 t).

#[local] Ltac split_andb :=
  repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end;
  repeat (apply andb_true_intro; split).

Lemma closedn_ren ρ n n' (t : term) : (forall m, m < n -> ρ m < n') -> closedn n t -> closedn n' t⟨ρ⟩.
Proof.
assert (Hup : forall ρ n n', (forall m, m < n -> ρ m < n') -> (forall m, m < S n -> upRen_term_term ρ m < S n')).
{ clear; intros ρ n n' Hρ [|m] ?; cbn; unfold funcomp, shift; [lia|].
  enough (ρ m < n') by lia; apply Hρ; lia. }
unfold closedn, is_true; revert ρ n n'; induction t; intros ρ k k' Hρ Ht; simpl in *; eauto.
all: split_andb; eauto.
now apply PeanoNat.Nat.ltb_lt, Hρ, PeanoNat.Nat.ltb_lt.
Qed.

Lemma closed0_ren ρ (t : term) : closed0 t -> closed0 t⟨ρ⟩.
Proof.
intros; eapply closedn_ren; [|eassumption].
intros; lia.
Qed.

Lemma closedn_shift : forall n t, closedn n t -> closedn (S n) t⟨↑⟩.
Proof.
intros; eapply closedn_ren; [|tea].
intros [] ?; compute; lia.
Qed.

Lemma closedn_subst σ n n' (t : term) : (forall m, m < n -> closedn n' (σ m)) -> closedn n t -> closedn n' t[σ].
Proof.
assert (Hup : forall σ n n', (forall m, m < n -> closedn n' (σ m)) -> (forall m, m < S n -> closedn (S n') (up_term_term σ m))).
{ clear; intros σ n n' Hσ [|m] ?; cbn; [reflexivity|]; unfold funcomp.
  apply closedn_shift, Hσ; lia. }
unfold closedn, is_true in *; revert σ n n'; induction t; intros σ k k' Hσ Ht; simpl in *; eauto.
all: split_andb; eauto.
now apply Hσ, PeanoNat.Nat.ltb_lt.
Qed.

Lemma closedn_beta : forall t u n, closedn (S n) t -> closedn n u -> closedn n t[u..].
Proof.
intros; eapply closedn_subst; [|tea].
intros [|m] ?; cbn; [tea|].
change (PeanoNat.Nat.ltb m n = true); apply PeanoNat.Nat.ltb_lt; lia.
Qed.

Lemma closedn_beta2 : forall t u v n, closedn (S (S n)) t -> closedn n u -> closedn n v -> closedn n t[u .: v..].
Proof.
intros; eapply closedn_subst; [|tea].
intros [|[|m]] ?; cbn; [tea|tea|].
change (PeanoNat.Nat.ltb m n = true); apply PeanoNat.Nat.ltb_lt; lia.
Qed.

Lemma closed0_subst σ (t : term) : closed0 t -> closed0 t[σ].
Proof.
apply closedn_subst; intros; lia.
Qed.
