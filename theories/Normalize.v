(* Computation of deep normal forms, by recursion on the accessibility of deep reduction. *)
From LogRel Require Import Utils Syntax.All.

Notation dec A := (A + (A -> False))%type.
Lemma dec_no {A} : dec A -> dec (A -> False). Proof. intros [a|a]; [right; auto|now left]. Defined.

(** * Normal forms and weak-head neutral terms are decidable *)
(* one premise after the other: those which are necessary are assumed, the others are dropped *)
Ltac no := let K := fresh in intros K; inversion K; subst; first [contradiction|match goal with H : dne _ |- _ => solve [inversion H; subst; contradiction] end].
Ltac all_of := repeat match goal with H : (_ + _)%type |- _ => first [destruct H as [H|H]; [|solve [right; no]]|clear H] end; solve [left; constructor; assumption|right; no].
Lemma dnf_dne_dec t : dec (dnf t) * dec (dne t).
Proof.
assert (Hne : forall t, (dnf t -> dne t) -> dec (dne t) -> dec (dnf t) * dec (dne t)) by (intros u Hu [D|D]; split; [left; now constructor|now left|right; auto|now right]).
Local Ltac nn := right; let K := fresh in intros K; solve [inversion K].
Local Ltac ne H := apply H; [let K := fresh in intros K; inversion K; subst; assumption|].
induction t; repeat match goal with H : (_ * _)%type |- _ => destruct H end; try (match goal with s : sort |- _ => destruct s end).
all: try (split; [|nn]).
all: try solve [left; constructor|split; left; repeat constructor|all_of].
all: ne Hne; try all_of.
pose proof (dec_no (eqnf_dec t2 t5)); all_of.
Defined.
Definition dnf_dec t : dec (dnf t) := Datatypes.fst (dnf_dne_dec t).
Definition dne_dec t : dec (dne t) := Datatypes.snd (dnf_dne_dec t).
Lemma whne_dec t : dec (whne t).
Proof.
induction t; try (match goal with s : sort |- _ => destruct s end).
all: try solve [left; constructor|right; let K := fresh in intros K; solve [inversion K]|all_of].
pose proof (dec_no (eqnf_dec t2 t5)); pose proof (dnf_dec t2); pose proof (dnf_dec t5); all_of.
Defined.

(** * One step of reduction, or none *)
Notation can d t := {u & @OneRedAlg d t u}.
Lemma hd_lam s t : dec {A & {b & t = tLambda A s b}}.
Proof. destruct t; try (right; intros (?&?&e); discriminate e); destruct (sort_EqDec s s0) as [->|n]; [left; eauto|right; intros (?&?&e); congruence]. Defined.
Lemma hd_zero t : dec (t = tZero). Proof. destruct t; try (right; discriminate); now left. Defined.
Lemma hd_succ t : dec {n & t = tSucc n}. Proof. destruct t; try (right; intros (?&e); discriminate e); left; eauto. Defined.
Lemma hd_pair t : dec {A & {B & {a & {b & t = tPair A B a b}}}}. Proof. destruct t; try (right; intros (?&?&?&?&e); discriminate e); left; eauto 6. Defined.
Lemma hd_ret t : dec {A & {a & t = tReturn A a}}. Proof. destruct t; try (right; intros (?&?&e); discriminate e); left; eauto. Defined.
Lemma step t : forall d, dec (can d t).
Proof.
Local Ltac ny := let u := fresh "u" in let K := fresh in intros [u K]; inversion K; subst;
  first [contradiction|discriminate|match goal with H : _ -> False |- _ => solve [apply H; repeat eexists; eassumption|apply H; repeat eexists] end].
Local Ltac yy := eexists; solve [econstructor; first [eassumption|reflexivity]].
Local Ltac cl := try solve [left; yy]; try solve [right; ny].
(* the analyses follow the order of evaluation; each one closes its branches if it can *)
Local Ltac st T := let H := fresh "H" in destruct T as [H|H]; [try match type of H with can _ _ => destruct H as [? H] end|]; cl.
Local Ltac hn t I := st (I false); st (whne_dec t); st (I true); st (dne_dec t).
induction t; intros d; cl.
all: try (match goal with s : sort |- _ => destruct s end); destruct d; cl.
all: lazymatch goal with
| |- context [@OneRedAlg _ (tSucc _)] => st (IHt true)
| |- context [@OneRedAlg _ (tBox _)] => st (IHt true)
| |- context [@OneRedAlg _ (tLambda _ _ _)] => st (IHt2 true)
| |- context [@OneRedAlg _ (tReturn _ _)] => st (IHt1 true)
| |- context [@OneRedAlg _ (tEmptyElim prop _ _)] => st (IHt1 true)
| |- context [@OneRedAlg _ (tProd _ _ _)] => st (IHt1 true); st (dnf_dec t1); st (IHt2 true)
| |- context [@OneRedAlg _ (tSig _ _)] => st (IHt1 true); st (dnf_dec t1); st (IHt2 true)
| |- context [@OneRedAlg _ (tRefl _ _)] => st (IHt1 true); st (dnf_dec t1); st (IHt2 true)
| |- context [@OneRedAlg _ (tPair _ _ _ _)] => st (IHt3 true); st (dnf_dec t3); st (IHt4 true)
| _ => idtac end.
1, 2: destruct (hd_lam set t1) as [(?&?&->)|?]; cl; hn t1 IHt1; st (IHt2 true).
1, 2: destruct (hd_lam prop t1) as [(?&?&->)|?]; cl; hn t1 IHt1.
1-4: destruct (hd_zero t4) as [->|?]; cl; destruct (hd_succ t4) as [(?&->)|?]; cl; hn t4 IHt4; st (IHt1 true); st (dnf_dec t1); st (IHt2 true); st (dnf_dec t2); st (IHt3 true).
1, 2: hn t2 IHt2; st (IHt1 true).
1-4: destruct (hd_pair t) as [(?&?&?&?&->)|?]; cl; hn t IHt.
- st (IHt1 true); st (dnf_dec t1); st (IHt2 true); st (dnf_dec t2); st (IHt3 true).
- st (IHt2 true); st (dnf_dec t2); st (IHt5 true); st (dnf_dec t5); st (eqnf_dec t2 t5); st (IHt1 true); st (dnf_dec t1); st (IHt3 true); st (dnf_dec t3); st (IHt4 true).
- st (IHt2 true); st (dnf_dec t2); st (IHt5 true); st (dnf_dec t5); st (eqnf_dec t2 t5).
- destruct (hd_ret t4) as [(?&?&->)|?]; cl; hn t4 IHt4; st (IHt1 true); st (dnf_dec t1); st (IHt2 true); st (dnf_dec t2); st (IHt3 true).
- destruct (hd_ret t4) as [(?&?&->)|?]; cl; hn t4 IHt4.
Defined.

(** * Normalization *)
Definition red1 u t : Prop := inhabited (@OneRedAlg true t u).
(* as reduction is deterministic, a term with a normal form is accessible *)
Lemma nf_acc t v : isNf t v -> Acc red1 t.
Proof.
intros [R D]; induction R as [t|t t' u R1 R IH]; constructor; intros w [K]; [destruct (dnf_nored _ _ D K)|].
rewrite (dred_det K R1); exact (IH D).
Qed.
(* all steps, until there is none *)
Fixpoint iter t (a : Acc red1 t) : { v & (@RedClosureAlg true t v * (can true v -> False))%type } :=
  match step t true with
  | inl (Specif.existT _ u R) => let (v, H) := iter u (Acc_inv a (inhabits R : red1 u t)) in Specif.existT _ v (Datatypes.pair (redSuccAlg R (Datatypes.fst H)) (Datatypes.snd H))
  | inr N => Specif.existT _ t (Datatypes.pair redIdAlg N)
  end.
(* normal forms can be computed from their mere existence *)
Definition nf_of t : (exists v, inhabited (isNf t v)) -> { v & isNf t v }.
Proof.
intros H; assert (a : Acc red1 t) by (destruct H as [v [H]]; exact (nf_acc _ _ H)); destruct (iter t a) as [v (R&N)]; exists v; split; [exact R|].
destruct (dnf_dec v) as [D|D]; [exact D|exfalso]; destruct H as [w [[R' D']]]; pose proof (dred_red_det _ _ _ D' R' R) as K; inversion K; subst; [contradiction|apply N; eexists; eassumption].
Defined.
