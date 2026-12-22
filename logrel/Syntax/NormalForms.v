(** * LogRel.Syntax.NormalForms: definition of normal and neutral forms, and properties. *)
From Stdlib Require Import ssrbool.
From Equations Require Import Equations. (* for depelim *)
From LogRel Require Import AutoSubst.Extra Utils.
From LogRel.Syntax Require Import BasicAst Context Closed.

(** Deep normal forms *)

(** Only the abstractions whose domain has the right sort can be applied *)
Definition isLambda (s : sort) (t : term) := match t with
| tLambda _ s' _ => match s, s' with set, set | prop, prop => true | _, _ => false end
| _ => false
end.

Definition isNatConstructor (t : term) := match t with
| tZero | tSucc _ => true
| _ => false
end.

Definition isPairConstructor (t : term) := match t with
| tPair _ _ _ _ => true
| _ => false
end.

Definition isEmptyConstructor (t : term) := false.

Definition isIdConstructor (t : term) := match t with
| tRefl _ _ => true
| _ => false
end.

Definition isBoxConstructor (t : term) := match t with
| tReturn _ _ => true
| _ => false
end.

Definition isAccConstructor (t : term) := match t with
| tAccIntro _ _ _ _ _ => true
| _ => false
end.

Unset Elimination Schemes.

Inductive dnf : term -> Set :=
  | dnf_tSort {s} : dnf (tSort s)
  | dnf_tProd {s A B} : dnf A -> dnf B -> dnf (tProd A s B)
  | dnf_tLambda {s A t} : dnf t -> dnf (tLambda A s t)
  | dnf_tNat : dnf tNat
  | dnf_tZero : dnf tZero
  | dnf_tSucc {n} : dnf n -> dnf (tSucc n)
  | dnf_tEmpty {s} : dnf (tEmpty s)
  | dnf_tSig {A B} : dnf A -> dnf B -> dnf (tSig A B)
  | dnf_tPair {A B a b} : dnf a -> dnf b -> dnf (tPair A B a b)
  | dnf_tId {A x y} : dnf A -> dnf x -> dnf y -> dnf (tId A x y)
  | dnf_tRefl {A x} : dnf A -> dnf x -> dnf (tRefl A x)
  | dnf_tBox {A} : dnf A -> dnf (tBox A)
  | dnf_tReturn {A t} : dnf A -> dnf t -> dnf (tReturn A t)
  | dnf_tAcc {sA A R x} : dnf A -> dnf R -> dnf x -> dnf (tAcc sA A R x)
  | dnf_tAccIntro {sA A R x f} : dnf f -> dnf (tAccIntro sA A R x f)
  | dnf_dne {n} : dne n -> dnf n
with dne : term -> Set :=
  | dne_tRel {v} : dne (tRel v)
  | dne_tApp {s n t} : dne n -> dnf t -> dne (tApp n t s)
  | dne_tNatElim {s P hz hs n} : dnf P -> dnf hz -> dnf hs -> dne n -> dne (tNatElim s P hz hs n)
  | dne_tEmptyElim {s P n} : dnf P -> dne n -> dne (tEmptyElim s P n)
  | dne_tFst {n} : dne n -> dne (tFst n)
  | dne_tSnd {n} : dne n -> dne (tSnd n)
  | dne_tIdElim {A x P hr y e} : dnf A -> dnf x -> dnf P -> dnf hr -> dnf y -> dne e -> dne (tIdElim A x P hr y e)
  | dne_tBoxElim {A P h t} : dnf A -> dnf P -> dnf h -> dne t -> dne (tBoxElim A P h t)
  | dne_tAccElim {sA s A R P F x p} : dnf P -> dnf F -> dnf x -> dne p -> dne (tAccElim sA s A R P F x p)

.

Set Elimination Schemes.

Scheme
  Induction for dnf Sort Type with
  Induction for dne Sort Type.

Definition dnf_dne_rect P Q p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 :=
  pair
    (dnf_rect P Q p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25)
    (dne_rect P Q p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25).

(** ** Weak-head normal forms and neutrals. *)

Inductive whnf : term -> Type :=
  | whnf_tSort {s} : whnf (tSort s)
  | whnf_tProd {s A B} : whnf (tProd A s B)
  | whnf_tLambda {s A t} : whnf (tLambda A s t)
  | whnf_tNat : whnf tNat
  | whnf_tZero : whnf tZero
  | whnf_tSucc {n} : whnf (tSucc n)
  | whnf_tEmpty {s} : whnf (tEmpty s)
  | whnf_tSig {A B} : whnf (tSig A B)
  | whnf_tPair {A B a b} : whnf (tPair A B a b)
  | whnf_tId {A x y} : whnf (tId A x y)
  | whnf_tRefl {A x} : whnf (tRefl A x)
  | whnf_tBox {A} : whnf (tBox A)
  | whnf_tReturn {A t} : whnf (tReturn A t)
  | whnf_tAcc {sA A R x} : whnf (tAcc sA A R x)
  | whnf_tAccIntro {sA A R x f} : whnf (tAccIntro sA A R x f)
  | whnf_whne {n} : whne n -> whnf n
with whne : term -> Type :=
  | whne_tRel {v} : whne (tRel v)
  | whne_tApp {s n t} : whne n -> whne (tApp n t s)
  | whne_tNatElim {s P hz hs n} : whne n -> whne (tNatElim s P hz hs n)
  | whne_tEmptyElim {s P e} : whne e -> whne (tEmptyElim s P e)
  | whne_tFst {p} : whne p -> whne (tFst p)
  | whne_tSnd {p} : whne p -> whne (tSnd p)
  | whne_tIdElim {A x P hr y e} : whne e -> whne (tIdElim A x P hr y e)
  | whne_tBoxElim {A P h t} : whne t -> whne (tBoxElim A P h t)
  | whne_tAccElim {sA s A R P F x p} : whne p -> whne (tAccElim sA s A R P F x p)

.

#[global] Hint Constructors whne whnf : gen_typing.

Equations Derive Signature for whne.

Ltac inv_whne :=
  repeat lazymatch goal with
    | H : whne _ |- _ =>
    try solve [inversion H] ; block H
  end; unblock.

Lemma dnf_dne_whnf_whne : (forall v, dnf v -> whnf v) × (forall n, dne n -> whne n).
Proof.
apply dnf_dne_rect; intros; now constructor.
Qed.

Lemma dnf_whnf : forall v, dnf v -> whnf v.
Proof.
intros; now apply dnf_dne_whnf_whne.
Qed.

Lemma dne_whne : forall v, dne v -> whne v.
Proof.
intros; now apply dnf_dne_whnf_whne.
Qed.

Lemma dne_dnf_whne : forall v, dnf v -> whne v -> dne v.
Proof.
intros v [] H; inversion H; subst; tea.
Qed.

Lemma neSort s : whne (tSort s) -> False.
Proof.
  inversion 1.
Qed.

Lemma nePi s A B : whne (tProd A s B) -> False.
Proof.
  inversion 1.
Qed.

Lemma neLambda s A t : whne (tLambda A s t) -> False.
Proof.
  inversion 1.
Qed.

#[global] Hint Resolve neSort nePi neLambda : gen_typing.

(** There are no closed neutral terms. *)
Lemma closed0_whne : forall t, closed0 t -> whne t -> False.
Proof.
unfold closed0; intros t Hc Ht; induction Ht; cbn in *; [discriminate Hc|..].
all: repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end; eauto.
Qed.

Section RenDnf.

Lemma dnf_dne_ren : (forall t, dnf t -> forall ρ, ren_inj ρ -> dnf t⟨ρ⟩) × (forall t, dne t -> forall ρ, ren_inj ρ -> dne t⟨ρ⟩).
Proof.
apply dnf_dne_rect; cbn; intros; now (econstructor; eauto using upRen_term_term_inj).
Qed.

Local Ltac inv_dne := try match goal with H : dne _ |- _ => inversion H; subst end.

Lemma dnf_dne_ren_rev : forall t ρ, (dnf t⟨ρ⟩ -> dnf t) × (whne t⟨ρ⟩ -> whne t).
Proof.
induction t; intros ρ; split; cbn in *; intros; inv_whne.
all: repeat match goal with H : forall ρ, (_ × _) |- _ =>
  pose proof (fun ρ => fst (H ρ));
  pose proof (fun ρ => snd (H ρ));
  clear H
end.
all: repeat match goal with H : dnf ?t |- _ => is_var t; inversion H; subst; clear H end.
all: try now (constructor; match goal with H : whne _ |- _ => inversion H end; subst).
all: try now (match goal with H : dnf ?t |- _ => inversion H; subst; clear H end; inv_dne; constructor).
all: try now (
  match goal with H : dnf ?t |- _ => inversion H; subst; clear H end;
  match goal with H : dne ?t |- _ => inversion H; subst; clear H end;
  do 2 constructor; eauto; apply dne_dnf_whne; eauto using dnf_dne, dne_whne).
Qed.

Lemma dnf_ren_rev : forall t ρ, dnf t⟨ρ⟩ -> dnf t.
Proof.
intros; now eapply dnf_dne_ren_rev.
Qed.

Lemma dne_ren_rev : forall t ρ, dne t⟨ρ⟩ -> dne t.
Proof.
intros.
eapply dne_dnf_whne.
+ eapply dnf_dne_ren_rev; now constructor.
+ apply dnf_dne_whnf_whne in H.
  now apply dnf_dne_ren_rev in H.
Qed.

Lemma whne_ren_rev : forall t ρ, whne t⟨ρ⟩ -> whne t.
Proof.
intros; now eapply dnf_dne_ren_rev.
Qed.

Lemma dne_ren ρ (t : term) : ren_inj ρ -> dne t -> dne t⟨ρ⟩.
Proof.
intros; now apply dnf_dne_ren.
Qed.

Lemma dnf_ren ρ (t : term) : ren_inj ρ -> dnf t -> dnf t⟨ρ⟩.
Proof.
intros; now apply dnf_dne_ren.
Qed.

End RenDnf.

(** ** Restricted classes of normal forms *)

Inductive is_eta_expanded : term -> Type :=
| is_eta_expanded_intro :
  forall s f, is_eta_expanded (tApp f⟨↑⟩ (tRel 0) s).

Inductive isType : term -> Type :=
  | UnivType {s} : isType (tSort s)
  | ProdType {s  A B} : isType (tProd A s B)
  | NatType : isType tNat
  | EmptyType {s} : isType (tEmpty s)
  | SigType {A B} : isType (tSig A B)
  | IdType {A x y} : isType (tId A x y)
  | BoxType {A} : isType (tBox A)
  | AccType {sA A R x} : isType (tAcc sA A R x)
  | NeType {A}  : whne A -> isType A.

Derive Signature for isType.

Inductive isPosType : term -> Type :=
  | UnivPos {s} : isPosType (tSort s)
  | NatPos : isPosType tNat
  | EmptyPos {s} : isPosType (tEmpty s)
  | IdPos {A x y} : isPosType (tId A x y)
  | BoxPos {A} : isPosType (tBox A)
  | AccPos {sA A R x} : isPosType (tAcc sA A R x)
  | NePos {A}  : whne A -> isPosType A.

Inductive isFun : term -> Type :=
  | LamFun {s A t} : isFun (tLambda A s t)
  | NeFun  {f} : whne f -> isFun f.

Inductive isNat : term -> Type :=
  | ZeroNat : isNat tZero
  | SuccNat {t} : isNat (tSucc t)
  | NeNat {n} : whne n -> isNat n.

Inductive isPair : term -> Type :=
  | PairPair {A B a b} : isPair (tPair A B a b)
  | NePair {p} : whne p -> isPair p.

Inductive isId : term -> Type :=
  | ReflId {A a} : isId (tRefl A a)
  | NeId {n} : whne n -> isId n.

Definition isPosType_isType t (i : isPosType t) : isType t.
Proof. destruct i; now constructor. Defined.

Coercion isPosType_isType : isPosType >-> isType.

Definition isType_whnf t (i : isType t) : whnf t.
Proof. destruct i; now constructor. Defined.

Coercion isType_whnf : isType >-> whnf.

Definition isFun_whnf t (i : isFun t) : whnf t.
Proof. destruct i; now constructor. Defined.

Coercion isFun_whnf : isFun >-> whnf.

Definition isPair_whnf t (i : isPair t) : whnf t.
Proof. destruct i; now constructor. Defined.

Coercion isPair_whnf : isPair >-> whnf.

Definition isNat_whnf t (i : isNat t) : whnf t :=
  match i with
  | ZeroNat => whnf_tZero
  | SuccNat => whnf_tSucc
  | NeNat n => whnf_whne n
  end.

Definition isId_whnf t (i : isId t) : whnf t :=
  match i with
  | ReflId => whnf_tRefl
  | NeId n => whnf_whne n
  end.

#[global] Hint Resolve isPosType_isType isType_whnf isFun_whnf isNat_whnf isPair_whnf isId_whnf : gen_typing.
#[global] Hint Constructors isPosType isType isFun isNat isId : gen_typing.

Equations Derive Signature for isNat.

Lemma isNat_zero (n : isNat tZero) : n = ZeroNat.
Proof.
  depelim n.
  1: easy.
  inversion w.
Qed.

Lemma isNat_succ t (n : isNat (tSucc t)) : n = SuccNat.
Proof.
  depelim n.
  1: easy.
  inversion w.
Qed.

Lemma isNat_ne t (n : isNat t) : whne t -> ∑ w, n = NeNat w.
Proof.
  intros w.
  depelim n.
  1-2: now inversion w.
  now eexists.
Qed.

Derive Signature for isId.

Lemma isId_refl A a (n : isId (tRefl A a)) : n = ReflId.
Proof.
  depelim n.
  1: reflexivity.
  inversion w ; cbn ; easy.
Qed.

Lemma isId_ne t (n : isId t) : whne t -> ∑ w, n = NeId w.
Proof.
  intros w.
  dependent inversion n ; subst.
  1: inversion w.
  now eexists.
Qed.

(** * Unicity of witnesses *)

(*
Definition whne_uniq {t} (w1 w2 : whne t) : w1 = w2.
Proof.
  induction w1; depelim w2; f_equal; eauto.
Qed.

Derive Signature for isType.

Definition isType_uniq {A} (w1 w2 : isType A) : w1 = w2.
Proof.
  destruct w1; depelim w2; try reflexivity; try solve [inv_whne].
  f_equal; now eapply whne_uniq.
Qed.

Lemma isNat_uniq {t} (p q : isNat t) : p = q.
Proof.
  destruct p; depind q; try easy; try now inversion w.
  f_equal; eapply whne_uniq.
Qed.

Lemma isId_uniq {t} (p q : isId t) : p = q.
Proof.
  destruct p; depind q; try easy; try now inversion w.
  f_equal; eapply whne_uniq.
Qed.
*)

(** ** Canonical forms *)

Inductive isCanonical : term -> Type :=
  | can_tSort {s} : isCanonical (tSort s)
  | can_tProd {s A B} : isCanonical (tProd A s B)
  | can_tLambda {s A t} : isCanonical (tLambda A s t)
  | can_tNat : isCanonical tNat
  | can_tZero : isCanonical tZero
  | can_tSucc {n} : isCanonical (tSucc n)
  | can_tEmpty {s} : isCanonical (tEmpty s)
  | can_tSig {A B} : isCanonical (tSig A B)
  | can_tPair {A B a b}: isCanonical (tPair A B a b)
  | can_tId {A x y}: isCanonical (tId A x y)
  | can_tRefl {A x}: isCanonical (tRefl A x)
  | can_tBox {A}: isCanonical (tBox A)
  | can_tReturn {A t}: isCanonical (tReturn A t)
  | can_tAcc {sA A R x}: isCanonical (tAcc sA A R x)
  | can_tAccIntro {sA A R x f}: isCanonical (tAccIntro sA A R x f).

#[global] Hint Constructors isCanonical : gen_typing.

Lemma can_whne_exclusive t : isCanonical t -> whne t -> False.
Proof.
  intros Hcan Hne.
  inversion Hcan ; subst ; inversion Hne.
Qed.

(*
Lemma whnf_can_whne t : whnf t <~> isCanonical t + whne t.
Proof.
  split.
  - intros [].
    all: try solve [left ; now constructor | now right].
  - intros [[]|[]] ; now repeat constructor.
Qed.

Lemma not_can_whne t : whnf t -> ¬ isCanonical t -> whne t.
Proof.
  intros []%whnf_can_whne ; eauto.
  now intros [].
Qed.

Lemma not_whne_can t : whnf t -> ¬ whne t -> isCanonical t.
Proof.
  intros []%whnf_can_whne ; eauto.
  now intros [].
Qed.
*)

(** ** Stacks *)
(** A representation of evaluation contexts as lists of destructors with a hole.
  A neutral is exactly a variable in an evaluation context. *)

Variant dest_entry : Type :=
| eEmptyElim (s : sort) (P : term)
| eNatElim (s : sort) (P : term) (hs hz : term)
| eApp (u : term) (s : sort)
| eFst
| eSnd
| eIdElim (A x P hr y : term)
| eBoxElim (A P h : term)
| eAccElim (sA s : sort) (A R P F x : term).

Definition zip1 (t : term) (e : dest_entry) : term :=
match e with
  | eEmptyElim s P => (tEmptyElim s P t)
  | eNatElim s P hs hz => (tNatElim s P hs hz t)
  | eApp u s => (tApp t u s)
  | eFst => tFst t
  | eSnd => tSnd t
  | eIdElim A x P hr y => tIdElim A x P hr y t
  | eBoxElim A P h => tBoxElim A P h t
  | eAccElim sA s A R P F x => tAccElim sA s A R P F x t
end.

Definition stack := list dest_entry.

Fixpoint zip t (π : stack) :=
match π with
| nil => t
| cons s π => zip (zip1 t s) π
end.

Variant ty_entry : term -> Type :=
| eSort s : ty_entry (tSort s)
| eProd s A B : ty_entry (tProd A s B)
| eNat : ty_entry tNat
| eEmpty s : ty_entry (tEmpty s)
| eSig A B : ty_entry (tSig A B)
| eId A x y : ty_entry (tId A x y)
| eBox A : ty_entry (tBox A)
| eAcc sA A R x : ty_entry (tAcc sA A R x).

Variant nat_entry : term -> Type :=
| eZero : nat_entry tZero
| eSucc t : nat_entry (tSucc t).

(** ** Normal and neutral forms are stable by renaming *)

Section RenWhnf.

  #[local] Ltac push_renaming :=
  repeat match goal with
  | eq : _ = ?t⟨_⟩ |- _ =>
      destruct t ; cbn in * ; try solve [congruence] ;
      inversion eq ; subst ; clear eq
  end.

  Variable (ρ : nat -> nat).

  Lemma whne_ren t : whne (t⟨ρ⟩) <~> whne t.
  Proof.
    split.
    - apply whne_ren_rev.
    - induction 1 ; cbn; now econstructor.
  Qed.

  Lemma whnf_ren t : whnf (t⟨ρ⟩) <~> whnf t.
  Proof.
    split.
    - remember t⟨ρ⟩ as t'.
      intros Hnf.
      induction Hnf in t, Heqt' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isType_ren A : isType (A⟨ρ⟩) <~> isType A.
  Proof.
    split.
    - remember A⟨ρ⟩ as A'.
      intros Hty.
      induction Hty in A, HeqA' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isPosType_ren A : isPosType (A⟨ρ⟩) <~> isPosType A.
  Proof.
    split.
    - remember A⟨ρ⟩ as A'.
      intros Hty.
      induction Hty in A, HeqA' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isFun_ren f : isFun (f⟨ρ⟩) <~> isFun f.
  Proof.
    split.
    - remember f⟨ρ⟩ as f'.
      intros Hfun.
      induction Hfun in f, Heqf' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.


  Lemma isPair_ren p : isPair (p⟨ρ⟩) <~> isPair p.
  Proof.
    split.
    - remember p⟨ρ⟩ as p'.
      intros Hpair.
      induction Hpair in p, Heqp' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isId_ren p : isId (p⟨ρ⟩) <~> isId p.
  Proof.
    split.
    - remember p⟨ρ⟩ as p'.
      intros Hid.
      induction Hid in p, Heqp' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isCanonical_ren t : isCanonical (t⟨ρ⟩) <~> isCanonical t.
  Proof.
    split.
    all: destruct t ; cbn ; inversion 1.
    all: now econstructor.
  Qed.

End RenWhnf.

#[global] Hint Resolve whne_ren whnf_ren isType_ren isPosType_ren isFun_ren isId_ren isCanonical_ren : gen_typing.

(** Computational variant of the above *)

Fixpoint is_nf ne t {struct t} := match t with
| tSort _ | tNat | tZero | tEmpty _ => negb ne
| tProd A s B => negb ne && is_nf false A && is_nf false B
| tLambda A s t => negb ne && is_nf false t
| tSucc t => negb ne && is_nf false t
| tSig A B => negb ne && is_nf false A && is_nf false B
| tPair A B a b => negb ne && is_nf false a && is_nf false b
| tId A t u => negb ne && is_nf false A && is_nf false t && is_nf false u
| tRefl A t => negb ne && is_nf false A && is_nf false t
| tRel _ => true
| tApp t u _ => is_nf true t && is_nf false u
| tNatElim s P hz hs n => is_nf false P && is_nf false hz && is_nf false hs && is_nf true n
| tEmptyElim _ P e => is_nf false P && is_nf true e
| tFst t => is_nf true t
| tSnd t => is_nf true t
| tIdElim A x P hr y e =>
  is_nf false A && is_nf false x && is_nf false P && is_nf false hr && is_nf false y && is_nf true e
| tBox A => negb ne && is_nf false A
| tReturn A t => negb ne && is_nf false A && is_nf false t
| tBoxElim A P h t => is_nf false A && is_nf false P && is_nf false h && is_nf true t
| tAcc _ A R x => negb ne && is_nf false A && is_nf false R && is_nf false x
| tAccIntro _ _ _ _ f => negb ne && is_nf false f
| tAccElim _ _ _ _ P F x p => is_nf false P && is_nf false F && is_nf false x && is_nf true p
end.

Definition is_dnf t := is_nf false t.
Definition is_dne t := is_nf true t.

Fixpoint is_wnf ne t {struct t} := match t with
| tSort _ | tNat | tZero | tEmpty _ => negb ne
| tProd A s B => negb ne
| tLambda A s t => negb ne
| tSucc t => negb ne
| tSig A B => negb ne
| tPair A B a b => negb ne
| tId A t u => negb ne
| tRefl A t => negb ne
| tRel _ => true
| tApp t u s => is_wnf true t
| tNatElim s P hz hs n => is_wnf true n
| tEmptyElim _ P e => is_wnf true e
| tFst t => is_wnf true t
| tSnd t => is_wnf true t
| tIdElim A x P hr y e => is_wnf true e
| tBox A => negb ne
| tReturn A t => negb ne
| tBoxElim A P h t => is_wnf true t
| tAcc _ _ _ _ | tAccIntro _ _ _ _ _ => negb ne
| tAccElim _ _ _ _ _ _ _ p => is_wnf true p
end.

Definition is_whnf t := is_wnf false t.
Definition is_whne t := is_wnf true t.

Lemma is_nf_incl : forall t, is_dne t -> is_dnf t.
Proof.
induction t; cbn; intros.
all: repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end.
all: repeat (apply andb_true_intro; split); eauto.
Qed.

Lemma dnf_dne_is_nf :
  (forall t, dnf t -> is_dnf t = true) × (forall t, dne t -> is_dne t = true).
Proof.
apply dnf_dne_rect; cbn; intros.
all: repeat (apply andb_true_intro; split); eauto.
+ now apply is_nf_incl.
Qed.

Lemma is_nf_dnf_dne :
  forall t, (is_dnf t = true -> dnf t) × (is_dne t = true -> dne t).
Proof.
induction t; split; intros; cbn in *.
all: repeat match goal with H : _ × _ |- _ => destruct H end.
all: repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end.
all: try discriminate.
all: try match goal with |- dnf _ => constructor end.
all: try match goal with |- dne _ => constructor end.
all: eauto using dnf, dne.
Qed.

Lemma is_dnf_dnf : forall t, is_dnf t = true -> dnf t.
Proof.
intros; now eapply is_nf_dnf_dne.
Qed.

Lemma dnf_is_dnf : forall t, dnf t -> is_dnf t = true.
Proof.
intros; now eapply dnf_dne_is_nf.
Qed.

Lemma is_dne_dne : forall t, is_dne t = true -> dne t.
Proof.
intros; now eapply is_nf_dnf_dne.
Qed.

Lemma dne_is_dne : forall t, dne t -> is_dne t = true.
Proof.
intros; now eapply dnf_dne_is_nf.
Qed.

Lemma whne_is_whne : forall t, whne t -> is_whne t = true.
Proof.
induction 1; cbn.
all: repeat (apply andb_true_intro; split); eauto using whne, whnf.
Qed.

Lemma is_whne_whne : forall t, is_whne t = true -> whne t.
Proof.
induction t; cbn; intros; try discriminate.
all: repeat match goal with H : _ |- _ => apply andb_prop in H; destruct H end.
all: eauto using whne, whnf.
Qed.
