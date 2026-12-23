(* Decidability of declarative conversion, for well-typed terms and types: they are convertible when their deep normal forms are equal
   after erasure, that is up to eta and annotations. One direction is [conv_tm]. The other one, soundness, is proved here on
   typed normal forms, by induction on their size, together for types, for terms of the same type, and for neutral terms,
   whose types are then convertible, or two universes because of cumulativity. *)
From Stdlib Require Import ConstructiveEpsilon Lia.
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes LR Valid Sem Rules Nat Empty Id Prod Sig Acc AccElim Typing Fund Decl Inj Main SubjRed.
Import Pred (cv).

(** * Erasure of normal forms *)
Fixpoint sz t : nat := match t with
  | tProd A B | tSig A B => S (sz A + sz B)
  | tLambda _ t => 3 + sz t
  | tPair _ _ a b => 3 + sz a + sz b
  | tApp n a => S (sz n + sz a)
  | tSucc n | tFst n | tSnd n | tAccIntro _ _ _ n => S (sz n)
  | tAcc A R x => S (sz A + sz R + sz x)
  | tId A x y => S (sz A + sz x + sz y)
  | tNatElim P a b n => S (sz P + sz a + sz b + sz n)
  | tEmptyElim P n => S (sz P + sz n)
  | tIdElim _ _ P h _ n => S (sz P + sz h + sz n)
  | tAccElim _ _ P F _ n => S (sz P + sz F + sz n)
  | _ => 1 end.
Lemma sz_ren t : forall ρ, sz (ren_term ρ t) = sz t.
Proof. induction t; intros ρ; cbn; auto. Qed.
(* neutral terms, whose heads are neutral *)
Fixpoint neu m : Prop := match m with
  | tRel _ => True
  | tApp n _ | tFst n | tSnd n | tNatElim _ _ _ n | tEmptyElim _ n | tIdElim _ _ _ _ _ n | tAccElim _ _ _ _ _ n | tBoxElim _ _ _ n => neu n
  | _ => False end.
Definition good m : Prop := match m with tApp _ _ | tFst _ | tSnd _ => neu m | _ => True end.
Lemma neu_good m : neu m -> good m. Proof. destruct m; cbn; tauto. Qed.
Lemma neu_ren m : forall ρ, neu (ren_term ρ m) -> neu m. Proof. induction m; intros ρ; cbn; eauto. Qed.
Lemma erase_good : (forall t, dnf t -> good (erase t)) × (forall t, dne t -> neu (erase t)).
Proof.
apply (dnf_dne_rect (fun t _ => good (erase t)) (fun t _ => neu (erase t))); intros; cbn [erase]; try exact I; try (cbn; assumption).
- destruct (eta_fun_intro (erase t)) as [m _|m]; [exact I|]; apply neu_good; match goal with H : good _ |- _ => exact (neu_ren _ _ H) end.
- destruct (eta_pair_intro (erase a) (erase b)) as [m m' _|m]; [exact I|]; apply neu_good; match goal with H : good (tFst _) |- _ => exact H end.
- now apply neu_good.
Qed.
Lemma dnf_good t : dnf t -> good (erase t). Proof. destruct erase_good as [H _]; exact (H t). Qed.
Lemma dne_neu t : dne t -> neu (erase t). Proof. destruct erase_good as [_ H]; exact (H t). Qed.
Lemma lam_spec A t : dnf t -> erase (tLambda A t) = tLambda U (erase t) \/ neu (erase (tLambda A t)) /\ erase t = tApp (shf (erase (tLambda A t))) (tRel 0).
Proof.
intros H; pose proof (dnf_good _ H) as K; cbn [erase]; destruct (eta_fun_intro (erase t)) as [m _|m]; [now left|right; split; [exact (neu_ren _ _ K)|reflexivity]].
Qed.
Lemma pair_spec A B a b : dnf a -> erase (tPair A B a b) = tPair U U (erase a) (erase b) \/
  neu (erase (tPair A B a b)) /\ erase a = tFst (erase (tPair A B a b)) /\ erase b = tSnd (erase (tPair A B a b)).
Proof.
intros H; pose proof (dnf_good _ H) as K; cbn [erase]; destruct (eta_pair_intro (erase a) (erase b)) as [m m' _|m]; [now left|right; split; [exact K|now split]].
Qed.
Lemma erase_shf t : erase (shf t) = shf (erase t). Proof. symmetry; exact (erase_ren t shift shift_inj). Qed.
Lemma lam_lam A A' t t' : dnf t -> dnf t' -> erase (tLambda A t) = erase (tLambda A' t') -> erase t = erase t'.
Proof.
intros H H' E; destruct (lam_spec A t H) as [e|[N e]], (lam_spec A' t' H') as [e'|[N' e']]; rewrite E in *.
- rewrite e in e'; now injection e'.
- rewrite e in N'; destruct N'.
- rewrite e' in N; destruct N.
- now rewrite e, e'.
Qed.
Lemma lam_ne A t n : dnf t -> dne n -> erase (tLambda A t) = erase n -> erase t = erase (tApp (shf n) (tRel 0)).
Proof.
intros H H' E; cbn [erase]; rewrite erase_shf; destruct (lam_spec A t H) as [e|[_ e]]; rewrite E in *; [|exact e].
pose proof (dne_neu _ H') as K; rewrite e in K; destruct K.
Qed.
Lemma pair_pair A A' B B' a a' b b' : dnf a -> dnf a' -> erase (tPair A B a b) = erase (tPair A' B' a' b') -> erase a = erase a' /\ erase b = erase b'.
Proof.
intros H H' E; destruct (pair_spec A B a b H) as [e|(N&e&f)], (pair_spec A' B' a' b' H') as [e'|(N'&e'&f')]; rewrite E in *.
- rewrite e in e'; now injection e'.
- rewrite e in N'; destruct N'.
- rewrite e' in N; destruct N.
- split; congruence.
Qed.
Lemma pair_ne A B a b n : dnf a -> dne n -> erase (tPair A B a b) = erase n -> erase a = erase (tFst n) /\ erase b = erase (tSnd n).
Proof.
intros H H' E; cbn [erase]; destruct (pair_spec A B a b H) as [e|(_&e)]; rewrite E in *; [|exact e].
pose proof (dne_neu _ H') as K; rewrite e in K; destruct K.
Qed.

(** * Conversion of contexts, for all judgements *)
Definition cvC (Δ Γ : ctx) : Type := [ ⊢ Δ ] * forall n A, in_ct Γ n A -> [ Δ ⊢ tRel n : A ].
Definition cx := renaming Cn Cn_up (fun Δ ρ Γ n A _ h K => h n A K).
Lemma cvC_Cn {Δ Γ} : cvC Δ Γ -> Cn Δ (fun n => n) Γ. Proof. intros [_ H] n A K; rewrite rinstId'_term; exact (H _ _ K). Qed.
Lemma cx_ty {Δ Γ A} : cvC Δ Γ -> [ Γ ⊢ A ] -> [ Δ ⊢ A ].
Proof. intros C H; pose proof (Datatypes.snd (Datatypes.fst (Datatypes.snd cx) _ _ H) _ _ (Datatypes.fst C) (cvC_Cn C)) as K; now rewrite rinstId'_term in K. Qed.
Lemma cx_tm {Δ Γ t A} : cvC Δ Γ -> [ Γ ⊢ t : A ] -> [ Δ ⊢ t : A ].
Proof. intros C H; pose proof (Datatypes.snd (Datatypes.fst (Datatypes.snd (Datatypes.snd cx)) _ _ _ H) _ _ (Datatypes.fst C) (cvC_Cn C)) as K; now rewrite !rinstId'_term in K. Qed.
Lemma sh_tm {Γ C t A} : [ Γ ⊢ C ] -> [ Γ ⊢ t : A ] -> [ (Γ ,, C)%ctx ⊢ shf t : shf A ].
Proof. intros HC H; refine (Datatypes.snd (Datatypes.fst (Datatypes.snd (Datatypes.snd weakening)) _ _ _ H) _ shift (cCons _ _ (wf_T HC) HC) _); intros n D K; exact (ct_there _ _ _ _ K). Qed.
Lemma sh_eq {Γ C t u A} : [ Γ ⊢ C ] -> [ Γ ⊢ t ≡ u : A ] -> [ (Γ ,, C)%ctx ⊢ shf t ≡ shf u : shf A ].
Proof. intros HC H; refine (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd weakening))) _ _ _ _ H) _ shift (cCons _ _ (wf_T HC) HC) _); intros n D K; exact (ct_there _ _ _ _ K). Qed.
Lemma cvC_id {Γ} : [ ⊢ Γ ] -> cvC Γ Γ. Proof. intros H; split; [exact H|intros n A K; exact (tmVar _ _ _ H K)]. Qed.
Lemma cvC_up {Δ Γ A A'} : cvC Δ Γ -> [ Δ ⊢ A ≡ A' ] -> [ Δ ⊢ A ] -> cvC (Δ ,, A)%ctx (Γ ,, A')%ctx.
Proof.
intros [HD H] E HA; pose proof (cCons _ _ HD HA) as HD'; split; [exact HD'|]; intros n B K; remember (Γ ,, A')%ctx as G eqn:e; destruct K as [G' B|G' B C n K]; injection e; intros; subst.
- exact (tmConv _ _ _ _ (tmVar _ _ _ HD' (ct_here _ _)) (sh_cv _ _ _ _ HA E)).
- exact (sh_tm HA (H _ _ K)).
Qed.
Lemma cvC_1 {Γ A A'} : [ Γ ⊢ A ] -> [ Γ ⊢ A ≡ A' ] -> cvC (Γ ,, A)%ctx (Γ ,, A')%ctx. Proof. intros HA E; exact (cvC_up (cvC_id (wf_T HA)) E HA). Qed.
Lemma v0 {Γ A} : [ Γ ⊢ A ] -> [ (Γ ,, A)%ctx ⊢ tRel 0 : shf A ]. Proof. intros HA; exact (tmVar _ _ _ (cCons _ _ (wf_T HA) HA) (ct_here _ _)). Qed.
Lemma mot_id {Γ A A' x x'} : [ Γ ⊢ A ] -> [ Γ ⊢ x : A ] -> [ Γ ⊢ A ≡ A' ] -> [ Γ ⊢ x ≡ x' : A ] -> cvC (Γ ,, A ,, idMotTy A x)%ctx (Γ ,, A' ,, idMotTy A' x')%ctx.
Proof.
intros HA Hx EA Ex; refine (cvC_up (cvC_1 HA EA) (ceUniv _ _ _ prop _) (tyUniv _ _ prop _)).
- exact (cqId _ _ _ _ _ _ _ (sh_cv _ _ _ _ HA EA) (sh_eq HA Ex) (cqRefl _ _ _ (v0 HA))).
- exact (tmId _ _ _ _ (sh_ty _ _ _ HA HA) (sh_tm HA Hx) (v0 HA)).
Qed.
Lemma mot_acc {Γ A A' R R'} : [ Γ ⊢ A ] -> [ Γ ⊢ R : accRelTy A ] -> [ Γ ⊢ A ≡ A' ] -> [ Γ ⊢ R ≡ R' : accRelTy A ] ->
  cvC (Γ ,, A ,, accMotTy A R)%ctx (Γ ,, A' ,, accMotTy A' R')%ctx.
Proof.
intros HA HR EA ER; pose proof (sh_tm HA HR) as HR1; pose proof (sh_eq HA ER) as ER1; rewrite rn_rel in HR1, ER1; refine (cvC_up (cvC_1 HA EA) (ceUniv _ _ _ prop _) (tyUniv _ _ prop _)).
- exact (cqAcc _ _ _ _ _ _ _ (sh_cv _ _ _ _ HA EA) ER1 (cqRefl _ _ _ (v0 HA))).
- exact (tmAcc _ _ _ _ (sh_ty _ _ _ HA HA) HR1 (v0 HA)).
Qed.

(** * Consequences of the model *)
Notation cl_T H := (proj2 (Datatypes.fst (Datatypes.snd (Datatypes.snd typing_closed)) _ _ _ H)).
Lemma succ_cv Γ P P' b b' : [ (Γ ,, tNat)%ctx ⊢ P ≡ P' ] -> [ Γ ⊢ b : elimSuccHypTy P ] -> [ Γ ⊢ b' : elimSuccHypTy P' ] -> inhabited ([ Γ ⊢ elimSuccHypTy P ≡ elimSuccHypTy P' ]).
Proof.
intros HP Hb Hb'; apply (sem_ty _ _ _ (wf_E Hb)); [|exact (cl_T Hb)|exact (cl_T Hb')].
exact (Hesh (GT := decl_typing) (f_cv HP)).
Qed.
Lemma hyp_cv Γ A A' R R' P P' F F' : [ Γ ⊢ A ≡ A' ] -> [ Γ ⊢ R ≡ R' : accRelTy A ] -> [ (Γ ,, A ,, accMotTy A R)%ctx ⊢ P ≡ P' ] ->
  [ Γ ⊢ F : elimAccHypTy A R P ] -> [ Γ ⊢ F' : elimAccHypTy A' R' P' ] -> inhabited ([ Γ ⊢ elimAccHypTy A R P ≡ elimAccHypTy A' R' P' ]).
Proof.
intros EA ER EP HF HF'; apply (sem_ty _ _ _ (wf_E HF)); [|exact (cl_T HF)|exact (cl_T HF')].
pose (GT := decl_typing); pose proof (f_cv EA : ETy (lift Γ) set A A') as eA; unfold STy; rewrite !hyp_eq; exact (eH eA (f_eq ER) (ctx_at prop (f_cv EP))).
Qed.
(* the order of cumulativity: conversion, or PROP below U *)
Definition le Γ A B : Type := ([ Γ ⊢ A ≡ B ] + [ Γ ⊢ A ≡ PROP ] * [ Γ ⊢ U ≡ B ])%type.
Lemma le_tm {Γ t A B} : le Γ A B -> [ Γ ⊢ t : A ] -> [ Γ ⊢ t : B ].
Proof. intros [E|[E E']] H; [exact (tmConv _ _ _ _ H E)|exact (tmConv _ _ _ _ (tmCum _ _ (tmConv _ _ _ _ H E)) E')]. Qed.
Lemma le_eq {Γ t u A B} : le Γ A B -> [ Γ ⊢ t ≡ u : A ] -> [ Γ ⊢ t ≡ u : B ].
Proof. intros [E|[E E']] H; [exact (cqConv _ _ _ _ _ H E)|exact (cqConv _ _ _ _ _ (cqCum _ _ _ (cqConv _ _ _ _ _ H E)) E')]. Qed.
Lemma up_tm {Γ A s} : [ Γ ⊢ A : tSort s ] -> [ Γ ⊢ A : U ]. Proof. destruct s; [exact (fun H => H)|exact (tmCum _ _)]. Qed.
Lemma up_eq {Γ A B s} : [ Γ ⊢ A ≡ B : tSort s ] -> [ Γ ⊢ A ≡ B : U ]. Proof. destruct s; [exact (fun H => H)|exact (cqCum _ _ _)]. Qed.
Lemma whnf_sort Γ T s : whnf T -> [ Γ ⊢ T ≡ tSort s ] -> T = tSort s.
Proof. intros W H; destruct (sort_inv _ _ _ (ceSym _ _ _ H)) as [K]; exact (red_whnf _ _ K W). Qed.
Lemma prod_sig Γ A B C D : [ Γ ⊢ tProd A B ≡ tSig C D ] -> False.
Proof. intros H; destruct (prod_inv _ _ _ _ H) as (A'&B'&R&_); apply rd_eq in R; [discriminate|constructor]. Qed.
Lemma empty_inj Γ s s' : [ Γ ⊢ tEmpty s ≡ tEmpty s' ] -> s = s'.
Proof. intros H; destruct (conv_ty _ _ _ H) as [[v v' Hv Hv' E]]; rewrite <- (isNf_dnf_det _ _ dnf_tEmpty Hv), <- (isNf_dnf_det _ _ dnf_tEmpty Hv') in E; injection E; auto. Qed.

(** * Inversion of typing *)
Lemma le_trans Γ A B C : le Γ A B -> le Γ B C -> le Γ A C.
Proof.
intros [E|[E E']] [F|[F F']].
- left; exact (ceTrans _ _ _ _ E F).
- right; exact (pr (ceTrans _ _ _ _ E F) F').
- right; exact (pr E (ceTrans _ _ _ _ E' F)).
- exfalso; pose proof (whnf_sort _ _ _ whnf_tSort (ceTrans _ _ _ _ E' F)) as e; discriminate e.
Qed.
Lemma le_l {Γ A B} : le Γ A B -> inhabited ([ Γ ⊢ A ]).
Proof. intros [E|[E _]]; destruct (boundary_ty _ _ _ E) as [(K&_)]; now constructor. Qed.
(* a type which is not a universe is below its conversions only *)
Lemma le_cv {Γ A B} : le Γ A B -> whnf A -> (forall s, A <> tSort s) -> [ Γ ⊢ A ≡ B ].
Proof. intros [E|[E _]] W N; [exact E|destruct (N _ (whnf_sort _ _ _ W E))]. Qed.
Ltac lcv E := apply le_cv in E; [|constructor|discriminate].
(* the premises of the rule for [t], where [T] is the type in its conclusion *)
Definition prem Γ t T : Prop := match t with
  | tRel n => inhabited (in_ct Γ n T)
  | tSort s => s = prop /\ T = U
  | tNat => T = U
  | tZero => T = tNat
  | tEmpty s => T = tSort s
  | tProd A B => (exists sA, inhabited ([ Γ ⊢ A : tSort sA ] * [ (Γ ,, A)%ctx ⊢ B : U ]) /\ T = U) \/ inhabited ([ Γ ⊢ A ] * [ (Γ ,, A)%ctx ⊢ B : PROP ]) /\ T = PROP
  | tSig A B => exists sA sB, inhabited ([ Γ ⊢ A : tSort sA ] * [ (Γ ,, A)%ctx ⊢ B : tSort sB ]) /\ T = U
  | tAcc A R x => inhabited ([ Γ ⊢ A ] * [ Γ ⊢ R : accRelTy A ] * [ Γ ⊢ x : A ]) /\ T = PROP
  | tId A x y => inhabited ([ Γ ⊢ A ] * [ Γ ⊢ x : A ] * [ Γ ⊢ y : A ]) /\ T = PROP
  | tSucc n => inhabited ([ Γ ⊢ n : tNat ]) /\ T = tNat
  | tLambda A b => exists B, inhabited ([ Γ ⊢ A ] * [ (Γ ,, A)%ctx ⊢ b : B ]) /\ T = tProd A B
  | tPair A B a b => inhabited ([ Γ ⊢ A ] * [ (Γ ,, A)%ctx ⊢ B ] * [ Γ ⊢ a : A ] * [ Γ ⊢ b : B[a..] ]) /\ T = tSig A B
  | tAccIntro A R x f => inhabited ([ Γ ⊢ A ] * [ Γ ⊢ R : accRelTy A ] * [ Γ ⊢ x : A ] * [ Γ ⊢ f : accInvTy A R x ]) /\ T = tAcc A R x
  | tRefl A x => inhabited ([ Γ ⊢ A ] * [ Γ ⊢ x : A ]) /\ T = tId A x x
  | tApp f a => exists A B, inhabited ([ Γ ⊢ A ] * [ (Γ ,, A)%ctx ⊢ B ] * [ Γ ⊢ f : tProd A B ] * [ Γ ⊢ a : A ]) /\ T = B[a..]
  | tFst p => exists A B, inhabited ([ Γ ⊢ A ] * [ (Γ ,, A)%ctx ⊢ B ] * [ Γ ⊢ p : tSig A B ]) /\ T = A
  | tSnd p => exists A B, inhabited ([ Γ ⊢ A ] * [ (Γ ,, A)%ctx ⊢ B ] * [ Γ ⊢ p : tSig A B ]) /\ T = B[(tFst p)..]
  | tNatElim P a b n => inhabited ([ (Γ ,, tNat)%ctx ⊢ P ] * [ Γ ⊢ a : P[tZero..] ] * [ Γ ⊢ b : elimSuccHypTy P ] * [ Γ ⊢ n : tNat ]) /\ T = P[n..]
  | tEmptyElim P e => exists s, inhabited ([ (Γ ,, tEmpty s)%ctx ⊢ P ] * [ Γ ⊢ e : tEmpty s ]) /\ T = P[e..]
  | tIdElim A x P h y e => inhabited ([ Γ ⊢ A ] * [ Γ ⊢ x : A ] * [ (Γ ,, A ,, idMotTy A x)%ctx ⊢ P ] * [ Γ ⊢ h : P[(tRefl A x) .: x..] ] * [ Γ ⊢ y : A ] * [ Γ ⊢ e : tId A x y ]) /\ T = P[e .: y..]
  | tAccElim A R P F x p => inhabited ([ Γ ⊢ A ] * [ Γ ⊢ R : accRelTy A ] * [ (Γ ,, A ,, accMotTy A R)%ctx ⊢ P ] * [ Γ ⊢ F : elimAccHypTy A R P ] * [ Γ ⊢ x : A ] * [ Γ ⊢ p : tAcc A R x ]) /\ T = P[p .: x..]
  | _ => False end.
Lemma tm_inv Γ t T : [ Γ ⊢ t : T ] -> exists T', prem Γ t T' /\ inhabited (le Γ T' T).
Proof.
intros H; induction H.
all: try match goal with IH : exists T', _ /\ inhabited (le _ T' ?A), E : [ _ ⊢ ?A ≡ _ ] |- _ => destruct IH as (T'&K&[E']); exists T'; split; [exact K|constructor; exact (le_trans _ _ _ _ E' (inl E))] end.
all: try match goal with IH : exists T', _ /\ inhabited (le _ T' PROP), H : [ _ ⊢ _ : PROP ] |- _ => destruct IH as (T'&K&[E']); exists T'; split; [exact K|constructor; pose proof (wf_E H) as W] end.
all: try (refine (le_trans _ _ _ _ E' (inr (pr (ceRefl _ _ (tySort _ _ W)) (ceRefl _ _ (tySort _ _ W)))))).
all: match goal with |- exists T', prem ?G ?t T' /\ inhabited (le _ T' ?T) => exists T; split; [|assert (K : [ G ⊢ t : T ]) by (econstructor; eassumption); destruct (boundary_tm _ _ _ K) as [K']; constructor; exact (inl (ceRefl _ _ K'))] end.
all: cbn; repeat match goal with |- exists _, _ => eexists end; try (left; eexists; split; [constructor; split; eassumption|reflexivity]); try (right; split; [constructor; split; eassumption|reflexivity]);
  repeat first [reflexivity|eassumption|constructor].
Qed.
(* types which are not in a universe *)
Definition premT Γ A : Prop := match A with
  | tSort _ | tNat | tEmpty _ => True
  | tProd A B | tSig A B => inhabited ([ Γ ⊢ A ] * [ (Γ ,, A)%ctx ⊢ B ])
  | tZero | tSucc _ | tLambda _ _ | tPair _ _ _ _ | tAccIntro _ _ _ _ | tRefl _ _ | tBox _ | tReturn _ _ | tBoxElim _ _ _ _ => False
  | _ => exists s, inhabited ([ Γ ⊢ A : tSort s ]) end.
Lemma ty_inv' Γ A : [ Γ ⊢ A ] -> premT Γ A.
Proof.
intros H; destruct H as [| | | | |Γ A s H]; try exact I; try (constructor; split; assumption).
destruct (tm_inv _ _ _ H) as (T&K&[E]); destruct A; cbn in *; try exact I; try (eexists; constructor; eassumption); try exact K.
all: repeat match goal with H : exists _, _ |- _ => destruct H as [? H] | H : _ /\ _ |- _ => destruct H | H : _ \/ _ |- _ => destruct H | H : inhabited _ |- _ => destruct H as [H] | H : (_ * _)%type |- _ => destruct H end; subst.
all: try (constructor; split; first [assumption|eapply tyUniv; eassumption]).
all: lcv E; apply whnf_sort in E; [discriminate|constructor].
Qed.

(** * Soundness *)
Definition ST k : Prop := forall Γ A A', sz A + sz A' < k -> dnf A -> dnf A' -> [ Γ ⊢ A ] -> [ Γ ⊢ A' ] -> erase A = erase A' -> inhabited ([ Γ ⊢ A ≡ A' ]).
Definition SC k : Prop := forall Γ t u T, sz t + sz u < k -> dnf t -> dnf u -> [ Γ ⊢ t : T ] -> [ Γ ⊢ u : T ] -> erase t = erase u -> inhabited ([ Γ ⊢ t ≡ u : T ]).
(* the types of neutral terms: convertible, or two universes *)
Definition sm Γ A B : Type := ([ Γ ⊢ A ≡ B ] + { s & { s' & [ Γ ⊢ A ≡ tSort s ] * [ Γ ⊢ B ≡ tSort s' ] } })%type.
Lemma sm_le Γ A A' B B' : sm Γ A A' -> le Γ A B -> le Γ A' B' -> sm Γ B B'.
Proof.
intros H K K'; assert (L : forall C D s, le Γ C D -> [ Γ ⊢ C ≡ tSort s ] -> { s' & [ Γ ⊢ D ≡ tSort s' ] }).
{ intros C D s [E|[_ E]] F; eexists; [exact (ceTrans _ _ _ _ (ceSym _ _ _ E) F)|exact (ceSym _ _ _ E)]. }
destruct H as [E|(s&s'&E&E')].
- destruct K as [K|[K1 K2]], K' as [K'|[K1' K2']]; [left; exact (ceTrans _ _ _ _ (ceSym _ _ _ K) (ceTrans _ _ _ _ E K'))| | |left; exact (ceTrans _ _ _ _ (ceSym _ _ _ K2) K2')].
  + right; eexists _, _; exact (pr (ceTrans _ _ _ _ (ceSym _ _ _ K) (ceTrans _ _ _ _ E K1')) (ceSym _ _ _ K2')).
  + right; eexists _, _; exact (pr (ceSym _ _ _ K2) (ceTrans _ _ _ _ (ceSym _ _ _ K') (ceTrans _ _ _ _ (ceSym _ _ _ E) K1))).
- destruct (L _ _ _ K E) as [s1 E1], (L _ _ _ K' E') as [s2 E2]; right; exists s1, s2; exact (pr E1 E2).
Qed.
Lemma sm_cv {Γ A B} : sm Γ A B -> whnf A -> (forall s, A <> tSort s) -> [ Γ ⊢ A ≡ B ].
Proof. intros [E|(s&_&E&_)] W N; [exact E|destruct (N _ (whnf_sort _ _ _ W E))]. Qed.
Definition SN k : Prop := forall Γ n n' T T', sz n + sz n' < k -> dne n -> dne n' -> [ Γ ⊢ n : T ] -> [ Γ ⊢ n' : T' ] -> erase n = erase n' ->
  inhabited ([ Γ ⊢ n ≡ n' : T ] * sm Γ T T').
Lemma ne_ty Γ n : dne n -> premT Γ n -> exists s, inhabited ([ Γ ⊢ n : tSort s ]). Proof. intros D K; destruct D; first [exact K|destruct K]. Qed.
(* a type convertible to an element of a universe is also one of its elements *)
Definition SU k : Prop := forall Γ A A' s, sz A + sz A' < k -> dnf A -> dnf A' -> [ Γ ⊢ A : tSort s ] -> [ Γ ⊢ A' ] -> erase A = erase A' -> inhabited ([ Γ ⊢ A ≡ A' : tSort s ]).
Ltac op := repeat match goal with H : exists _, _ |- _ => destruct H as [? H] | H : _ /\ _ |- _ => destruct H | H : inhabited _ |- _ => destruct H as [H] | H : (_ * _)%type |- _ => destruct H end; subst.
Ltac sizes := cbn [sz] in *; rewrite ?sz_ren; lia.
Lemma in_ct_det Γ n A B : in_ct Γ n A -> in_ct Γ n B -> A = B.
Proof. intros H; revert B; induction H as [Γ A|Γ A C n H IH]; intros B K; inversion K; subst; [reflexivity|f_equal; auto]. Qed.
Lemma mot_id_eq A x y : tId A x y = (idMotTy A x)[y..].
Proof. change (tId A x y = tId (subst_term (y..) (shf A)) (subst_term (y..) (shf x)) y); now rewrite !shf_x. Qed.
Lemma mot_acc_eq A R x : tAcc A R x = (accMotTy A R)[x..].
Proof. change (tAcc A R x = tAcc (subst_term (x..) (shf A)) (subst_term (x..) (shf R)) x); now rewrite !shf_x. Qed.
Lemma sub_id Γ A x P P' y y' e e' : [ (Γ ,, A ,, idMotTy A x)%ctx ⊢ P ≡ P' ] -> [ Γ ⊢ y ≡ y' : A ] -> [ Γ ⊢ e ≡ e' : tId A x y ] -> inhabited ([ Γ ⊢ P[e .: y..] ≡ P'[e' .: y'..] ]).
Proof. intros HP Hy He; rewrite mot_id_eq in He; exact (sub2 _ _ _ _ _ _ _ _ _ HP Hy He). Qed.
Lemma sub_acc Γ A R P P' y y' e e' : [ (Γ ,, A ,, accMotTy A R)%ctx ⊢ P ≡ P' ] -> [ Γ ⊢ y ≡ y' : A ] -> [ Γ ⊢ e ≡ e' : tAcc A R y ] -> inhabited ([ Γ ⊢ P[e .: y..] ≡ P'[e' .: y'..] ]).
Proof. intros HP Hy He; rewrite mot_acc_eq in He; exact (sub2 _ _ _ _ _ _ _ _ _ HP Hy He). Qed.

Lemma step_N k : ST k -> SC k -> SN k -> SN (S k).
Proof.
intros IT IC IN Γ n n' T T' Hk D D' H H' E; destruct (tm_inv _ _ _ H) as (T0&K&[e]), (tm_inv _ _ _ H') as (T0'&K'&[e']).
assert (G : inhabited ([ Γ ⊢ n ≡ n' : T0 ] * [ Γ ⊢ T0 ≡ T0' ])).
2: { destruct G as [(G&G')]; constructor; exact (pr (le_eq e G) (sm_le _ _ _ _ _ (inl G') e e')). }
destruct (le_l e) as [HT0]; clear H H' e e'.
destruct D as [v|n a Dn Da|P z s n DP Dz Ds Dn|P n DP Dn|n Dn|n Dn|A x P h y n DA Dx DP Dh Dy Dn|A P h n DA DP Dh Dn|A R P F x n DP DF Dx Dn];
  destruct D' as [v'|n' a' Dn' Da'|P' z' s' n' DP' Dz' Ds' Dn'|P' n' DP' Dn'|n' Dn'|n' Dn'|A' x' P' h' y' n' DA' Dx' DP' Dh' Dy' Dn'|A' P' h' n' DA' DP' Dh' Dn'|A' R' P' F' x' n' DP' DF' Dx' Dn'];
  cbn [erase] in E; try discriminate E; injection E; clear E; intros; cbn [prem] in K, K'; op; try contradiction.
- assert (T0' = T0) by (eapply in_ct_det; eassumption); subst; constructor; split; [apply cqRefl; constructor; [exact (wf_T HT0)|assumption]|now apply ceRefl].
- match goal with Hn : [ Γ ⊢ n : _ ], Hn' : [ Γ ⊢ n' : _ ] |- _ => destruct (IN _ n n' _ _ ltac:(sizes) Dn Dn' Hn Hn' ltac:(assumption)) as [(En&ET)] end; apply sm_cv in ET; [|constructor|discriminate]; destruct (prod_inj _ _ _ _ _ ET) as [(EA&EB)].
  match goal with Ha : [ Γ ⊢ a : _ ], Ha' : [ Γ ⊢ a' : _ ] |- _ => destruct (IC _ a a' _ ltac:(sizes) Da Da' Ha (tmConv _ _ _ _ Ha' (ceSym _ _ _ EA)) ltac:(assumption)) as [Ea] end; destruct (sub1 _ _ _ _ _ _ EB Ea) as [EC].
  constructor; split; [refine (cqApp _ _ _ _ _ _ _ _ _ En Ea); assumption|exact EC].
- match goal with HP : [ _ ⊢ P ], HP' : [ _ ⊢ P' ] |- _ => destruct (IT _ P P' ltac:(sizes) DP DP' HP HP' ltac:(assumption)) as [EP] end.
  match goal with Hn : [ Γ ⊢ n : _ ], Hn' : [ Γ ⊢ n' : _ ] |- _ => destruct (IN _ n n' _ _ ltac:(sizes) Dn Dn' Hn Hn' ltac:(assumption)) as [(En&_)] end.
  destruct (sub1 _ _ _ _ _ _ EP (cqRefl _ _ _ (tmZero _ (wf_T HT0)))) as [E0], (sub1 _ _ _ _ _ _ EP En) as [E1].
  match goal with Hz : [ Γ ⊢ z : _ ], Hz' : [ Γ ⊢ z' : _ ] |- _ => destruct (IC _ z z' _ ltac:(sizes) Dz Dz' Hz (tmConv _ _ _ _ Hz' (ceSym _ _ _ E0)) ltac:(assumption)) as [Ez] end.
  match goal with Hs : [ Γ ⊢ s : _ ], Hs' : [ Γ ⊢ s' : _ ] |- _ => destruct (succ_cv _ _ _ _ _ EP Hs Hs') as [E2]; destruct (IC _ s s' _ ltac:(sizes) Ds Ds' Hs (tmConv _ _ _ _ Hs' (ceSym _ _ _ E2)) ltac:(assumption)) as [Es] end.
  constructor; split; [apply cqElim; assumption|exact E1].
- match goal with Hn : [ Γ ⊢ n : _ ], Hn' : [ Γ ⊢ n' : _ ] |- _ => destruct (IN _ n n' _ _ ltac:(sizes) Dn Dn' Hn Hn' ltac:(assumption)) as [(En&ET)] end; apply sm_cv in ET; [|constructor|discriminate]; pose proof (empty_inj _ _ _ ET); subst.
  match goal with HP : [ _ ⊢ P ], HP' : [ _ ⊢ P' ] |- _ => destruct (IT _ P P' ltac:(sizes) DP DP' HP HP' ltac:(assumption)) as [EP] end.
  destruct (sub1 _ _ _ _ _ _ EP En) as [E1]; constructor; split; [exact (cqEmptyElim _ _ _ _ _ _ EP En)|exact E1].
- match goal with Hn : [ Γ ⊢ n : _ ], Hn' : [ Γ ⊢ n' : _ ] |- _ => destruct (IN _ n n' _ _ ltac:(sizes) Dn Dn' Hn Hn' ltac:(assumption)) as [(En&ET)] end; apply sm_cv in ET; [|constructor|discriminate]; destruct (sig_inj _ _ _ _ _ ET) as [(EA&EB)].
  constructor; split; [refine (cqFst _ _ _ _ _ _ _ En); assumption|exact EA].
- match goal with Hn : [ Γ ⊢ n : _ ], Hn' : [ Γ ⊢ n' : _ ] |- _ => destruct (IN _ n n' _ _ ltac:(sizes) Dn Dn' Hn Hn' ltac:(assumption)) as [(En&ET)] end; apply sm_cv in ET; [|constructor|discriminate]; destruct (sig_inj _ _ _ _ _ ET) as [(EA&EB)].
  assert (EF : [ Γ ⊢ tFst n ≡ tFst n' : _ ]) by (refine (cqFst _ _ _ _ _ _ _ En); assumption); destruct (sub1 _ _ _ _ _ _ EB EF) as [E1].
  constructor; split; [refine (cqSnd _ _ _ _ _ _ _ En); assumption|exact E1].
- match goal with Hn : [ Γ ⊢ n : _ ], Hn' : [ Γ ⊢ n' : _ ] |- _ => destruct (IN _ n n' _ _ ltac:(sizes) Dn Dn' Hn Hn' ltac:(assumption)) as [(En&ET)] end; apply sm_cv in ET; [|constructor|discriminate]; destruct (id_inj _ _ _ _ _ _ _ ET) as [((EA&Ex)&Ey)].
  match goal with HP : [ (_ ,, A ,, _)%ctx ⊢ P ], HP' : [ _ ⊢ P' ], HA : [ Γ ⊢ A ], Hx : [ Γ ⊢ x : A ] |- _ => destruct (IT _ P P' ltac:(sizes) DP DP' HP (cx_ty (mot_id HA Hx EA Ex) HP') ltac:(assumption)) as [EP] end.
  destruct (sub_id _ _ _ _ _ _ _ _ _ EP Ex (cqIdRefl _ _ _ _ _ EA Ex)) as [E0], (sub_id _ _ _ _ _ _ _ _ _ EP Ey En) as [E1].
  match goal with Hz : [ Γ ⊢ h : _ ], Hz' : [ Γ ⊢ h' : _ ] |- _ => destruct (IC _ h h' _ ltac:(sizes) Dh Dh' Hz (tmConv _ _ _ _ Hz' (ceSym _ _ _ E0)) ltac:(assumption)) as [Ez] end.
  constructor; split; [apply cqIdElim; assumption|exact E1].
- match goal with Hn : [ Γ ⊢ n : _ ], Hn' : [ Γ ⊢ n' : _ ] |- _ => destruct (IN _ n n' _ _ ltac:(sizes) Dn Dn' Hn Hn' ltac:(assumption)) as [(En&ET)] end; apply sm_cv in ET; [|constructor|discriminate]; destruct (acc_inj _ _ _ _ _ _ _ ET) as [((EA&ER)&Ex)].
  match goal with HP : [ (_ ,, A ,, _)%ctx ⊢ P ], HP' : [ _ ⊢ P' ], HA : [ Γ ⊢ A ], HR : [ Γ ⊢ R : _ ] |- _ => destruct (IT _ P P' ltac:(sizes) DP DP' HP (cx_ty (mot_acc HA HR EA ER) HP') ltac:(assumption)) as [EP] end.
  destruct (sub_acc _ _ _ _ _ _ _ _ _ EP Ex En) as [E1].
  match goal with Hz : [ Γ ⊢ F : _ ], Hz' : [ Γ ⊢ F' : _ ] |- _ => destruct (hyp_cv _ _ _ _ _ _ _ _ _ EA ER EP Hz Hz') as [E0]; destruct (IC _ F F' _ ltac:(sizes) DF DF' Hz (tmConv _ _ _ _ Hz' (ceSym _ _ _ E0)) ltac:(assumption)) as [Ez] end.
  constructor; split; [apply cqAccElim; assumption|exact E1].
Qed.
(* an abstraction, or a pair, and any term of the same type *)
Lemma lam_dom Γ A t T : [ Γ ⊢ tLambda A t : T ] -> exists B, inhabited ([ Γ ⊢ A ] * [ (Γ ,, A)%ctx ⊢ t : B ] * [ (Γ ,, A)%ctx ⊢ B ] * [ Γ ⊢ tProd A B ≡ T ]).
Proof.
intros H; destruct (tm_inv _ _ _ H) as (T0&K&[E]); cbn in K; op; lcv E; eexists; match goal with Ht : [ _ ⊢ t : _ ] |- _ => destruct (boundary_tm _ _ _ Ht) as [HB] end; constructor; repeat split; eassumption.
Qed.
Lemma eta_step Γ A B t u : [ Γ ⊢ A ] -> [ (Γ ,, A)%ctx ⊢ t : B ] -> [ (Γ ,, A)%ctx ⊢ B ] -> [ Γ ⊢ u : tProd A B ] ->
  [ (Γ ,, A)%ctx ⊢ t ≡ tApp (shf u) (tRel 0) : B ] -> [ Γ ⊢ tLambda A t ≡ u : tProd A B ].
Proof.
intros HA Ht HB Hu E; exact (cqTrans _ _ _ _ _ (cqLam _ _ _ _ _ _ _ HA (ceRefl _ _ HA) (ceRefl _ _ HA) E) (cqEta _ _ _ _ HA HB Hu)).
Qed.
Lemma var_app Γ A B u : [ Γ ⊢ A ] -> [ (Γ ,, A)%ctx ⊢ B ] -> [ Γ ⊢ u : tProd A B ] -> inhabited ([ (Γ ,, A)%ctx ⊢ tApp (shf u) (tRel 0) : B ]).
Proof.
intros HA HB Hu; pose proof (cqEta _ _ _ _ HA HB Hu) as E; destruct (boundary_cv _ _ _ _ E) as [(H&_)]; destruct (lam_dom _ _ _ _ H) as (B'&[(((_&K)&_)&E')]).
destruct (prod_inj _ _ _ _ _ E') as [(_&E1)]; constructor; exact (tmConv _ _ _ _ K E1).
Qed.
Lemma C_lam_ne k Γ A t n T : SC k -> sz (tLambda A t) + sz n < S k -> dnf t -> dne n -> [ Γ ⊢ tLambda A t : T ] -> [ Γ ⊢ n : T ] -> erase (tLambda A t) = erase n -> inhabited ([ Γ ⊢ tLambda A t ≡ n : T ]).
Proof.
intros IC Hk D D' H H' E; destruct (lam_dom _ _ _ _ H) as (B&[(((HA&Ht)&HB)&ET)]); pose proof (tmConv _ _ _ _ H' (ceSym _ _ _ ET)) as Hn; destruct (var_app _ _ _ _ HA HB Hn) as [Hv].
assert (Dv : dnf (tApp (shf n) (tRel 0))) by (apply dnf_dne; constructor; [exact (dne_ren _ _ shift_inj D')|repeat constructor]).
destruct (IC _ t (tApp (shf n) (tRel 0)) _ ltac:(sizes) D Dv Ht Hv (lam_ne _ _ _ D D' E)) as [Eb].
constructor; exact (cqConv _ _ _ _ _ (eta_step _ _ _ _ _ HA Ht HB Hn Eb) ET).
Qed.
(* pairs *)
Lemma pair_dom Γ A B a b T : [ Γ ⊢ tPair A B a b : T ] -> inhabited ([ Γ ⊢ A ] * [ (Γ ,, A)%ctx ⊢ B ] * [ Γ ⊢ a : A ] * [ Γ ⊢ b : B[a..] ] * [ Γ ⊢ tSig A B ≡ T ]).
Proof. intros H; destruct (tm_inv _ _ _ H) as (T0&K&[E]); cbn in K; op; lcv E; constructor; repeat split; assumption. Qed.
Lemma etaS_step Γ A B a b u : [ Γ ⊢ A ] -> [ (Γ ,, A)%ctx ⊢ B ] -> [ Γ ⊢ u : tSig A B ] ->
  [ Γ ⊢ a ≡ tFst u : A ] -> [ Γ ⊢ b ≡ tSnd u : B[a..] ] -> [ Γ ⊢ tPair A B a b ≡ u : tSig A B ].
Proof.
intros HA HB Hu Ea Eb; exact (cqTrans _ _ _ _ _ (cqPair _ _ _ _ _ _ _ _ _ _ _ (ceRefl _ _ HA) (ceRefl _ _ HA) (ceRefl _ _ HB) (ceRefl _ _ HB) Ea Eb) (cqPairEta _ _ _ _ HA HB Hu)).
Qed.
Lemma C_pair_ne k Γ A B a b n T : SC k -> sz (tPair A B a b) + sz n < S k -> dnf a -> dnf b -> dne n -> [ Γ ⊢ tPair A B a b : T ] -> [ Γ ⊢ n : T ] ->
  erase (tPair A B a b) = erase n -> inhabited ([ Γ ⊢ tPair A B a b ≡ n : T ]).
Proof.
intros IC Hk Da Db D' H H' E; destruct (pair_dom _ _ _ _ _ _ H) as [((((HA&HB)&Ha)&Hb)&ET)]; pose proof (tmConv _ _ _ _ H' (ceSym _ _ _ ET)) as Hn; destruct (pair_ne _ _ _ _ _ Da D' E) as [E1 E2].
destruct (IC _ a (tFst n) _ ltac:(sizes) Da (dnf_dne (dne_tFst D')) Ha (tmFst _ _ _ _ HA HB Hn) E1) as [Ea]; destruct (sub1 _ _ _ _ _ _ (ceRefl _ _ HB) Ea) as [EB].
destruct (IC _ b (tSnd n) _ ltac:(sizes) Db (dnf_dne (dne_tSnd D')) Hb (tmConv _ _ _ _ (tmSnd _ _ _ _ HA HB Hn) (ceSym _ _ _ EB)) E2) as [Eb].
constructor; exact (cqConv _ _ _ _ _ (etaS_step _ _ _ _ _ _ HA HB Hn Ea Eb) ET).
Qed.
Lemma sort_conf Γ T s s' : [ Γ ⊢ tSort s ≡ T ] -> [ Γ ⊢ tSort s' ≡ T ] -> s = s'.
Proof. intros H K; pose proof (whnf_sort _ _ _ whnf_tSort (ceTrans _ _ _ _ H (ceSym _ _ _ K))) as e; now injection e. Qed.
(* different shapes have different erasures *)
Ltac shapes E := first
  [discriminate E
  |match type of E with
   | erase ?n = _ => is_var n; match goal with D : dne n |- _ => let N := fresh in pose proof (dne_neu _ D) as N; rewrite E in N; cbn in N; contradiction end
   | _ = erase ?n => is_var n; match goal with D : dne n |- _ => let N := fresh in pose proof (dne_neu _ D) as N; rewrite <- E in N; cbn in N; contradiction end
   | erase (tLambda ?A ?t) = _ => match goal with D : dnf t |- _ => let e := fresh in let N := fresh in destruct (lam_spec A t D) as [e|[N _]]; [rewrite E in e; discriminate e|rewrite E in N; cbn in N; contradiction] end
   | _ = erase (tLambda ?A ?t) => match goal with D : dnf t |- _ => let e := fresh in let N := fresh in destruct (lam_spec A t D) as [e|[N _]]; [rewrite <- E in e; discriminate e|rewrite <- E in N; cbn in N; contradiction] end
   | erase (tPair ?A ?B ?a ?b) = _ => match goal with D : dnf a |- _ => let e := fresh in let N := fresh in destruct (pair_spec A B a b D) as [e|[N _]]; [rewrite E in e; discriminate e|rewrite E in N; cbn in N; contradiction] end
   | _ = erase (tPair ?A ?B ?a ?b) => match goal with D : dnf a |- _ => let e := fresh in let N := fresh in destruct (pair_spec A B a b D) as [e|[N _]]; [rewrite <- E in e; discriminate e|rewrite <- E in N; cbn in N; contradiction] end
   end].
Lemma inh_sym Γ T t u : inhabited ([ Γ ⊢ t ≡ u : T ]) -> inhabited ([ Γ ⊢ u ≡ t : T ]). Proof. intros [H]; constructor; exact (cqSym _ _ _ _ H). Qed.
(* the elements of a universe *)
Lemma step_U k : ST k -> SC k -> SN k -> SU k -> SU (S k).
Proof.
intros IT IC IN IU Γ A0 A0' so Hk D D' H H' E; pose proof (step_N _ IT IC IN) as IN1; pose proof (ty_inv' _ _ (tyUniv _ _ _ H)) as K0; pose proof (ty_inv' _ _ H') as K'.
destruct (tm_inv _ _ _ H) as (T0&K&[e]).
destruct D as [s|A B DA DB|A t Dt| | |n Dn|s|A B DA DB|A B a b Da Db|A x y DA Dx Dy|A x DA Dx|A DA|A t DA Dt|A R x DA DR Dx|A R x f Df|n Dn];
  destruct D' as [s'|A' B' DA' DB'|A' t' Dt'| | |n' Dn'|s'|A' B' DA' DB'|A' B' a' b' Da' Db'|A' x' y' DA' Dx' Dy'|A' x' DA' Dx'|A' DA'|A' t' DA' Dt'|A' R' x' DA' DR' Dx'|A' R' x' f' Df'|n' Dn'];
  try (cbn in K0; contradiction); try (cbn in K'; contradiction); try solve [exfalso; shapes E].
all: try (cbn [erase] in E; injection E; intros; subst); try (constructor; now apply cqRefl).
- destruct K' as [(HA'&HB')]; destruct K as [(sA&[(HA&HB)]&->)|([(HA&HB)]&->)].
  + destruct (IU _ A A' _ ltac:(sizes) DA DA' HA HA' ltac:(assumption)) as [EA].
    destruct (IU _ B B' _ ltac:(sizes) DB DB' HB (cx_ty (cvC_1 (tyUniv _ _ _ HA) (ceUniv _ _ _ _ EA)) HB') ltac:(assumption)) as [EB].
    constructor; exact (le_eq e (cqProdSet _ _ _ _ _ _ HA EA EB)).
  + destruct (IT _ A A' ltac:(sizes) DA DA' HA HA' ltac:(assumption)) as [EA], (IU _ B B' _ ltac:(sizes) DB DB' HB (cx_ty (cvC_1 HA EA) HB') ltac:(assumption)) as [EB].
    constructor; exact (le_eq e (cqProdProp _ _ _ _ _ HA EA EB)).
- destruct K' as [(HA'&HB')]; destruct K as (sA&sB&[(HA&HB)]&->).
  destruct (IU _ A A' _ ltac:(sizes) DA DA' HA HA' ltac:(assumption)) as [EA].
  destruct (IU _ B B' _ ltac:(sizes) DB DB' HB (cx_ty (cvC_1 (tyUniv _ _ _ HA) (ceUniv _ _ _ _ EA)) HB') ltac:(assumption)) as [EB].
  constructor; exact (le_eq e (cqSig _ _ _ _ _ _ _ EA EB)).
- destruct K as ([((HA&Hx)&Hy)]&->), K' as (s'&[L']); destruct (tm_inv _ _ _ L') as (T0'&([((HA'&Hx')&Hy')]&->)&_).
  destruct (IT _ A A' ltac:(sizes) DA DA' HA HA' ltac:(assumption)) as [EA].
  destruct (IC _ x x' _ ltac:(sizes) Dx Dx' Hx (tmConv _ _ _ _ Hx' (ceSym _ _ _ EA)) ltac:(assumption)) as [Ex], (IC _ y y' _ ltac:(sizes) Dy Dy' Hy (tmConv _ _ _ _ Hy' (ceSym _ _ _ EA)) ltac:(assumption)) as [Ey].
  constructor; exact (le_eq e (cqId _ _ _ _ _ _ _ EA Ex Ey)).
- destruct K as ([((HA&HR)&Hx)]&->), K' as (s'&[L']); destruct (tm_inv _ _ _ L') as (T0'&([((HA'&HR')&Hx')]&->)&_).
  destruct (IT _ A A' ltac:(sizes) DA DA' HA HA' ltac:(assumption)) as [EA].
  destruct (IC _ x x' _ ltac:(sizes) Dx Dx' Hx (tmConv _ _ _ _ Hx' (ceSym _ _ _ EA)) ltac:(assumption)) as [Ex], (IC _ R R' _ ltac:(sizes) DR DR' HR (tmConv _ _ _ _ HR' (ceSym _ _ _ (cv_rel _ _ _ HA EA))) ltac:(assumption)) as [ER].
  constructor; exact (le_eq e (cqAcc _ _ _ _ _ _ _ EA ER Ex)).
- destruct (ne_ty _ _ Dn' K') as [s' [L']]; destruct (IN1 _ n n' _ _ Hk Dn Dn' H L' E) as [(M&_)]; constructor; exact M.
Qed.
(* a term whose type is a universe, up to cumulativity *)
Lemma C_ty k Γ A A' s s' T : SU k -> sz A + sz A' < k -> dnf A -> dnf A' -> [ Γ ⊢ A : tSort s ] -> [ Γ ⊢ A' : tSort s' ] -> le Γ (tSort s) T -> erase A = erase A' -> inhabited ([ Γ ⊢ A ≡ A' : T ]).
Proof. intros IU Hk D D' H H' e E; destruct (IU _ _ _ _ Hk D D' H (tyUniv _ _ _ H') E) as [M]; constructor; exact (le_eq e M). Qed.
Lemma step_C k : ST k -> SC k -> SN k -> SU k -> SC (S k).
Proof.
intros IT IC IN IU Γ t u T Hk D D' H H' E; pose proof (step_N _ IT IC IN) as IN1; pose proof (step_U _ IT IC IN IU) as IU1.
(* types which are terms of a universe *)
assert (small : forall s s' Z', [ Γ ⊢ t : tSort s ] -> le Γ (tSort s) T -> [ Γ ⊢ u : tSort s' ] -> le Γ (tSort s') Z' -> inhabited ([ Γ ⊢ t ≡ u : T ])).
{ intros s s' Z' L e L' _; exact (C_ty _ _ _ _ _ _ _ IU1 Hk D D' L L' e E). }
destruct D as [s|A B DA DB|A t Dt| | |n Dn|s|A B DA DB|A B a b Da Db|A x y DA Dx Dy|A x DA Dx|A DA|A t DA Dt|A R x DA DR Dx|A R x f Df|n Dn];
  destruct D' as [s'|A' B' DA' DB'|A' t' Dt'| | |n' Dn'|s'|A' B' DA' DB'|A' B' a' b' Da' Db'|A' x' y' DA' Dx' Dy'|A' x' DA' Dx'|A' DA'|A' t' DA' Dt'|A' R' x' DA' DR' Dx'|A' R' x' f' Df'|n' Dn'];
  try solve [exfalso; shapes E].
all: try (cbn [erase] in E; injection E; intros; subst).
- constructor; now apply cqRefl.
- destruct (tm_inv _ _ _ H) as (T0&K&[e]), (tm_inv _ _ _ H') as (T0'&K'&[e']); cbn in K, K'.
  assert (KU : forall Z A B, prem Γ (tProd A B) Z -> exists s, Z = tSort s /\ inhabited ([ Γ ⊢ tProd A B : tSort s ])).
  { intros Z C C' [(sA&[(HA&HB)]&->)|([(HA&HB)]&->)]; eexists; (split; [reflexivity|constructor]); [eapply tmProdSet; eassumption|now apply tmProdProp]. }
  destruct (KU _ _ _ K) as (s&->&[L]), (KU _ _ _ K') as (s'&->&[L']); exact (small _ _ _ L e L' e').
- destruct (lam_dom _ _ _ _ H) as (B&[(((HA&Ht)&HB)&ET)]), (lam_dom _ _ _ _ H') as (B'&[(((HA'&Ht')&HB')&ET')]); destruct (prod_inj _ _ _ _ _ (ceTrans _ _ _ _ ET (ceSym _ _ _ ET'))) as [(EA&EB)].
  destruct (IC _ t t' _ ltac:(sizes) Dt Dt' Ht (tmConv _ _ _ _ (cx_tm (cvC_1 HA EA) Ht') (ceSym _ _ _ EB)) (lam_lam _ _ _ _ Dt Dt' E)) as [Et].
  constructor; exact (cqConv _ _ _ _ _ (cqLam _ _ _ _ _ _ _ HA (ceRefl _ _ HA) EA Et) ET).
- exfalso; destruct (lam_dom _ _ _ _ H) as (B&[(_&ET)]), (pair_dom _ _ _ _ _ _ H') as [(_&ET')]; exact (prod_sig _ _ _ _ _ (ceTrans _ _ _ _ ET (ceSym _ _ _ ET'))).
- eapply C_lam_ne; eassumption.
- constructor; now apply cqRefl.
- constructor; now apply cqRefl.
- destruct (tm_inv _ _ _ H) as (T0&([Hn]&->)&[e]), (tm_inv _ _ _ H') as (T0'&([Hn']&->)&_); destruct (IC _ n n' _ ltac:(sizes) Dn Dn' Hn Hn' ltac:(assumption)) as [En]; constructor; exact (le_eq e (cqSucc _ _ _ En)).
- constructor; now apply cqRefl.
- destruct (tm_inv _ _ _ H) as (T0&(sA&sB&[(HA&HB)]&->)&[e]), (tm_inv _ _ _ H') as (T0'&(sA'&sB'&[(HA'&HB')]&->)&[e']).
  exact (small _ _ _ (tmSig _ _ _ _ _ HA HB) e (tmSig _ _ _ _ _ HA' HB') e').
- exfalso; destruct (lam_dom _ _ _ _ H') as (B1&[(_&ET)]), (pair_dom _ _ _ _ _ _ H) as [(_&ET')]; exact (prod_sig _ _ _ _ _ (ceTrans _ _ _ _ ET (ceSym _ _ _ ET'))).
- destruct (pair_dom _ _ _ _ _ _ H) as [((((HA&HB)&Ha)&Hb)&ET)], (pair_dom _ _ _ _ _ _ H') as [((((HA'&HB')&Ha')&Hb')&ET')]; destruct (sig_inj _ _ _ _ _ (ceTrans _ _ _ _ ET (ceSym _ _ _ ET'))) as [(EA&EB)].
  destruct (pair_pair _ _ _ _ _ _ _ _ Da Da' E) as [E1 E2]; destruct (IC _ a a' _ ltac:(sizes) Da Da' Ha (tmConv _ _ _ _ Ha' (ceSym _ _ _ EA)) E1) as [Ea]; destruct (sub1 _ _ _ _ _ _ EB Ea) as [EC].
  destruct (IC _ b b' _ ltac:(sizes) Db Db' Hb (tmConv _ _ _ _ Hb' (ceSym _ _ _ EC)) E2) as [Eb].
  constructor; exact (cqConv _ _ _ _ _ (cqPair _ _ _ _ _ _ _ _ _ _ _ (ceRefl _ _ HA) EA (ceRefl _ _ HB) EB Ea Eb) ET).
- match goal with Da : dnf a, Db : dnf b, Dn : dne n' |- _ => exact (C_pair_ne _ _ _ _ _ _ _ _ IC Hk Da Db Dn H H' E) end.
- destruct (tm_inv _ _ _ H) as (T0&([((HA&Hx)&Hy)]&->)&[e]), (tm_inv _ _ _ H') as (T0'&([((HA'&Hx')&Hy')]&->)&[e']).
  exact (small _ _ _ (tmId _ _ _ _ HA Hx Hy) e (tmId _ _ _ _ HA' Hx' Hy') e').
- destruct (tm_inv _ _ _ H) as (T0&([(HA&Hx)]&->)&[e]), (tm_inv _ _ _ H') as (T0'&([(HA'&Hx')]&->)&[e']); lcv e; lcv e'; destruct (id_inj _ _ _ _ _ _ _ (ceTrans _ _ _ _ e (ceSym _ _ _ e'))) as [((EA&Ex)&_)].
  constructor; exact (cqConv _ _ _ _ _ (cqIdRefl _ _ _ _ _ EA Ex) e).
- destruct (tm_inv _ _ _ H) as (T0&[]&_).
- destruct (tm_inv _ _ _ H) as (T0&[]&_).
- destruct (tm_inv _ _ _ H) as (T0&([((HA&HR)&Hx)]&->)&[e]), (tm_inv _ _ _ H') as (T0'&([((HA'&HR')&Hx')]&->)&[e']).
  exact (small _ _ _ (tmAcc _ _ _ _ HA HR Hx) e (tmAcc _ _ _ _ HA' HR' Hx') e').
- destruct (tm_inv _ _ _ H) as (T0&([(((HA&HR)&Hx)&Hf)]&->)&[e]), (tm_inv _ _ _ H') as (T0'&([(((HA'&HR')&Hx')&Hf')]&->)&[e']); lcv e; lcv e'; destruct (acc_inj _ _ _ _ _ _ _ (ceTrans _ _ _ _ e (ceSym _ _ _ e'))) as [((EA&ER)&Ex)].
  destruct (cT EA) as [KA], (cE ER) as [KR], (cE Ex) as [Kx]; destruct (inv_cv _ _ _ _ _ _ _ KA KR Kx) as [(_&EI)].
  destruct (IC _ f f' _ ltac:(sizes) Df Df' Hf (tmConv _ _ _ _ Hf' (ceSym _ _ _ EI)) ltac:(assumption)) as [Ef].
  constructor; exact (cqConv _ _ _ _ _ (cqAccIntro _ _ _ _ _ _ _ _ _ EA ER Ex Ef) e).
- apply inh_sym; match goal with Dn : dne n, Dt : dnf t' |- _ => exact (C_lam_ne _ _ _ _ _ _ IC (eq_ind _ (fun m => m < S k) Hk _ (PeanoNat.Nat.add_comm _ _)) Dt Dn H' H (eq_sym E)) end.
- apply inh_sym; match goal with Dn : dne n, Da : dnf a', Db : dnf b' |- _ => exact (C_pair_ne _ _ _ _ _ _ _ _ IC (eq_ind _ (fun m => m < S k) Hk _ (PeanoNat.Nat.add_comm _ _)) Da Db Dn H' H (eq_sym E)) end.
- destruct (IN1 _ n n' _ _ Hk Dn Dn' H H' E) as [(En&_)]; constructor; exact En.
Qed.
Lemma step_T k : ST k -> SC k -> SN k -> SU k -> ST (S k).
Proof.
intros IT IC IN IU Γ A0 A0' Hk D D' H H' E; pose proof (step_U _ IT IC IN IU) as IU1; pose proof (ty_inv' _ _ H) as K; pose proof (ty_inv' _ _ H') as K'.
(* types which are terms of a universe *)
assert (small : forall s, [ Γ ⊢ A0 : tSort s ] -> inhabited ([ Γ ⊢ A0 ≡ A0' ])).
{ intros s L; destruct (IU1 _ _ _ _ Hk D D' L H' E) as [M]; constructor; exact (ceUniv _ _ _ _ M). }
destruct D as [s|A B DA DB|A t Dt| | |n Dn|s|A B DA DB|A B a b Da Db|A x y DA Dx Dy|A x DA Dx|A DA|A t DA Dt|A R x DA DR Dx|A R x f Df|n Dn];
  destruct D' as [s'|A' B' DA' DB'|A' t' Dt'| | |n' Dn'|s'|A' B' DA' DB'|A' B' a' b' Da' Db'|A' x' y' DA' Dx' Dy'|A' x' DA' Dx'|A' DA'|A' t' DA' Dt'|A' R' x' DA' DR' Dx'|A' R' x' f' Df'|n' Dn'];
  try (cbn in K; contradiction); try (cbn in K'; contradiction); try solve [exfalso; shapes E].
all: try (cbn [erase] in E; injection E; intros; subst); try (constructor; now apply ceRefl).
- destruct K as [(HA&HB)], K' as [(HA'&HB')]; destruct (IT _ A A' ltac:(sizes) DA DA' HA HA' ltac:(assumption)) as [EA].
  destruct (IT _ B B' ltac:(sizes) DB DB' HB (cx_ty (cvC_1 HA EA) HB') ltac:(assumption)) as [EB]; constructor; exact (ceProd _ _ _ _ _ HA EA EB).
- destruct K as [(HA&HB)], K' as [(HA'&HB')]; destruct (IT _ A A' ltac:(sizes) DA DA' HA HA' ltac:(assumption)) as [EA].
  destruct (IT _ B B' ltac:(sizes) DB DB' HB (cx_ty (cvC_1 HA EA) HB') ltac:(assumption)) as [EB]; constructor; exact (ceSig _ _ _ _ _ EA EB).
- destruct K as [s [L]]; exact (small _ L).
- destruct K as [s [L]]; exact (small _ L).
- destruct (ne_ty _ _ Dn K) as [s [L]]; exact (small _ L).
Qed.
Lemma sound k : ST k /\ SC k /\ SN k /\ SU k.
Proof.
induction k as [|k (IT&IC&IN&IU)]; [split; [|split; [|split]]; repeat intro; lia|].
exact (conj (step_T _ IT IC IN IU) (conj (step_C _ IT IC IN IU) (conj (step_N _ IT IC IN) (step_U _ IT IC IN IU)))).
Qed.
Theorem nf_sound Γ t u T : dnf t -> dnf u -> [ Γ ⊢ t : T ] -> [ Γ ⊢ u : T ] -> eqnf t u -> inhabited ([ Γ ⊢ t ≡ u : T ]).
Proof. intros D D' H H' E; exact (proj1 (proj2 (sound _)) _ _ _ _ (PeanoNat.Nat.lt_succ_diag_r _) D D' H H' E). Qed.
Theorem nf_sound_ty Γ A B : dnf A -> dnf B -> [ Γ ⊢ A ] -> [ Γ ⊢ B ] -> eqnf A B -> inhabited ([ Γ ⊢ A ≡ B ]).
Proof. intros D D' H H' E; exact (proj1 (sound _) _ _ _ (PeanoNat.Nat.lt_succ_diag_r _) D D' H H' E). Qed.

(** * Decidability *)
(* for well-typed terms, conversion is the equality of normal forms *)
Theorem conv_iff Γ t u A : [ Γ ⊢ t : A ] -> [ Γ ⊢ u : A ] -> inhabited ([ Γ ⊢ t ≡ u : A ]) <-> cv t u.
Proof.
intros H H'; split; [intros [K]; exact (conv_tm _ _ _ _ K)|intros [[v w [R D] [R' D'] E]]].
destruct (subject_reduction _ _ _ _ _ H R) as [(E1&K1)], (subject_reduction _ _ _ _ _ H' R') as [(E2&K2)], (nf_sound _ _ _ _ D D' K1 K2 E) as [E3].
constructor; exact (cqTrans _ _ _ _ _ E1 (cqTrans _ _ _ _ _ E3 (cqSym _ _ _ _ E2))).
Qed.
Theorem conv_ty_iff Γ A B : [ Γ ⊢ A ] -> [ Γ ⊢ B ] -> inhabited ([ Γ ⊢ A ≡ B ]) <-> cv A B.
Proof.
intros H H'; split; [intros [K]; exact (conv_ty _ _ _ K)|intros [[v w [R D] [R' D'] E]]].
destruct (subject_reduction_ty _ _ _ _ H R) as [(E1&K1)], (subject_reduction_ty _ _ _ _ H' R') as [(E2&K2)], (nf_sound_ty _ _ _ D D' K1 K2 E) as [E3].
constructor; exact (ceTrans _ _ _ _ E1 (ceTrans _ _ _ _ E3 (ceSym _ _ _ E2))).
Qed.
(* normal forms can be computed from their mere existence *)
Definition nf_of t : (exists v, inhabited (isNf t v)) -> { v & isNf t v }.
Proof.
intros H; assert (Hk : exists k, eval true t k <> None) by (destruct H as [v [[R D]]]; destruct (bigstep_eval _ _ _ (dredalg_bigstep _ _ R D)) as [k e]; exists k; rewrite e; discriminate).
apply constructive_indefinite_ground_description_nat in Hk; [|intros k; destruct (eval true t k); [left; discriminate|now right]].
destruct Hk as [k Hk]; destruct (eval true t k) as [v|] eqn:e; [|now destruct Hk]; apply eval_bigstep in e; exists v; exact (Build_isNf _ _ (bigstep_dredalg _ _ _ e) (bigstep_dnf _ _ e)).
Defined.
Definition cv_dec t u : (exists v, inhabited (isNf t v)) -> (exists v, inhabited (isNf u v)) -> {cv t u} + {~ cv t u}.
Proof.
intros H H'; destruct (nf_of t H) as [v Hv], (nf_of u H') as [w Hw]; destruct (term_eq_dec (erase v) (erase w)) as [E|E]; [left; constructor; exact (Build_eqNf _ _ v w Hv Hw E)|right].
intros [[v' w' Hv' Hw' E']]; apply E; rewrite (isNf_irr _ _ _ Hv Hv'), (isNf_irr _ _ _ Hw Hw'); exact E'.
Defined.
Theorem conv_dec Γ t u A : [ Γ ⊢ t : A ] -> [ Γ ⊢ u : A ] -> {inhabited ([ Γ ⊢ t ≡ u : A ])} + {~ inhabited ([ Γ ⊢ t ≡ u : A ])}.
Proof. intros H H'; destruct (cv_dec t u (norm_tm _ _ _ H) (norm_tm _ _ _ H')) as [K|K]; [left|right]; rewrite (conv_iff _ _ _ _ H H'); exact K. Defined.
Theorem conv_ty_dec Γ A B : [ Γ ⊢ A ] -> [ Γ ⊢ B ] -> {inhabited ([ Γ ⊢ A ≡ B ])} + {~ inhabited ([ Γ ⊢ A ≡ B ])}.
Proof. intros H H'; destruct (cv_dec A B (norm_ty _ _ H) (norm_ty _ _ H')) as [K|K]; [left|right]; rewrite (conv_ty_iff _ _ _ H H'); exact K. Defined.
Definition results := (@nf_sound, @nf_sound_ty, @conv_iff, @conv_ty_iff, @conv_dec, @conv_ty_dec).
Print Assumptions results.
