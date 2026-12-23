(* Main results: canonicity and consistency, and the normalisation of relevant terms, even open ones, from the fundamental lemma. *)
From Stdlib Require Import ConstructiveEpsilon.
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Import LR Subst Irr Valid Sem Rules Nat Empty Id Sig Typing Fund.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, sc, bot, bot_dec).

(* the parts of the fundamental lemma *)
Definition fund_ctx Γ (H : [ ⊢ Γ ]) : IdE Γ := Datatypes.fst fundamental Γ H.
Definition fund_ty Γ s A (H : [ Γ ⊢ A @ s ]) : ETy Γ s A A := Datatypes.fst (Datatypes.snd fundamental) _ _ _ H.
Definition fund_tm Γ s t A (H : [ Γ ⊢ t : A @ s ]) : ETm Γ s t t A := Datatypes.fst (Datatypes.snd (Datatypes.snd fundamental)) _ _ _ _ H.
Definition fund_cty Γ s A B (H : [ Γ ⊢ A ≡ B @ s ]) : ETy Γ s A B := Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd fundamental))) _ _ _ _ H.
Definition fund_ctm Γ s t u A (H : [ Γ ⊢ t ≡ u : A @ s ]) : ETm Γ s t u A := Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd fundamental))) _ _ _ _ _ H.

(** * Normalisation and convertibility, in any context *)
(* convertible relevant terms have normal forms, which are equal up to proofs and annotations *)
Lemma inst_id (Γ : context) G (r : env G) t : scoped (length Γ) t -> (forall n, n < length Γ -> et (r n) = tRel n) -> inst r t = t.
Proof. intros H E; exact (H _ E). Qed.
Theorem conv_tm Γ t u A : [ Γ ⊢ t ≡ u : A @ set ] -> inhabited (eqNf t u).
Proof.
intros H; destruct (fund_ctx _ (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd wf_ctx))) _ _ _ _ _ H)) as (G&r&Hr&Hn).
destruct (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd typing_scoped))) _ _ _ _ _ H) as [S1 S2].
destruct (tm_cv _ _ _ _ (fund_ctm _ _ _ _ _ H) _ r r Hr (proj1 Hr)) as (_&_&K); rewrite (inst_id _ _ _ _ S1 Hn), (inst_id _ _ _ _ S2 Hn) in K; exact K.
Qed.
Theorem conv_ty Γ s A B : [ Γ ⊢ A ≡ B @ s ] -> inhabited (eqNf A B).
Proof.
intros H; destruct (fund_ctx _ (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd wf_ctx))) _ _ _ _ H)) as (G&r&Hr&Hn).
destruct (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd typing_scoped))) _ _ _ _ H) as [S1 S2].
destruct (ty_cv _ _ _ _ (fund_cty _ _ _ _ H) _ r r Hr (proj1 Hr)) as (_&_&K); rewrite (inst_id _ _ _ _ S1 Hn), (inst_id _ _ _ _ S2 Hn) in K; exact K.
Qed.
Theorem norm_tm Γ t A : [ Γ ⊢ t : A @ set ] -> exists v, inhabited (isNf t v).
Proof. intros H; destruct (conv_tm _ _ _ _ (cqRefl _ _ _ _ H)) as [[v _ Hv _ _]]; now exists v. Qed.
Theorem norm_ty Γ s A : [ Γ ⊢ A @ s ] -> exists v, inhabited (isNf A v).
Proof. intros H; destruct (conv_ty _ _ _ _ (ceRefl _ _ _ H)) as [[v _ Hv _ _]]; now exists v. Qed.

(** * Consistency *)
(* the closed world has no neutral terms *)
Lemma no_bot : bot ε -> False. Proof. intros H; exact (H eq_refl). Qed.
Theorem consistency_empty t s : [ ε ⊢ t : tEmpty s @ s ] -> False.
Proof.
intros H; destruct id_nil as (G&r&Hr&Hn) eqn:e; injection e; intros _ <-.
exact (no_bot (empty_bot _ _ _ _ (proj2 (proj2 (empty_V2 _ _ _ _ (fund_tm _ _ _ _ H) _ _ Hr))))).
Qed.
(* falsity, as the product of all propositions *)
Definition Fls := tProd (tSort prop) set (tRel 0).
Lemma Fls_cod s : [ (ε ,, tSort s @ set) ⊢ tRel 0 : tSort s @ set ].
Proof. exact (tmVar (ε ,, tSort s @ set) 0 (tSort s) set (cCons _ _ _ cNil (tySort _ s cNil)) (in_here ε (tSort s) set)). Qed.
Lemma Fls_ty : [ ε ⊢ Fls : tSort prop @ set ].
Proof. exact (tmProdProp _ _ _ _ (tySort _ prop cNil) (Fls_cod prop)). Qed.
Lemma consistency_all s t : [ ε ⊢ t : tProd (tSort s) set (tRel 0) @ s ] -> False.
Proof. intros H; exact (consistency_empty _ _ (tmApp _ _ _ _ _ _ _ (tySort _ s cNil) (tyUniv _ _ _ (Fls_cod s)) H (tmEmpty _ s cNil))). Qed.
Theorem consistency t : [ ε ⊢ t : Fls @ prop ] -> False. Proof. exact (consistency_all prop t). Qed.
Theorem consistency_set t : [ ε ⊢ t : tProd (tSort set) set (tRel 0) @ set ] -> False. Proof. exact (consistency_all set t). Qed.

(** * Canonicity *)
(* evaluation is a function, so that normal forms can be extracted from their mere existence *)
Lemma nf_ex t v : inhabited ([t ⇊ v]) -> [t ⇊ v].
Proof.
intros H; assert (Hk : exists k, eval true t k <> None) by (destruct H as [H]; destruct (bigstep_eval _ _ _ H) as [k e]; exists k; rewrite e; discriminate).
apply constructive_indefinite_ground_description_nat in Hk; [|intros k; destruct (eval true t k); [left; discriminate|now right]].
destruct Hk as [k Hk]; destruct (eval true t k) as [u|] eqn:e; [|now destruct Hk]; apply eval_bigstep in e.
assert (E : u = v) by (destruct H as [H]; exact (bigstep_det _ _ _ _ e H)); now subst.
Qed.
Fixpoint to_nat (v : num) : nat := match v with vZ => 0 | vS v => S (to_nat v) | vN => 0 end.
Lemma nrel_closed v : forall t, nrel ε v t t -> inhabited ([t ⇊ qNat (to_nat v)]).
Proof.
assert (K : forall t t' u, [t ⤳* t'] -> [t' ⇊ u] -> [t ⇊ u]).
{ intros t t' u R H; destruct (isNf_exp _ _ _ R (Build_isNf _ _ (bigstep_dredalg _ _ _ H) (bigstep_dnf _ _ H))); now apply dredalg_bigstep. }
induction v as [|v IH|]; intros t H; cbn [to_nat qNat].
- destruct H as (_&_&[R]&_); constructor; refine (K _ _ _ R _); constructor.
- destruct H as (_&_&m&m'&[R]&[R']&H); pose proof (Basics.wh_det _ _ _ R R' ltac:(constructor) ltac:(constructor)) as e; injection e; intros; subst m'.
  destruct (IH m H) as [IH']; constructor; refine (K _ _ _ R _); now constructor.
- destruct (no_bot (Basics.N0_bot _ _ _ H)).
Qed.
Theorem canonicity t : [ ε ⊢ t : tNat @ set ] -> ∑ n : nat, [t ⇊ qNat n].
Proof.
intros H; pose (r := (fun n => zE ε) : env ε); assert (Hr : VE ε r) by (split; [intros n; exact (zE_ok ε)|exact I]); set (e := fund_tm _ _ _ _ H).
exists (to_nat (nv e ε r Hr)); apply nf_ex; apply nrel_closed.
pose proof (nv_ok _ _ e _ _ Hr) as K; rewrite (inst_id ε _ _ _ (Datatypes.fst (Datatypes.snd (Datatypes.snd typing_scoped)) _ _ _ _ H)) in K; [exact K|intros n Hn; destruct (PeanoNat.Nat.nlt_0_r _ Hn)].
Qed.
(* the sides of a closed equality are convertible: equality reflects conversion in the empty context *)
Theorem canonicity_id A x y e : [ ε ⊢ x : A @ set ] -> [ ε ⊢ y : A @ set ] -> [ ε ⊢ e : tId A x y @ prop ] -> inhabited (eqNf x y).
Proof.
intros Kx Ky H; pose (r := (fun n => zE ε) : env ε); assert (Hr : VE ε r) by (split; [intros n; exact (zE_ok ε)|exact I]).
assert (E : forall t, scoped 0 t -> inst r t = t) by (intros t Ht; apply (inst_id ε _ _ _ Ht); intros n Hn; destruct (PeanoNat.Nat.nlt_0_r _ Hn)).
destruct (tm_ok (fund_tm _ _ _ _ H) _ _ Hr) as [H1 _]; pose proof (pf_ok _ _ _ _ (fund_tm _ _ _ _ H) _ _ Hr) as H2.
destruct (LR_inv H1) as [(o&A'&Hred&_)|(_&V0&a&v&v'&HA&_&_&_&_&HQ)]; [inversion Hred|].
assert (HQ' : Q (pc0 (tmc (fund_tm ε prop e (tId A x y) H) ε r Hr)) (cId a (inst r x) v (inst r y) v')) by (apply q_sym; exact HQ).
destruct (holds_Q _ _ HQ' H2) as [B|K]; [destruct (no_bot B)|].
destruct (escape' _ _ _ (LR_wf _ _ _ _ _ _ HA) eq_refl K) as (_&_&K'); rewrite !Rh_id, !E in K'; [exact K'|..]; first [exact (Datatypes.fst (Datatypes.snd (Datatypes.snd typing_scoped)) _ _ _ _ Kx)|exact (Datatypes.fst (Datatypes.snd (Datatypes.snd typing_scoped)) _ _ _ _ Ky)].
Qed.
Print Assumptions norm_tm. Print Assumptions consistency. Print Assumptions consistency_set. Print Assumptions consistency_empty. Print Assumptions canonicity. Print Assumptions canonicity_id.
