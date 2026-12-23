(* Declarative typing is an instance of the generic interface. Beyond the rules, this needs only stability by weakening:
   conversions are judgements with both sides typed, and the model provides the instances which would need substitution. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Typing.

(** * Renamings *)
Notation rn := ren_term. Notation up1 ρ := (upRen_term_term ρ). Notation up2 ρ := (up1 (up1 ρ)).
Ltac nr := repeat change (@ren1 _ _ _ Ren_term) with ren_term in *; repeat change (@subst1 _ _ _ Subst_term) with subst_term in *.
Lemma rn_shf ρ t : rn (up1 ρ) (rn shift t) = rn shift (rn ρ t).
Proof. rewrite !renRen_term; now apply extRen_term. Qed.
Lemma rn_one ρ t a : rn ρ (subst_term (a..) t) = subst_term ((rn ρ a)..) (rn (up1 ρ) t).
Proof. rewrite substRen_term, renSubst_term; apply ext_term; now intros [|n]. Qed.
Lemma rn_two ρ t a b : rn ρ (subst_term (a .: b..) t) = subst_term (rn ρ a .: (rn ρ b)..) (rn (up2 ρ) t).
Proof. rewrite substRen_term, renSubst_term; apply ext_term; now intros [|[|n]]. Qed.
Lemma rn_up2 ρ t : rn (up2 (up1 ρ)) (rn (up2 shift) t) = rn (up2 shift) (rn (up2 ρ) t).
Proof. rewrite !renRen_term; apply extRen_term; now intros [|[|n]]. Qed.
Lemma rn_succ ρ P : rn ρ (elimSuccHypTy P) = elimSuccHypTy (rn (up1 ρ) P).
Proof. unfold elimSuccHypTy; cbn; f_equal; f_equal; nr; rewrite !renRen_term, substRen_term, renSubst_term; [idtac..|]; rewrite ?substRen_term; apply ext_term; now intros [|n]. Qed.
Lemma rn_rel ρ A : rn ρ (accRelTy A) = accRelTy (rn ρ A).
Proof. unfold accRelTy; cbn; nr; now rewrite rn_shf. Qed.
Lemma rn_inv ρ A R x : rn ρ (accInvTy A R x) = accInvTy (rn ρ A) (rn ρ R) (rn ρ x).
Proof. unfold accInvTy; cbn; nr; now rewrite !rn_shf. Qed.
Lemma rn_hyp ρ A R P : rn ρ (elimAccHypTy A R P) = elimAccHypTy (rn ρ A) (rn ρ R) (rn (up2 ρ) P).
Proof. unfold elimAccHypTy, accIhTy, accInvTy; cbn; nr; rewrite !rn_two; cbn; nr; now rewrite !rn_up2, !rn_shf. Qed.
Lemma rn_red ρ A R P F x f : rn ρ (accRed A R P F x f) = accRed (rn ρ A) (rn ρ R) (rn (up2 ρ) P) (rn ρ F) (rn ρ x) (rn ρ f).
Proof. exact (accRed_ren _ _ _ _ _ _ ρ). Qed.

(** * Weakening *)
Definition Rn (Δ : ctx) (ρ : nat -> nat) (Γ : ctx) : Type := forall n A, in_ct Γ n A -> in_ct Δ (ρ n) (rn ρ A).
Lemma Rn_up Δ ρ Γ A : Rn Δ ρ Γ -> Rn (Δ ,, rn ρ A)%ctx (up1 ρ) (Γ ,, A)%ctx.
Proof.
intros H n B Hn; remember (Γ ,, A)%ctx as G eqn:e; destruct Hn as [G' A'|G' A' B' n Hn]; injection e; intros; subst; nr; rewrite rn_shf; [exact (ct_here _ _)|exact (ct_there _ _ _ _ (H _ _ Hn))].
Qed.
(* the proof is by induction for any relation [Rn] between contexts which is stable by extension and gives the types of variables:
   it is used below for weakenings, and for the conversion of contexts *)
Section Ren.
Context (Rn : ctx -> (nat -> nat) -> ctx -> Type).
Context (Rn_up : forall Δ ρ Γ A, [ Δ ⊢ rn ρ A ] -> Rn Δ ρ Γ -> Rn (Δ ,, rn ρ A)%ctx (up1 ρ) (Γ ,, A)%ctx).
Context (Rn_var : forall Δ ρ Γ n A, [ ⊢ Δ ] -> Rn Δ ρ Γ -> in_ct Γ n A -> [ Δ ⊢ tRel (ρ n) : rn ρ A ]).
(* the types of a context can be renamed *)
Fixpoint Wk (Γ : ctx) : Type := match Γ with nil => unit | cons A Γ => Wk Γ * forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ Γ -> [ Δ ⊢ rn ρ A ] end.
Notation WT Γ A := (Wk Γ * forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ Γ -> [ Δ ⊢ rn ρ A ])%type.
Notation WE Γ t A := (Wk Γ * forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ Γ -> [ Δ ⊢ rn ρ t : rn ρ A ])%type.
Notation WcT Γ A B := (Wk Γ * forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ Γ -> [ Δ ⊢ rn ρ A ≡ rn ρ B ])%type.
Notation WcE Γ t u A := (Wk Γ * forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ Γ -> [ Δ ⊢ rn ρ t ≡ rn ρ u : rn ρ A ])%type.
(* the renaming of a premise, below at most two binders *)
Ltac push hD hR := lazymatch type of hD with [ ⊢ ?D ] => lazymatch type of hR with Rn _ ?r ?G =>
  try match goal with W : Wk (cext (cext G ?A) ?I) |- _ => pose proof (Datatypes.fst W : Wk (cext G A)) end;
  repeat match goal with
  | W : Wk (cext G ?A) |- _ => let hA := fresh "hA" in pose proof (Datatypes.snd W D r hD hR) as hA; cbn beta in hA;
      let hD' := fresh "hD" in pose proof (cCons _ _ hD hA) as hD'; let hR' := fresh "hR" in pose proof (Rn_up _ _ _ A hA hR) as hR'; 
      repeat match goal with
      | W' : Wk (cext (cext G A) ?I) |- _ => let hI := fresh "hI" in pose proof (Datatypes.snd W' _ _ hD' hR') as hI;
          let hD'' := fresh "hD" in pose proof (cCons _ _ hD' hI) as hD''; let hR'' := fresh "hR" in pose proof (Rn_up _ _ _ I hI hR') as hR'';
          repeat match goal with H : forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ (cext (cext G A) I) -> _ |- _ => specialize (H _ _ hD'' hR'') end; clear W' end;
      repeat match goal with H : forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ (cext G A) -> _ |- _ => specialize (H _ _ hD' hR') end; clear W end;
  repeat match goal with H : forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ G -> _ |- _ => specialize (H _ _ hD hR) end end end.
Hint Rewrite rn_shf rn_one rn_two rn_succ rn_rel rn_inv rn_hyp rn_red : rn.
Ltac norm := cbn [ren_term] in *; nr; repeat match goal with H : _ |- _ => progress (autorewrite with rn in H; cbn [ren_term] in H; nr) end; autorewrite with rn; cbn [ren_term]; nr; autorewrite with rn.
Theorem renaming : (forall Γ, [ ⊢ Γ ] -> Wk Γ) * ((forall Γ A, [ Γ ⊢ A ] -> WT Γ A) * ((forall Γ t A, [ Γ ⊢ t : A ] -> WE Γ t A) *
  ((forall Γ A B, [ Γ ⊢ A ≡ B ] -> WcT Γ A B) * (forall Γ t u A, [ Γ ⊢ t ≡ u : A ] -> WcE Γ t u A)))).
Proof.
apply (typing_r Wk (fun Γ A => WT Γ A) (fun Γ t A => WE Γ t A) (fun Γ A B => WcT Γ A B) (fun Γ t u A => WcE Γ t u A)); intros.
1: exact tt.
1: assumption.
all: repeat match goal with H : (Wk _ * _)%type |- _ => destruct H end.
all: split; [assumption||match goal with W : Wk (cext _ _) |- _ => exact (Datatypes.fst W) | W : Wk (cext (cext _ _) _) |- _ => exact (Datatypes.fst (Datatypes.fst W)) end|].
all: intros Δ ρ hD hR; push hD hR; norm.
all: try solve [econstructor; eassumption].
- eapply Rn_var; eassumption.
Qed.
End Ren.
Definition weakening := renaming Rn (fun Δ ρ Γ A _ => Rn_up Δ ρ Γ A) (fun Δ ρ Γ n A hD hR H => tmVar Δ (ρ n) _ hD (hR n A H)).
Lemma er_Rn D G (w : D ≤ G) : Rn (er D) w (er G).
Proof. intros n A H; destruct (in_ct_er _ _ _ H) as [s K]; exact (er_in _ _ _ _ (in_ctx_wk _ _ _ _ _ w K)). Qed.

(** * Derived conversions *)
Lemma sh_ty Γ A B : [ Γ ⊢ A ] -> [ Γ ⊢ B ] -> [ (Γ ,, A)%ctx ⊢ rn shift B ].
Proof.
intros HA HB; refine (Datatypes.snd (Datatypes.fst (Datatypes.snd weakening) _ _ HB) _ shift (cCons _ _ (Datatypes.fst (Datatypes.snd wf_ctx) _ _ HA) HA) _); intros n C H; exact (ct_there _ _ _ _ H).
Qed.
Lemma sh_cv Γ A B C : [ Γ ⊢ A ] -> [ Γ ⊢ B ≡ C ] -> [ (Γ ,, A)%ctx ⊢ rn shift B ≡ rn shift C ].
Proof.
intros HA HB; refine (Datatypes.snd (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd weakening))) _ _ _ HB) _ shift (cCons _ _ (Datatypes.fst (Datatypes.snd wf_ctx) _ _ HA) HA) _); intros n D H; exact (ct_there _ _ _ _ H).
Qed.
(* the conversion of contexts, as a renaming by the identity *)
Definition Cn (Δ : ctx) (ρ : nat -> nat) (Γ : ctx) : Type := forall n A, in_ct Γ n A -> [ Δ ⊢ tRel (ρ n) : rn ρ A ].
Lemma Cn_up Δ ρ Γ A : [ Δ ⊢ rn ρ A ] -> Cn Δ ρ Γ -> Cn (Δ ,, rn ρ A)%ctx (up1 ρ) (Γ ,, A)%ctx.
Proof.
intros HA H n B Hn; pose proof (cCons _ _ (Datatypes.fst (Datatypes.snd wf_ctx) _ _ HA) HA) as HD.
remember (Γ ,, A)%ctx as G eqn:e; destruct Hn as [G' A'|G' A' B' n Hn]; injection e; intros; subst; nr; rewrite rn_shf; [exact (tmVar _ _ _ HD (ct_here _ _))|].
refine (Datatypes.snd (Datatypes.fst (Datatypes.snd (Datatypes.snd weakening)) _ _ _ (H _ _ Hn)) _ shift HD _); intros m C K; exact (ct_there _ _ _ _ K).
Qed.
Lemma ctx_cv Γ A A' B C : [ Γ ⊢ A ] -> [ Γ ⊢ A' ] -> [ Γ ⊢ A ≡ A' ] -> [ (Γ ,, A)%ctx ⊢ B ≡ C ] -> [ (Γ ,, A')%ctx ⊢ B ≡ C ].
Proof.
intros HA HA' E H; pose proof (cCons _ _ (Datatypes.fst (Datatypes.snd wf_ctx) _ _ HA') HA') as HD.
pose proof (Datatypes.snd (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd (renaming Cn Cn_up (fun Δ ρ Γ n A _ h K => h n A K))))) _ _ _ H) _ (fun n => n) HD) as K.
rewrite !(rinstId'_term) in K; apply K; intros n D Hn; rewrite rinstId'_term; remember (Γ ,, A)%ctx as G eqn:e; destruct Hn as [G' A0|G' A0 B' n Hn]; injection e; intros; subst.
- exact (tmConv _ _ _ _ (tmVar _ _ _ HD (ct_here _ _)) (ceSym _ _ _ (sh_cv _ _ _ _ HA' E))).
- exact (tmVar _ _ _ HD (ct_there _ _ _ _ Hn)).
Qed.
Lemma cv_rel Γ A B : [ Γ ⊢ A ] -> [ Γ ⊢ A ≡ B ] -> [ Γ ⊢ accRelTy A ≡ accRelTy B ].
Proof.
intros HA H; pose proof (sh_ty _ _ _ HA HA) as K; refine (ceProd _ _ _ _ _ HA H (ceProd _ _ _ _ _ K (sh_cv _ _ _ _ HA H) (ceRefl _ _ (tySort _ _ (cCons _ _ (Datatypes.fst (Datatypes.snd wf_ctx) _ _ K) K))))).
Qed.

(** * The instance *)
Definition dT Γ A B : Type := [ Γ ⊢ A ] * [ Γ ⊢ B ] * [ Γ ⊢ A ≡ B ].
Definition dE Γ A t u : Type := [ Γ ⊢ t : A ] * [ Γ ⊢ u : A ] * [ Γ ⊢ t ≡ u : A ].
Definition dN Γ A t u : Type := whne t * whne u * dE Γ A t u.
Definition dR Γ A t u : Type := [t ⤳* u] * dE Γ A t u.
Lemma dE_app Γ A B f g a b : dT Γ A A -> dT (Γ ,, A)%ctx B B -> dE Γ (tProd A B) f g -> dE Γ A a b -> dT Γ B[a..] B[b..] -> dE Γ B[a..] (tApp f a) (tApp g b).
Proof.
intros ((HA&_)&_) ((HB&_)&_) ((Hf&Hg)&Hfg) ((Ha&Hb)&Hab) (_&E); split; [split|].
- exact (tmApp _ _ _ _ _ HA HB Hf Ha).
- exact (tmConv _ _ _ _ (tmApp _ _ _ _ _ HA HB Hg Hb) (ceSym _ _ _ E)).
- exact (cqApp _ _ _ _ _ _ _ HA HB Hfg Hab).
Qed.
Lemma dE_snd Γ A B p q : dT Γ A A -> dT (Γ ,, A)%ctx B B -> dE Γ (tSig A B) p q -> dT Γ B[(tFst p)..] B[(tFst q)..] -> dE Γ B[(tFst p)..] (tSnd p) (tSnd q).
Proof.
intros ((HA&_)&_) ((HB&_)&_) ((Hf&Hg)&Hfg) (_&E); split; [split|].
- exact (tmSnd _ _ _ _ HA HB Hf).
- exact (tmConv _ _ _ _ (tmSnd _ _ _ _ HA HB Hg) (ceSym _ _ _ E)).
- exact (cqSnd _ _ _ _ _ HA HB Hfg).
Qed.
Lemma dE_fst Γ A B p q : dT Γ A A -> dT (Γ ,, A)%ctx B B -> dE Γ (tSig A B) p q -> dE Γ A (tFst p) (tFst q).
Proof. intros ((HA&_)&_) ((HB&_)&_) ((Hf&Hg)&Hfg); split; [split|]; [exact (tmFst _ _ _ _ HA HB Hf)|exact (tmFst _ _ _ _ HA HB Hg)|exact (cqFst _ _ _ _ _ HA HB Hfg)]. Qed.
Lemma dE_conv Γ A B t u : dE Γ A t u -> [ Γ ⊢ A ≡ B ] -> dE Γ B t u.
Proof. intros ((H1&H2)&H3) E; split; [split|]; [exact (tmConv _ _ _ _ H1 E)|exact (tmConv _ _ _ _ H2 E)|exact (cqConv _ _ _ _ _ H3 E)]. Qed.
Lemma dE_nat Γ P P' a a' b b' n n' : dT (Γ ,, tNat)%ctx P P' -> dT Γ P[tZero..] P'[tZero..] -> dT Γ (elimSuccHypTy P) (elimSuccHypTy P') ->
  dE Γ P[tZero..] a a' -> dE Γ (elimSuccHypTy P) b b' -> dE Γ tNat n n' -> dT Γ P[n..] P'[n'..] -> dE Γ P[n..] (tNatElim P a b n) (tNatElim P' a' b' n').
Proof.
intros ((HP&HP')&EP) (_&E0) (_&ES) ((Ha&Ha')&Ea) ((Hb&Hb')&Eb) ((Hn&Hn')&En) (_&E); split; [split|].
- exact (tmElim _ _ _ _ _ HP Ha Hb Hn).
- exact (tmConv _ _ _ _ (tmElim _ _ _ _ _ HP' (tmConv _ _ _ _ Ha' E0) (tmConv _ _ _ _ Hb' ES) Hn') (ceSym _ _ _ E)).
- exact (cqElim _ _ _ _ _ _ _ _ _ EP Ea Eb En).
Qed.
Lemma dE_emp Γ s P P' e e' : dT (Γ ,, tEmpty s)%ctx P P' -> dE Γ (tEmpty s) e e' -> dT Γ P[e..] P'[e'..] -> dE Γ P[e..] (tEmptyElim P e) (tEmptyElim P' e').
Proof.
intros ((HP&HP')&EP) ((He&He')&Ee) (_&E); split; [split|].
- exact (tmEmptyElim _ _ _ _ HP He).
- exact (tmConv _ _ _ _ (tmEmptyElim _ _ _ _ HP' He') (ceSym _ _ _ E)).
- exact (cqEmptyElim _ _ _ _ _ _ EP Ee).
Qed.
Section Acc.
Context {Γ : ctx} {A A' R R' x x' : term} (HA : dT Γ A A') (HR : dE Γ (accRelTy A) R R') (Hx : dE Γ A x x').
Lemma dR' : [ Γ ⊢ R' : accRelTy A' ].
Proof. destruct HA as ((KA&_)&E), HR as ((_&K)&_); exact (tmConv _ _ _ _ K (cv_rel _ _ _ KA E)). Qed.
Lemma dx' : [ Γ ⊢ x' : A' ]. Proof. destruct HA as (_&E), Hx as ((_&K)&_); exact (tmConv _ _ _ _ K E). Qed.
Lemma dE_acc : dE Γ (tSort prop) (tAcc A R x) (tAcc A' R' x').
Proof.
pose proof dR'; pose proof dx'; destruct HA as ((KA&KA')&EA), HR as ((KR&_)&ER), Hx as ((Kx&_)&Ex); split; [split|].
- exact (tmAcc _ _ _ _ KA KR Kx).
- now apply tmAcc.
- exact (cqAcc _ _ _ _ _ _ _ EA ER Ex).
Qed.
Lemma dE_intro f f' : dT Γ (accInvTy A R x) (accInvTy A' R' x') -> dE Γ (accInvTy A R x) f f' -> dE Γ (tAcc A R x) (tAccIntro A R x f) (tAccIntro A' R' x' f').
Proof.
intros (_&EI) ((Hf&Hf')&Ef); pose proof dR'; pose proof dx'; pose proof dE_acc as (_&E); destruct HA as ((KA&KA')&EA), HR as ((KR&_)&ER), Hx as ((Kx&_)&Ex); split; [split|].
- exact (tmAccIntro _ _ _ _ _ KA KR Kx Hf).
- refine (tmConv _ _ _ _ (tmAccIntro _ _ _ _ _ KA' _ _ (tmConv _ _ _ _ Hf' EI)) (ceSym _ _ _ (ceUniv _ _ _ _ E))); assumption.
- exact (cqAccIntro _ _ _ _ _ _ _ _ _ EA ER Ex Ef).
Qed.
Lemma dE_accElim P P' F F' p p' : dT (Γ ,, A ,, accMotTy A R)%ctx P P' -> [ (Γ ,, A' ,, accMotTy A' R')%ctx ⊢ P' ] -> dT Γ (elimAccHypTy A R P) (elimAccHypTy A' R' P') ->
  dE Γ (elimAccHypTy A R P) F F' -> dE Γ (tAcc A R x) p p' -> dT Γ P[p .: x..] P'[p' .: x'..] -> dE Γ P[p .: x..] (tAccElim A R P F x p) (tAccElim A' R' P' F' x' p').
Proof.
intros ((HP&_)&EP) HP' (_&EH) ((HF&HF')&EF) ((Hp&Hp')&Ep) (_&E); pose proof dR'; pose proof dx'; pose proof dE_acc as (_&E0); destruct HA as ((KA&KA')&EA), HR as ((KR&_)&ER), Hx as ((Kx&_)&Ex); split; [split|].
- exact (tmAccElim _ _ _ _ _ _ _ KA KR HP HF Kx Hp).
- refine (tmConv _ _ _ _ (tmAccElim _ _ _ _ _ _ _ KA' _ HP' (tmConv _ _ _ _ HF' EH) _ (tmConv _ _ _ _ Hp' (ceUniv _ _ _ _ E0))) (ceSym _ _ _ E)); assumption.
- exact (cqAccElim _ _ _ _ _ _ _ _ _ _ _ _ _ EA ER EP EF Ex Ep).
Qed.
End Acc.
Section Id.
Context {Γ : ctx} {A A' x x' : term} (HA : dT Γ A A') (Hx : dE Γ A x x').
Lemma dE_id y y' : dE Γ A y y' -> dE Γ (tSort prop) (tId A x y) (tId A' x' y').
Proof.
intros Hy; pose proof (dx' HA Hx); pose proof (dx' HA Hy); destruct HA as ((KA&KA')&EA), Hx as ((Kx&_)&Ex), Hy as ((Ky&_)&Ey); split; [split|].
- now apply tmId.
- now apply tmId.
- now apply cqId.
Qed.
Lemma dE_rfl : dE Γ (tId A x x) (tRefl A x) (tRefl A' x').
Proof.
pose proof (dx' HA Hx); pose proof (dE_id _ _ Hx) as (_&E); destruct HA as ((KA&KA')&EA), Hx as ((Kx&_)&Ex); split; [split|].
- now apply tmRefl.
- refine (tmConv _ _ _ _ (tmRefl _ _ _ KA' _) (ceSym _ _ _ (ceUniv _ _ _ _ E))); assumption.
- now apply cqIdRefl.
Qed.
Lemma dE_idElim P P' h h' y y' e e' : dT (Γ ,, A ,, idMotTy A x)%ctx P P' -> [ (Γ ,, A' ,, idMotTy A' x')%ctx ⊢ P' ] -> dT Γ P[(tRefl A x) .: x..] P'[(tRefl A' x') .: x'..] ->
  dE Γ P[(tRefl A x) .: x..] h h' -> dE Γ A y y' -> dE Γ (tId A x y) e e' -> dT Γ P[e .: y..] P'[e' .: y'..] -> dE Γ P[e .: y..] (tIdElim A x P h y e) (tIdElim A' x' P' h' y' e').
Proof.
intros ((HP&_)&EP) HP' (_&EH) ((HF&HF')&EF) Hy ((Hp&Hp')&Ep) (_&E); pose proof (dx' HA Hx); pose proof (dx' HA Hy); pose proof (dE_id _ _ Hy) as (_&E0).
destruct HA as ((KA&KA')&EA), Hx as ((Kx&_)&Ex), Hy as ((Ky&_)&Ey); split; [split|].
- exact (tmIdElim _ _ _ _ _ _ _ KA Kx HP HF Ky Hp).
- refine (tmConv _ _ _ _ (tmIdElim _ _ _ _ _ _ _ KA' _ HP' (tmConv _ _ _ _ HF' EH) _ (tmConv _ _ _ _ Hp' (ceUniv _ _ _ _ E0))) (ceSym _ _ _ E)); assumption.
- exact (cqIdElim _ _ _ _ _ _ _ _ _ _ _ _ _ EA Ex EP EF Ey Ep).
Qed.
End Id.
Lemma rT {Γ A} : [ Γ ⊢ A ] -> dT Γ A A. Proof. intros H; exact (Datatypes.pair (Datatypes.pair H H) (ceRefl _ _ H)). Qed.
Lemma rE {Γ t A} : [ Γ ⊢ t : A ] -> dE Γ A t t. Proof. intros H; exact (Datatypes.pair (Datatypes.pair H H) (cqRefl _ _ _ H)). Qed.
Ltac un := repeat match goal with H : inhabited _ |- _ => destruct H as [H] end; try constructor.
Lemma red_two Γ A t u : [t ⤳* u] -> dE Γ A t u -> dR Γ A t u. Proof. exact (fun H K => Datatypes.pair H K). Qed.
Lemma one t u : [t ⤳ u] -> [t ⤳* u]. Proof. intros H; exact (redSuccAlg H redIdAlg). Qed.
Lemma wf_T {Γ A} : [ Γ ⊢ A ] -> [ ⊢ Γ ]. Proof. exact (Datatypes.fst (Datatypes.snd wf_ctx) _ _). Qed.
Lemma wf_E {Γ t A} : [ Γ ⊢ t : A ] -> [ ⊢ Γ ]. Proof. exact (Datatypes.fst (Datatypes.snd (Datatypes.snd wf_ctx)) _ _ _). Qed.
Lemma dT_sort Γ s A B : dE Γ (tSort s) A B -> dT Γ A B.
Proof. intros ((H1&H2)&H3); exact (Datatypes.pair (Datatypes.pair (tyUniv _ _ _ H1) (tyUniv _ _ _ H2)) (ceUniv _ _ _ _ H3)). Qed.

Lemma dE_sym {Γ A t u} : dE Γ A t u -> dE Γ A u t. Proof. intros ((H1&H2)&H3); exact (Datatypes.pair (Datatypes.pair H2 H1) (cqSym _ _ _ _ H3)). Qed.
Lemma dE_trans {Γ A t u v} : dE Γ A t u -> dE Γ A u v -> dE Γ A t v.
Proof. intros ((H1&_)&H3) ((_&K2)&K3); exact (Datatypes.pair (Datatypes.pair H1 K2) (cqTrans _ _ _ _ _ H3 K3)). Qed.
Lemma mkE {Γ A t u} : [ Γ ⊢ t : A ] -> [ Γ ⊢ u : A ] -> [ Γ ⊢ t ≡ u : A ] -> dE Γ A t u. Proof. exact (fun H K L => Datatypes.pair (Datatypes.pair H K) L). Qed.
Lemma mkT {Γ A B} : [ Γ ⊢ A ] -> [ Γ ⊢ B ] -> [ Γ ⊢ A ≡ B ] -> dT Γ A B. Proof. exact (fun H K L => Datatypes.pair (Datatypes.pair H K) L). Qed.
Lemma dE_eta Γ A B f g : [ Γ ⊢ A ] -> [ (Γ ,, A)%ctx ⊢ B ] -> [ Γ ⊢ f : tProd A B ] -> [ Γ ⊢ g : tProd A B ] ->
  [ (Γ ,, A)%ctx ⊢ tApp (rn shift f) (tRel 0) ≡ tApp (rn shift g) (tRel 0) : B ] -> dE Γ (tProd A B) f g.
Proof.
intros HA HB Hf Hg H; refine (mkE Hf Hg (cqTrans _ _ _ _ _ (cqSym _ _ _ _ (cqEta _ _ _ _ HA HB Hf)) (cqTrans _ _ _ _ _ _ (cqEta _ _ _ _ HA HB Hg)))).
exact (cqLam _ _ _ _ _ _ _ HA (ceRefl _ _ HA) (ceRefl _ _ HA) H).
Qed.
Lemma dE_etaS Γ A B p q : [ Γ ⊢ A ] -> [ (Γ ,, A)%ctx ⊢ B ] -> [ Γ ⊢ p : tSig A B ] -> [ Γ ⊢ q : tSig A B ] ->
  [ Γ ⊢ tFst p ≡ tFst q : A ] -> [ Γ ⊢ tSnd p ≡ tSnd q : B[(tFst p)..] ] -> dE Γ (tSig A B) p q.
Proof.
intros HA HB Hf Hg H H'; refine (mkE Hf Hg (cqTrans _ _ _ _ _ (cqSym _ _ _ _ (cqPairEta _ _ _ _ HA HB Hf)) (cqTrans _ _ _ _ _ _ (cqPairEta _ _ _ _ HA HB Hg)))).
exact (cqPair _ _ _ _ _ _ _ _ _ _ _ (ceRefl _ _ HA) (ceRefl _ _ HA) (ceRefl _ _ HB) (ceRefl _ _ HB) H H').
Qed.
Lemma dE_accElimR Γ A R P F x p p' : [ Γ ⊢ A ] -> [ Γ ⊢ R : accRelTy A ] -> [ (Γ ,, A ,, accMotTy A R)%ctx ⊢ P ] -> [ Γ ⊢ F : elimAccHypTy A R P ] -> [ Γ ⊢ x : A ] ->
  dE Γ (tAcc A R x) p p' -> dT Γ P[p .: x..] P[p' .: x..] -> dE Γ P[p .: x..] (tAccElim A R P F x p) (tAccElim A R P F x p').
Proof.
intros KA KR KP HF Kx ((H1&H2)&H3) (_&E); refine (mkE (tmAccElim _ _ _ _ _ _ _ KA KR KP HF Kx H1) (tmConv _ _ _ _ (tmAccElim _ _ _ _ _ _ _ KA KR KP HF Kx H2) (ceSym _ _ _ E)) _).
exact (cqAccElim _ _ _ _ _ _ _ _ _ _ _ _ _ (ceRefl _ _ KA) (cqRefl _ _ _ KR) (ceRefl _ _ KP) (cqRefl _ _ _ HF) (cqRefl _ _ _ Kx) H3).
Qed.
Lemma accRed_step Γ A R P F x A1 R1 x1 f : dT Γ A A1 -> dE Γ (accRelTy A) R R1 -> dE Γ A x x1 -> dT (Γ ,, A ,, accMotTy A R)%ctx P P ->
  [ Γ ⊢ F : elimAccHypTy A R P ] -> [ Γ ⊢ f : accInvTy A R x ] -> dT Γ (accInvTy A R x) (accInvTy A1 R1 x1) ->
  dT Γ P[(tAccIntro A R x f) .: x..] P[(tAccIntro A1 R1 x1 f) .: x..] -> [ Γ ⊢ accRed A R P F x f : P[(tAccIntro A R x f) .: x..] ] ->
  dE Γ P[(tAccIntro A1 R1 x1 f) .: x..] (tAccElim A R P F x (tAccIntro A1 R1 x1 f)) (accRed A R P F x f).
Proof.
intros HA HR Hx HP HF Hf HI HE HD; pose proof HA as ((KA&_)&_); pose proof HR as ((KR&_)&_); pose proof Hx as ((Kx&_)&_); pose proof HP as ((KP&_)&_); pose proof HE as (_&KE).
pose proof (dE_intro HA HR Hx _ _ HI (rE Hf)) as Hi.
pose proof (dE_accElimR _ _ _ _ _ _ _ _ KA KR KP HF Kx Hi HE) as K.
refine (dE_conv _ _ _ _ _ (dE_trans (dE_sym K) (mkE _ HD (cqAccBeta _ _ _ _ _ _ _ KA KR KP HF Kx Hf))) KE); exact (Datatypes.fst (Datatypes.fst K)).
Qed.
Lemma idBeta_step Γ A x P h y A1 z : dT Γ A A1 -> dE Γ A x z -> dE Γ A x y -> dT (Γ ,, A ,, idMotTy A x)%ctx P P -> [ Γ ⊢ h : P[(tRefl A x) .: x..] ] ->
  dT Γ P[(tRefl A x) .: x..] P[(tRefl A1 z) .: y..] -> dE Γ P[(tRefl A1 z) .: y..] (tIdElim A x P h y (tRefl A1 z)) h.
Proof.
intros HA Hz Hy ((KP&_)&_) Hh (_&KE); pose proof HA as ((KA&_)&_); pose proof Hz as ((Kx&_)&_); pose proof Hy as ((_&Ky)&Ey); pose proof (dE_id (rT KA) (rE Kx) _ _ Hy) as (_&E0).
pose proof (dE_rfl HA Hz) as ((H1&H2)&H3); refine (mkE (tmIdElim _ _ _ _ _ _ _ KA Kx KP Hh Ky (tmConv _ _ _ _ H2 (ceUniv _ _ _ _ E0))) (tmConv _ _ _ _ Hh KE) (cqConv _ _ _ _ _ (cqTrans _ _ _ _ _ (cqSym _ _ _ _ _) (cqIdBeta _ _ _ _ _ KA Kx KP Hh)) KE)).
exact (cqIdElim _ _ _ _ _ _ _ _ _ _ _ _ _ (ceRefl _ _ KA) (cqRefl _ _ _ Kx) (ceRefl _ _ KP) (cqRefl _ _ _ Hh) Ey H3).
Qed.
Lemma wkT {D G A} (w : D ≤ G) : wfC (er D) -> wfT (er G) A -> wfT (er D) (Pred.R w A).
Proof. intros HD H; exact (Datatypes.snd (Datatypes.fst (Datatypes.snd weakening) _ _ H) _ _ HD (er_Rn _ _ w)). Qed.
Lemma wkE {D G t A} (w : D ≤ G) : wfC (er D) -> wfE (er G) t A -> wfE (er D) (Pred.R w t) (Pred.R w A).
Proof. intros HD H; exact (Datatypes.snd (Datatypes.fst (Datatypes.snd (Datatypes.snd weakening)) _ _ _ H) _ _ HD (er_Rn _ _ w)). Qed.
Lemma wkcE {D G t u A} (w : D ≤ G) : wfC (er D) -> dE (er G) A t u -> dE (er D) (Pred.R w A) (Pred.R w t) (Pred.R w u).
Proof.
intros HD ((H1&H2)&H3); exact (mkE (wkE w HD H1) (wkE w HD H2) (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd weakening))) _ _ _ _ H3) _ _ HD (er_Rn _ _ w))).
Qed.
Ltac ih := repeat match goal with H : inhabited _ |- _ => destruct H as [H] end.
Definition decl_typing : GenTyping.
Proof.
pose (@Datatypes.pair) as pr.
refine {|
  wfc G := inhabited (wfC (er G));
  Tcv G A B := inhabited (dT (er G) A B);
  ttm G A t := inhabited (wfE (er G) t A);
  tcv G A t u := inhabited (dE (er G) A t u);
  ncv G A t u := inhabited (dN (er G) A t u);
  trd G A t u := inhabited (dR (er G) A t u) |}; cbn [er decl_type].

(* contexts and weakenings *)
- constructor; constructor.
- intros G A [((H&_)&_)]; constructor; exact (cCons _ _ (wf_T H) H).
- intros D G w A B [HD] [((H1&H2)&H3)]; constructor; exact (mkT (wkT w HD H1) (wkT w HD H2) (Datatypes.snd (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd weakening))) _ _ _ H3) _ _ HD (er_Rn _ _ w))).
- intros D G w A t [HD] [H]; constructor; exact (wkE w HD H).
- intros D G w A t u [HD] [H]; constructor; exact (wkcE w HD H).
- intros D G w A t u [HD] [((W&W')&H)]; constructor; refine (pr _ _ (pr _ _ _ _) (wkcE w HD H)); now apply whne_ren.
- intros D G w A t u [HD] [(R&H)]; constructor; refine (pr _ _ _ (wkcE w HD H)); apply credalg_wk; [apply wk_inj|exact R].
(* structure *)
- intros G A B [((H1&H2)&H3)]; constructor; exact (mkT H2 H1 (ceSym _ _ _ H3)).
- intros G A B C [((H1&H2)&H3)] [((K1&K2)&K3)]; constructor; exact (mkT H1 K2 (ceTrans _ _ _ _ H3 K3)).
- intros G A B t [H] [(_&E)]; constructor; exact (tmConv _ _ _ _ H E).
- intros G A t u [((H&_)&_)]; constructor; exact H.
- intros G A t u [H]; constructor; exact (dE_sym H).
- intros G A t u v [H] [K]; constructor; exact (dE_trans H K).
- intros G A B t u [H] [(_&E)]; constructor; exact (dE_conv _ _ _ _ _ H E).
- intros G A t u [(_&((H&_)&_))]; constructor; exact H.
- intros G A t u [((W&W')&H)]; constructor; exact (pr _ _ (pr _ _ W' W) (dE_sym H)).
- intros G A t u v [((W&_)&H)] [((_&W')&K)]; constructor; exact (pr _ _ (pr _ _ W W') (dE_trans H K)).
- intros G A B t u [(W&H)] [(_&E)]; constructor; exact (pr _ _ W (dE_conv _ _ _ _ _ H E)).
- intros G A t u [((W&_)&_)]; constructor; exact W.
- intros G A t u _ [(_&H)]; constructor; exact H.
- intros G A t u [(R&_)]; constructor; exact R.
- intros G A t u [(_&((H&_)&_))]; constructor; exact H.
- intros G A t u [(_&((_&H)&_))]; constructor; exact H.
- intros G A t [H]; constructor; exact (pr _ _ redIdAlg (rE H)).
- intros G A t u v [(R&H)] [(R'&K)]; constructor; exact (pr _ _ (gred_trans _ _ _ _ R R') (dE_trans H K)).
- intros G A B t u [(R&H)] [(_&E)]; constructor; exact (pr _ _ R (dE_conv _ _ _ _ _ H E)).
- intros G A t t' u u' [(_&H)] [(_&K)] [L]; constructor; exact (dE_trans H (dE_trans L (dE_sym K))).
(* variables *)
- intros G n A s [HG] H; constructor; refine (pr _ _ (pr _ _ _ _) (rE (tmVar _ _ _ HG (er_in _ _ _ _ H)))); constructor.
(* universes and base types *)
- intros G s [HG]; constructor; exact (rT (tySort _ s HG)).
- intros G A B s [H]; constructor; exact (dT_sort _ _ _ _ H).
- intros G A B [((H1&H2)&H3)]; constructor; exact (mkE (tmCum _ _ H1) (tmCum _ _ H2) (cqCum _ _ _ H3)).
- intros G [HG]; constructor; exact (rE (tmProp _ HG)).
- intros G [HG]; constructor; exact (rE (tmNat _ HG)).
- intros G [HG]; constructor; exact (rE (tmZero _ HG)).
- intros G t u [((H1&H2)&H3)]; constructor; exact (mkE (tmSucc _ _ H1) (tmSucc _ _ H2) (cqSucc _ _ _ H3)).
- intros G s [HG]; constructor; exact (rE (tmEmpty _ s HG)).
(* products *)
- intros G A A' B B' [((H1&H2)&H3)] [((K1&_)&K3)] [((K2&_)&_)]; constructor; exact (mkT (tyProd _ _ _ H1 K1) (tyProd _ _ _ H2 K2) (ceProd _ _ _ _ _ H1 H3 K3)).
- intros G A A' sA B B' [((H1&H2)&H3)] [((K1&_)&K3)] [((K2&_)&_)]; constructor; exact (mkE (tmProdSet _ _ _ _ H1 K1) (tmProdSet _ _ _ _ H2 K2) (cqProdSet _ _ _ _ _ _ H1 H3 K3)).
- intros G A A' B B' [((H1&H2)&H3)] [((K1&_)&K3)] [((K2&_)&_)]; constructor; exact (mkE (tmProdProp _ _ _ H1 K1) (tmProdProp _ _ _ H2 K2) (cqProdProp _ _ _ _ _ H1 H3 K3)).
- intros G A B t [((HA&_)&_)] _ [H]; constructor; exact (tmLam _ _ _ _ HA H).
- intros G A B f a [((HA&_)&_)] [((HB&_)&_)] [H] [K]; constructor; exact (tmApp _ _ _ _ _ HA HB H K).
- intros G A B f g [((HA&_)&_)] [((HB&_)&_)] [H] [K] [(_&E)]; constructor; exact (dE_eta _ _ _ _ _ HA HB H K E).
- intros G A B f g a b [HA] [HB] [((W&W')&H)] [K] [E]; constructor; refine (pr _ _ (pr _ _ _ _) (dE_app _ _ _ _ _ _ _ HA HB H K E)); now constructor.
- intros G A B f g a [((HA&_)&_)] [((HB&_)&_)] [(R&((H1&H2)&H3))] [K]; constructor.
  exact (pr _ _ (redalg_app R) (mkE (tmApp _ _ _ _ _ HA HB H1 K) (tmApp _ _ _ _ _ HA HB H2 K) (cqApp _ _ _ _ _ _ _ HA HB H3 (cqRefl _ _ _ K)))).
- intros G A B t a [((HA&_)&_)] [((HB&_)&_)] [H] [K] [L]; constructor; refine (pr _ _ (one _ _ BRed) (mkE (tmApp _ _ _ _ _ HA HB (tmLam _ _ _ _ HA H) K) L (cqBeta _ _ _ _ _ HA H K))).
(* pairs *)
- intros G A A' B B' [((H1&H2)&H3)] [((K1&_)&K3)] [((K2&_)&_)]; constructor; exact (mkT (tySig _ _ _ H1 K1) (tySig _ _ _ H2 K2) (ceSig _ _ _ _ _ H3 K3)).
- intros G A A' sA B B' sB [((H1&H2)&H3)] [((K1&_)&K3)] [((K2&_)&_)]; constructor; exact (mkE (tmSig _ _ _ _ _ H1 K1) (tmSig _ _ _ _ _ H2 K2) (cqSig _ _ _ _ _ _ _ H3 K3)).
- intros G A B a b [((HA&_)&_)] [((HB&_)&_)] [H] [K]; constructor; exact (tmPair _ _ _ _ _ HA HB H K).
- intros G A B p [((HA&_)&_)] [((HB&_)&_)] [H]; constructor; exact (tmFst _ _ _ _ HA HB H).
- intros G A B p [((HA&_)&_)] [((HB&_)&_)] [H]; constructor; exact (tmSnd _ _ _ _ HA HB H).
- intros G A B p q [((HA&_)&_)] [((HB&_)&_)] [H] [K] [(_&E)] [(_&E')]; constructor; exact (dE_etaS _ _ _ _ _ HA HB H K E E').
- intros G A B p q [HA] [HB] [((W&W')&H)]; constructor; refine (pr _ _ (pr _ _ _ _) (dE_fst _ _ _ _ _ HA HB H)); now constructor.
- intros G A B p q [HA] [HB] [((W&W')&H)] [E]; constructor; refine (pr _ _ (pr _ _ _ _) (dE_snd _ _ _ _ _ HA HB H E)); now constructor.
- intros G A B p q [HA] [HB] [(R&H)]; constructor; exact (pr _ _ (redalg_fst R) (dE_fst _ _ _ _ _ HA HB H)).
- intros G A B p q [HA] [HB] [(R&H)] [E]; constructor; exact (pr _ _ (redalg_snd R) (dE_snd _ _ _ _ _ HA HB H E)).
- intros G A B a b [((HA&_)&_)] [((HB&_)&_)] [H] [K]; constructor.
  exact (pr _ _ (one _ _ fstPair) (mkE (tmFst _ _ _ _ HA HB (tmPair _ _ _ _ _ HA HB H K)) H (cqFstBeta _ _ _ _ _ HA HB H K))).
- intros G A B a b [((HA&_)&_)] [((HB&_)&_)] [H] [K] [(_&E)]; constructor.
  exact (pr _ _ (one _ _ sndPair) (mkE (tmSnd _ _ _ _ HA HB (tmPair _ _ _ _ _ HA HB H K)) (tmConv _ _ _ _ K E) (cqSndBeta _ _ _ _ _ HA HB H K))).
(* natural numbers *)
- intros G P P' a a' b b' n n' [HP] [H0] [HS] [Ha] [Hb] [((W&W')&Hn)] [E]; constructor; refine (pr _ _ (pr _ _ _ _) (dE_nat _ _ _ _ _ _ _ _ _ HP H0 HS Ha Hb Hn E)); now constructor.
- intros G P a b n n' [((HP&_)&_)] [Ha] [Hb] [(R&((H1&H2)&H3))] [(_&E)]; constructor.
  exact (pr _ _ (redalg_natElim R) (mkE (tmElim _ _ _ _ _ HP Ha Hb H1) (tmConv _ _ _ _ (tmElim _ _ _ _ _ HP Ha Hb H2) (ceSym _ _ _ E)) (cqElim _ _ _ _ _ _ _ _ _ (ceRefl _ _ HP) (cqRefl _ _ _ Ha) (cqRefl _ _ _ Hb) H3))).
- intros G P a b [((HP&_)&_)] [Ha] [Hb]; constructor.
  exact (pr _ _ (one _ _ natElimZero) (mkE (tmElim _ _ _ _ _ HP Ha Hb (tmZero _ (wf_E Ha))) Ha (cqElimZ _ _ _ _ HP Ha Hb))).
- intros G P a b n [((HP&_)&_)] [Ha] [Hb] [Hn] [L]; constructor.
  exact (pr _ _ (one _ _ natElimSucc) (mkE (tmElim _ _ _ _ _ HP Ha Hb (tmSucc _ _ Hn)) L (cqElimS _ _ _ _ _ HP Ha Hb Hn))).
(* the empty types *)
- intros G s P P' e e' [HP] [((W&W')&H)] [E]; constructor; refine (pr _ _ (pr _ _ _ _) (dE_emp _ _ _ _ _ _ HP H E)); now constructor.
- intros G s P e e' [HP] [(R&H)] [E]; constructor; exact (pr _ _ (redalg_natEmpty R) (dE_emp _ _ _ _ _ _ HP H E)).
(* accessibility *)
- intros G A A' R R' x x' [HA] [HR] [Hx]; constructor; exact (dE_acc HA HR Hx).
- intros G A A' R R' x x' f f' [HA] [HR] [Hx] [HI] [Hf]; constructor; exact (dE_intro HA HR Hx _ _ HI Hf).
- intros G A A' R R' P P' F F' x x' p p' [HA] [HR] [HP] [((HP'&_)&_)] [HH] [HF] [Hx] [((W&W')&Hp)] [E]; constructor.
  refine (pr _ _ (pr _ _ _ _) (dE_accElim HA HR Hx _ _ _ _ _ _ HP HP' HH HF Hp E)); now constructor.
- intros G A R P F x p p' [((HA&_)&_)] [HR] [((HP&_)&_)] [HF] [Hx] [(R'&Hp)] [E]; constructor; exact (pr _ _ (redalg_accElim R') (dE_accElimR _ _ _ _ _ _ _ _ HA HR HP HF Hx Hp E)).
- intros G A R P F x A1 R1 x1 f [HA] [HR] [Hx] [HP] [HF] [Hf] [HI] [HE] [HD]; constructor; exact (pr _ _ (one _ _ accElimIntro) (accRed_step _ _ _ _ _ _ _ _ _ _ HA HR Hx HP HF Hf HI HE HD)).
(* equality *)
- intros G A A' x x' y y' [HA] [Hx] [Hy]; constructor; exact (dE_id HA Hx _ _ Hy).
- intros G A A' x x' [HA] [Hx]; constructor; exact (dE_rfl HA Hx).
- intros G A A' x x' P P' h h' y y' e e' [HA] [Hx] [HP] [((HP'&_)&_)] [HH] [Hh] [Hy] [((W&W')&He)] [E]; constructor.
  refine (pr _ _ (pr _ _ _ _) (dE_idElim HA Hx _ _ _ _ _ _ _ _ HP HP' HH Hh Hy He E)); now constructor.
- intros G A x P h y e e' [((HA&_)&_)] [Hx] [((HP&_)&_)] [Hh] [Hy] [(R'&((H1&H2)&H3))] [(_&E)]; constructor.
  exact (pr _ _ (redalg_idElim R') (mkE (tmIdElim _ _ _ _ _ _ _ HA Hx HP Hh Hy H1) (tmConv _ _ _ _ (tmIdElim _ _ _ _ _ _ _ HA Hx HP Hh Hy H2) (ceSym _ _ _ E))
    (cqIdElim _ _ _ _ _ _ _ _ _ _ _ _ _ (ceRefl _ _ HA) (cqRefl _ _ _ Hx) (ceRefl _ _ HP) (cqRefl _ _ _ Hh) (cqRefl _ _ _ Hy) H3))).
- intros G A x P h y A1 z [HA] [Hz] [Hy] [HP] [Hh] [E]; constructor; exact (pr _ _ (one _ _ idElimRefl) (idBeta_step _ _ _ _ _ _ _ _ HA Hz Hy HP Hh E)).
Defined.
