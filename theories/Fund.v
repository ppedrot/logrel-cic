(* The fundamental lemma. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes AccRel LR Subst Irr Valid Sem Rules Nat Empty Id Sig Acc AccElim AccRules Typing.
Import Pred (cv, cv_sym, cv_trans).

(** * Types *)
Definition ty_pi {Γ sA sB A C B D} (eA : ETy Γ sA A C) (eB : ETy (Γ ,, A @ sA) sB B D) : ETy Γ sB (tProd A B) (tProd C D).
Proof.
refine {| tyc := fun G r Hr => mkCd (pc sB (Pi (fun G r H => proj1 (ty_ok eA G r H)) (tyc eB) Hr)) |}; intros G r Hr.
exact (Pi_cong (fun G r H => proj1 (ty_ok eA G r H)) (fun G r H => proj1 (proj2 (ty_ok eA G r H))) (fun G r H => proj1 (ty_ok eB G r H)) (fun G r H => proj1 (proj2 (ty_ok eB G r H)))
  (fun G r H => proj2 (proj2 (ty_ok eA G r H))) (fun G r H => proj2 (proj2 (ty_ok eB G r H))) _ _ Hr).
Defined.
Definition ty_sort Γ s : ETy Γ set (tSort s) (tSort s).
Proof. refine {| tyc := fun G r _ => mkCd (ucd s G) |}; intros G r Hr; split; [apply ucd_LR|split; [apply ucd_LR|apply Pred.cv_dnf; constructor]]. Defined.
Definition ty_nat Γ : ETy Γ set tNat tNat.
Proof. refine {| tyc := caN |}; intros G r Hr; split; [exact (HN _ _ _ Hr)|split; [exact (HN _ _ _ Hr)|apply Pred.cv_dnf; constructor]]. Defined.
Definition ty_sym {Γ s A B} (e : ETy Γ s A B) : ETy Γ s B A.
Proof. refine {| tyc := tyc e |}; intros G r Hr; destruct (ty_ok e _ _ Hr) as (H1&H2&H3); exact (conj H2 (conj H1 (cv_sym _ _ H3))). Defined.
Definition ty_trans {Γ s A B C} (e : ETy Γ s A B) (e' : ETy Γ s B C) : ETy Γ s A C.
Proof.
refine {| tyc := tyc e |}; intros G r Hr; destruct (ty_ok e _ _ Hr) as (H1&H2&H3), (ty_ok e' _ _ Hr) as (K1&K2&K3).
split; [exact H1|split; [exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) K2 (proj1 irr _ _ _ _ _ _ K1 _ _ (proj1 Hr) H2))|exact (cv_trans _ _ _ H3 K3)]].
Defined.

(** * Terms *)
Definition tm_sym {Γ s t u A} (e : ETm Γ s t u A) : ETm Γ s u t A.
Proof. refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2]; split; [exact H1|exact (V2_sym _ _ _ _ _ _ _ (LR_wf _ _ _ _ _ _ H1) H2)]. Defined.
Definition tm_trans {Γ s t u v A} (e : ETm Γ s t u A) (e' : ETm Γ s u v A) : ETm Γ s t v A.
Proof.
refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2], (tm_ok e' _ _ Hr) as [K1 K2]; split; [exact H1|].
pose proof (LR_wf _ _ _ _ _ _ H1) as Hc; refine (V2_trans _ _ _ _ _ _ _ _ Hc H2 _); pose proof (proj1 irr _ _ _ _ _ _ K1 _ _ (proj1 Hr) H1) as HQ.
exact (V2_EQ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) K2 (conj HQ (Vd_rel _ _ _ _ _ _ _ _ _ _ (proj1 Hr) HQ (proj1 K2) (proj1 (proj2 H2))))).
Defined.

(* products *)
Section Products.
Context {Γ : context} {sA s : sort} {A A' : term} (eA : ETy Γ sA A A').
Notation HA := (fun G r H => proj1 (ty_ok eA G r H)).
Definition tm_lam {t u B} A1 A2 (e : ETm (Γ ,, A @ sA) s t u B) : ETm Γ s (tLambda A1 t) (tLambda A2 u) (tProd A B).
Proof.
refine {| tmc := fun G r Hr => mkPt (pc s (Pi HA (fun G r H => mkCd (pc0 (tmc e G r H))) Hr)) (pin s (lamv HA (tmc e) Hr)) |}; intros G r Hr.
assert (HB : LRf (Γ ,, A @ sA) s B (fun G r H => mkCd (pc0 (tmc e G r H)))) by (intros X x Hx; exact (proj1 (tm_ok e _ _ Hx))).
destruct (Pi_ok HA _ HB _ _ Hr) as [Hc HL]; split; [exact HL|].
exact (in_V2 hid _ _ s Hc (Pi_SC _ _ _ _ _ _ _ _ _ HA HB Hr) _ _ _ _ (lam_V2 HA _ HB _ _ A1 A2 _ _ Hr (fun X x Hx => proj2 (tm_ok e X x Hx)))).
Defined.
(* the value of an argument, and its validity *)
Definition av {a b} (ea : ETm Γ sA a b A) {G} {r : env G} (Hr : VE Γ r) := arg HA Hr (proj1 (tm_ok ea G r Hr)) (pv0 (tmc ea G r Hr)).
Lemma av_V2 a b (ea : ETm Γ sA a b A) G (r : env G) (Hr : VE Γ r) : V2 r a b (rc hid (cc (tyc eA G r Hr))) (av ea Hr).
Proof. exact (arg_V2 HA Hr _ _ _ _ _ (proj1 (tm_ok ea G r Hr)) (proj2 (tm_ok ea G r Hr))). Qed.
Lemma av_ok {a b} (ea : ETm Γ sA a b A) {G} {r : env G} (Hr : VE Γ r) : okE (Ex (inst r a) (tyc eA G r Hr) hid (av ea Hr)).
Proof. exact (arg_ok HA Hr _ _ (proj1 (av_V2 _ _ ea _ _ Hr))). Qed.
Definition tm_beta {t B a} A1 (e : ETm (Γ ,, A @ sA) s t t B) (ea : ETm Γ sA a a A) : ETm Γ s (tApp (tLambda A1 t) a) t[a..] B[a..].
Proof.
refine {| tmc := fun G r Hr => tmc e G (bnd (tyc eA) Hr G hid (inst r a) (av ea Hr)) (bnd_VE HA Hr hid (av_ok ea Hr)) |}; intros G r Hr.
assert (HB : LRf (Γ ,, A @ sA) s B (fun G r H => mkCd (pc0 (tmc e G r H)))) by (intros X x Hx; exact (proj1 (tm_ok e _ _ Hx))).
pose proof (proj1 (av_V2 _ _ ea _ _ Hr)) as V1; pose proof (Q_rst _ _ _ _ _ _ hid (LR_wf _ _ _ _ _ _ (HA _ _ Hr))) as Ha.
destruct (tm_ok e _ _ (bnd_VE HA Hr hid (av_ok ea Hr))) as [L1 L2].
split; [exact (inst_LR HA HB Hr _ _ V1 (av_ok ea Hr))|]; pose proof (LR_wf _ _ _ _ _ _ L1) as Hc.
refine (V2_red _ _ _ _ _ _ _ (proj1 Hr) Hc (rBeta _ _ _ _) (Vd_subst _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Ha Hc V1 _)).
refine (Vd_EQ _ _ _ _ _ _ _ _ _ _ _ (proj1 L2) (EQ_refl _ _ _ _ Hc (proj1 (proj2 (proj1 L2))))).
apply sim_cons; [exact (av_ok ea Hr)|intros n; exact (rstE_id _ _ (proj1 Hr n))].
Defined.
Context {B B' : term} (eB : ETy (Γ ,, A @ sA) s B B').
Notation HB := (fun G r H => proj1 (ty_ok eB G r H)).
Definition fv {f g} (ef : ETm Γ s f g (tProd A B)) {G} {r : env G} (Hr : VE Γ r) := fnv HA HB Hr (proj1 (tm_ok ef G r Hr)) (pv0 (tmc ef G r Hr)).
Definition tm_app {f g a b} (ef : ETm Γ s f g (tProd A B)) (ea : ETm Γ sA a b A) : ETm Γ s (tApp f a) (tApp g b) B[a..].
Proof.
refine {| tmc := fun G r Hr => @mkPt G _ (cc (tyc eB G (bnd (tyc eA) Hr G hid (inst r a) (av ea Hr)) (bnd_VE HA Hr hid (av_ok ea Hr)))) (fv ef Hr G hid (inst r a) (av ea Hr) (av_ok ea Hr)) |}; intros G r Hr.
pose proof (av_V2 _ _ ea _ _ Hr) as V; pose proof (fn_V2 HA HB Hr _ _ _ _ _ (proj1 (tm_ok ef _ _ Hr)) (proj2 (tm_ok ef _ _ Hr))) as F.
split; [exact (inst_LR HA HB Hr _ _ (proj1 V) (av_ok ea Hr))|].
exact (app_V2 _ _ _ _ _ _ _ hid _ (cc (tyc eA G r Hr)) _ _ (fun D w b v (k : KX b (tyc eA G r Hr) w v) => cc (tyc eB D (bnd (tyc eA) Hr D w b v) (bnd_VE HA Hr w k))) _ _ _
  (proj1 Hr) (proj1 (Pi_ok HA _ HB _ _ Hr)) F V (proj1 (proj2 (proj1 V))) (av_ok ea Hr)).
Defined.
Definition tm_eta {f} A1 (ef : ETm Γ s f f (tProd A B)) : ETm Γ s (tLambda A1 (tApp (shf f) (tRel 0))) f (tProd A B).
Proof.
refine {| tmc := fun G r Hr => mkPt (pc s (Pi HA (tyc eB) Hr)) (pin s (fv ef Hr)) |}; intros G r Hr.
pose proof (fn_V2 HA HB Hr _ _ _ _ _ (proj1 (tm_ok ef _ _ Hr)) (proj2 (tm_ok ef _ _ Hr))) as F.
destruct (Pi_ok HA _ HB _ _ Hr) as [Hc HL]; split; [exact HL|].
exact (in_V2 hid _ _ s Hc (Pi_SC _ _ _ _ _ _ _ _ _ HA HB Hr) _ _ _ _ (eta_V2 _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Hc (proj1 F))).
Defined.
End Products.

(* universes *)
Definition tm_code {Γ A B} s (x : forall G (r : env G), VE Γ r -> uV s G) : (forall G (r : env G) (H : VE Γ r), LR s G r A _ (El (Uc (sm s (x G r H)))) /\ LR s G r B _ (El (Uc (sm s (x G r H)))) /\ cv (inst r A) (inst r B)) ->
  ETm Γ set A B (tSort s).
Proof.
intros H; refine {| tmc := fun G r H => @mkPt G _ (ucd s G) (x G r H) |}; intros G r Hr; split; [apply ucd_LR|].
destruct (H _ _ Hr) as (H1&H2&H3); exact (u_V2 _ _ _ _ _ _ (proj1 Hr) H1 H2 H3).
Defined.
Definition tm_prop Γ : ETm Γ set (tSort prop) (tSort prop) (tSort set).
Proof. refine (tm_code set (fun G r _ => mkU (cT no_leaf G prop)) _); intros G r Hr; exact (ty_ok (ty_sort Γ prop) _ _ Hr). Defined.
Definition tm_nat Γ : ETm Γ set tNat tNat (tSort set).
Proof. refine (tm_code set (fun G r _ => mkU (cN no_leaf G)) _); intros G r Hr; exact (ty_ok (ty_nat Γ) _ _ Hr). Defined.
Definition tm_empty Γ s : ETm Γ set (tEmpty s) (tEmpty s) (tSort s).
Proof.
refine (tm_code s (fun G r _ => match s return uV s G with set => mkU (cS no_leaf G (@N0 G)) | prop => @N0 G end) _).
intros G r Hr; pose proof (ty_ok (ty_empty Γ s) _ _ Hr) as H; destruct s; exact H.
Defined.
Definition tm_prod_set {Γ sA A C B D} (eA : ETm Γ set A C (tSort sA)) (eB : ETm (Γ ,, A @ sA) set B D (tSort set)) : ETm Γ set (tProd A B) (tProd C D) (tSort set).
Proof.
refine (tm_code set (fun G r Hr => mkU (cP no_leaf G G hid _ (Uc (sm sA (smf eA G r Hr))) _ _ (fun X w b v (k : KX b (tyc (univ_ty eA) G r Hr) w v) =>
  Uc (sm set (smf eB X (bnd (tyc (univ_ty eA)) Hr X w b v) (bnd_VE (fun G r H => proj1 (ty_ok (univ_ty eA) G r H)) Hr w k)))))) _).
intros G r Hr; exact (ty_ok (ty_pi (univ_ty eA) (univ_ty eB)) _ _ Hr).
Defined.
(* impredicativity: the domain is any type, as the code is only the relation of the product *)
Definition tm_prod_prop {Γ sA A C B D} (eA : ETy Γ sA A C) (eB : ETm (Γ ,, A @ sA) set B D (tSort prop)) : ETm Γ set (tProd A B) (tProd C D) (tSort prop).
Proof.
refine (tm_code prop (fun G r Hr => sqr (Pi (fun G r H => proj1 (ty_ok eA G r H)) (tyc (univ_ty eB)) Hr)) _).
intros G r Hr; exact (ty_ok (ty_pi eA (univ_ty eB)) _ _ Hr).
Defined.

Definition tm_sig_set {Γ sA sB A C B D} (eA : ETm Γ set A C (tSort sA)) (eB : ETm (Γ ,, A @ sA) set B D (tSort sB)) : ETm Γ set (tSig A B) (tSig C D) (tSort set).
Proof.
refine (tm_code set (fun G r Hr => mkU (cG no_leaf G G hid _ (Uc (sm sA (smf eA G r Hr))) _ _ (fun X w b v (k : KX b (tyc (univ_ty eA) G r Hr) w v) =>
  Uc (sm sB (smf eB X (bnd (tyc (univ_ty eA)) Hr X w b v) (bnd_VE (fun G r H => proj1 (ty_ok (univ_ty eA) G r H)) Hr w k)))))) _).
intros G r Hr; exact (ty_ok (ty_sig (univ_ty eA) (univ_ty eB)) _ _ Hr).
Defined.
(* the type of the second projection of a pair mentions the first one *)
Definition tm_sndBeta {Γ sA sB A A' B B' a a' b b'} (eA : ETy Γ sA A A') (eB : ETy (Γ ,, A @ sA) sB B B') (ea : ETm Γ sA a a' A) (eb : ETm Γ sB b b' B[a..]) A1 B1 :
  ETm Γ sB (tSnd (tPair A1 B1 a b)) b B[(tFst (tPair A1 B1 a b))..].
Proof. exact (tm_conv (tm_sndBeta0 eb A1 B1) (ty_subst eA (ty_l eB) (tm_sym (tm_fstBeta ea A1 B1)))). Defined.

(* accessibility is in PROP, even on a large type *)
Definition tm_acc {Γ sA A A' R R' x x'} (eA : ETy Γ sA A A') (eR : ETm Γ set R R' (accRelTy A)) (ex : ETm Γ sA x x' A) : ETm Γ set (tAcc A R x) (tAcc A' R' x') (tSort prop).
Proof. exact (tm_code prop (fun G r Hr => aW eA eR ex Hr) (fun G r Hr => acc_ok eA eR ex Hr)). Defined.

(* and so is equality *)
Definition tm_id {Γ sA A A' x x' y y'} (eA : ETy Γ sA A A') (ex : ETm Γ sA x x' A) (ey : ETm Γ sA y y' A) : ETm Γ set (tId A x y) (tId A' x' y') (tSort prop).
Proof. exact (tm_code prop (fun G r Hr => iB eA Hr ex ey) (fun G r Hr => id_ok eA Hr ex ey)). Defined.

(* numerals *)
Definition tm_zero Γ : ETm Γ set tZero tZero tNat.
Proof. refine {| tmc := fun G r _ => mkPt (cN U_leaf G) vZ |}; intros G r Hr; split; [exact (HN _ _ _ Hr)|apply V2_zero]. Defined.
Definition tm_succ {Γ n n'} (e : ETm Γ set n n' tNat) : ETm Γ set (tSucc n) (tSucc n') tNat.
Proof. refine {| tmc := fun G r Hr => mkPt (cN U_leaf G) (vS (nv e G r Hr)) |}; intros G r Hr; split; [exact (HN _ _ _ Hr)|apply V2_succ; exact (nv_V2 _ _ e _ _ Hr)]. Defined.

(** * Contexts: the identity is a valid environment *)
Definition IdE Γ := { G : context & { r : env G | VE Γ r /\ forall n, et (r n) = tRel n } }.
Definition id_nil : IdE ε.
Proof.
exists ε; exists (fun n => Ent (tRel n) (cS U_leaf ε (@N0 ε)) tt); split; [|reflexivity]; split; [|exact I]; intros n.
assert (H : wf (cS U_leaf ε (@N0 ε))) by (split; [apply N0_cand|split; [apply N0_cand|split; auto]]); exact (conj H (neutral _ _ _ H (Pred.N0_var n))).
Defined.
Definition id_cons {Γ A s} (H : IdE Γ) (e : ETy Γ s A A) : IdE (Γ ,, A @ s).
Proof.
destruct H as (G&r&Hr&Hn); set (u := of_wk (Pred.nxt G)); eexists; exists (bnd (tyc e) Hr _ u (tRel 0) (dv0 (rc u (cc (tyc e G r Hr))))).
pose proof (proj1 (ty_ok e _ _ Hr)) as HA; pose proof (Q_rst _ _ _ _ _ _ u (LR_wf _ _ _ _ _ _ HA)) as Ha; split.
- exact (VE_ext _ _ _ _ _ _ u _ _ _ _ Hr HA (conj Ha (neutral _ _ _ Ha (Pred.N0_var 0)))).
- intros [|n]; [reflexivity|]; change (Rh u (et (r n)) = tRel (S n)); rewrite Hn; exact (Rh_nxt G _).
Defined.

(** * Sorts *)
(* By cumulativity, a type of sort [prop] is also one of sort [set], with the same code. The judgements, which do not mention sorts,
   are interpreted at sort [set]; the rules which need the sort [prop] go back to it by irrelevance across sorts, [irr_sort]. *)
Definition ty_set {Γ s A B} (e : ETy Γ s A B) : ETy Γ set A B.
Proof. refine {| tyc := tyc e |}; intros G r Hr; destruct (ty_ok e _ _ Hr) as (H1&H2&H3); destruct s; [exact (conj H1 (conj H2 H3))|exact (conj (lrCum _ _ _ _ _ H1) (conj (lrCum _ _ _ _ _ H2) H3))]. Defined.
Definition tm_set {Γ s t u A} (e : ETm Γ s t u A) : ETm Γ set t u A.
Proof. refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2]; split; [destruct s; [exact H1|exact (lrCum _ _ _ _ _ H1)]|exact H2]. Defined.
(* the rule of cumulativity: the code of a proposition is a small code *)
Definition tm_cum {Γ s A B} (e : ETm Γ set A B (tSort s)) : ETm Γ set A B (tSort set) :=
  tm_code set (fun G r Hr => sm s (smf e G r Hr)) (fun G r Hr => ty_ok (ty_set (univ_ty e)) G r Hr).
Definition hs Δ s A : Prop := forall G (r : env G), VE Δ r -> exists V (c : bcode G V), LR s G r A _ c.
Lemma hs_l {Δ s A B} (e : ETy Δ s A B) : hs Δ s A. Proof. intros G r Hr; eexists _, _; exact (proj1 (ty_ok e _ _ Hr)). Qed.
Lemma hs_inv {Δ sA A A' R R' x x'} (eA : ETy Δ sA A A') (eR : ETm Δ set R R' (accRelTy A)) (ex : ETm Δ sA x x' A) : hs Δ prop (accInvTy A R x).
Proof. intros G r Hr; eexists _, _; exact (proj2 (inv_ok eA eR ex Hr)). Qed.
(* a type of two sorts has the same elements at both *)
Definition tm_at {Δ s s' t u A} (h : hs Δ s' A) (e : ETm Δ s t u A) : ETm Δ s' t u A.
Proof.
refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2]; split; [|exact H2]; destruct (h _ _ Hr) as (V&c&K).
exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) K (irr_sort _ _ _ _ _ _ _ _ _ (proj1 Hr) K H1)).
Defined.
(* the last type of a context, when it has sort [s'] *)
Lemma VE_set {Γ A s G} {r : env G} : VE (Γ ,, A @ s) r -> VE (Γ ,, A @ set) r.
Proof. destruct s; [exact (fun H => H)|]; intros [Hr [H1 H2]]; exact (conj Hr (conj H1 (lrCum _ _ _ _ _ H2))). Qed.
Definition ctx_at {Γ A s B B'} s' (e : ETy (Γ ,, A @ set) s B B') : ETy (Γ ,, A @ s') s B B' :=
  {| tyc := fun G r Hr => tyc e G r (VE_set Hr); ty_ok := fun G r Hr => ty_ok e G r (VE_set Hr) |}.

(** ** Rules at sort [set] *)
Definition s_emptyElim {Γ s P P' e e'} (eP : ETy (Γ ,, tEmpty s @ set) set P P') (ee : ETm Γ set e e' (tEmpty s)) : ETm Γ set (tEmptyElim P e) (tEmptyElim P' e') P[e..] :=
  empty_elim (ctx_at s eP) _ _ (tm_at (hs_l (ty_empty Γ s)) ee).
Section Acc.
Context {Γ : context} {A A' R R' x x' : term} (eA : ETy Γ set A A') (eR : ETm Γ set R R' (accRelTy A)) (ex : ETm Γ set x x' A).
Definition s_accIntro {f f'} (ef : ETm Γ set f f' (accInvTy A R x)) : ETm Γ set (tAccIntro A R x f) (tAccIntro A' R' x' f') (tAcc A R x) :=
  tm_set (tm_accIntro eA eR ex _ _ _ _ _ _ (tm_at (hs_inv eA eR ex) ef)).
Context {P P' F F' : term} (eP : ETy (Γ ,, A @ set ,, accMotTy A R @ set) set P P') (eF : ETm Γ set F F' (elimAccHypTy A R P)).
Definition s_accElim {p p'} (ep : ETm Γ set p p' (tAcc A R x)) : ETm Γ set (tAccElim A R P F x p) (tAccElim A' R' P' F' x' p') P[p .: x..] :=
  tm_accElim eA eR ex (ctx_at prop eP) eF (tm_at (hs_l (ty_acc eA eR ex)) ep).
Definition s_accBeta {f} (ef : ETm Γ set f f (accInvTy A R x)) : ETm Γ set (tAccElim A R P F x (tAccIntro A R x f)) (accRed A R P F x f) P[(tAccIntro A R x f) .: x..] :=
  tm_accBeta eA eR ex (ctx_at prop eP) eF (tm_at (hs_inv eA eR ex) ef).
End Acc.
Definition s_idElim {Γ A A' x x' P P' hr hr' y y' e e'} (eA : ETy Γ set A A') (ex : ETm Γ set x x' A) (eP : ETy (Γ ,, A @ set ,, idMotTy A x @ set) set P P')
  (eh : ETm Γ set hr hr' P[(tRefl A x) .: x..]) (ey : ETm Γ set y y' A) (ee : ETm Γ set e e' (tId A x y)) : ETm Γ set (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e') P[e .: y..] :=
  tm_idElim eA ex (ctx_at prop eP) eh ey (tm_at (hs_l (ty_id eA ex ey)) ee).

(** * Fundamental lemma *)
Fixpoint lift (Γ : ctx) : context := match Γ with nil => ε | Datatypes.cons A Γ => lift Γ ,, A @ set end.
Definition SCx (Γ : ctx) : Type := IdE (lift Γ).
Definition STy (Γ : ctx) A B : Type := ETy (lift Γ) set A B.
Definition STm (Γ : ctx) t u A : Type := ETm (lift Γ) set t u A.
Lemma in_ct_lift Γ n A : in_ct Γ n A -> in_ctx (lift Γ) n A set.
Proof. induction 1; cbn; now constructor. Qed.
Theorem fundamental : (forall Γ, [ ⊢ Γ ] -> SCx Γ) * ((forall Γ A, [ Γ ⊢ A ] -> STy Γ A A) * ((forall Γ t A, [ Γ ⊢ t : A ] -> STm Γ t t A) *
  ((forall Γ A B, [ Γ ⊢ A ≡ B ] -> STy Γ A B) * (forall Γ t u A, [ Γ ⊢ t ≡ u : A ] -> STm Γ t u A)))).
Proof.
apply (typing_r SCx (fun Γ A => STy Γ A A) (fun Γ t A => STm Γ t t A) STy STm); intros; unfold SCx, STy, STm in *; cbn [lift cext] in *.
- exact id_nil.
- eapply id_cons; eassumption.
- apply ty_sort.
- apply ty_nat.
- exact (ty_set (ty_empty _ _)).
- eapply ty_pi; eassumption.
- eapply ty_sig; eassumption.
- eapply ty_set, univ_ty; eassumption.
- apply tm_var, in_ct_lift; assumption.
- apply tm_prop.
- apply tm_nat.
- eapply tm_prod_set; [eapply tm_cum|]; eassumption.
- eapply tm_prod_prop; eassumption.
- eapply tm_lam; eassumption.
- eapply tm_app; eassumption.
- apply tm_zero.
- now apply tm_succ.
- eapply elim_tm; eassumption.
- apply tm_empty.
- eapply s_emptyElim; eassumption.
- eapply tm_acc; eassumption.
- eapply s_accIntro; eassumption.
- eapply s_accElim; eassumption.
- eapply tm_id; eassumption.
- eapply tm_set, tm_refl; eassumption.
- eapply s_idElim; eassumption.
- eapply tm_sig_set; eapply tm_cum; eassumption.
- eapply tm_pair; eassumption.
- eapply tm_fst; eassumption.
- eapply tm_snd; eassumption.
- eapply tm_conv; eassumption.
- eapply tm_cum; eassumption.
- eapply ty_pi; eassumption.
- eapply ty_sig; eassumption.
- eassumption.
- eapply ty_set, univ_ty; eassumption.
- eapply ty_sym; eassumption.
- eapply ty_trans; eassumption.
- eapply tm_beta; eassumption.
- eapply tm_eta; eassumption.
- eapply tm_prod_set; [eapply tm_cum|]; eassumption.
- eapply tm_prod_prop; eassumption.
- eapply tm_app; eassumption.
- eapply tm_lam; eassumption.
- now apply tm_succ.
- eapply elim_tm; eassumption.
- eapply elim_zero; eassumption.
- eapply elim_succ; eassumption.
- eapply s_emptyElim; eassumption.
- eapply tm_acc; eassumption.
- eapply s_accIntro; eassumption.
- eapply s_accElim; eassumption.
- eapply s_accBeta; eassumption.
- eapply tm_id; eassumption.
- eapply tm_set, tm_refl; eassumption.
- eapply s_idElim; eassumption.
- eapply tm_idBeta; eassumption.
- eapply tm_sig_set; eapply tm_cum; eassumption.
- match goal with eA : ETy ?G ?sA ?A _, eB : ETy (?G ,, ?A @ ?sA) _ ?B _ |- ETm _ _ _ _ (tSig ?A ?B) => eapply (tm_pair eA eB); eassumption end.
- eapply tm_fst; eassumption.
- eapply tm_snd; eassumption.
- eapply tm_sigEta; eassumption.
- eapply tm_fstBeta; eassumption.
- eapply tm_sndBeta; eassumption.
- eassumption.
- eapply tm_conv; eassumption.
- eapply tm_sym; eassumption.
- eapply tm_trans; eassumption.
- eapply tm_cum; eassumption.
Qed.
Print Assumptions fundamental.
