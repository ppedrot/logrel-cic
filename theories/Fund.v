(* The fundamental lemma, normalisation and consistency. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes LR Subst Valid Sem Rules Nat Empty Typing.
Import Pred (cv, cv_sym, cv_trans).

(** * Types *)
Definition ty_pi {Γ sA sB A C B D} (eA : ETy Γ sA A C) (eB : ETy (Γ ,, A @ sA) sB B D) : ETy Γ sB (tProd A sA B) (tProd C sA D).
Proof.
refine {| tyc := fun G r => mkCd (pc sB (Pi sA (tyc eA) (tyc eB) r)) |}; intros G r Hr.
exact (Pi_cong _ _ _ _ _ _ _ _ _ (fun G r H => proj1 (ty_ok eA G r H)) (fun G r H => proj1 (proj2 (ty_ok eA G r H))) (fun G r H => proj1 (ty_ok eB G r H)) (fun G r H => proj1 (proj2 (ty_ok eB G r H)))
  (fun G r H => proj2 (proj2 (ty_ok eA G r H))) (fun G r H => proj2 (proj2 (ty_ok eB G r H))) _ _ Hr).
Defined.
Definition ty_sort Γ s : ETy Γ set (tSort s) (tSort s).
Proof. refine {| tyc := fun G r => mkCd (ucd s G) |}; intros G r Hr; split; [apply ucd_LR|split; [apply ucd_LR|apply Pred.cv_dnf; constructor]]. Defined.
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
Definition tm_var Γ n A s (H : in_ctx Γ n A s) : ETm Γ s (tRel n) (tRel n) A.
Proof.
refine {| tmc := fun G r => mkPt (ec (r n)) (ev (r n)) |}; intros G r Hr; split; [exact (VE_var _ _ _ _ H _ _ Hr)|].
destruct (VAL_var _ r n (proj1 Hr)) as [H1 H2]; split; [exact (conj H1 H2)|split; [exact (conj H1 H2)|exact (proj1 H2)]].
Defined.
Definition tm_conv {Γ s t u A B} (e : ETm Γ s t u A) (eA : ETy Γ s A B) : ETm Γ s t u B.
Proof.
refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2], (ty_ok eA _ _ Hr) as (K1&K2&_); split; [|exact H2].
exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) K2 (proj1 irr _ _ _ _ _ _ K1 _ _ (proj1 Hr) H1)).
Defined.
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
Definition tm_lam {t u B} A1 A2 (e : ETm (Γ ,, A @ sA) s t u B) : ETm Γ s (tLambda A1 sA t) (tLambda A2 sA u) (tProd A sA B).
Proof.
refine {| tmc := fun G r => mkPt (pc s (Pi sA (tyc eA) (fun G r => mkCd (pc0 (tmc e G r))) r)) (pin s (lamv (tyc eA) (tmc e) r)) |}; intros G r Hr.
assert (HB : LRf (Γ ,, A @ sA) s B (fun G r => mkCd (pc0 (tmc e G r)))) by (intros X x Hx; exact (proj1 (tm_ok e _ _ Hx))).
destruct (Pi_ok _ _ _ _ _ _ _ HA HB _ _ Hr) as [Hc HL]; split; [exact HL|].
exact (in_V2 hid sA _ _ s Hc (Pi_SC _ _ _ _ _ _ _ _ _ HA HB Hr) _ _ _ _ (lam_V2 _ _ _ _ _ _ _ HA HB _ _ A1 A2 _ _ (fun X x Hx => proj2 (tm_ok e X x Hx)) Hr)).
Defined.
Definition tm_beta {t B a} A1 (e : ETm (Γ ,, A @ sA) s t t B) (ea : ETm Γ sA a a A) : ETm Γ s (tApp (tLambda A1 sA t) a sA) t[a..] B[a..].
Proof.
refine {| tmc := fun G r => tmc e G (bnd (tyc eA) r G hid (inst r a) (arg (tyc eA) r (pc0 (tmc ea G r)) (pv0 (tmc ea G r)))) |}; intros G r Hr.
assert (HB : LRf (Γ ,, A @ sA) s B (fun G r => mkCd (pc0 (tmc e G r)))) by (intros X x Hx; exact (proj1 (tm_ok e _ _ Hx))).
destruct (tm_ok ea _ _ Hr) as [K1 K2]; pose proof (arg_V2 _ _ _ _ HA _ Hr _ _ _ _ _ K1 K2) as V; pose proof (proj1 V) as V1.
pose proof (Q_rst _ _ _ _ _ _ hid (LR_wf _ _ _ _ _ _ (HA _ _ Hr))) as Ha.
pose proof (bnd_VE _ _ _ _ HA _ _ _ hid (inst r a) _ Hr (conj Ha (proj1 (proj2 V1)))) as Hb; destruct (tm_ok e _ _ Hb) as [L1 L2].
split; [exact (inst_LR _ _ _ _ _ _ _ HA HB _ Hr _ _ V1)|]; pose proof (LR_wf _ _ _ _ _ _ L1) as Hc.
refine (V2_red _ _ _ _ _ _ _ (proj1 Hr) Hc (rBeta _ _ _ _ _) (Vd_subst _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Ha Hc V1 _)).
refine (Vd_EQ _ _ _ _ _ _ _ _ _ _ _ (proj1 L2) (EQ_refl _ _ _ _ Hc (proj1 (proj2 (proj1 L2))))).
apply sim_cons; [exact (conj Ha (proj1 (proj2 V1)))|intros n; exact (rstE_id _ _ (proj1 Hr n))].
Defined.
Context {B B' : term} (eB : ETy (Γ ,, A @ sA) s B B').
Notation HB := (fun G r H => proj1 (ty_ok eB G r H)).
Definition tm_app {f g a b} (ef : ETm Γ s f g (tProd A sA B)) (ea : ETm Γ sA a b A) : ETm Γ s (tApp f a sA) (tApp g b sA) B[a..].
Proof.
refine {| tmc := fun G r => let v := arg (tyc eA) r (pc0 (tmc ea G r)) (pv0 (tmc ea G r)) in
  @mkPt G _ (cc (tyc eB G (bnd (tyc eA) r G hid (inst r a) v))) (fnv sA s (tyc eA) (tyc eB) r (pc0 (tmc ef G r)) (pv0 (tmc ef G r)) G hid (inst r a) v) |}; intros G r Hr.
destruct (tm_ok ef _ _ Hr) as [F1 F2]; destruct (tm_ok ea _ _ Hr) as [K1 K2].
pose proof (arg_V2 _ _ _ _ HA _ Hr _ _ _ _ _ K1 K2) as V; pose proof (fn_V2 _ _ _ _ _ _ _ HA HB _ Hr _ _ _ _ _ F1 F2) as F.
split; [exact (inst_LR _ _ _ _ _ _ _ HA HB _ Hr _ _ (proj1 V))|].
exact (app_V2 _ _ _ _ _ _ _ _ hid _ (cc (tyc eA G r)) _ (fun D w b v => cc (tyc eB D (bnd (tyc eA) r D w b v))) _ _ _ (proj1 Hr) (proj1 (Pi_ok _ _ _ _ _ _ _ HA HB _ _ Hr)) F V (proj1 (proj2 (proj1 V)))).
Defined.
Definition tm_eta {f} A1 (ef : ETm Γ s f f (tProd A sA B)) : ETm Γ s (tLambda A1 sA (tApp (shf f) (tRel 0) sA)) f (tProd A sA B).
Proof.
refine {| tmc := fun G r => mkPt (pc s (Pi sA (tyc eA) (tyc eB) r)) (pin s (fnv sA s (tyc eA) (tyc eB) r (pc0 (tmc ef G r)) (pv0 (tmc ef G r)))) |}; intros G r Hr.
destruct (tm_ok ef _ _ Hr) as [F1 F2]; pose proof (fn_V2 _ _ _ _ _ _ _ HA HB _ Hr _ _ _ _ _ F1 F2) as F.
destruct (Pi_ok _ _ _ _ _ _ _ HA HB _ _ Hr) as [Hc HL]; split; [exact HL|].
exact (in_V2 hid sA _ _ s Hc (Pi_SC _ _ _ _ _ _ _ _ _ HA HB Hr) _ _ _ _ (eta_V2 _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Hc (proj1 F))).
Defined.
End Products.

(* universes *)
Definition tm_code {Γ A B} s (x : forall G, env G -> uV s G) : (forall G (r : env G), VE Γ r -> LR s G r A _ (El (Uc (sm s (x G r)))) /\ LR s G r B _ (El (Uc (sm s (x G r)))) /\ cv (inst r A) (inst r B)) ->
  ETm Γ set A B (tSort s).
Proof.
intros H; refine {| tmc := fun G r => @mkPt G _ (ucd s G) (x G r) |}; intros G r Hr; split; [apply ucd_LR|].
destruct (H _ _ Hr) as (H1&H2&H3); exact (u_V2 _ _ _ _ _ _ (proj1 Hr) H1 H2 H3).
Defined.
Definition tm_prop Γ : ETm Γ set (tSort prop) (tSort prop) (tSort set).
Proof. refine (tm_code set (fun G r => mkU (cT no_leaf G prop)) _); intros G r Hr; exact (ty_ok (ty_sort Γ prop) _ _ Hr). Defined.
Definition tm_nat Γ : ETm Γ set tNat tNat (tSort set).
Proof. refine (tm_code set (fun G r => mkU (cN no_leaf G)) _); intros G r Hr; exact (ty_ok (ty_nat Γ) _ _ Hr). Defined.
Definition tm_empty Γ s : ETm Γ set (tEmpty s) (tEmpty s) (tSort s).
Proof.
refine (tm_code s (fun G r => match s return uV s G with set => mkU (cS no_leaf G (@N0 G)) | prop => @N0 G end) _).
intros G r Hr; pose proof (ty_ok (ty_empty Γ s) _ _ Hr) as H; destruct s; exact H.
Defined.
(* impredicativity: at sort PROP the domain is arbitrary, and the code is the relation of the product *)
Definition tm_prod {Γ sA sB A C B D} (eA : ETm Γ set A C (tSort sA)) (eB : ETm (Γ ,, A @ sA) set B D (tSort sB)) : ETm Γ set (tProd A sA B) (tProd C sA D) (tSort sB).
Proof.
destruct sB.
- refine (tm_code set (fun G r => mkU (cP no_leaf G G hid sA _ (Uc (sm sA (smf eA G r))) _ (fun X w b v => Uc (sm set (smf eB X (bnd (tyc (univ_ty eA)) r X w b v)))))) _).
  intros G r Hr; exact (ty_ok (ty_pi (univ_ty eA) (univ_ty eB)) _ _ Hr).
- refine (tm_code prop (fun G r => sqr (Pi sA (tyc (univ_ty eA)) (tyc (univ_ty eB)) r)) _).
  intros G r Hr; exact (ty_ok (ty_pi (univ_ty eA) (univ_ty eB)) _ _ Hr).
Defined.

(* numerals *)
Definition tm_zero Γ : ETm Γ set tZero tZero tNat.
Proof. refine {| tmc := fun G r => mkPt (cN U_leaf G) vZ |}; intros G r Hr; split; [exact (HN _ _ _ Hr)|apply V2_zero]. Defined.
Definition tm_succ {Γ n n'} (e : ETm Γ set n n' tNat) : ETm Γ set (tSucc n) (tSucc n') tNat.
Proof. refine {| tmc := fun G r => mkPt (cN U_leaf G) (vS (nv e G r)) |}; intros G r Hr; split; [exact (HN _ _ _ Hr)|apply V2_succ; exact (nv_V2 _ _ e _ _ Hr)]. Defined.

(** * Contexts: the identity is a valid environment *)
Definition IdE Γ := { G : context & { r : env G | VE Γ r /\ forall n, et (r n) = tRel n } }.
Definition id_nil : IdE ε.
Proof.
exists ε; exists (fun n => Ent (tRel n) (cS U_leaf ε (@N0 ε)) tt); split; [|reflexivity]; split; [|exact I]; intros n.
assert (H : wf (cS U_leaf ε (@N0 ε))) by (split; [apply N0_cand|split; [apply N0_cand|split; auto]]); exact (conj H (neutral _ _ _ H (Pred.N0_var n))).
Defined.
Definition id_cons {Γ A s} (H : IdE Γ) (e : ETy Γ s A A) : IdE (Γ ,, A @ s).
Proof.
destruct H as (G&r&Hr&Hn); set (u := of_wk (Pred.nxt G)); eexists; exists (bnd (tyc e) r _ u (tRel 0) (dv0 (rc u (cc (tyc e G r))))).
pose proof (proj1 (ty_ok e _ _ Hr)) as HA; pose proof (Q_rst _ _ _ _ _ _ u (LR_wf _ _ _ _ _ _ HA)) as Ha; split.
- exact (VE_ext _ _ _ _ _ _ u _ _ _ _ Hr HA (conj Ha (neutral _ _ _ Ha (Pred.N0_var 0)))).
- intros [|n]; [reflexivity|]; change (Rh u (et (r n)) = tRel (S n)); rewrite Hn; exact (Rh_nxt G _).
Defined.

(** * Fundamental lemma *)
Theorem fundamental : (forall Γ, [ ⊢ Γ ] -> IdE Γ) * ((forall Γ s A, [ Γ ⊢ A @ s ] -> ETy Γ s A A) * ((forall Γ s t A, [ Γ ⊢ t : A @ s ] -> ETm Γ s t t A) *
  ((forall Γ s A B, [ Γ ⊢ A ≡ B @ s ] -> ETy Γ s A B) * (forall Γ s t u A, [ Γ ⊢ t ≡ u : A @ s ] -> ETm Γ s t u A)))).
Proof.
apply (typing_r IdE (fun Γ s A => ETy Γ s A A) (fun Γ s t A => ETm Γ s t t A) ETy ETm); intros.
- exact id_nil.
- now apply id_cons.
- apply ty_sort.
- apply ty_nat.
- apply ty_empty.
- now apply ty_pi.
- now apply univ_ty.
- now apply tm_var.
- apply tm_prop.
- apply tm_nat.
- now apply tm_prod.
- eapply tm_lam; eassumption.
- eapply tm_app; eassumption.
- apply tm_zero.
- now apply tm_succ.
- eapply elim_tm; eassumption.
- apply tm_empty.
- eapply empty_elim; eassumption.
- eapply tm_conv; eassumption.
- now apply ty_pi.
- assumption.
- now apply univ_ty.
- now apply ty_sym.
- eapply ty_trans; eassumption.
- eapply tm_beta; eassumption.
- eapply tm_eta; eassumption.
- now apply tm_prod.
- eapply tm_app; eassumption.
- eapply tm_lam; eassumption.
- now apply tm_succ.
- eapply elim_tm; eassumption.
- eapply elim_zero; eassumption.
- eapply elim_succ; eassumption.
- eapply empty_elim; eassumption.
- assumption.
- eapply tm_conv; eassumption.
- now apply tm_sym.
- eapply tm_trans; eassumption.
Qed.

(** * Normalisation and convertibility, at both sorts *)
Lemma inst_id G (r : env G) t : (forall n, et (r n) = tRel n) -> inst r t = t.
Proof. intros H; unfold inst; rewrite <- (instId'_term t) at 2; now apply ext_term. Qed.
Theorem conv_tm Γ s t u A : [ Γ ⊢ t ≡ u : A @ s ] -> cv t u.
Proof.
intros H; destruct (Datatypes.fst fundamental _ (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd wf_ctx))) _ _ _ _ _ H)) as (G&r&Hr&Hn).
pose proof (tm_cv _ _ _ _ _ (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd fundamental))) _ _ _ _ _ H) _ r r Hr (proj1 Hr)) as K; now rewrite !inst_id in K.
Qed.
Theorem conv_ty Γ s A B : [ Γ ⊢ A ≡ B @ s ] -> cv A B.
Proof.
intros H; destruct (Datatypes.fst fundamental _ (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd wf_ctx))) _ _ _ _ H)) as (G&r&Hr&Hn).
pose proof (ty_cv _ _ _ _ (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd fundamental))) _ _ _ _ H) _ r r Hr (proj1 Hr)) as K; now rewrite !inst_id in K.
Qed.
Theorem norm_tm Γ s t A : [ Γ ⊢ t : A @ s ] -> exists v, inhabited (isNf t v).
Proof. intros H; destruct (conv_tm _ _ _ _ _ (cqRefl _ _ _ _ H)) as [[v _ Hv _ _]]; now exists v. Qed.
Theorem norm_ty Γ s A : [ Γ ⊢ A @ s ] -> exists v, inhabited (isNf A v).
Proof. intros H; destruct (conv_ty _ _ _ _ (ceRefl _ _ _ H)) as [[v _ Hv _ _]]; now exists v. Qed.

(** * Consistency *)
Lemma closed_sub (t : term) : forall k σ, (forall m, closedn k (σ m)) -> closedn k t[σ].
Proof.
assert (Hup : forall k σ, (forall m, closedn k (σ m)) -> forall m, closedn (S k) (up_term_term σ m)) by (intros k σ H [|m]; [reflexivity|exact (closedn_shift _ _ (H m))]).
unfold closedn, is_true in *; induction t; intros k σ H; cbn; try reflexivity; try exact (H _); rewrite ?Bool.andb_true_iff; repeat split; auto.
Qed.
Lemma red_closed t u : [t ⤳ u] -> closed0 t -> closed0 u.
Proof.
unfold closed0, is_true; intros H; remember false as d eqn:e; induction H; try (subst; discriminate); cbn; intros Hc; rewrite ?Bool.andb_true_iff in *; try tauto.
destruct Hc as [[_ Ht] Ha]; exact (closedn_beta _ _ _ Ht Ha).
Qed.
Lemma reds_closed t u : [t ⤳* u] -> closed0 t -> closed0 u.
Proof. induction 1; [auto|intros Hc; eauto using red_closed]. Qed.
Theorem consistency_empty t s : [ ε ⊢ t : tEmpty s @ s ] -> False.
Proof.
intros H; assert (Hb : cv tNat tNat) by (apply Pred.cv_dnf; constructor).
(* an environment of closed terms *)
pose (r := (fun _ => Ent tNat (cT U_leaf ε prop) (@N0 ε)) : env ε).
assert (Hr : VE ε r) by (split; [intros n; exact (conj eq_refl (conj Hb (conj (N0_cand ε) (conj (N0_cand ε) (fun X u t t' => conj (fun k => k) (fun k => k))))))|exact I]).
destruct (empty_V2 _ _ _ _ (Datatypes.fst (Datatypes.snd (Datatypes.snd fundamental)) _ _ _ _ H) _ _ Hr) as (_&_&K).
destruct (proj1 K) as [n _ R _ W _ _]; apply (closed0_whne n); [|exact W].
refine (reds_closed _ _ R _); apply closed_sub; intros m; reflexivity.
Qed.
(* falsity, as the product of all propositions *)
Definition Fls := tProd (tSort prop) set (tRel 0).
Lemma Fls_ty : [ ε ⊢ Fls : tSort prop @ set ].
Proof.
assert (H : [ ε ⊢ tSort prop : tSort set @ set ]) by (apply tmProp; constructor); refine (tmProd _ _ _ _ prop H _).
exact (tmVar (ε ,, tSort prop @ set) 0 (tSort prop) set (cCons _ _ _ cNil (tySort _ prop cNil)) (in_here ε (tSort prop) set)).
Qed.
Theorem consistency t : [ ε ⊢ t : Fls @ prop ] -> False.
Proof.
intros H.
(* a closed argument, with the relation of neutral terms as its value *)
pose (b := tNat); assert (Hb : cv b b) by (apply Pred.cv_dnf; constructor).
assert (HT : T (cT U_leaf ε prop) (cT U_leaf ε prop) b (@N0 ε) b (@N0 ε)) by exact (conj Hb (conj (N0_cand ε) (conj (N0_cand ε) (fun X u t t' => conj (fun k => k) (fun k => k))))).
pose (r := (fun _ => Ent b (cT U_leaf ε prop) (@N0 ε)) : env ε).
assert (Hr : VE ε r) by (split; [intros n; exact (conj eq_refl HT)|exact I]).
assert (HB : LRf (ε ,, tSort prop @ set) prop (tRel 0) (tyc (univ_ty (tm_var (ε ,, tSort prop @ set) 0 _ set (in_here _ _ _))))) by (intros X x Hx; exact (proj1 (ty_ok (univ_ty _) _ _ Hx))).
pose proof (tm_ok (Datatypes.fst (Datatypes.snd (Datatypes.snd fundamental)) _ _ _ _ H) _ _ Hr) as [H1 H2].
pose proof (fn_V2 _ _ _ _ _ _ _ (fun G r H => proj1 (ty_ok (ty_sort ε prop) G r H)) HB _ Hr _ _ _ _ _ H1 H2) as F.
pose proof (proj1 (proj2 (proj1 F)) ε hid b (@N0 ε) b (@N0 ε) HT ε hid) as [K _].
assert (K' : Pred.N0r (Rh (@hid ε) (tApp (Rh (@hid ε) (inst r t)) b set)) (Rh (@hid ε) (tApp (Rh (@hid ε) (inst r t)) b set))) by exact (proj1 K); rewrite !Rh_id in K'.
destruct K' as [n _ R _ W _ _].
apply (closed0_whne n); [|exact W].
assert (Hc : closed0 (tApp (inst r t) b set)) by (assert (C : closedn 0 (inst r t)) by (apply closed_sub; intros m; reflexivity); unfold closed0, closedn, is_true in *; cbn; now rewrite C).
exact (reds_closed _ _ R Hc).
Qed.
Theorem consistency_set t : [ ε ⊢ t : tProd (tSort set) set (tRel 0) @ set ] -> False.
Proof.
intros H.
(* a closed argument, with the relation of neutral terms as its value *)
pose (b := tNat); pose (E0 := mkU (cS no_leaf ε (@N0 ε))); assert (Hb : cv b b) by (apply Pred.cv_dnf; constructor).
assert (HT : T (cL U_leaf ε tt) (cL U_leaf ε tt) b E0 b E0) by exact (conj Hb (conj (N0_cand ε) (conj (N0_cand ε) (fun X u t t' => conj (fun k => k) (fun k => k))))).
pose (r := (fun _ => Ent b (cL U_leaf ε tt) E0) : env ε).
assert (Hr : VE ε r) by (split; [intros n; exact (conj I HT)|exact I]).
assert (HB : LRf (ε ,, tSort set @ set) set (tRel 0) (tyc (univ_ty (tm_var (ε ,, tSort set @ set) 0 _ set (in_here _ _ _))))) by (intros X x Hx; exact (proj1 (ty_ok (univ_ty _) _ _ Hx))).
pose proof (tm_ok (Datatypes.fst (Datatypes.snd (Datatypes.snd fundamental)) _ _ _ _ H) _ _ Hr) as [H1 H2].
pose proof (fn_V2 _ _ _ _ _ _ _ (fun G r H => proj1 (ty_ok (ty_sort ε set) G r H)) HB _ Hr _ _ _ _ _ H1 H2) as F.
pose proof (proj1 (proj2 (proj1 F)) ε hid b E0 b E0 HT ε hid) as [K _].
assert (K' : Pred.N0r (Rh (@hid ε) (tApp (Rh (@hid ε) (inst r t)) b set)) (Rh (@hid ε) (tApp (Rh (@hid ε) (inst r t)) b set))) by exact (proj1 K); rewrite !Rh_id in K'.
destruct K' as [n _ R _ W _ _].
apply (closed0_whne n); [|exact W].
assert (Hc : closed0 (tApp (inst r t) b set)) by (assert (C : closedn 0 (inst r t)) by (apply closed_sub; intros m; reflexivity); unfold closed0, closedn, is_true in *; cbn; now rewrite C).
exact (reds_closed _ _ R Hc).
Qed.
Print Assumptions fundamental. Print Assumptions norm_tm. Print Assumptions consistency. Print Assumptions consistency_set. Print Assumptions consistency_empty.
