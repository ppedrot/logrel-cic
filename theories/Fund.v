(* The fundamental lemma. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Import LR Subst Irr Valid Sem Rules Nat Empty Id Sig Typing.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, sc, bot, bot_dec).

(** * Types *)
Definition ty_sort Γ s : ETy Γ set (tSort s) (tSort s).
Proof. refine {| tyc := fun G r _ => mkCd (ucd s G) |}; intros G r Hr; split; [apply ucd_LR|split; [apply ucd_LR|apply Basics.cv_dnf; [reflexivity|constructor]]]. Defined.
Definition ty_nat Γ : ETy Γ set tNat tNat.
Proof. refine {| tyc := caN |}; intros G r Hr; split; [exact (HN _ _ _ Hr)|split; [exact (HN _ _ _ Hr)|apply Basics.cv_dnf; [reflexivity|constructor]]]. Defined.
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

(* products; those over propositions only require the truth of their type *)
Section Products.
Context {Γ : context} {sA : sort} {A A' : term} (eA : ETy Γ sA A A').
Notation HA := (fun G r H => proj1 (ty_ok eA G r H)).
(* the value of an argument, and its validity *)
Definition av {a b} (ea : ETm Γ sA a b A) {G} {r : env G} (Hr : VE Γ r) := arg HA Hr (proj1 (tm_ok ea G r Hr)) (pv0 (tmc ea G r Hr)).
Lemma av_V2 a b (ea : ETm Γ sA a b A) G (r : env G) (Hr : VE Γ r) : V2 r a b (rc hid (cc (tyc eA G r Hr))) (av ea Hr).
Proof. exact (arg_V2 HA Hr _ _ _ _ _ (proj1 (tm_ok ea G r Hr)) (proj2 (tm_ok ea G r Hr))). Qed.
Lemma av_ok {a b} (ea : ETm Γ sA a b A) {G} {r : env G} (Hr : VE Γ r) : okE (Ex (inst r a) (tyc eA G r Hr) hid (av ea Hr)).
Proof. exact (arg_ok HA Hr _ _ (proj1 (av_V2 _ _ ea _ _ Hr))). Qed.
Lemma body_LR {s t u B} (e : ETm (Γ ,, A @ sA) s t u B) : LRf (Γ ,, A @ sA) s B (fun G r H => mkCd (pc0 (tmc e G r H))).
Proof. intros X x Hx; exact (proj1 (tm_ok e _ _ Hx)). Qed.
(* the type of an application *)
Lemma app_LR {s a b} {B : term} {cb : cfam s (Γ ,, A @ sA)} (HB : LRf (Γ ,, A @ sA) s B cb) (ea : ETm Γ sA a b A) G (r : env G) (Hr : VE Γ r) :
  LR s G r B[a..] _ (cc (cb G (bnd (tyc eA) Hr G hid (inst r a) (av ea Hr)) (bnd_VE HA Hr hid (av_ok ea Hr)))).
Proof. exact (inst_LR HA Hr HB _ _ (proj1 (av_V2 _ _ ea _ _ Hr)) (av_ok ea Hr)). Qed.

(** ** Relevant products *)
Definition lam_set {t u B} A1 A2 (e : ETm (Γ ,, A @ sA) set t u B) : ETm Γ set (tLambda A1 sA t) (tLambda A2 sA u) (tProd A sA B).
Proof.
refine {| tmc := fun G r Hr => mkPt (Pi HA (fun G r H => mkCd (pc0 (tmc e G r H))) Hr) (lamv HA (tmc e) Hr) |}; intros G r Hr.
split; [exact (proj2 (Pi_ok HA _ (body_LR e) _ _ Hr))|exact (lam_V2 HA _ (body_LR e) _ _ A1 A2 _ _ Hr (fun X x Hx => proj2 (tm_ok e X x Hx)))].
Defined.
Definition beta_set {t B a} A1 (e : ETm (Γ ,, A @ sA) set t t B) (ea : ETm Γ sA a a A) : ETm Γ set (tApp (tLambda A1 sA t) a sA) t[a..] B[a..].
Proof.
refine {| tmc := fun G r Hr => tmc e G (bnd (tyc eA) Hr G hid (inst r a) (av ea Hr)) (bnd_VE HA Hr hid (av_ok ea Hr)) |}; intros G r Hr.
pose proof (proj1 (av_V2 _ _ ea _ _ Hr)) as V1; pose proof (Q_rst _ _ _ _ _ _ hid (LR_wf _ _ _ _ _ _ (HA _ _ Hr))) as Ha.
destruct (tm_ok e _ _ (bnd_VE HA Hr hid (av_ok ea Hr))) as [L1 L2].
split; [exact (app_LR (body_LR e) ea _ _ Hr)|]; pose proof (LR_wf _ _ _ _ _ _ L1) as Hc.
assert (Sa : sA = set -> SC r a) by (intros q; exact (SC_STB _ _ _ _ _ q Ha (proj2 V1))).
refine (V2_red _ _ _ _ _ _ _ (proj1 Hr) Hc (fun _ => SC_app _ _ _ _ _ (lam_SC HA _ (body_LR e) _ A1 (fun X x Hx => proj2 (tm_ok e X x Hx)) _ _ Hr) Sa) (rBeta _ _ _ _ _) (Vd_subst _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Ha Hc V1 _)).
refine (Vd_EQ _ _ _ _ _ _ _ _ _ _ _ (proj1 L2) (EQ_refl _ _ _ _ Hc (proj1 (proj2 (proj1 L2))))).
apply sim_cons; [exact (av_ok ea Hr)|intros n; exact (rstE_id _ _ (proj1 Hr n))].
Defined.
Section Set_cod.
Context {B B' : term} (eB : ETy (Γ ,, A @ sA) set B B').
Notation HB := (fun G r H => proj1 (ty_ok eB G r H)).
Definition fv {f g} (ef : ETm Γ set f g (tProd A sA B)) {G} {r : env G} (Hr : VE Γ r) := fnv HA Hr HB (proj1 (tm_ok ef G r Hr)) (pv0 (tmc ef G r Hr)).
Definition app_set {f g a b} (ef : ETm Γ set f g (tProd A sA B)) (ea : ETm Γ sA a b A) : ETm Γ set (tApp f a sA) (tApp g b sA) B[a..].
Proof.
refine {| tmc := fun G r Hr => @mkPt set G _ (cc (tyc eB G (bnd (tyc eA) Hr G hid (inst r a) (av ea Hr)) (bnd_VE HA Hr hid (av_ok ea Hr)))) (fv ef Hr G hid (inst r a) (av ea Hr) (av_ok ea Hr)) |}; intros G r Hr.
pose proof (av_V2 _ _ ea _ _ Hr) as V; pose proof (fn_V2 HA Hr HB _ _ _ _ _ (proj1 (tm_ok ef _ _ Hr)) (proj2 (tm_ok ef _ _ Hr))) as F.
split; [exact (app_LR HB ea _ _ Hr)|].
exact (app_V2 _ _ _ _ _ _ _ _ hid _ (cc (tyc eA G r Hr)) _ _ (fun D w b v (k : okE (Ex b (tyc eA G r Hr) w v)) => cc (tyc eB D (bnd (tyc eA) Hr D w b v) (bnd_VE HA Hr w k))) _ _ _
  (proj1 Hr) (proj1 (Pi_ok HA _ HB _ _ Hr)) F V (proj1 (proj2 (proj1 V))) (av_ok ea Hr)).
Defined.
Definition eta_set {f} A1 (ef : ETm Γ set f f (tProd A sA B)) : ETm Γ set (tLambda A1 sA (tApp (shf f) (tRel 0) sA)) f (tProd A sA B).
Proof.
refine {| tmc := fun G r Hr => mkPt (Pi HA (tyc eB) Hr) (fv ef Hr) |}; intros G r Hr.
pose proof (fn_V2 HA Hr HB _ _ _ _ _ (proj1 (tm_ok ef _ _ Hr)) (proj2 (tm_ok ef _ _ Hr))) as F.
destruct (Pi_ok HA _ HB _ _ Hr) as [Hc HL]; split; [exact HL|exact (eta_V2 _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Hc (proj1 F))].
Defined.
End Set_cod.
(** ** Impredicative products *)
Definition lam_prop {t u B} x y (e : ETm (Γ ,, A @ sA) prop t u B) : ETm Γ prop x y (tProd A sA B).
Proof.
refine (tm_pf (fun G r Hr => mkCd (PiC HA (fun G r H => mkCd (pc0 (tmc e G r H))) Hr)) (fun G r Hr => proj2 (PiC_ok HA _ (body_LR e) _ _ Hr)) _).
intros G r Hr; apply PiC_holds; intros D w b v k; exact (pf_ok _ _ _ _ e _ _ (bnd_VE HA Hr w k)).
Defined.
Definition app_prop {B B' f g a b} x y (eB : ETy (Γ ,, A @ sA) prop B B') (ef : ETm Γ prop f g (tProd A sA B)) (ea : ETm Γ sA a b A) : ETm Γ prop x y B[a..].
Proof.
refine (tm_pf (fun G r Hr => tyc eB G _ (bnd_VE HA Hr hid (av_ok ea Hr))) (fun G r Hr => app_LR (fun G r H => proj1 (ty_ok eB G r H)) ea _ _ Hr) _).
intros G r Hr; exact (pf_app HA Hr (fun G r H => proj1 (ty_ok eB G r H)) _ _ (proj1 (tm_ok ef _ _ Hr)) (pf_ok _ _ _ _ ef _ _ Hr) _ _ _).
Defined.
Definition beta_prop {t B a} x y (e : ETm (Γ ,, A @ sA) prop t t B) (ea : ETm Γ sA a a A) : ETm Γ prop x y B[a..].
Proof.
refine (tm_pf (fun G r Hr => mkCd (pc0 (tmc e G _ (bnd_VE HA Hr hid (av_ok ea Hr))))) (fun G r Hr => app_LR (body_LR e) ea _ _ Hr) _).
intros G r Hr; exact (pf_ok _ _ _ _ e _ _ (bnd_VE HA Hr hid (av_ok ea Hr))).
Defined.
(** ** Both *)
Definition tm_lam {s t u B} A1 A2 : ETm (Γ ,, A @ sA) s t u B -> ETm Γ s (tLambda A1 sA t) (tLambda A2 sA u) (tProd A sA B) :=
  match s with set => lam_set A1 A2 | prop => lam_prop _ _ end.
Definition tm_beta {s t B a} A1 : ETm (Γ ,, A @ sA) s t t B -> ETm Γ sA a a A -> ETm Γ s (tApp (tLambda A1 sA t) a sA) t[a..] B[a..] :=
  match s with set => beta_set A1 | prop => beta_prop _ _ end.
Definition tm_app {s B B' f g a b} : ETy (Γ ,, A @ sA) s B B' -> ETm Γ s f g (tProd A sA B) -> ETm Γ sA a b A -> ETm Γ s (tApp f a sA) (tApp g b sA) B[a..] :=
  match s with set => fun eB => app_set eB | prop => fun eB => app_prop _ _ eB end.
Definition tm_eta {s B B' f} A1 : ETy (Γ ,, A @ sA) s B B' -> ETm Γ s f f (tProd A sA B) -> ETm Γ s (tLambda A1 sA (tApp (shf f) (tRel 0) sA)) f (tProd A sA B) :=
  match s with set => fun eB => eta_set eB A1 | prop => fun _ ef => tm_pi ef end.
End Products.

(* universes *)
Definition tm_code {Γ A B} s (x : forall G (r : env G), VE Γ r -> uV s G) : (forall G (r : env G) (H : VE Γ r), LR s G r A _ (Els s (x G r H)) /\ LR s G r B _ (Els s (x G r H)) /\ cv G (inst r A) (inst r B)) ->
  ETm Γ set A B (tSort s).
Proof.
intros H; refine {| tmc := fun G r H => @mkPt set G _ (ucd s G) (x G r H) |}; intros G r Hr; split; [apply ucd_LR|].
destruct (H _ _ Hr) as (H1&H2&H3); exact (u_V2 _ _ _ _ _ _ (proj1 Hr) H1 H2 H3).
Defined.
Definition tm_prop Γ : ETm Γ set (tSort prop) (tSort prop) (tSort set).
Proof. refine (tm_code set (fun G r _ => mkU (cT no_leaf G)) _); intros G r Hr; exact (ty_ok (ty_sort Γ prop) _ _ Hr). Defined.
Definition tm_nat Γ : ETm Γ set tNat tNat (tSort set).
Proof. refine (tm_code set (fun G r _ => mkU (cN no_leaf G)) _); intros G r Hr; exact (ty_ok (ty_nat Γ) _ _ Hr). Defined.
Definition tm_empty Γ s : ETm Γ set (tEmpty s) (tEmpty s) (tSort s).
Proof.
refine (tm_code s (fun G r _ => match s return uV s G with set => mkU (cE no_leaf G) | prop => pbot end) _).
intros G r Hr; pose proof (ty_ok (ty_empty Γ s) _ _ Hr) as H; destruct s; exact H.
Defined.
Definition tm_prod_set {Γ sA A C B D} (eA : ETm Γ set A C (tSort sA)) (eB : ETm (Γ ,, A @ sA) set B D (tSort set)) : ETm Γ set (tProd A sA B) (tProd C sA D) (tSort set).
Proof.
refine (tm_code set (fun G r Hr => mkU (cP no_leaf G G hid sA _ (sc_ (sm sA (smf eA G r Hr))) _ _ (fun X w b v (k : okE (Ex b (tyc (univ_ty eA) G r Hr) w v)) =>
  Uc (smf eB X (bnd (tyc (univ_ty eA)) Hr X w b v) (bnd_VE (fun G r H => proj1 (ty_ok (univ_ty eA) G r H)) Hr w k))))) _).
intros G r Hr; exact (ty_ok (ty_pi (univ_ty eA) (univ_ty eB)) _ _ Hr).
Defined.
(* impredicativity: the domain is any type, as the code is only the relation of the product *)
Definition tm_prod_prop {Γ sA A C B D} (eA : ETy Γ sA A C) (eB : ETm (Γ ,, A @ sA) set B D (tSort prop)) : ETm Γ set (tProd A sA B) (tProd C sA D) (tSort prop).
Proof.
refine (tm_code prop (fun G r Hr => PiP hid (fun D w b v (k : okE (Ex b (tyc eA G r Hr) w v)) => trv (cc (tyc (univ_ty eB) D (bnd (tyc eA) Hr D w b v) (bnd_VE (fun G r H => proj1 (ty_ok eA G r H)) Hr w k))))) _).
intros G r Hr; exact (ty_ok (ty_pi eA (univ_ty eB)) _ _ Hr).
Defined.

Definition tm_sig_set {Γ A C B D} (eA : ETm Γ set A C (tSort set)) (eB : ETm (Γ ,, A @ set) set B D (tSort set)) : ETm Γ set (tSig A B) (tSig C D) (tSort set).
Proof.
refine (tm_code set (fun G r Hr => mkU (cG no_leaf G G hid _ (Uc (smf eA G r Hr)) _ _ (fun X w b v (k : okE (Ex b (tyc (univ_ty eA) G r Hr) w v)) =>
  Uc (smf eB X (bnd (tyc (univ_ty eA)) Hr X w b v) (bnd_VE (fun G r H => proj1 (ty_ok (univ_ty eA) G r H)) Hr w k))))) _).
intros G r Hr; exact (ty_ok (ty_sig (univ_ty eA) (univ_ty eB)) _ _ Hr).
Defined.
(* the type of the second projection of a pair mentions the first one *)
Definition tm_sndBeta {Γ A A' B B' a a' b b'} (eA : ETy Γ set A A') (eB : ETy (Γ ,, A @ set) set B B') (ea : ETm Γ set a a' A) (eb : ETm Γ set b b' B[a..]) A1 B1 :
  ETm Γ set (tSnd (tPair A1 B1 a b)) b B[(tFst (tPair A1 B1 a b))..].
Proof. exact (tm_conv (tm_sndBeta0 ea eb A1 B1) (ty_subst eA (ty_l eB) (tm_sym (tm_fstBeta ea eb A1 B1)))). Defined.

(* equality is in PROP, even on a large type *)
Definition tm_id {Γ A A' x x' y y'} (eA : ETy Γ set A A') (ex : ETm Γ set x x' A) (ey : ETm Γ set y y' A) : ETm Γ set (tId A x y) (tId A' x' y') (tSort prop).
Proof. exact (tm_code prop (fun G r Hr => iP eA Hr ex ey) (fun G r Hr => id_ok eA Hr ex ey)). Defined.

(** * Contexts: the identity is a valid environment *)
(* it is only the identity on the variables of the context, the others are mapped to closed terms *)
Definition IdE Γ := { G : context & { r : env G | VE Γ r /\ forall n, n < length Γ -> et (r n) = tRel n } }.
Definition zE G : ent G := Ent tZero (cN U_leaf G) vZ.
Lemma zE_ok G : okE (zE G).
Proof. exact (conj I (proj1 (proj2 (proj1 (V2_zero G (fun _ => Ent tZero (cN U_leaf G) vZ)))))). Qed.
Definition id_nil : IdE ε.
Proof. exists ε; exists (fun n => zE ε); split; [split; [intros n; exact (zE_ok ε)|exact I]|intros n H; destruct (PeanoNat.Nat.nlt_0_r _ H)]. Defined.
Definition id_cons {Γ A s} (H : IdE Γ) (e : ETy Γ s A A) : IdE (Γ ,, A @ s).
Proof.
destruct H as (G&r&Hr&Hn); set (u := of_wk (Basics.nxt s G)); eexists; exists (bnd (tyc e) Hr _ u (tRel 0) (dv0 (rc u (cc (tyc e G r Hr))))).
pose proof (proj1 (ty_ok e _ _ Hr)) as HA; pose proof (Q_rst _ _ _ _ _ _ u (LR_wf _ _ _ _ _ _ HA)) as Ha; split.
- exact (VE_ext _ _ _ _ _ _ u _ _ _ _ Hr HA (okE_var _ _ _ u _ _ Ha)).
- intros [|n] H; [reflexivity|]; change (Rh u (et (r n)) = tRel (S n)); rewrite (Hn n) by (now apply PeanoNat.Nat.succ_lt_mono); unfold u; now rewrite Rh_nxt.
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
- eapply ty_sig; eassumption.
- now apply univ_ty.
- now apply tm_var.
- apply tm_prop.
- apply tm_nat.
- now apply tm_prod_set.
- now apply tm_prod_prop.
- eapply tm_lam; eassumption.
- eapply tm_app; eassumption.
- exact (tm_zero _).
- now apply tm_succ.
- eapply tm_natElim; eassumption.
- apply tm_empty.
- eapply tm_emptyElim; eassumption.
- eapply tm_id; eassumption.
- eapply tm_refl; eassumption.
- eapply tm_idElim; eassumption.
- eapply tm_sig_set; eassumption.
- eapply tm_pair; eassumption.
- eapply tm_fst; eassumption.
- eapply tm_snd; eassumption.
- eapply tm_conv; eassumption.
- now apply ty_pi.
- eapply ty_sig; eassumption.
- assumption.
- now apply univ_ty.
- now apply ty_sym.
- eapply ty_trans; eassumption.
- eapply tm_beta; eassumption.
- eapply tm_eta; eassumption.
- now apply tm_prod_set.
- now apply tm_prod_prop.
- eapply tm_app; eassumption.
- eapply tm_lam; eassumption.
- now apply tm_succ.
- eapply tm_natElim; eassumption.
- eapply tm_natElimZ; eassumption.
- eapply tm_natElimS; eassumption.
- eapply tm_emptyElim; eassumption.
- eapply tm_id; eassumption.
- eapply tm_refl; eassumption.
- eapply tm_idElim; eassumption.
- eapply tm_idBeta; eassumption.
- eapply tm_sig_set; eassumption.
- match goal with eA : ETy ?G ?sA ?A _, eB : ETy (?G ,, ?A @ ?sA) _ ?B _ |- ETm _ _ _ _ (tSig ?A ?B) => eapply (tm_pair eA eB); eassumption end.
- eapply tm_fst; eassumption.
- eapply tm_snd; eassumption.
- eapply tm_sigEta; eassumption.
- eapply tm_fstBeta; eassumption.
- eapply tm_sndBeta; eassumption.
- eapply tm_pi; eassumption.
- assumption.
- eapply tm_conv; eassumption.
- now apply tm_sym.
- eapply tm_trans; eassumption.
Qed.
Print Assumptions fundamental.
