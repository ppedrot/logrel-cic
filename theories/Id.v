(* Semantic rules: equality, reflexivity and its eliminator, whose motive depends on the proof. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel IdRel LR Subst Irr Valid Sem Rules Nat.
Section Gt.
Context {GT : GenTyping}.


(** * Variables and weakening *)
Definition tm_var Γ n A s (H : in_ctx Γ n A s) : ETm Γ s (tRel n) (tRel n) A.
Proof.
refine {| tmc := fun G r _ => mkPt (ec (r n)) (ev (r n)) |}; intros G r Hr; split; [exact (VE_var _ _ _ _ H _ _ Hr)|].
destruct (VAL_var _ r n (proj1 Hr)) as [H1 H2]; split; [exact (conj H1 H2)|split; [exact (conj H1 H2)|exact (proj1 H2)]].
Defined.
Lemma LR_shf G (r : env G) A s V (c : bcode G V) : okenv r -> LR s G (fun n => r (S n)) A _ c -> LR s G r (shf A) _ c.
Proof.
intros Hr H; assert (Hx : REN hid shift (fun n => r (S n)) r) by (intros n; exact (rstE_id _ _ (Hr (S n)))).
exact (proj1 renaming _ _ _ _ _ _ H _ hid shift _ _ _ (fun n => Hr (S n)) Hr Hx (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H))).
Qed.
Definition ty_wk {Γ C s' s A B} (e : ETy Γ s A B) : ETy (Γ ,, C @ s') s (shf A) (shf B).
Proof.
refine {| tyc := fun G r Hr => tyc e G _ (VE_tl _ _ _ _ _ Hr) |}; intros G r Hr; destruct (ty_ok e _ _ (VE_tl _ _ _ _ _ Hr)) as (H1&H2&H3).
split; [exact (LR_shf _ _ _ _ _ _ (proj1 Hr) H1)|split; [exact (LR_shf _ _ _ _ _ _ (proj1 Hr) H2)|rewrite !inst_x; exact H3]].
Defined.
Definition tm_wk {Γ C s' s t u A} (e : ETm Γ s t u A) : ETm (Γ ,, C @ s') s (shf t) (shf u) (shf A).
Proof.
refine {| tmc := fun G r Hr => tmc e G _ (VE_tl _ _ _ _ _ Hr) |}; intros G r Hr; destruct (tm_ok e _ _ (VE_tl _ _ _ _ _ Hr)) as (H1&H2).
split; [exact (LR_shf _ _ _ _ _ _ (proj1 Hr) H1)|exact (V2_wk _ r shift _ _ _ _ _ (proj1 Hr) (LR_wf _ _ _ _ _ _ H1) H2)].
Defined.
Definition tm_l {Γ s t u A} (e : ETm Γ s t u A) : ETm Γ s t t A.
Proof. refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2]; split; [exact H1|exact (V2_l _ _ _ _ _ _ _ H2)]. Defined.
Definition tm_r {Γ s t u A} (e : ETm Γ s t u A) : ETm Γ s u u A.
Proof.
refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2]; split; [exact H1|].
exact (V2_l _ _ _ _ _ _ _ (V2_sym _ _ _ _ _ _ _ (LR_wf _ _ _ _ _ _ H1) H2)).
Defined.
Lemma V2_T G (r r' : env G) t u V (c : bcode G V) v : wf c -> sim r r' -> V2 r t u c v -> T c c (inst r t) v (inst r' u) v.
Proof.
intros Hc Hs (_&H2&H3); refine (e_trans _ _ _ _ Hc Hc H3 (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs Hc H2 (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hs H2 (EQ_refl _ _ _ _ Hc (proj1 (proj2 H2)))))).
Qed.
Lemma T_hid G V (c : bcode G V) t v t' v' : T (rc hid c) (rc hid c) t v t' v' -> T c c t v t' v'.
Proof. destruct c; exact (fun H => H). Qed.
Lemma TS2 Γ s P0 P1 (c : cfam Γ) : LRf Γ s P0 c -> LRf Γ s P1 c -> forall G (r r' : env G), VE Γ r -> sim r r' -> Tcv G (inst r P0) (inst r' P1).
Proof.
intros H0 H1 G r r' V Hs; refine (Tcv_trans _ _ _ _ (LR2_Tcv _ _ _ _ _ _ _ _ (proj1 V) (H0 _ _ V) (H1 _ _ V)) (Tcv_trans _ _ _ _ (LR_Tcv _ _ _ _ _ _ (proj1 V) (H1 _ _ V)) (Tcv_sym _ _ _ _))).
exact (LR_TS _ _ _ _ _ _ (H1 _ _ V) (proj1 V) G hid _ (fun n => eqE_trans _ _ _ _ (rstE_id _ _ (proj1 V n)) (Hs n))).
Qed.
(* instances of a term under two variables *)
Definition upi2 {G} (r : env G) t := subst_term (up_term_term (up_term_term (sub r))) t.
Lemma inst_cons2 G (r : env G) e1 e2 t : inst (cons e2 (cons e1 r)) t = (upi2 r t)[(et e2) .: (et e1)..].
Proof. unfold inst, upi2; rewrite substSubst_term; apply ext_term; intros [|[|n]]; [reflexivity|reflexivity|]; cbn; unfold funcomp; now asimpl. Qed.
Lemma inst_two G (r : env G) P t u : inst r P[t .: u..] = (upi2 r P)[(inst r t) .: (inst r u)..].
Proof. unfold inst, upi2; rewrite !substSubst_term; apply ext_term; intros [|[|n]]; [reflexivity|reflexivity|]; cbn; unfold funcomp; now asimpl. Qed.
Lemma under2_ty Γ sA A (ca : cfam Γ) sB B (cb : cfam (Γ ,, A @ sA)) s P Q (HA : LRf Γ sA A ca) (HB : LRf (Γ ,, A @ sA) sB B cb) (e : ETy (Γ ,, A @ sA ,, B @ sB) s P Q)
  G (r r' : env G) X Y : VE Γ r -> sim r r' -> Tcv G X (inst r A) -> Tcv (ct G ,, X @ set) Y (upi r B) -> Tcv (ct G ,, X @ set ,, Y @ set) (upi2 r P) (upi2 r' Q).
Proof.
intros Hr Hs HX HY; destruct (fresh _ _ _ _ _ _ _ X Hr (HA _ _ Hr) HX) as (KC&r1&V1&E1&E2).
destruct (fresh_sim _ _ _ _ _ _ (proj1 V1) (E2 (tRel 0)) E1 Hs) as (r1'&S1&_&E3); rewrite <- E2 in HY.
pose proof (under_ty _ _ _ _ _ _ _ HB e _ r1 r1' Y V1 S1 HY) as K.
assert (U : forall (q : env (cex G X KC)) (q0 : env G), (forall t, inst q t = upi q0 t) -> forall t, upi q t = upi2 q0 t).
{ intros q q0 H t; unfold upi at 1, upi2; apply ext_term; intros [|n]; [reflexivity|]; exact (f_equal (ren_term shift) (H (tRel n))). }
rewrite (U _ _ E2), (U _ _ E3) in K; exact K.
Qed.

(** * Values of terms, at the code of their type *)
Section Vof.
Context {Γ : context} {sA : sort} {A A' : term} (eA : ETy Γ sA A A') {G : con} {r : env G} (Hr : VE Γ r).
Notation a := (cc (tyc eA G r Hr)).
Lemma iLR : LR sA G r A _ a. Proof. exact (proj1 (ty_ok eA G r Hr)). Qed.
Lemma iWf : wf a. Proof. exact (LR_wf _ _ _ _ _ _ iLR). Qed.
Lemma vof_Q {y y'} (ey : ETm Γ sA y y' A) : Q (pc0 (tmc ey G r Hr)) a.
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok ey G r Hr)) _ _ (proj1 Hr) iLR). Qed.
Definition vof {y y'} (ey : ETm Γ sA y y' A) := cst (vof_Q ey) (pv0 (tmc ey G r Hr)).
Lemma vof_V2 {y y'} (ey : ETm Γ sA y y' A) : V2 r y y' a (vof ey).
Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ (vof_Q ey) (proj1 Hr) (proj2 (tm_ok ey G r Hr))). Qed.
(* the relation of equality proofs *)
Definition iB {y y' z z'} (ey : ETm Γ sA y y' A) (ez : ETm Γ sA z z' A) : rel G := IdB a (inst r y) (vof ey) (inst r z) (vof ez).
Notation iC ey ez := (cId a (inst r _) (vof ey) (inst r _) (vof ez)).
Lemma vof_l {y y'} (ey : ETm Γ sA y y' A) : T a a (inst r y) (vof ey) (inst r y) (vof ey). Proof. exact (proj1 (proj2 (proj1 (vof_V2 ey)))). Qed.
Lemma iB_cand {y y' z z'} (ey : ETm Γ sA y y' A) (ez : ETm Γ sA z z' A) : cand (idf U_leaf a (inst r y) (inst r z)) (iB ey ez).
Proof. exact (id_cand _ _ _ _ _ _ _ iWf (vof_l ey) (vof_l ez)). Qed.
Lemma id_ok {y y' z z'} (ey : ETm Γ sA y y' A) (ez : ETm Γ sA z z' A) :
  LR prop G r (tId A y z) _ (cId a (inst r y) (vof ey) (inst r z) (vof ez)) /\ LR prop G r (tId A' y' z') _ (cId a (inst r y) (vof ey) (inst r z) (vof ez)) /\ Tcv G (inst r (tId A y z)) (inst r (tId A' y' z')).
Proof.
destruct (ty_ok eA G r Hr) as (_&HA'&K1); destruct (vof_V2 ey) as ([Y1 Y2]&[Y1' Y2']&Y3), (vof_V2 ez) as ([Z1 Z2]&[Z1' Z2']&Z3).
split; [|split].
- exact (lrId sA G r A y z _ a (vof ey) (vof ez) _ (cId a (inst r y) (vof ey) (inst r z) (vof ez)) iLR Y1 Y2 Z1 Z2 (id_Q _ _ _ _ _ _ _ _ _ _ _ _ _ iWf iWf iWf (proj1 Y2) (proj1 Z2))).
- exact (lrId sA G r A' y' z' _ a (vof ey) (vof ez) _ (cId a (inst r y) (vof ey) (inst r z) (vof ez)) HA' Y1' Y2' Z1' Z2' (id_Q _ _ _ _ _ _ _ _ _ _ _ _ _ iWf iWf iWf (e_sym _ _ _ iWf Y3) (e_sym _ _ _ iWf Z3))).
- exact (Tcv_tm _ _ _ _ (tcv_id _ _ _ _ _ _ _ K1 (tm_tcv _ _ _ _ _ ey _ _ _ Hr (proj1 Hr)) (tm_tcv _ _ _ _ _ ez _ _ _ Hr (proj1 Hr)))).
Qed.
(* the type of proofs, in a related environment *)
Lemma idT_cv {y y' z z'} (ey : ETm Γ sA y y' A) (ez : ETm Γ sA z z' A) D (w : D ⊑ G) r' : sim (rste w r) r' ->
  Tcv D (tId (inst r' A) (inst r' y) (inst r' z)) (idf U_leaf a (inst r y) (inst r z) D w).
Proof.
intros Hs; exact (LR_TS _ _ _ _ _ _ (proj1 (id_ok ey ez)) (proj1 Hr) D w r' Hs).
Qed.
End Vof.
Definition ty_id {Γ sA A A' y y' z z'} (eA : ETy Γ sA A A') (ey : ETm Γ sA y y' A) (ez : ETm Γ sA z z' A) : ETy Γ prop (tId A y z) (tId A' y' z').
Proof. exact {| tyc := fun G r Hr => mkCd (cId (cc (tyc eA G r Hr)) (inst r y) (vof eA Hr ey) (inst r z) (vof eA Hr ez)); ty_ok := fun G r Hr => id_ok eA Hr ey ez |}. Defined.

(* in a code without values *)
Lemma cS_ty {so} G (r : env G) t t' B V (c : bcode G V) v F C : okenv r -> LR so G r B _ c -> LR so G r B _ (cS U_leaf G F C) -> V2 r t t' c v -> V2 r t t' (cS U_leaf G F C) tt.
Proof.
intros Hr H1 H2 H; pose proof (V2_cst _ _ _ _ _ _ _ _ _ (proj1 irr _ _ _ _ _ _ H1 _ _ Hr H2) Hr H) as K.
revert K; generalize (cst (proj1 irr _ _ _ _ _ _ H1 _ _ Hr H2) v); intros []; exact (fun K => K).
Qed.

(** * Reflexivity *)
Section Refl.
Context {Γ : context} {sA : sort} {A A' x x' : term} (eA : ETy Γ sA A A') (ex : ETm Γ sA x x' A).
Lemma refl_in G (r : env G) (Hr : VE Γ r) D (w : D ⊑ G) A1 x1 A2 x2 : Tcv D (ty (cc (tyc eA G r Hr)) D w) A1 -> Tcv D (ty (cc (tyc eA G r Hr)) D w) A2 ->
  tcv D (ty (cc (tyc eA G r Hr)) D w) (Rh w (inst r x)) x1 -> tcv D (ty (cc (tyc eA G r Hr)) D w) (Rh w (inst r x)) x2 -> iB eA Hr ex ex D w (tRefl A1 x1) (tRefl A2 x2).
Proof.
intros H1 H2 H3 H4; pose proof (T_rst _ _ _ _ _ _ w _ _ _ _ (iWf eA Hr) (vof_l eA Hr ex)) as Kx.
assert (K : forall A1 x1, Tcv D (ty (cc (tyc eA G r Hr)) D w) A1 -> tcv D (ty (cc (tyc eA G r Hr)) D w) (Rh w (inst r x)) x1 -> isR D (ty (cc (tyc eA G r Hr)) D w) (Rh w (inst r x)) (Rh w (inst r x)) (tRefl A1 x1)).
{ intros A0 x0 K1 K2; pose proof (tcv_refl _ _ _ _ K2) as K3; exists A0 x0; auto.
  refine (trd_refl _ _ _ (tcv_r _ _ _ _ (tcv_conv _ _ _ _ _ (tcv_rfl _ _ _ _ _ K1 K2) (Tcv_tm _ _ _ _ (tcv_id _ _ _ _ _ _ _ (Tcv_l _ _ _ K1) K3 K3))))). }
right; split; [exact (isR_cv _ _ _ _ _ _ (K _ _ H1 H3) (K _ _ H2 H4))|split; [exact (K _ _ H1 H3)|split; [exact (K _ _ H2 H4)|exact (T_e _ _ Kx)]]].
Qed.
Lemma refl_tc G (r : env G) (Hr : VE Γ r) D (w : D ⊑ G) r' : sim (rste w r) r' ->
  (Tcv D (ty (cc (tyc eA G r Hr)) D w) (inst r' A) /\ tcv D (ty (cc (tyc eA G r Hr)) D w) (Rh w (inst r x)) (inst r' x)) /\ (Tcv D (ty (cc (tyc eA G r Hr)) D w) (inst r' A') /\ tcv D (ty (cc (tyc eA G r Hr)) D w) (Rh w (inst r x)) (inst r' x')).
Proof.
intros Hs; pose proof (VE_rst _ _ _ _ w Hr) as Hw; pose proof (VE_sim _ _ _ _ Hw Hs) as Hr'.
pose proof (LR_TS _ _ _ _ _ _ (iLR eA Hr) (proj1 Hr) D w _ (proj1 Hw)) as K0; pose proof (LR_TS _ _ _ _ _ _ (iLR eA Hr) (proj1 Hr) D w _ Hs) as K.
pose proof (tm_tcv _ _ _ _ _ ex _ _ _ Hw Hs) as L; pose proof (tm_tcv _ _ _ _ _ ex _ _ _ Hr' (proj1 Hr')) as L'; rewrite <- inst_rst.
pose proof (tcv_conv _ _ _ _ _ L K0) as M; pose proof (tcv_conv _ _ _ _ _ L' K) as M'.
split; [split; [exact (Tcv_sym _ _ _ K)|exact (tcv_trans _ _ _ _ _ M (tcv_sym _ _ _ _ M'))]|split; [|exact M]].
exact (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ K) (ty_tcv _ _ _ _ eA _ _ _ Hr' (proj1 Hr'))).
Qed.
End Refl.
(* reflexivity is valid, for both sides of a pair of related annotations *)
Definition ty_r {Γ s A B} (e : ETy Γ s A B) : ETy Γ s B B.
Proof.
refine {| tyc := tyc e |}; intros G r Hr; destruct (ty_ok e _ _ Hr) as (H1&H2&H3); exact (conj H2 (conj H2 (Tcv_r _ _ _ H3))).
Defined.
Definition ty_l {Γ s A B} (e : ETy Γ s A B) : ETy Γ s A A.
Proof. refine {| tyc := tyc e |}; intros G r Hr; destruct (ty_ok e _ _ Hr) as (H1&H2&H3); exact (conj H1 (conj H1 (Tcv_l _ _ _ H3))). Defined.
Definition tm_conv {Γ s t u A B} (e : ETm Γ s t u A) (eA : ETy Γ s A B) : ETm Γ s t u B.
Proof.
refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2], (ty_ok eA _ _ Hr) as (K1&K2&_); split; [|exact H2].
exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) K2 (proj1 irr _ _ _ _ _ _ K1 _ _ (proj1 Hr) H1)).
Defined.
Lemma refl_Vd {Γ sA A A' x x'} (eA : ETy Γ sA A A') (ex : ETm Γ sA x x' A) G (r : env G) (Hr : VE Γ r) :
  Vd r (tRefl A x) (cId (cc (tyc eA G r Hr)) (inst r x) (vof eA Hr ex) (inst r x) (vof eA Hr ex)) tt /\ Vd r (tRefl A' x') (cId (cc (tyc eA G r Hr)) (inst r x) (vof eA Hr ex) (inst r x) (vof eA Hr ex)) tt.
Proof.
split; (split; [apply vlS|split]).
- destruct (refl_tc eA ex G r Hr _ hid r (fun n => rstE_id _ _ (proj1 Hr n))) as [[K1 K2] _]; pose proof (refl_in eA ex _ r Hr _ hid _ _ _ _ K1 K1 K2 K2) as K; exact (conj K K).
- intros D w r' Hs; destruct (refl_tc eA ex G r Hr _ w _ (proj1 (VE_rst _ _ _ _ w Hr))) as [[K1 K2] _], (refl_tc eA ex G r Hr _ w _ Hs) as [[L1 L2] _].
  pose proof (refl_in eA ex _ r Hr _ w _ _ _ _ K1 L1 K2 L2) as K; rewrite !inst_rst in K; exact (conj K K).
- destruct (refl_tc eA ex G r Hr _ hid r (fun n => rstE_id _ _ (proj1 Hr n))) as [_ [K1 K2]]; pose proof (refl_in eA ex _ r Hr _ hid _ _ _ _ K1 K1 K2 K2) as K; exact (conj K K).
- intros D w r' Hs; destruct (refl_tc eA ex G r Hr _ w _ (proj1 (VE_rst _ _ _ _ w Hr))) as [_ [K1 K2]], (refl_tc eA ex G r Hr _ w _ Hs) as [_ [L1 L2]].
  pose proof (refl_in eA ex _ r Hr _ w _ _ _ _ K1 L1 K2 L2) as K; rewrite !inst_rst in K; exact (conj K K).
Qed.
Definition tm_refl {Γ sA A A' x x'} (eA : ETy Γ sA A A') (ex : ETm Γ sA x x' A) : ETm Γ prop (tRefl A x) (tRefl A' x') (tId A x x).
Proof.
refine {| tmc := fun G r Hr => @mkPt _ G _ (cId (cc (tyc eA G r Hr)) (inst r x) (vof eA Hr ex) (inst r x) (vof eA Hr ex)) tt |}; intros G r Hr; split; [exact (proj1 (id_ok eA Hr ex ex))|].
destruct (refl_Vd eA ex _ _ Hr) as [V V']; split; [exact V|split; [exact V'|]].
destruct (refl_tc eA ex G r Hr _ hid r (fun n => rstE_id _ _ (proj1 Hr n))) as [[K1 K2] [L1 L2]]; pose proof (refl_in eA ex _ r Hr _ hid _ _ _ _ K1 L1 K2 L2) as K; exact (conj K K).
Defined.

(** * Elimination *)
(* a valid proof is stably reflexivity, or stably neutral *)
Lemma idB_isR G V (a : bcode G V) x v y v' D (w : D ⊑ G) p p' : IdB a x v y v' D w p p' -> isRu p -> isRu p'.
Proof. intros [H|(_&_&H&_)] K; [destruct (isRu_ne _ _ _ _ H K)|exact (isR_u _ _ _ _ _ H)]. Qed.
Lemma idB_isR' G V (a : bcode G V) x v y v' D (w : D ⊑ G) p p' : IdB a x v y v' D w p p' -> isRu p' -> isRu p.
Proof. intros [H|(_&H&_)] K; [destruct (isRu_ne _ _ _ _ (N0_sym _ _ _ _ H) K)|exact (isR_u _ _ _ _ _ H)]. Qed.
Lemma idB_N0 G V (a : bcode G V) x v y v' D (w : D ⊑ G) p p' : IdB a x v y v' D w p p' -> ~ isRu p -> N0r D (idf U_leaf a x y D w) p p'.
Proof. intros [H|(_&H&_)] K; [exact H|destruct (K (isR_u _ _ _ _ _ H))]. Qed.
Lemma idB_wn G V (a : bcode G V) x v y v' D (w : D ⊑ G) p p' : IdB a x v y v' D w p p' -> wn p.
Proof. intros [H|(_&H&_)]; [exact (wn_ne _ _ _ _ H)|exact (isRu_wn _ (isR_u _ _ _ _ _ H))]. Qed.
Lemma isRu_ren D G (w : D ⊑ G) p : isRu p -> isRu (Rh w p).
Proof. intros (A&x&[R]); exists (Rh w A), (Rh w x); constructor; exact (Pred.R_red _ _ _ _ (tRefl A x) R). Qed.
Lemma idB_RFS G (r : env G) V (a : bcode G V) x v y v' p : Vd r p (cId a x v y v') tt -> isRu (inst r p) -> RFS r p.
Proof. intros [_ [H1 H2]] K; split; [exact K|]; intros D w r' Hs; exact (idB_isR _ _ _ _ _ _ _ _ _ _ _ (proj1 (H2 D w r' Hs)) (isRu_ren _ _ w _ K)). Qed.
Lemma idB_Ns G (r : env G) V (a : bcode G V) x v y v' p : Vd r p (cId a x v y v') tt -> ~ isRu (inst r p) -> forall D (w : D ⊑ G) r', sim (rste w r) r' -> N0r D (idf U_leaf a x y D w) (Rh w (inst r p)) (inst r' p).
Proof.
intros [_ [H1 H2]] K D w r' Hs; pose proof (idB_N0 _ _ _ _ _ _ _ _ _ _ _ (proj1 H1) K) as N.
assert (Kw : ~ isRu (Rh w (inst r p))) by exact (isRu_ne _ _ _ _ (N0_Rh _ _ w _ _ _ N)).
exact (idB_N0 _ _ _ _ _ _ _ _ _ _ _ (proj1 (H2 D w r' Hs)) Kw).
Qed.
Lemma Ns_NEs G (r : env G) p (F : fam G) : (forall D (w : D ⊑ G) r', sim (rste w r) r' -> N0r D (F D w) (Rh w (inst r p)) (inst r' p)) -> NEs r p.
Proof. intros H D w r' Hs; destruct (N0_whd _ _ _ _ (H D w r' Hs)) as (n&n'&_&R&_&W); exists n'; exact (conj R W). Qed.

Section Elim.
Context {Γ : context} {sA s : sort} {A A' x x' : term} (eA : ETy Γ sA A A') (ex : ETm Γ sA x x' A).
Notation HA := (fun G r H => proj1 (ty_ok eA G r H)).
(* the type of proofs in the context of the motive *)
Notation I := (tId (shf A) (shf x) (tRel 0)).
Definition ev0 : ETm (Γ ,, A @ sA) sA (tRel 0) (tRel 0) (shf A) := tm_var _ 0 _ _ (in_here Γ A sA).
Definition eI : ETy (Γ ,, A @ sA) prop I (tId (shf A') (shf x') (tRel 0)) := ty_id (ty_wk eA) (tm_wk ex) ev0.
Notation HI := (fun G r H => proj1 (ty_ok eI G r H)).
Context {P P' : term} (eP : ETy (Γ ,, A @ sA ,, I @ prop) s P P').
Lemma HP1 : LRf (Γ ,, A @ sA ,, I @ prop) s P (tyc eP). Proof. intros X z Hz; exact (proj1 (ty_ok eP _ _ Hz)). Qed.
Lemma HP2 : LRf (Γ ,, A @ sA ,, I @ prop) s P' (tyc eP). Proof. intros X z Hz; exact (proj1 (proj2 (ty_ok eP _ _ Hz))). Qed.

(** ** Instances of the motive *)
Notation ΓI := (Γ ,, A @ sA ,, I @ prop).
Lemma mot2 P0 P1 (H0 : LRf ΓI s P0 (tyc eP)) (H1 : LRf ΓI s P1 (tyc eP)) G (r r' : env G) (Hr : VE Γ r) b b' v v' q q' : sim r r' ->
  T (cc (tyc eA G r Hr)) (cc (tyc eA G r Hr)) b v b' v' -> IdB (cc (tyc eA G r Hr)) (inst r x) (vof eA Hr ex) b v G hid q q' -> Tcv G (upi2 r P0)[q .: b..] (upi2 r' P1)[q' .: b'..].
Proof.
intros Hs Hb Hq; pose proof (iWf eA Hr) as Hc; set (a := cc (tyc eA G r Hr)) in *.
assert (Tb : T a a b v b v) by exact (e_trans _ _ _ _ Hc Hc Hb (e_sym _ _ _ Hc Hb)).
set (r1 := cons (Ent b a v) r); assert (V1 : VE (Γ ,, A @ sA) r1) by exact (VE_cons _ _ _ _ _ _ a _ _ Hr (HA _ _ Hr) (conj Hc Tb)).
assert (S1 : sim r1 (cons (Ent b' a v') r')) by (apply sim_cons; [exact (conj Hc Hb)|exact Hs]).
pose proof (LR_wf _ _ _ _ _ _ (HI _ _ V1)) as HcI; set (ci := cc (tyc eI G r1 V1)) in *.
assert (HQ : Q ci (cId a (inst r x) (vof eA Hr ex) b v)).
{ refine (proj1 irr _ _ _ _ _ _ (HI _ _ V1) _ _ (proj1 V1) _).
  destruct (V2_wk _ r1 shift _ _ _ _ _ (proj1 V1) Hc (V2_l _ _ _ _ _ _ _ (vof_V2 eA Hr ex))) as [[X1 X2] _]; destruct (VAL_var _ r1 0 (proj1 V1)) as [Y1 Y2].
  exact (lrId sA G r1 (shf A) (shf x) (tRel 0) _ a (vof eA Hr ex) v _ (cId a (inst r x) (vof eA Hr ex) b v) (LR_shf _ _ _ _ _ _ (proj1 V1) (HA _ _ Hr)) X1 X2 Y1 Y2
    (eq_ind_r (fun z => Q (cId a z (vof eA Hr ex) b v) (cId a (inst r x) (vof eA Hr ex) b v)) (id_Q _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hc Hc (vof_l eA Hr ex) Tb) (inst_x _ shift r1 x))). }
assert (Tq : T ci ci q tt q' tt) by (pose proof (proj2 (proj1 (proj2 (proj2 HQ)) G hid q q') Hq) as K; exact (conj K K)).
assert (V2e : VE ΓI (cons (Ent q ci tt) r1)) by exact (VE_cons _ _ _ _ _ _ ci _ _ V1 (HI _ _ V1) (conj HcI (e_trans _ _ _ _ HcI HcI Tq (e_sym _ _ _ HcI Tq)))).
rewrite <- (inst_cons2 _ r (Ent b a v) (Ent q ci tt)), <- (inst_cons2 _ r' (Ent b' a v') (Ent q' ci tt)).
refine (TS2 _ _ _ _ _ H0 H1 _ _ _ V2e _); apply sim_cons; [exact (conj HcI Tq)|exact S1].
Qed.

(** ** Typing of eliminations *)
Definition elI {G} (r : env G) A x P hr y n := tIdElim (inst r A) (inst r x) (upi2 r P) (inst r hr) (inst r y) n.
(* the hypotheses of the rules, for one side *)
Definition wtI A0 x0 P0 h0 := LRf ΓI s P0 (tyc eP) /\ forall G (r : env G) (Hr : VE Γ r),
  Tcv G (inst r A) (inst r A0) /\ T (cc (tyc eA G r Hr)) (cc (tyc eA G r Hr)) (inst r x) (vof eA Hr ex) (inst r x0) (vof eA Hr ex) /\
  Tcv (ct G ,, inst r A0 @ set ,, idMotTy (inst r A0) (inst r x0) @ set) (upi2 r P0) (upi2 r P0) /\ ttm G (upi2 r P0)[(tRefl (inst r A0) (inst r x0)) .: (inst r x0)..] (inst r h0).
Lemma tcA G (r : env G) (Hr : VE Γ r) b v b' v' : T (cc (tyc eA G r Hr)) (cc (tyc eA G r Hr)) b v b' v' -> tcv G (inst r A) b b'.
Proof. intros H; exact (tcv_conv _ _ _ _ _ (escape _ _ _ (iWf eA Hr) H) (Tcv_sym _ _ _ (LR_Tcv _ _ _ _ _ _ (proj1 Hr) (HA _ _ Hr)))). Qed.
Lemma mot_I G (r r' : env G) : VE Γ r -> sim r r' -> Tcv (ct G ,, inst r A @ set ,, idMotTy (inst r A) (inst r x) @ set) (upi2 r P) (upi2 r' P').
Proof.
intros Hr Hs; pose proof (Tcv_l _ _ _ (ty_tcv _ _ _ _ eA _ _ _ Hr (proj1 Hr))) as K.
refine (under2_ty _ _ _ _ _ _ _ _ _ _ (fun G r H => proj1 (ty_ok eA G r H)) HI eP _ _ _ _ _ Hr Hs K _).
pose proof (Tcv_l _ _ _ (under_ty _ _ _ _ _ _ _ (fun G r H => proj1 (ty_ok eA G r H)) eI _ _ _ _ Hr (proj1 Hr) K)) as K'.
refine (eq_ind _ (fun z => Tcv _ z _) K' _ _); exact (f_equal2 (fun a b => tId a b (tRel 0)) (upi_shf _ r A) (upi_shf _ r x)).
Qed.
Lemma rfl_B {G} {r : env G} (Hr : VE Γ r) A1 x1 A2 x2 v : Tcv G (inst r A) A1 -> Tcv G (inst r A) A2 -> T (cc (tyc eA G r Hr)) (cc (tyc eA G r Hr)) (inst r x) (vof eA Hr ex) x1 v ->
  tcv G (inst r A) (inst r x) x2 -> IdB (cc (tyc eA G r Hr)) (inst r x) (vof eA Hr ex) (inst r x) (vof eA Hr ex) G hid (tRefl A1 x1) (tRefl A2 x2).
Proof.
intros H1 H2 H3 H4; pose proof (LR_Tcv _ _ _ _ _ _ (proj1 Hr) (HA _ _ Hr)) as K; pose proof (Tcv_sym _ _ _ K) as K'.
apply (refl_in eA ex _ r Hr _ hid); rewrite ?Rh_id; [exact (Tcv_trans _ _ _ _ K' H1)|exact (Tcv_trans _ _ _ _ K' H2)|exact (tcv_conv _ _ _ _ _ (tcA _ _ _ _ _ _ _ H3) K)|exact (tcv_conv _ _ _ _ _ H4 K)].
Qed.
Lemma elI_trd A0 x0 P0 h0 y y0 (W : wtI A0 x0 P0 h0) (ey : ETm Γ sA y y0 A) G (r : env G) (Hr : VE Γ r) n n' : trd G (tId (inst r A) (inst r x) (inst r y)) n n' ->
  IdB (cc (tyc eA G r Hr)) (inst r x) (vof eA Hr ex) (inst r y) (vof eA Hr ey) G hid n n' -> trd G (upi2 r P0)[n .: (inst r y0)..] (elI r A0 x0 P0 h0 y0 n) (elI r A0 x0 P0 h0 y0 n').
Proof.
intros R Hn; destruct W as [HP0 W]; destruct (W _ _ Hr) as (K1&K2&K3&K4); pose proof (iWf eA Hr) as Hc.
pose proof (iB_cand eA Hr ex ey) as HC; pose proof (c_trans HC _ _ _ _ _ Hn (c_sym HC _ _ _ _ Hn)) as Hnn.
pose proof (V2_T _ _ _ _ _ _ _ _ Hc (proj1 Hr) (vof_V2 eA Hr ey)) as Ty.
pose proof (tcA _ _ _ _ _ _ _ K2) as Kx; pose proof (tcA _ _ _ _ _ _ _ Ty) as Ky.
refine (trd_idElim _ _ _ _ _ _ _ _ (Tcv_r _ _ _ K1) (ttm_conv _ _ _ _ (tcv_r _ _ _ _ Kx) K1) K3 K4 (ttm_conv _ _ _ _ (tcv_r _ _ _ _ Ky) K1) (trd_conv _ _ _ _ _ R (Tcv_tm _ _ _ _ (tcv_id _ _ _ _ _ _ _ K1 Kx Ky))) _).
exact (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ (mot2 _ _ HP0 HP0 _ _ _ Hr _ _ _ _ _ _ (proj1 Hr) Ty Hnn)) (mot2 _ _ HP0 HP0 _ _ _ Hr _ _ _ _ _ _ (proj1 Hr) Ty Hn)).
Qed.
Lemma elI_beta A0 x0 P0 h0 y y0 (W : wtI A0 x0 P0 h0) (ey : ETm Γ sA y y0 A) G (r : env G) (Hr : VE Γ r) n : 
  IdB (cc (tyc eA G r Hr)) (inst r x) (vof eA Hr ex) (inst r y) (vof eA Hr ey) G hid n n -> isRu n -> trd G (upi2 r P0)[n .: (inst r y0)..] (elI r A0 x0 P0 h0 y0 n) (inst r h0).
Proof.
intros Hn Hu; destruct Hn as [N|(_&K&_&E)]; [destruct (isRu_ne _ _ _ _ N Hu)|].
destruct K as [A1 z R HA1 Hz Hy]; assert (Hn' : IdB (cc (tyc eA G r Hr)) (inst r x) (vof eA Hr ex) (inst r y) (vof eA Hr ey) G hid n (tRefl A1 z)).
{ pose proof (mkR _ _ _ _ _ _ _ R HA1 Hz Hy) as K; pose proof (mkR _ _ _ _ _ _ _ (trd_refl _ _ _ (trd_r _ _ _ _ R)) HA1 Hz Hy) as K'.
  right; split; [exact (isR_cv _ _ _ _ _ _ K K')|split; [exact K|split; [exact K'|exact E]]]. }
repeat rewrite Rh_id in R; repeat rewrite Rh_id in Hz; repeat rewrite Rh_id in Hy; pose proof (T_hid _ _ _ _ _ _ _ (T_i (cc (tyc eA G r Hr)) (cc (tyc eA G r Hr)) E)) as E'.
pose proof (res_id _ _ (cc (tyc eA G r Hr)) (vof eA Hr ex)) as e; pose proof (res_id _ _ (cc (tyc eA G r Hr)) (vof eA Hr ey)) as e'; unfold res in e, e'; rewrite !Rh_id, e, e' in E'; clear E e e'.
destruct W as [HP0 W]; pose proof (W _ _ Hr) as (K1&K2&K3&K4); pose proof (iWf eA Hr) as Hc.
pose proof (LR_Tcv _ _ _ _ _ _ (proj1 Hr) (HA _ _ Hr)) as K0; pose proof (Tcv_sym _ _ _ K0) as K0'.
pose proof (tcv_conv _ _ _ _ _ Hz K0') as Hz'; pose proof (Tcv_trans _ _ _ _ K0 HA1) as HA1'.
pose proof (V2_T _ _ _ _ _ _ _ _ Hc (proj1 Hr) (vof_V2 eA Hr ey)) as Ty; pose proof (tcA _ _ _ _ _ _ _ K2) as Kx; pose proof (tcA _ _ _ _ _ _ _ Ty) as Ky; pose proof (tcA _ _ _ _ _ _ _ E') as Kxy.
assert (R' : trd G (tId (inst r A) (inst r x) (inst r y)) n (tRefl A1 z)) by exact (trd_conv _ _ _ _ _ R (Tcv_sym _ _ _ (Tcv_tm _ _ _ _ (tcv_id _ _ _ _ _ _ _ K0 (tcv_refl _ _ _ _ Kxy) (tcv_refl _ _ _ _ Ky))))).
refine (trd_trans _ _ _ _ _ (elI_trd _ _ _ _ _ _ (conj HP0 W) ey _ _ Hr _ _ R' Hn') _).
pose proof (iB_cand eA Hr ex ey) as HC; pose proof (c_trans HC _ _ _ _ _ Hn' (c_sym HC _ _ _ _ Hn')) as Hnn.
refine (trd_conv _ _ _ _ _ _ (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ (mot2 _ _ HP0 HP0 _ _ _ Hr _ _ _ _ _ _ (proj1 Hr) Ty Hn')) (mot2 _ _ HP0 HP0 _ _ _ Hr _ _ _ _ _ _ (proj1 Hr) Ty Hnn))).
pose proof (rfl_B Hr _ _ _ _ _ K1 K1 K2 Kx) as B1; pose proof (rfl_B Hr _ _ _ _ _ K1 HA1' K2 Hz') as B2.
refine (trd_idBeta _ _ _ _ _ _ _ _ (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ K1) HA1') (tcv_conv _ _ _ _ _ (tcv_trans _ _ _ _ _ (tcv_sym _ _ _ _ Kx) Hz') K1)
  (tcv_conv _ _ _ _ _ (tcv_trans _ _ _ _ _ (tcv_sym _ _ _ _ Kx) (tcv_trans _ _ _ _ _ Kxy Ky)) K1) K3 K4 _).
exact (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ (mot2 _ _ HP0 HP0 _ _ _ Hr _ _ _ _ _ _ (proj1 Hr) K2 B1)) (mot2 _ _ HP0 HP0 _ _ _ Hr _ _ _ _ _ _ (proj1 Hr) (e_trans _ _ _ _ Hc Hc E' Ty) B2)).
Qed.

Lemma wtl {hr hr'} (eh : ETm Γ s hr hr' P[(tRefl A x) .: x..]) : wtI A x P hr.
Proof.
split; [exact HP1|]; intros G r Hr; pose proof (tm_tcv _ _ _ _ _ eh _ _ _ Hr (proj1 Hr)) as Y; rewrite inst_two in Y.
exact (conj (Tcv_l _ _ _ (ty_tcv _ _ _ _ eA _ _ _ Hr (proj1 Hr))) (conj (vof_l eA Hr ex) (conj (Tcv_l _ _ _ (mot_I _ _ _ Hr (proj1 Hr))) (tcv_l _ _ _ _ Y)))).
Qed.
Lemma mot_rfl G (r r' : env G) : VE Γ r -> sim r r' -> Tcv G (upi2 r P)[(tRefl (inst r A) (inst r x)) .: (inst r x)..] (upi2 r' P')[(tRefl (inst r' A') (inst r' x')) .: (inst r' x')..].
Proof.
intros Hr Hs; pose proof (ty_tcv _ _ _ _ eA _ _ _ Hr Hs) as K; pose proof (V2_T _ _ _ _ _ _ _ _ (iWf eA Hr) Hs (vof_V2 eA Hr ex)) as E.
exact (mot2 _ _ HP1 HP2 _ _ _ Hr _ _ _ _ _ _ Hs E (rfl_B Hr _ _ _ _ _ (Tcv_l _ _ _ K) K (vof_l eA Hr ex) (tm_tcv _ _ _ _ _ ex _ _ _ Hr Hs))).
Qed.
Lemma wtr {hr hr'} (eh : ETm Γ s hr hr' P[(tRefl A x) .: x..]) : wtI A' x' P' hr'.
Proof.
split; [exact HP2|]; intros G r Hr; pose proof (tm_tcv _ _ _ _ _ eh _ _ _ Hr (proj1 Hr)) as Y; rewrite inst_two in Y.
pose proof (ty_tcv _ _ _ _ eA _ _ _ Hr (proj1 Hr)) as K.
split; [exact K|split; [exact (V2_T _ _ _ _ _ _ _ _ (iWf eA Hr) (proj1 Hr) (vof_V2 eA Hr ex))|split; [|exact (ttm_conv _ _ _ _ (tcv_r _ _ _ _ Y) (mot_rfl _ _ _ Hr (proj1 Hr)))]]].
refine (Tcv_r _ _ _ (under2_ty _ _ _ _ _ _ _ _ _ _ (fun G r H => proj1 (ty_ok eA G r H)) HI eP _ _ _ _ _ Hr (proj1 Hr) (Tcv_sym _ _ _ K) _)).
pose proof (Tcv_sym _ _ _ (under_ty _ _ _ _ _ _ _ (fun G r H => proj1 (ty_ok eA G r H)) eI _ _ _ _ Hr (proj1 Hr) (Tcv_sym _ _ _ K))) as K'.
refine (eq_ind _ (fun z => Tcv _ z _) K' _ _); exact (f_equal2 (fun a b => tId a b (tRel 0)) (upi_shf _ r A') (upi_shf _ r x')).
Qed.
Lemma N0_B {y y'} (ey : ETm Γ sA y y' A) G (r : env G) (Hr : VE Γ r) n n' : N0r G (tId (inst r A) (inst r x) (inst r y)) n n' -> IdB (cc (tyc eA G r Hr)) (inst r x) (vof eA Hr ex) (inst r y) (vof eA Hr ey) G hid n n'.
Proof. intros N; left; exact (N0_conv _ _ _ _ _ N (idT_cv eA Hr ex ey _ hid _ (fun n => rstE_id _ _ (proj1 Hr n)))). Qed.
Lemma mot_N P0 P1 (H0 : LRf ΓI s P0 (tyc eP)) (H1 : LRf ΓI s P1 (tyc eP)) {y y'} (ey : ETm Γ sA y y' A) G (r r' : env G) n n' : VE Γ r -> sim r r' -> N0r G (tId (inst r A) (inst r x) (inst r y)) n n' ->
  Tcv G (upi2 r P0)[n .: (inst r y)..] (upi2 r' P1)[n' .: (inst r' y')..].
Proof. intros Hr Hs N; exact (mot2 _ _ H0 H1 _ _ _ Hr _ _ _ _ _ _ Hs (V2_T _ _ _ _ _ _ _ _ (iWf eA Hr) Hs (vof_V2 eA Hr ey)) (N0_B ey _ _ Hr _ _ N)). Qed.
Lemma idT2 {y y'} (ey : ETm Γ sA y y' A) G (r r' : env G) : VE Γ r -> sim r r' -> Tcv G (tId (inst r A) (inst r x) (inst r y)) (tId (inst r' A) (inst r' x) (inst r' y)).
Proof.
intros Hr Hs; exact (Tcv_trans _ _ _ _ (idT_cv eA Hr ex ey _ hid _ (fun n => rstE_id _ _ (proj1 Hr n))) (Tcv_sym _ _ _ (idT_cv eA Hr ex ey _ hid _ (fun n => eqE_trans _ _ _ _ (rstE_id _ _ (proj1 Hr n)) (Hs n))))).
Qed.

(** ** Eliminations of neutral proofs *)
Section Neutral.
Context {y y' hr hr' : term} (ey : ETm Γ sA y y' A) (eh : ETm Γ s hr hr' P[(tRefl A x) .: x..]).
Lemma id_N0 G (r r' : env G) n n' : VE Γ r -> sim r r' -> N0r G (tId (inst r A) (inst r x) (inst r y)) n n' ->
  N0r G (upi2 r P)[n .: (inst r y)..] (elI r A x P hr y n) (elI r' A' x' P' hr' y' n').
Proof.
intros Hr Hs N; pose proof (VE_sim _ _ _ _ Hr Hs) as Hr'; pose proof (mot_N _ _ HP1 HP2 ey _ _ _ _ _ Hr Hs N) as E1; destruct N as [m m' R R' K].
assert (Km : N0r G (tId (inst r A) (inst r x) (inst r y)) n m) by exact (N0i _ _ _ _ m m R (trd_refl _ _ _ (trd_r _ _ _ _ R)) (ncv_trans _ _ _ _ _ K (ncv_sym _ _ _ _ K))).
assert (Km' : N0r G (tId (inst r A) (inst r x) (inst r y)) n' m') by exact (N0i _ _ _ _ m' m' R' (trd_refl _ _ _ (trd_r _ _ _ _ R')) (ncv_trans _ _ _ _ _ (ncv_sym _ _ _ _ K) K)).
pose proof (idT2 ey _ _ _ Hr Hs) as ET.
exists (elI r A x P hr y m) (elI r' A' x' P' hr' y' m').
- exact (elI_trd _ _ _ _ _ _ (wtl eh) (tm_l ey) _ _ Hr _ _ R (N0_B (tm_l ey) _ _ Hr _ _ Km)).
- exact (trd_conv _ _ _ _ _ (elI_trd _ _ _ _ _ _ (wtr eh) ey _ _ Hr' _ _ (trd_conv _ _ _ _ _ R' ET) (N0_B ey _ _ Hr' _ _ (N0_conv _ _ _ _ _ Km' ET))) (Tcv_sym _ _ _ E1)).
- pose proof (tm_tcv _ _ _ _ _ eh _ _ _ Hr Hs) as Y; rewrite inst_two in Y; destruct (proj2 (wtr eh) _ _ Hr') as (_&_&K3&_).
  refine (ncv_conv _ _ _ _ _ (ncv_idElim _ _ _ _ _ _ _ _ _ _ _ _ _ (ty_tcv _ _ _ _ eA _ _ _ Hr Hs) (tm_tcv _ _ _ _ _ ex _ _ _ Hr Hs) (mot_I _ _ _ Hr Hs) K3 (mot_rfl _ _ _ Hr Hs) Y (tm_tcv _ _ _ _ _ ey _ _ _ Hr Hs) K
    (mot_N _ _ HP1 HP2 ey _ _ _ _ _ Hr Hs (N0_ne _ _ _ _ K))) _).
  exact (Tcv_sym _ _ _ (mot_N _ _ HP1 HP1 (tm_l ey) _ _ _ _ _ Hr (proj1 Hr) Km)).
Qed.
Lemma id_l G (r r' : env G) n n' : VE Γ r -> sim r r' -> N0r G (tId (inst r A) (inst r x) (inst r y)) n n' -> N0r G (upi2 r P)[n .: (inst r y)..] (elI r A x P hr y n) (elI r' A x P hr y n').
Proof.
intros Hr Hs N; pose proof (VE_sim _ _ _ _ Hr Hs) as Hr'; pose proof (N0_trans _ _ _ _ _ (N0_sym _ _ _ _ N) N) as N'; pose proof (idT2 ey _ _ _ Hr Hs) as ET.
refine (N0_trans _ _ _ _ _ (id_N0 _ _ _ _ _ Hr Hs N) (N0_sym _ _ _ _ (N0_conv _ _ _ _ _ (id_N0 _ _ _ _ _ Hr' (proj1 Hr') (N0_conv _ _ _ _ _ N' ET)) _))).
exact (Tcv_sym _ _ _ (mot_N _ _ HP1 HP1 (tm_l ey) _ _ _ _ _ Hr Hs N)).
Qed.
Lemma id_r G (r r' : env G) n n' : VE Γ r -> sim r r' -> N0r G (tId (inst r A) (inst r x) (inst r y)) n n' -> N0r G (upi2 r P')[n .: (inst r y')..] (elI r A' x' P' hr' y' n) (elI r' A' x' P' hr' y' n').
Proof.
intros Hr Hs N; pose proof (N0_trans _ _ _ _ _ N (N0_sym _ _ _ _ N)) as N'.
exact (N0_conv _ _ _ _ _ (N0_trans _ _ _ _ _ (N0_sym _ _ _ _ (id_N0 _ _ _ _ _ Hr (proj1 Hr) N')) (id_N0 _ _ _ _ _ Hr Hs N)) (mot_N _ _ HP1 HP2 ey _ _ _ _ _ Hr (proj1 Hr) N')).
Qed.
Lemma id_NSl G (r : env G) (Hr : VE Γ r) n V (c : bcode G V) : (forall D (w : D ⊑ G) r', sim (rste w r) r' -> N0r D (idf U_leaf (cc (tyc eA G r Hr)) (inst r x) (inst r y) D w) (Rh w (inst r n)) (inst r' n)) ->
  LR s G r P[n .: y..] _ c -> NS r (tIdElim A x P hr y n) c.
Proof.
intros HN HL D w r' Hs; pose proof (HN D w r' Hs) as N; rewrite <- inst_rst; rewrite <- (inst_rst _ _ w r n) in N; pose proof (VE_rst _ _ _ _ w Hr) as Hw.
refine (N0_conv _ _ _ _ _ (id_l _ _ _ _ _ Hw Hs (N0_conv _ _ _ _ _ N (Tcv_sym _ _ _ (idT_cv eA Hr ex ey _ w _ (proj1 Hw))))) _).
rewrite <- inst_two; exact (LR_TS _ _ _ _ _ _ HL (proj1 Hr) D w _ (proj1 Hw)).
Qed.
Lemma id_NSr G (r : env G) (Hr : VE Γ r) n V (c : bcode G V) : (forall D (w : D ⊑ G) r', sim (rste w r) r' -> N0r D (idf U_leaf (cc (tyc eA G r Hr)) (inst r x) (inst r y) D w) (Rh w (inst r n)) (inst r' n)) ->
  LR s G r P'[n .: y'..] _ c -> NS r (tIdElim A' x' P' hr' y' n) c.
Proof.
intros HN HL D w r' Hs; pose proof (HN D w r' Hs) as N; rewrite <- inst_rst; rewrite <- (inst_rst _ _ w r n) in N; pose proof (VE_rst _ _ _ _ w Hr) as Hw.
refine (N0_conv _ _ _ _ _ (id_r _ _ _ _ _ Hw Hs (N0_conv _ _ _ _ _ N (Tcv_sym _ _ _ (idT_cv eA Hr ex ey _ w _ (proj1 Hw))))) _).
rewrite <- inst_two; exact (LR_TS _ _ _ _ _ _ HL (proj1 Hr) D w _ (proj1 Hw)).
Qed.
End Neutral.

Section Env.
Context {G : con} {r : env G} (Hr : VE Γ r).
Notation a := (cc (tyc eA G r Hr)).
Definition ok1 b v := okE (Ex b (tyc eA G r Hr) hid v).
Definition E1 {b v} (k : ok1 b v) : VE (Γ ,, A @ sA) (bnd (tyc eA) Hr G hid b v) := bnd_VE HA Hr hid k.
Definition ok2' {b v} (k : ok1 b v) q := okE (Ex q (tyc eI G _ (E1 k)) hid tt).
Definition r2 {b v} (k : ok1 b v) q : env G := bnd (tyc eI) (E1 k) G hid q tt.
Definition E2 {b v} (k : ok1 b v) {q} (l : ok2' k q) : VE (Γ ,, A @ sA ,, I @ prop) (r2 k q) := bnd_VE HI (E1 k) hid l.
(* the code of the motive, at an element and a proof *)
Definition cM {b v} (k : ok1 b v) {q} (l : ok2' k q) := cc (tyc eP G _ (E2 k l)).
Lemma tyI y vy (Vy : Vd r y (rc hid a) vy) (k : ok1 (inst r y) vy) : LR prop G r (tId A x y) _ (cc (tyc eI G _ (E1 k))).
Proof.
pose proof (inst_LR HA HI Hr y vy Vy k) as H.
assert (E : I[y..] = tId A x y) by (cbn; now rewrite !Pred.shf_one).
exact (eq_ind _ (fun t => LR prop G r t _ _) H _ E).
Qed.
(* the substitution of both variables *)
Lemma P_LR P0 y e vy (Vy : Vd r y (rc hid a) vy) (k : ok1 (inst r y) vy) (Ve : Vd r e (rc hid (cc (tyc eI G _ (E1 k)))) tt) (l : ok2' k (inst r e)) :
  LRf (Γ ,, A @ sA ,, I @ prop) s P0 (tyc eP) -> LR s G r P0[e .: y..] _ (cM k l).
Proof.
intros HP; refine (proj1 substitution_all _ _ _ _ _ _ (HP _ _ (E2 k l)) (e .: y..) r (proj1 (E2 k l)) (proj1 Hr) _).
intros [|[|n]].
- split; [reflexivity|right; split; [exact (HS_wf _ _ _ (proj1 l))|exact Ve]].
- split; [symmetry; apply Rh_id|]; right.
  pose proof (Q_hid _ _ _ (proj1 k)) as K.
  pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Vy (EQ_sym _ _ _ _ _ _ _ (EQ_hid _ _ _ _ (proj1 k) (proj1 (proj2 Vy))))) as [V1 V2].
  split; [exact (HS_wf _ _ _ (q_l _ _ _ K))|split; [exact V1|exact V2]].
- split; [exact (eq_trans (eq_sym (Rh_id _ _)) (f_equal (Rh hid) (eq_sym (Rh_id _ _))))|left; exists n; split; [reflexivity|]].
  exact (eqE_trans _ _ _ _ (rstE_id _ _ (eqE_rst _ _ hid _ _ (proj1 Hr n))) (rstE_id _ _ (proj1 Hr n))).
Qed.
(* related arguments give equivalent codes *)
Lemma r2_sim {b v b' v'} (k : ok1 b v) (k' : ok1 b' v') q q' (l : ok2' k q) (l' : ok2' k' q') : T (rc hid a) (rc hid a) b v b' v' ->
  T (rc hid (cc (tyc eI G _ (E1 k)))) (rc hid (cc (tyc eI G _ (E1 k)))) q tt q' tt -> sim (r2 k q) (r2 k' q').
Proof.
intros Hb Hq; assert (H1 : sim (bnd (tyc eA) Hr G hid b v) (bnd (tyc eA) Hr G hid b' v')) by (apply sim_cons; [exact (conj (proj1 k) Hb)|exact (sim_rst _ _ hid _ _ (proj1 Hr))]).
pose proof (irr_sim _ _ _ _ _ _ _ _ _ H1 (HI _ _ (E1 k)) (HI _ _ (E1 k'))) as HQ; pose proof (Q_rst _ _ _ _ _ _ hid HQ) as HQ'.
apply sim_cons; [split; [exact HQ'|exact (conj (proj1 Hq) (proj1 (proj1 (proj2 (proj2 HQ')) G hid q q') (proj1 Hq)))]|exact (sim_rst _ _ hid _ _ H1)].
Qed.
Lemma cM_Q {b v b' v'} (k : ok1 b v) (k' : ok1 b' v') q q' (l : ok2' k q) (l' : ok2' k' q') : T (rc hid a) (rc hid a) b v b' v' ->
  T (rc hid (cc (tyc eI G _ (E1 k)))) (rc hid (cc (tyc eI G _ (E1 k)))) q tt q' tt -> Q (cM k l) (cM k' l').
Proof. intros Hb Hq; exact (irr_sim _ _ _ _ _ _ _ _ _ (r2_sim k k' _ _ l l' Hb Hq) (HP1 _ _ (E2 k l)) (HP1 _ _ (E2 k' l'))). Qed.
(* the arguments of the eliminator, in that environment *)
Section Args.
Context {y y' e e' : term} (ey : ETm Γ sA y y' A) (ee : ETm Γ prop e e' (tId A x y)).
Notation vy := (vof eA Hr ey).
Lemma yV2 : V2 r y y' (rc hid a) vy. Proof. exact (V2_rhid _ _ _ _ _ _ _ (proj1 Hr) (iWf eA Hr) (vof_V2 eA Hr ey)). Qed.
Lemma ky : ok1 (inst r y) vy. Proof. exact (arg_ok HA Hr _ _ (proj1 yV2)). Qed.
Lemma eV2 (k : ok1 (inst r y) vy) : V2 r e e' (rc hid (cc (tyc eI G _ (E1 k)))) tt.
Proof.
pose proof (tyI y vy (proj1 yV2) k) as H; pose proof (LR_wf _ _ _ _ _ _ H) as Hc.
exact (V2_rhid _ _ _ _ _ _ _ (proj1 Hr) Hc (cS_ty _ _ _ _ _ _ _ _ _ _ (proj1 Hr) (proj1 (tm_ok ee G r Hr)) H (proj2 (tm_ok ee G r Hr)))).
Qed.
Lemma ke (k : ok1 (inst r y) vy) : ok2' k (inst r e).
Proof. exact (conj (Q_rst _ _ _ _ _ _ hid (LR_wf _ _ _ _ _ _ (HI _ _ (E1 k)))) (proj1 (proj2 (proj1 (eV2 k))))). Qed.
(* proofs related at [tId A x y] are related at the type of the context *)
Lemma eI_T (k : ok1 (inst r y) vy) q q' : IdB a (inst r x) (vof eA Hr ex) (inst r y) vy G hid q q' -> T (rc hid (cc (tyc eI G _ (E1 k)))) (rc hid (cc (tyc eI G _ (E1 k)))) q tt q' tt.
Proof.
intros H; pose proof (proj1 irr _ _ _ _ _ _ (tyI y vy (proj1 yV2) k) _ _ (proj1 Hr) (proj1 (id_ok eA Hr ex ey))) as HQ.
pose proof (proj2 (proj1 (proj2 (proj2 HQ)) G hid q q') H) as K; exact (conj K K).
Qed.
(* the relation of proofs, at the type of [ee] *)
Lemma eT : V2 r e e' (cId a (inst r x) (vof eA Hr ex) (inst r y) (vof eA Hr ey)) tt.
Proof. exact (cS_ty _ _ _ _ _ _ _ _ _ _ (proj1 Hr) (proj1 (tm_ok ee G r Hr)) (proj1 (id_ok eA Hr ex ey)) (proj2 (tm_ok ee G r Hr))). Qed.
End Args.
Section Value.
Context {y y' e e' hr hr' : term} (ey : ETm Γ sA y y' A) (ee : ETm Γ prop e e' (tId A x y)) (eh : ETm Γ s hr hr' P[(tRefl A x) .: x..]).
Notation vy := (vof eA Hr ey).
(* the codes of the motive, for the branch and for the elimination *)
Notation er := (tm_refl eA ex).
Definition cR := cM (ky ex) (ke ex er (ky ex)).
Definition cJ := cM (ky ey) (ke ey ee (ky ey)).
Lemma J_LR : LR s G r P[e .: y..] _ cJ.
Proof. exact (P_LR P y e _ (proj1 (yV2 ey)) (ky ey) (proj1 (eV2 ey ee (ky ey))) _ HP1). Qed.
Lemma vh_Q : Q (pc0 (tmc eh G r Hr)) cR.
Proof.
refine (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok eh G r Hr)) _ _ (proj1 Hr) _).
exact (P_LR P x (tRefl A x) _ (proj1 (yV2 ex)) (ky ex) (proj1 (eV2 ex er (ky ex))) _ HP1).
Qed.
Lemma e_T : iB eA Hr ex ey G hid (inst r e) (inst r e). Proof. exact (proj1 (proj1 (proj2 (proj1 (eT ey ee))))). Qed.
(* if the proof is reflexivity, both codes are equivalent *)
Lemma J_Q : isRu (inst r e) -> Q cR cJ.
Proof.
intros K; destruct e_T as [N|(_&KR&_&HE)]; [destruct (isRu_ne _ _ _ _ N K)|]; pose proof (T_hid _ _ _ _ _ _ _ (T_i a a HE)) as H.
pose proof (res_id _ _ a (vof eA Hr ex)) as q; pose proof (res_id _ _ a vy) as q'; unfold res in q, q'; rewrite !Rh_id, q, q' in H.
apply cM_Q; [exact (T_rhid _ _ _ _ _ _ _ H)|].
pose proof (proj1 (proj1 (proj2 (proj1 (eV2 ex er (ky ex)))))) as Hx.
destruct (refl_Vd eA ex _ _ Hr) as [V0 _]; pose proof (proj1 (proj1 (proj2 V0))) as Hrr; destruct Hrr as [N|(_&Krr&_&Err)]; [destruct (isRu_ne _ _ _ _ N (ex_intro _ _ (ex_intro _ _ (inhabits (redIdAlg)))))|].
pose proof (escape _ _ _ (iWf eA Hr) H) as Kxy.
assert (KR' : isR G (ty a G hid) (Rh (@hid _ G) (inst r x)) (Rh (@hid _ G) (inst r x)) (inst r e)).
{ repeat rewrite Rh_id in KR; repeat rewrite Rh_id; exact (isR_cvt _ _ _ _ _ _ _ _ KR (Eq_ty _ _ _ (iWf eA Hr)) (tcv_refl _ _ _ _ Kxy) (tcv_sym _ _ _ _ Kxy)). }
assert (L : IdB a (inst r x) (vof eA Hr ex) (inst r x) (vof eA Hr ex) G hid (tRefl (inst r A) (inst r x)) (inst r e)) by exact (or_intror (conj (isR_cv _ _ _ _ _ _ Krr KR') (conj Krr (conj KR' Err)))).
exact (eI_T ex (ky ex) _ _ L).
Qed.
Definition Jv := match isRu_dec (inst r e) (idB_wn _ _ _ _ _ _ _ _ _ _ _ e_T) with
  | left K => cst (J_Q K) (cst vh_Q (pv0 (tmc eh G r Hr))) | right _ => dvt cJ (inst r (tIdElim A x P hr y e)) end.
Lemma J_LR' : LR s G r P'[e' .: y'..] _ cJ.
Proof.
pose (ey' := tm_r ey); pose (ee' := tm_conv (tm_r ee) (ty_id (ty_l eA) (tm_l ex) ey)).
pose proof (P_LR P' y' e' _ (proj1 (yV2 ey')) (ky ey') (proj1 (eV2 ey' ee' (ky ey'))) (ke ey' ee' (ky ey')) HP2) as H.
refine (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) H (q_sym _ _ _ (cM_Q _ _ _ _ _ _ _ (proj2 (proj2 (eV2 ey ee (ky ey))))))).
pose proof (Q_rst _ _ _ _ _ _ hid (iWf eA Hr)) as Hc; destruct (yV2 ey) as (_&Y2&Y3).
exact (e_trans _ _ _ _ Hc Hc Y3 (Vd_rel _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Hc Y2 (proj1 (yV2 ey')))).
Qed.
(* the reductions of both sides are typed *)
Lemma J_TR : RFS r e -> TR r (tIdElim A x P hr y e) None hr cJ.
Proof.
intros F; apply TR_none; intros D w r' Hs; pose proof (VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) Hs) as Hr'.
pose proof (cS_ty _ _ _ _ _ _ _ _ _ _ (proj1 Hr') (proj1 (tm_ok ee D r' Hr')) (proj1 (id_ok eA Hr' ex (tm_l ey))) (proj2 (tm_ok ee D r' Hr'))) as [V _].
pose proof (LR_TS _ _ _ _ _ _ J_LR (proj1 Hr) D w r' Hs) as K; rewrite inst_two in K.
exact (trd_conv _ _ _ _ _ (elI_beta _ _ _ _ _ _ (wtl eh) (tm_l ey) _ _ Hr' _ (proj1 (proj1 (proj2 V))) (proj2 F D w r' Hs)) K).
Qed.
Lemma J_TR' : RFS r e' -> TR r (tIdElim A' x' P' hr' y' e') None hr' cJ.
Proof.
intros F; apply TR_none; intros D w r' Hs; pose proof (VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) Hs) as Hr'.
pose proof (cS_ty _ _ _ _ _ _ _ _ _ _ (proj1 Hr') (proj1 (tm_ok ee D r' Hr')) (proj1 (id_ok eA Hr' ex ey)) (proj2 (tm_ok ee D r' Hr'))) as [_ [V _]].
pose proof (LR_TS _ _ _ _ _ _ J_LR' (proj1 Hr) D w r' Hs) as K; rewrite inst_two in K.
exact (trd_conv _ _ _ _ _ (elI_beta _ _ _ _ _ _ (wtr eh) ey _ _ Hr' _ (proj1 (proj1 (proj2 V))) (proj2 F D w r' Hs)) K).
Qed.
Lemma J_V2 : V2 r (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e') cJ Jv.
Proof.
pose proof J_LR as L; pose proof J_LR' as L'; pose proof (LR_wf _ _ _ _ _ _ L) as Hc; destruct (eT ey ee) as (V1&V1'&V3).
unfold Jv; destruct (isRu_dec _ _) as [K|K].
- pose proof (idB_isR _ _ _ _ _ _ _ _ _ _ _ (proj1 V3) K) as K'; pose proof (idB_RFS _ _ _ _ _ _ _ _ _ V1 K) as F1; pose proof (idB_RFS _ _ _ _ _ _ _ _ _ V1' K') as F2.
  refine (V2_red2 _ _ _ _ None None _ _ _ _ _ (proj1 Hr) Hc (proj1 Hr) (rR _ _ _ _ _ _ _ F1) (rR _ _ _ _ _ _ _ F2) (J_TR F1) (fun _ => J_TR' F2) _).
  exact (V2_cst _ _ _ _ _ _ _ _ _ (J_Q K) (proj1 Hr) (V2_cst _ _ _ _ _ _ _ _ _ vh_Q (proj1 Hr) (proj2 (tm_ok eh G r Hr)))).
- assert (K' : ~ isRu (inst r e')) by (intros q; exact (K (idB_isR' _ _ _ _ _ _ _ _ _ _ _ (proj1 V3) q))).
  pose proof (idB_Ns _ _ _ _ _ _ _ _ _ V1 K) as N; pose proof (idB_Ns _ _ _ _ _ _ _ _ _ V1' K') as N'.
  pose proof (id_NSl ey eh _ _ Hr _ _ _ N L) as C1; pose proof (id_NSr ey eh _ _ Hr _ _ _ N' L') as C2.
  pose proof (N0_conv _ _ _ _ _ (idB_N0 _ _ _ _ _ _ _ _ _ _ _ (proj1 V3) K) (Tcv_sym _ _ _ (idT_cv eA Hr ex ey _ hid _ (fun n => rstE_id _ _ (proj1 Hr n))))) as M.
  assert (E : Tcv G (upi2 r P)[(inst r e) .: (inst r y)..] (ty cJ G hid)) by (rewrite <- inst_two; exact (LR_Tcv _ _ _ _ _ _ (proj1 Hr) L)).
  pose proof (N0_conv _ _ _ _ _ (id_l ey eh _ _ _ _ _ Hr (proj1 Hr) (N0_trans _ _ _ _ _ M (N0_sym _ _ _ _ M))) E) as M1.
  pose proof (N0_sym _ _ _ _ (N0_conv _ _ _ _ _ (id_N0 ey eh _ _ _ _ _ Hr (proj1 Hr) M) E)) as M2.
  split; [|split; [|exact (T_neu _ _ _ _ _ _ Hc M1 M2)]].
  + exact (Vd_neu _ _ _ _ _ _ (proj1 Hr) Hc C1 (fun v => neId s _ _ _ _ _ _ _ _ _ _ _ _ _ (Ns_NEs _ _ _ _ N) L C1) M1).
  + exact (Vd_neu _ _ _ _ _ _ (proj1 Hr) Hc C2 (fun v => neId s _ _ _ _ _ _ _ _ _ _ _ _ _ (Ns_NEs _ _ _ _ N') L' C2) M2).
Qed.
End Value.
End Env.
Definition tm_idElim {y y' e e' hr hr'} (eh : ETm Γ s hr hr' P[(tRefl A x) .: x..]) (ey : ETm Γ sA y y' A) (ee : ETm Γ prop e e' (tId A x y)) :
  ETm Γ s (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e') P[e .: y..].
Proof. exact {| tmc := fun G r Hr => mkPt (cJ Hr ey ee) (Jv Hr ey ee eh); tm_ok := fun G r Hr => conj (J_LR Hr ey ee) (J_V2 Hr ey ee eh) |}. Defined.
(* the computation rule: the value is that of the branch *)
Definition tm_idBeta {hr} (eh : ETm Γ s hr hr P[(tRefl A x) .: x..]) : ETm Γ s (tIdElim A x P hr x (tRefl A x)) hr P[(tRefl A x) .: x..].
Proof.
refine {| tmc := tmc eh |}; intros G r Hr; destruct (tm_ok eh _ _ Hr) as [H1 H2]; split; [exact H1|].
assert (F : forall D (r' : env D), isRu (inst r' (tRefl A x))) by (intros D r'; exists (inst r' A), (inst r' x); constructor; reflexivity).
refine (V2_red _ _ _ _ _ _ _ (proj1 Hr) (LR_wf _ _ _ _ _ _ H1) (rR _ _ _ _ _ _ _ (conj (F _ r) (fun D w r' _ => F D r'))) _ (proj1 H2)).
apply TR_none; intros D w r' Hs; pose proof (VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) Hs) as Hr'; pose proof (LR_TS _ _ _ _ _ _ H1 (proj1 Hr) D w r' Hs) as K; rewrite inst_two in K.
pose proof (cS_ty _ _ _ _ _ _ _ _ _ _ (proj1 Hr') (proj1 (tm_ok (tm_refl eA ex) D r' Hr')) (proj1 (id_ok eA Hr' ex (tm_l ex))) (proj2 (tm_ok (tm_refl eA ex) D r' Hr'))) as [V _].
exact (trd_conv _ _ _ _ _ (elI_beta _ _ _ _ _ _ (wtl eh) (tm_l ex) _ _ Hr' _ (proj1 (proj1 (proj2 V))) (F D r')) K).
Defined.
End Elim.

End Gt.
