(* Semantic rules: accessibility, its constructor and its eliminator. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes AccRel LR Subst Irr Valid Sem Rules Nat Empty Acc AccElim.
Import Pred (cv, cv_sym, cv_trans).

(** * The type of orders *)
Lemma cR_LR G (r : env G) sA A V (a : bcode G V) : okenv r -> LR sA G r A _ a -> LR set G r (accRelTy sA A) _ (cRB sA a).
Proof.
intros Hr HA; pose proof (LR_wf _ _ _ _ _ _ HA) as Ha.
refine (proj2 (lrPi_free set G r A sA (tProd (shf A) sA (tSort prop)) G hid _ a (fun D (w : D ⊑ G) b v => vK a D w b v) _ (fun D (w : D ⊑ G) y (vy : V D w) _ => cPi D G w sA a (fun X (u : X ⊑ G) x (vx : V X u) (_ : vK a X u x vx) => cT U_leaf X prop))
  Hr (fun X u b v => iff_sym (kv a Ha X u b v)) _ _)).
- exact (LR_Q _ _ _ _ _ _ _ _ Hr HA (q_sym _ _ _ (Q_hid _ _ _ Ha))).
- intros D w y vy ky Hy; pose proof (cons_ok _ _ _ w _ Hr Hy) as Hr2.
  refine (proj2 (lrPi_free set D _ (shf A) sA (tSort prop) G w _ a (fun D (w : D ⊑ G) b v => vK a D w b v) _ (fun X (u : X ⊑ G) x (vx : V X u) (_ : vK a X u x vx) => cT U_leaf X prop) Hr2 (fun X u b v => iff_sym (kv a Ha X (u ∘ w) b v)) _ _)).
  + exact (wk_LR _ _ a _ _ hid _ _ _ w _ Hr Hy (LR_Q _ _ _ _ _ _ _ _ Hr HA (q_sym _ _ _ (Q_hid _ _ _ Ha)))).
  + intros X u x vx kx _; apply lrProp; exact eq_refl.
Qed.

Section Acc.
Context {Γ : context} {sA : sort} {A A' R R' x x' : term} (eA : ETy Γ sA A A') (eR : ETm Γ set R R' (accRelTy sA A)) (ex : ETm Γ sA x x' A).
Section Env.
Context {G : context} {r : env G} (Hr : VE Γ r).
Notation a := (cc (tyc eA G r Hr)).
Lemma aLR : LR sA G r A _ a. Proof. exact (proj1 (ty_ok eA G r Hr)). Qed.
Lemma aLR' : LR sA G r A' _ a. Proof. exact (proj1 (proj2 (ty_ok eA G r Hr))). Qed.
Lemma aWf : wf a. Proof. exact (LR_wf _ _ _ _ _ _ aLR). Qed.
Lemma vR_Q : Q (pc0 (tmc eR G r Hr)) (cRB sA a).
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok eR G r Hr)) _ _ (proj1 Hr) (cR_LR _ _ _ _ _ _ (proj1 Hr) aLR)). Qed.
Definition ovr := cst vR_Q (pv0 (tmc eR G r Hr)).
Lemma ovr_V2 : V2 r R R' (cRB sA a) ovr. Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ vR_Q (proj1 Hr) (proj2 (tm_ok eR G r Hr))). Qed.
Lemma ovr_T : exists t, T (cRB sA a) (cRB sA a) t ovr t ovr. Proof. exact (ex_intro _ (inst r R) (proj1 (proj2 (proj1 ovr_V2)))). Qed.
Lemma vx_Q : Q (pc0 (tmc ex G r Hr)) a.
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok ex G r Hr)) _ _ (proj1 Hr) aLR). Qed.
Definition ovx := cst vx_Q (pv0 (tmc ex G r Hr)).
Lemma ovx_V2 : V2 r x x' a ovx. Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ vx_Q (proj1 Hr) (proj2 (tm_ok ex G r Hr))). Qed.
Lemma ovx_k : vK a G hid (inst r x) ovx. Proof. exact (proj1 (proj2 (proj1 ovx_V2))). Qed.
(* the relations of accessibility proofs, and of their arguments *)
Definition aW := AW sA a ovr G hid (inst r x) ovx.
Definition iW := IW sA a ovr G hid (inst r x) ovx.
Lemma aW_cand : cand aW. Proof. exact (AW_cand sA a ovr aWf ovr_T _ _ _ _ ovx_k). Qed.
Lemma OK0 : OK sA a ovr G hid r A R.
Proof.
split; [exact (proj1 Hr)|split; [exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) aLR (q_sym _ _ _ (Q_hid _ _ _ aWf)))|]].
exact (V2_rhid _ _ _ _ _ _ _ (proj1 Hr) (LR_wf _ _ _ _ _ _ (cR_LR _ _ _ _ _ _ (proj1 Hr) aLR)) (V2_l _ _ _ _ _ _ _ ovr_V2)).
Qed.
Lemma xV2 : V2 r x x' (rc hid a) ovx. Proof. exact (V2_rhid _ _ _ _ _ _ _ (proj1 Hr) aWf ovx_V2). Qed.
Lemma xT : T (rc hid a) (rc hid a) (inst r x) ovx (inst r x) ovx. Proof. exact (proj1 (proj2 (proj1 xV2))). Qed.
Lemma acc_ok : LR prop G r (tAcc sA A R x) _ (cS U_leaf G aW) /\ LR prop G r (tAcc sA A' R' x') _ (cS U_leaf G aW) /\ cv (inst r (tAcc sA A R x)) (inst r (tAcc sA A' R' x')).
Proof.
pose proof (LR_wf _ _ _ _ _ _ (cR_LR _ _ _ _ _ _ (proj1 Hr) aLR)) as HcR.
destruct ovr_V2 as ([R1 R2]&[R1' R2']&R3), ovx_V2 as ([X1 X2]&[X1' X2']&X3).
pose proof (okA_i _ _ _ _ _ _ _ _ _ aWf R2 X2) as O1; pose proof (okA_i _ _ _ _ _ _ _ _ _ aWf R2' X2') as O2.
split; [|split].
- exact (lrAcc _ _ _ _ _ _ _ _ _ _ _ _ aLR R1 R2 X1 X2 (S_Q _ _ _ aW_cand (fun _ _ _ _ => iff_refl _))).
- exact (lrAcc _ _ _ _ _ _ _ _ _ _ _ _ aLR' R1' R2' X1' X2' (S_Q _ _ _ (okA_cand _ _ _ _ _ _ _ O2) (proj2 (proj2 (acc_Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ O2 O1 aWf (e_sym _ _ _ HcR R3) (e_sym _ _ _ aWf X3)))))).
- destruct (proj2 (proj2 (ty_ok eA G r Hr))) as [K1], (escape _ _ _ HcR R3) as [K2], (escape _ _ _ aWf X3) as [K3]; constructor; now apply eqNf_tAcc.
Qed.
Lemma inv_ok : cand iW /\ LR prop G r (accInvTy sA A R x) _ (cS U_leaf G iW).
Proof. exact (inv_LR sA a ovr aWf ovr_T G hid (inst r x) ovx ovx_k r A R x OK0 (conj (V2_l _ _ _ _ _ _ _ xV2) xT)). Qed.
Lemma S_ty t t' B V (c : bcode G V) v C : LR prop G r B _ c -> LR prop G r B _ (cS U_leaf G C) -> V2 r t t' c v -> V2 r t t' (cS U_leaf G C) tt.
Proof.
intros H1 H2 H; pose proof (V2_cst _ _ _ _ _ _ _ _ _ (proj1 irr _ _ _ _ _ _ H1 _ _ (proj1 Hr) H2) (proj1 Hr) H) as K.
revert K; generalize (cst (proj1 irr _ _ _ _ _ _ H1 _ _ (proj1 Hr) H2) v); intros []; exact (fun K => K).
Qed.
(* introductions *)
Lemma intro_T D (w : D ⊑ G) A1 R1 x1 A2 R2 x2 f f' : iW D w f f' -> aW D w (tAccIntro sA A1 R1 x1 f) (tAccIntro sA A2 R2 x2 f').
Proof.
intros H; refine (AccW_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ H _ _ _).
- exists sA, A1, R1, x1; constructor; reflexivity.
- exists sA, A2, R2, x2; constructor; reflexivity.
- destruct (c_esc _ (proj1 inv_ok) _ _ _ _ H) as [K]; constructor; now apply eqNf_tAccIntro.
Qed.
Lemma intro_Vd A1 R1 x1 f : Vd r f (cS U_leaf G iW) tt -> Vd r (tAccIntro sA A1 R1 x1 f) (cS U_leaf G aW) tt.
Proof.
intros [_ [H1 H2]]; split; [apply vlS|split].
- exact (conj (intro_T _ _ _ _ _ _ _ _ _ _ (proj1 H1)) (intro_T _ _ _ _ _ _ _ _ _ _ (proj2 H1))).
- intros D w r' Hs; exact (conj (intro_T _ _ _ _ _ _ _ _ _ _ (proj1 (H2 D w r' Hs))) (intro_T _ _ _ _ _ _ _ _ _ _ (proj2 (H2 D w r' Hs)))).
Qed.
Lemma intro_V2 A1 R1 x1 A2 R2 x2 f f' : V2 r f f' (cS U_leaf G iW) tt -> V2 r (tAccIntro sA A1 R1 x1 f) (tAccIntro sA A2 R2 x2 f') (cS U_leaf G aW) tt.
Proof.
intros (H1&H2&H3); split; [now apply intro_Vd|split; [now apply intro_Vd|]].
exact (conj (intro_T _ _ _ _ _ _ _ _ _ _ (proj1 H3)) (intro_T _ _ _ _ _ _ _ _ _ _ (proj2 H3))).
Qed.
End Env.
Definition ty_acc : ETy Γ prop (tAcc sA A R x) (tAcc sA A' R' x').
Proof. exact {| tyc := fun G r Hr => mkCd (cS U_leaf G (aW Hr)); ty_ok := fun G r Hr => acc_ok Hr |}. Defined.
Definition tm_accIntro A1 R1 x1 A2 R2 x2 {f f'} (ef : ETm Γ prop f f' (accInvTy sA A R x)) : ETm Γ prop (tAccIntro sA A1 R1 x1 f) (tAccIntro sA A2 R2 x2 f') (tAcc sA A R x).
Proof.
refine {| tmc := fun G r Hr => @mkPt G _ (cS U_leaf G (aW Hr)) tt |}; intros G r Hr; split; [exact (proj1 (acc_ok Hr))|].
destruct (tm_ok ef _ _ Hr) as [H1 H2]; exact (intro_V2 Hr _ _ _ _ _ _ _ _ (S_ty Hr _ _ _ _ _ _ _ H1 (proj2 (inv_ok Hr)) H2)).
Defined.

Context {s : sort} {P P' F F' : term} (eP : ETy (Γ ,, A @ sA) s P P') (eF : ETm Γ s F F' (elimAccHypTy sA s A R P)).
Notation HA := (fun G r H => proj1 (ty_ok eA G r H)).
Section ElimEnv.
Context {G : context} {r : env G} (Hr : VE Γ r).
Notation a := (cc (tyc eA G r Hr)).
Definition Mo D (w : D ⊑ G) y vy (k : vK a D w y vy) := cc (tyc eP D (bnd (tyc eA) Hr D w y vy) (bnd_VE HA Hr w (proj2 (kv a (aWf Hr) D w y vy) k))).
Lemma Mo_PK P0 : LRf (Γ ,, A @ sA) s P0 (tyc eP) -> PK a s Mo G hid r P0.
Proof.
intros HP Y z y vy k r4 ρ Hr4 Hs; pose proof (HP _ _ (bnd_VE HA Hr z (proj2 (kv a (aWf Hr) Y z y vy) k))) as H.
refine (proj1 renaming _ _ _ _ _ _ H _ hid ρ _ _ _ (proj1 (bnd_VE HA Hr z (proj2 (kv a (aWf Hr) Y z y vy) k))) Hr4 _ (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H))).
intros n; exact (eqE_trans _ _ _ _ (rstE_id _ _ (proj1 (bnd_VE HA Hr z (proj2 (kv a (aWf Hr) Y z y vy) k)) n)) (Hs n)).
Qed.
Lemma HP1 : LRf (Γ ,, A @ sA) s P (tyc eP). Proof. intros X y Hy; exact (proj1 (ty_ok eP _ _ Hy)). Qed.
Lemma HP2 : LRf (Γ ,, A @ sA) s P' (tyc eP). Proof. intros X y Hy; exact (proj1 (proj2 (ty_ok eP _ _ Hy))). Qed.
Notation brc := (pc s (brP sA a (ovr Hr) (aWf Hr) (ovr_T Hr) s Mo)).
Lemma vF_Q : Q (pc0 (tmc eF G r Hr)) brc.
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok eF G r Hr)) _ _ (proj1 Hr) (proj1 (proj2 (br_LR sA a (ovr Hr) (aWf Hr) (ovr_T Hr) s Mo r A R P (OK0 Hr) (Mo_PK P HP1))))). Qed.
Definition ovF := cst vF_Q (pv0 (tmc eF G r Hr)).
Lemma ovF_V2 : V2 r F F' brc ovF. Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ vF_Q (proj1 Hr) (proj2 (tm_ok eF G r Hr))). Qed.
Lemma Mo_cv D (w : D ⊑ G) r3 r4 : sim (rste w r) r3 -> sim (rste w r) r4 -> cv (subst_term (up_term_term (sub r3)) P) (subst_term (up_term_term (sub r4)) P').
Proof.
intros H3 H4; pose proof (VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) H3) as V3; pose proof (sim_trans _ _ _ _ (sim_sym _ _ _ H3) H4) as Hs; pose proof (VE_sim _ _ _ _ V3 Hs) as V4.
set (u := of_wk (Pred.nxt D)); set (c := cc (tyc eA D r3 V3)); assert (Hc : wf (rc u c)) by exact (Q_rst _ _ _ _ _ _ u (aWf V3)).
assert (He : okE (Ex (tRel 0) (tyc eA D r3 V3) u (dv0 (rc u c)))) by exact (conj Hc (neutral _ _ _ Hc (Pred.N0_var 0))).
pose proof (bnd_VE HA V3 u He) as Hu.
pose proof (ty_cv _ _ _ _ eP _ _ (cons (Ex (tRel 0) (tyc eA D r3 V3) u (dv0 (rc u c))) (rste u r4)) Hu (sim_cons _ _ _ _ _ He (sim_rst _ _ u _ _ Hs))) as KP.
unfold bnd in KP; rewrite !inst_up in KP by reflexivity; exact KP.
Qed.
Definition elv t (Ht : aW Hr G hid t t) := KA_ex sA s a (ovr Hr) (aWf Hr) (ovr_T Hr) Mo r A A' R R' P P' F F' (OK0 Hr) (Mo_PK P HP1) (Mo_PK P' HP2) ovF ovF_V2 Mo_cv
  G hid (inst r x) (ovx Hr) t (AccC_dom _ _ _ _ _ _ _ _ _ _ (proj1 (AW_hid _ _ _ _ _ _ _ _ _) Ht)) (ovx_k Hr) (proj1 (AW_hid _ _ _ _ _ _ _ _ _) Ht).
Lemma At0 : At r (@hid G) r (fun n => n).
Proof. split; [exact (proj1 Hr)|intros n; exact (rstE_id _ _ (proj1 Hr n))]. Qed.
Notation Mx := (Mo G hid (inst r x) (ovx Hr) (ovx_k Hr)).
Lemma upid' t : ren_term (upRen_term_term (fun n => n)) t = t. Proof. exact (upid t). Qed.
Lemma Px_LR : LR s G r P[x..] _ Mx.
Proof.
pose proof (P_LR sA s a (ovr Hr) (aWf Hr) Mo r A R (OK0 Hr) hid (inst r x) (ovx Hr) (ovx_k Hr) r (fun n => n) At0 P x (Mo_PK P HP1) (proj1 (xV2 Hr)) (xT Hr)) as H.
rewrite upid' in H; exact H.
Qed.
Lemma elv_V2 t p p' (Ht : aW Hr G hid t t) : V2 r p p' (cS U_leaf G (aW Hr)) tt -> aW Hr G hid t (inst r p) ->
  V2 r (tAccElim sA s A R P F x p) (tAccElim sA s A' R' P' F' x' p') Mx (proj1_sig (elv t Ht)).
Proof.
intros Hp Et; pose proof (proj1 (proj2_sig (elv t Ht)) r (fun n => n) x x' p p' At0 (xV2 Hr) (xT Hr) Hp Et) as H.
assert (E : forall t, ren_term (fun n => n) t = t) by exact rinstId'_term.
unfold EL in H; rewrite !upid', !E in H; exact H.
Qed.
End ElimEnv.

Definition tm_accElim {p p'} (ep : ETm Γ prop p p' (tAcc sA A R x)) : ETm Γ s (tAccElim sA s A R P F x p) (tAccElim sA s A' R' P' F' x' p') P[x..].
Proof.
pose (V := fun G (r : env G) (Hr : VE Γ r) => S_ty Hr _ _ _ _ _ _ _ (proj1 (tm_ok ep G r Hr)) (proj1 (acc_ok Hr)) (proj2 (tm_ok ep G r Hr))).
refine {| tmc := fun G r Hr => mkPt (Mo Hr G hid (inst r x) (ovx Hr) (ovx_k Hr)) (proj1_sig (elv Hr (inst r p) (proj1 (proj1 (proj2 (proj1 (V G r Hr))))))) |}.
intros G r Hr; split; [exact (Px_LR Hr)|exact (elv_V2 Hr _ _ _ _ (V G r Hr) (proj1 (proj1 (proj2 (proj1 (V G r Hr))))))].
Defined.

(* the value of the eliminator is that of its reduct *)
Lemma elv_red {G} {r : env G} (Hr : VE Γ r) t (Ht : aW Hr G hid t t) f : toI t (inst r f) -> V2 r f f (cS U_leaf G (iW Hr)) tt ->
  Vd r (accRed sA s A R P F x f) (Mo Hr G hid (inst r x) (ovx Hr) (ovx_k Hr)) (proj1_sig (elv Hr t Ht)).
Proof.
intros Hf Vf; pose proof (proj2 (proj2_sig (elv Hr t Ht)) _ Hf r (fun n => n) x x' f f (At0 Hr) (conj (xV2 Hr) (conj (xT Hr) (conj Vf (proj1 (proj2 (proj2 Vf))))))) as [H _].
assert (E : forall t, ren_term (fun n => n) t = t) by exact rinstId'_term.
unfold redt, IH in H; rewrite !upid', !E in H; exact H.
Qed.
Definition tm_accBeta {f} (ef : ETm Γ prop f f (accInvTy sA A R x)) : ETm Γ s (tAccElim sA s A R P F x (tAccIntro sA A R x f)) (accRed sA s A R P F x f) P[x..].
Proof.
pose (Vf := fun G (r : env G) (Hr : VE Γ r) => S_ty Hr _ _ _ _ _ _ _ (proj1 (tm_ok ef G r Hr)) (proj2 (inv_ok Hr)) (proj2 (tm_ok ef G r Hr))).
pose (V := fun G (r : env G) (Hr : VE Γ r) => intro_V2 Hr A R x A R x f f (Vf G r Hr)).
refine {| tmc := fun G r Hr => mkPt (Mo Hr G hid (inst r x) (ovx Hr) (ovx_k Hr)) (proj1_sig (elv Hr (inst r (tAccIntro sA A R x f)) (proj1 (proj1 (proj2 (proj1 (V G r Hr))))))) |}.
intros G r Hr; pose proof (Px_LR Hr) as HL; pose proof (LR_wf _ _ _ _ _ _ HL) as Hc; split; [exact HL|]; cbn [pc0 pv0 tmc].
set (Ht := proj1 (proj1 (proj2 (proj1 (V G r Hr))))).
pose proof (proj1 (elv_V2 Hr _ _ _ Ht (V G r Hr) Ht)) as L.
assert (Hf : toI (inst r (tAccIntro sA A R x f)) (inst r f)) by (exists sA, (inst r A), (inst r R), (inst r x); constructor; reflexivity).
pose proof (elv_red Hr _ Ht f Hf (Vf G r Hr)) as M; split; [exact L|split; [exact M|]].
assert (R1 : [inst r (tAccElim sA s A R P F x (tAccIntro sA A R x f)) ⤳* inst r (accRed sA s A R P F x f)]) by (unfold inst; rewrite accRed_sub; apply redalg_one_step; constructor).
refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc R1 _ (proj1 (proj2 M))); reflexivity.
Defined.
End Acc.
