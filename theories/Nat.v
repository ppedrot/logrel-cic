(* Semantic rules: natural numbers and their eliminator. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes LR Subst Valid Sem Rules.
Import Pred (cv, cv_sym, cv_trans).

(** * Convertibility of instances *)
Lemma tm_cv Γ s t u A (e : ETm Γ s t u A) G (r r' : env G) : VE Γ r -> sim r r' -> cv (inst r t) (inst r' u).
Proof.
intros Hr Hs; destruct (tm_ok e _ _ Hr) as [H1 (H2&H3&H4)]; pose proof (LR_wf _ _ _ _ _ _ H1) as Hc.
refine (cv_trans _ _ _ (escape _ _ _ Hc H4) _).
pose proof (proj2 (proj2 H3) G hid r' (fun n => eqE_trans _ _ _ _ (rstE_id _ _ (proj1 Hr n)) (Hs n))) as K; rewrite Rh_id in K.
exact (escape _ _ _ (Q_rst _ _ _ _ _ _ hid Hc) K).
Qed.
Lemma ty_cv Γ s A B (e : ETy Γ s A B) G (r r' : env G) : VE Γ r -> sim r r' -> cv (inst r A) (inst r' B).
Proof.
intros Hr Hs; destruct (ty_ok e _ _ Hr) as (_&H2&H3); refine (cv_trans _ _ _ H3 _).
pose proof (LR_escape _ _ _ _ _ _ H2 (proj1 Hr) G hid r' (fun n => eqE_trans _ _ _ _ (rstE_id _ _ (proj1 Hr n)) (Hs n))) as K; now rewrite Rh_id in K.
Qed.

(** * Numerals *)
Definition caN : cfam := fun G _ => mkCd (cN U_leaf G).
Lemma HN Γ : LRf Γ set tNat caN. Proof. intros G r _; exact (lrNat G r _ (cN U_leaf G) I). Qed.
Definition gn {G} (e : ent G) : num := cst (ec e) (cN U_leaf G) (ev e).
Lemma gn_ok G (e : ent G) : okE e -> Q (ec e) (cN U_leaf G) -> nrel (gn e) (et e) (et e).
Proof. intros [H K] HQ; pose proof (cst_EQ _ _ _ _ _ _ _ HQ K) as He; exact (proj2 (EQ_T _ _ _ _ _ _ _ _ He K)). Qed.
Lemma okN G b v b' : nrel v b b' -> eqE (Ent b (cN U_leaf G) v) (Ent b' (cN U_leaf G) v). Proof. intros H; exact (conj I (conj eq_refl H)). Qed.
Lemma nrel_sym v t t' : nrel v t t' -> nrel v t' t.
Proof. intros H; exact (proj2 (e_sym _ (cN U_leaf ε) (cN U_leaf ε) (I : wf (cN U_leaf ε)) (conj eq_refl H : T (cN U_leaf ε) (cN U_leaf ε) t v t' v))). Qed.
Lemma nrel_trans v t t' t'' : nrel v t t' -> nrel v t' t'' -> nrel v t t''.
Proof. intros H H'; exact (proj2 (e_trans _ (cN U_leaf ε) (cN U_leaf ε) (cN U_leaf ε) (I : wf (cN U_leaf ε)) (I : wf (cN U_leaf ε)) (conj eq_refl H : T (cN U_leaf ε) (cN U_leaf ε) t v t' v) (conj eq_refl H' : T (cN U_leaf ε) (cN U_leaf ε) t' v t'' v))). Qed.
Lemma nrel_exp v t t1 t' t1' : [t ⤳* t1] -> [t' ⤳* t1'] -> nrel v t1 t1' -> nrel v t t'.
Proof. intros R R' H; exact (proj2 (E_exp U_leaf (cN U_leaf ε) ε _ (cN U_leaf ε) ε hid hid _ _ v _ _ v I R R' (conj eq_refl H))). Qed.
(* the predecessor, as a term *)
Definition prd b := tNatElim set tNat tZero (tLambda tNat set (tLambda tNat set (tRel 1))) b.
Lemma prd_red b m : [b ⤳* tSucc m] -> [prd b ⤳* m].
Proof.
set (F := tLambda tNat set (tLambda tNat set (tRel 1))); intros H; set (x := tNatElim set tNat tZero F m).
assert (R1 : [tNatElim set tNat tZero F (tSucc m) ⤳* tApp (tApp F m set) x set]) by (apply redalg_one_step; constructor).
assert (R2 : [tApp F m set ⤳* tLambda tNat set (shf m)]) by (apply redalg_one_step; exact BRed).
assert (R3 : [tApp (tLambda tNat set (shf m)) x set ⤳* (shf m)[x..]]) by (apply redalg_one_step; constructor); rewrite Pred.shf_one in R3.
etransitivity; [exact (redalg_natElim H)|]; etransitivity; [exact R1|]; etransitivity; [exact (redalg_app R2)|exact R3].
Qed.
Lemma prd_ok v b b' m : nrel (vS v) b b' -> [b' ⤳* tSucc m] -> nrel v (prd b) m.
Proof.
intros (n&n'&[H]&[H']&K) L; pose proof (Pred.wh_det _ _ _ H' L ltac:(constructor) ltac:(constructor)) as e; injection e; intros; subst.
refine (nrel_exp _ _ _ _ _ (prd_red _ _ H) _ K); reflexivity.
Qed.
Lemma V2_N G (r : env G) t u v : Vd r t (cN U_leaf G) v -> Vd r u (cN U_leaf G) v -> nrel v (inst r t) (inst r u) -> V2 r t u (cN U_leaf G) v.
Proof. intros H H' K; split; [exact H|split; [exact H'|exact (conj eq_refl K)]]. Qed.
Lemma V2_zero G (r : env G) : V2 r tZero tZero (cN U_leaf G) vZ.
Proof.
assert (K : nrel vZ tZero tZero) by (split; constructor; reflexivity).
assert (H : Vd r tZero (cN U_leaf G) vZ) by (split; [constructor|split; [exact (conj eq_refl K)|intros; exact (conj eq_refl K)]]).
exact (V2_N _ _ _ _ _ H H K).
Qed.
Lemma V2_succ G (r : env G) t u v : V2 r t u (cN U_leaf G) v -> V2 r (tSucc t) (tSucc u) (cN U_leaf G) (vS v).
Proof.
intros (H&H'&K); assert (A : forall a b, nrel v a b -> nrel (vS v) (tSucc a) (tSucc b)) by (intros a b L; exists a, b; split; [constructor; reflexivity|split; [constructor; reflexivity|exact L]]).
assert (B : forall t, Vd r t (cN U_leaf G) v -> Vd r (tSucc t) (cN U_leaf G) (vS v)).
{ intros x [_ [L1 L2]]; split; [constructor|split; [exact (conj eq_refl (A _ _ (proj2 L1)))|]]; intros D w r' Hs; exact (conj eq_refl (A _ _ (proj2 (L2 D w r' Hs)))). }
exact (V2_N _ _ _ _ _ (B _ H) (B _ H') (A _ _ (proj2 K))).
Qed.

Lemma num_Q Γ G (r : env G) : VE (Γ ,, tNat @ set) r -> Q (ec (r 0)) (cN U_leaf G).
Proof. intros H; exact (proj1 irr _ _ _ _ _ _ (proj2 (proj2 H)) _ _ (proj1 (VE_tl _ _ _ _ _ H)) (HN Γ _ _ (VE_tl _ _ _ _ _ H))). Qed.

(** * Eliminator *)
Lemma succ_ty P : P[tSucc (tRel 0)]⇑⟨↑⟩ = subst_term (fun n => match n with 0 => tSucc (tRel 1) | S n => tRel (S (S n)) end) P.
Proof. rewrite substRen_term; apply ext_term; intros [|n]; reflexivity. Qed.
(* instances of the eliminator *)
Definition elt s {G} (r : env G) P a b n := tNatElim s (subst_term (up_term_term (sub r)) P) (inst r a) (inst r b) n.
Definition wkE s x P a b n := tNatElim s (ren_term (upRen_term_term x) P) (ren_term x a) (ren_term x b) n.
Lemma inst_wkE s G (r : env G) x P a b n : inst r (wkE s x P a b n) = elt s (fun k => r (x k)) P a b (inst r n).
Proof.
refine (f_equal3 (fun p q q' => tNatElim s p q q' (inst r n)) _ (inst_x _ _ _ _) (inst_x _ _ _ _)).
rewrite renSubst_term; apply ext_term; intros [|n']; reflexivity.
Qed.
Lemma stp_wkE s x P a b : stp s (ren_term (upRen_term_term x) P) (ren_term x a) (ren_term x b) =
  tApp (tApp (ren_term (fun n => S (x n)) b) (tRel 0) set) (wkE s (fun n => S (x n)) P a b (tRel 0)) s.
Proof.
unfold stp, wkE; rewrite !renRen_term; f_equal; f_equal; apply extRen_term; intros [|n]; reflexivity.
Qed.

Lemma V2_wk G (r1 : env G) x t u V (c : bcode G V) v : okenv r1 -> wf c -> V2 (fun k => r1 (x k)) t u c v -> V2 r1 (ren_term x t) (ren_term x u) c v.
Proof.
intros Hr Hc (H1&H2&H3); assert (Hr' : okenv (fun k => r1 (x k))) by (intros k; exact (Hr (x k))).
assert (A : forall t, Vd (fun k => r1 (x k)) t c v -> Vd r1 (ren_term x t) c v).
{ intros y Hy; refine (Vd_ren _ _ _ _ _ _ _ hid x _ _ _ _ Hr' Hr Hc (fun k => rstE_id _ _ (Hr (x k))) Hy _).
  rewrite Rh_id; exact (EQ_hid _ _ _ _ Hc (proj1 (proj2 Hy))). }
split; [exact (A _ H1)|split; [exact (A _ H2)|rewrite !inst_x; exact H3]].
Qed.
Lemma V2_red2 G (r : env G) t u o o' t1 u1 V (c : bcode G V) v : okenv r -> wf c -> sim (ext o r) (ext o' r) -> red r t o t1 -> red r u o' u1 ->
  V2 (ext o r) t1 u1 c v -> V2 r t u c v.
Proof.
intros Hr Hc Hs R R' (H1&H2&H3); pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hs H2 (EQ_refl _ _ _ _ Hc (proj1 (proj2 H2)))) as H2'.
split; [exact (Vd_red _ _ _ _ _ _ _ _ Hr Hc R H1)|split; [exact (Vd_red _ _ _ _ _ _ _ _ Hr Hc R' H2')|]].
destruct (red_inst _ _ _ _ _ R) as [S], (red_inst _ _ _ _ _ R') as [S'].
exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc S S' (e_trans _ _ _ _ Hc Hc H3 (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs Hc H2 H2'))).
Qed.
Lemma T_rhid G V (c : bcode G V) t v t' v' : T c c t v t' v' -> T (rc hid c) (rc hid c) t v t' v'.
Proof. destruct c; exact (fun H => H). Qed.
Lemma upid P : ren_term (upRen_term_term (fun k => k)) P = P.
Proof. rewrite <- (rinstId'_term P) at 2; apply extRen_term; intros [|n]; reflexivity. Qed.
Lemma wkE_id s P a b n : wkE s (fun k => k) P a b n = tNatElim s P a b n.
Proof. unfold wkE; rewrite upid; f_equal; apply rinstId'_term. Qed.
Section Elim.
(* [s] is the sort of the motive *)
Context {Γ : context} {s : sort} {P P' hz hz' hs hs' : term} (eP : ETy (Γ ,, tNat @ set) s P P').
Context (eZ : ETm Γ s hz hz' P[tZero..]) (eS : ETm Γ s hs hs' (elimSuccHypTy s P)).
Notation cb := (tyc eP).
Definition sgE {G} (r : env G) : env G := cons (Ent (tSucc (et (r 1))) (cN U_leaf G) (vS (gn (r 1)))) (fun n => r (S (S n))).
Definition c3 : cfam := fun G r => cb G (sgE r).
Definition cpi : cfam := fun G r => mkCd (pc s (Pi s cb c3 r)).
Lemma HP : LRf (Γ ,, tNat @ set) s P cb. Proof. intros G r Hr; exact (proj1 (ty_ok eP _ _ Hr)). Qed.
Lemma succ_nrel v a b : nrel v a b -> nrel (vS v) (tSucc a) (tSucc b).
Proof. intros H; exists a, b; split; [constructor; reflexivity|split; [constructor; reflexivity|exact H]]. Qed.
Lemma sgE_ok G (r : env G) : VE (Γ ,, tNat @ set ,, P @ s) r -> VE (Γ ,, tNat @ set) (sgE r).
Proof.
intros Hr; pose proof (VE_tl _ _ _ _ _ Hr) as H1; pose proof (VE_tl _ _ _ _ _ H1) as H2.
pose proof (num_Q _ _ _ H1) as K.
refine (VE_cons _ _ _ _ _ _ (cN U_leaf G) _ _ H2 (HN _ _ _ H2) (okN _ _ _ _ (succ_nrel _ _ _ (gn_ok _ _ (proj1 Hr 1) K)))).
Qed.
Lemma H3 : LRf (Γ ,, tNat @ set ,, P @ s) s P[tSucc (tRel 0)]⇑⟨↑⟩ c3.
Proof.
intros G r Hr; pose proof (sgE_ok _ _ Hr) as Hs; rewrite succ_ty.
refine (proj1 substitution_all _ _ _ _ _ _ (HP _ _ Hs) _ r (proj1 Hs) (proj1 Hr) _).
intros [|n]; [|split; [reflexivity|left; exists (S (S n)); split; [reflexivity|exact (proj1 Hr (S (S n)))]]].
pose proof (VE_tl _ _ _ _ _ Hr) as H1; pose proof (num_Q _ _ _ H1) as K.
split; [reflexivity|right]; split; [exact (HS_wf _ _ (cN U_leaf G) I)|].
destruct (VAL_var _ r 1 (proj1 Hr)) as [V1 V2]; pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) (conj V1 V2) (cst_EQ _ _ _ _ _ _ _ K (proj2 (proj1 Hr 1)))) as W.
refine (proj1 (V2_succ _ _ _ (tRel 1) _ (V2_N _ _ _ _ _ W W (proj2 (proj1 (proj2 W)))))).
Qed.
Lemma Hpi : LRf (Γ ,, tNat @ set) s (tProd P s P[tSucc (tRel 0)]⇑⟨↑⟩) cpi.
Proof. intros G r Hr; exact (proj2 (Pi_ok _ _ _ _ _ _ _ HP H3 _ _ Hr)). Qed.

(* the value, by recursion on the numeral; [b] is a representative *)
Definition Cn {G} (r : env G) b v := cc (cb G (bnd caN r G hid b v)).
Definition Fs {G} (r : env G) := fnv set s caN cpi r (pc0 (tmc eS G r)) (pv0 (tmc eS G r)).
Fixpoint natv {G} (r : env G) (v : num) (b : term) {struct v} : cV (cb G (bnd caN r G hid b v)) G hid :=
match v return cV (cb G (bnd caN r G hid b v)) G hid with
| vZ => cst (pc0 (tmc eZ G r)) (Cn r b vZ) (pv0 (tmc eZ G r))
| vN => dv0 (Cn r b vN)
| vS v0 => let r1 := bnd caN r G hid (prd b) v0 in let x := natv r v0 (prd b) in let b2 := elt s r P hz hs (prd b) in
    cst (cc (c3 G (bnd cb r1 G hid b2 x))) (Cn r b (vS v0)) (pout s (Pi s cb c3 r1) (Fs r G hid (prd b) v0) G hid b2 x)
end.

Lemma bN_VE G (r : env G) b v : VE Γ r -> nrel v b b -> VE (Γ ,, tNat @ set) (bnd caN r G hid b v).
Proof. intros Hr H; exact (bnd_VE _ _ _ _ (HN Γ) _ _ _ hid b v Hr (okN _ _ _ _ H)). Qed.
Lemma bN_sim G (r : env G) b b' v : VE Γ r -> nrel v b b' -> sim (bnd caN r G hid b v) (cons (Ent b' (cN U_leaf G) v) r).
Proof. intros Hr H; apply sim_cons; [exact (okN _ _ _ _ H)|intros n; exact (rstE_id _ _ (proj1 Hr n))]. Qed.
Lemma nl v a b : nrel v a b -> nrel v a a. Proof. intros H; exact (nrel_trans _ _ _ _ H (nrel_sym _ _ _ H)). Qed.
Lemma nr v a b : nrel v a b -> nrel v b b. Proof. intros H; exact (nrel_trans _ _ _ _ (nrel_sym _ _ _ H) H). Qed.
(* the code of the motive, for a term in an extended environment *)
Lemma Cn_LR G (r1 : env G) x n b v P0 : (forall G (r : env G), VE (Γ ,, tNat @ set) r -> LR s G r P0 _ (cc (cb G r))) ->
  okenv r1 -> VE Γ (fun k => r1 (x k)) -> NRS r1 n v -> nrel v b (inst r1 n) -> LR s G r1 (ren_term (upRen_term_term x) P0)[n..] _ (Cn (fun k => r1 (x k)) b v).
Proof.
intros H0 Hr1 Hr Hn Hb; set (r := fun k => r1 (x k)) in *.
pose proof (LR_sim _ _ _ _ _ _ _ (bN_sim _ _ _ _ _ Hr Hb) (H0 _ _ (bN_VE _ _ _ _ Hr (nl _ _ _ Hb)))) as H.
assert (He : okE (Ent (inst r1 n) (cN U_leaf G) v)) by exact (okN _ _ _ _ (nr _ _ _ Hb)).
refine (substitution _ _ _ _ _ _ (cN U_leaf G) v _ _ Hr1 I (vlN _ _ _ _) Hn _).
refine (proj1 renaming _ _ _ _ _ _ H _ hid (upRen_term_term x) _ _ _ (sim_cons _ _ _ _ _ He (proj1 Hr)) (sim_cons _ _ _ _ _ He Hr1) _ _).
- intros [|k]; [exact (rstE_id _ _ He)|exact (rstE_id _ _ (proj1 Hr k))].
- exact (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H)).
Qed.
Lemma Cn_wf G (r : env G) b v : VE Γ r -> nrel v b b -> wf (Cn r b v).
Proof. intros Hr Hb; exact (LR_wf _ _ _ _ _ _ (HP _ _ (bN_VE _ _ _ _ Hr Hb))). Qed.

(* neutral scrutinee *)
Lemma elt_cv G (r r' : env G) n n' : VE Γ r -> sim r r' -> Pred.N0r n n' -> cv (elt s r P hz hs n) (elt s r' P' hz' hs' n').
Proof.
intros Hr Hs [m m' R R' W W' K].
refine (Pred.cv_exp _ _ _ _ (redalg_natElim R) (redalg_natElim R') _).
destruct (tm_cv _ _ _ _ _ eZ _ _ _ Hr Hs) as [Kz], (tm_cv _ _ _ _ _ eS _ _ _ Hr Hs) as [Ks], K as [K].
set (u := of_wk (Pred.nxt G)); assert (V0 : nrel vN (tRel 0) (tRel 0)) by exact (Pred.N0_var 0).
pose proof (bnd_VE _ _ _ _ (HN Γ) _ _ _ u (tRel 0) vN Hr (okN _ _ _ _ V0)) as Hu.
destruct (ty_cv _ _ _ _ eP _ _ (bnd caN r' _ u (tRel 0) vN) Hu (sim_cons _ _ _ _ _ (okN _ _ _ _ V0) (sim_rst _ _ u _ _ Hs))) as [KP].
unfold bnd in KP; rewrite !inst_up in KP by reflexivity; constructor; now apply eqNf_tNatElim.
Qed.
Lemma N0_NRS G (r : env G) n D (w : D ⊑ G) r' : NRS r n vN -> sim (rste w r) r' -> Pred.N0r (inst (rste w r) n) (inst r' n).
Proof. intros H Hs; rewrite inst_rst; exact (proj2 (proj2 H D w r' Hs)). Qed.
Lemma wkE_CVS G (r1 : env G) x n : okenv r1 -> VE Γ (fun k => r1 (x k)) -> NRS r1 n vN -> CVS r1 (wkE s x P hz hs n) /\ CVS r1 (wkE s x P' hz' hs' n).
Proof.
intros Hr1 Hr Hn; split; intros D w r' Hs; rewrite <- inst_rst, !inst_wkE; pose proof (VE_rst _ _ _ _ w Hr) as Hw; pose proof (N0_NRS _ _ _ _ w _ Hn Hs) as N;
  assert (Hs' : sim (rste w (fun k => r1 (x k))) (fun k => r' (x k))) by (intros k; exact (Hs (x k))).
- exact (cv_trans _ _ _ (elt_cv _ _ _ _ _ Hw Hs' N) (cv_sym _ _ (elt_cv _ _ _ _ _ (VE_sim _ _ _ _ Hw Hs') (sim_r _ _ _ Hs') (Pred.N0_trans _ _ _ (Pred.N0_sym _ _ N) N)))).
- exact (cv_trans _ _ _ (cv_sym _ _ (elt_cv _ _ _ _ _ Hw (proj1 Hw) (Pred.N0_trans _ _ _ N (Pred.N0_sym _ _ N)))) (elt_cv _ _ _ _ _ Hw Hs' N)).
Qed.

(** ** The step at a successor *)
Definition KK v := forall G (r1 : env G) x n n' b, okenv r1 -> VE Γ (fun k => r1 (x k)) -> NRS r1 n v -> NRS r1 n' v -> nrel v (inst r1 n) (inst r1 n') -> nrel v b (inst r1 n) ->
  V2 r1 (wkE s x P hz hs n) (wkE s x P' hz' hs' n') (Cn (fun k => r1 (x k)) b v) (natv (fun k => r1 (x k)) v b).
Lemma elim_step v0 : KK v0 -> forall G (r1 : env G) x b m, okenv r1 -> VE Γ (fun k => r1 (x k)) -> nrel (vS v0) b (tSucc m) ->
  V2 (cons (numE (m, v0)) r1) (stp s (ren_term (upRen_term_term x) P) (ren_term x hz) (ren_term x hs)) (stp s (ren_term (upRen_term_term x) P') (ren_term x hz') (ren_term x hs'))
    (Cn (fun k => r1 (x k)) b (vS v0)) (natv (fun k => r1 (x k)) (vS v0) b).
Proof.
intros IH G r1 x b m Hr1 Hr Hb; pose proof (prd_ok _ _ _ m Hb ltac:(reflexivity)) as Hp.
rewrite !stp_wkE; set (r := fun k => r1 (x k)) in *; set (r2 := cons (numE (m, v0)) r1); set (x2 := fun n => S (x n)).
assert (Hr2 : okenv r2) by (apply sim_cons; [exact (okN _ _ _ _ (nr _ _ _ Hp))|exact Hr1]).
pose proof (tm_ok eS _ _ Hr) as [S1 S2].
pose proof (fn_V2 _ _ _ _ _ _ _ (HN Γ) Hpi _ Hr _ _ _ _ _ S1 S2) as F; pose proof (proj1 (Pi_ok _ _ _ _ _ _ _ (HN Γ) Hpi _ _ Hr)) as Hc.
pose proof (V2_wk _ r2 x2 _ _ _ _ _ Hr2 Hc F) as F2.
assert (N0 : V2 r2 (tRel 0) (tRel 0) (cN U_leaf G) v0) by (destruct (VAL_var _ r2 0 Hr2) as [V1 V2]; exact (V2_N _ _ _ _ _ (conj V1 V2) (conj V1 V2) (nr _ _ _ Hp))).
pose proof (app_V2 G r2 _ _ (tRel 0) (tRel 0) set G hid _ (cc (caN G r)) _ (fun D w b v => cc (cpi D (bnd caN r D w b v))) (Fs r) v0 (prd b) Hr2 Hc F2 N0 (conj eq_refl Hp)) as A1.
pose proof (IH G r2 x2 (tRel 0) (tRel 0) (prd b) Hr2 Hr (proj2 (proj1 N0)) (proj2 (proj1 N0)) (nr _ _ _ Hp) Hp) as X.
set (r' := bnd caN r G hid (prd b) v0) in *; change (fun k => r2 (x2 k)) with r in X.
assert (Hr' : VE (Γ ,, tNat @ set) r') by exact (bN_VE _ _ _ _ Hr (nl _ _ _ Hp)).
pose proof (LR_wf _ _ _ _ _ _ (HP _ _ Hr')) as Hc1.
assert (B : T (Cn r (prd b) v0) (Cn r (prd b) v0) (elt s r P hz hs (prd b)) (natv r v0 (prd b)) (inst r2 (wkE s x2 P hz hs (tRel 0))) (natv r v0 (prd b))).
{ pose (r5 := cons (numE (G := G) (prd b, v0)) r1); assert (Hs : sim r2 r5) by (apply sim_cons; [exact (okN _ _ _ _ (nrel_sym _ _ _ Hp))|exact Hr1]).
  pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hs (proj1 X) (EQ_refl _ _ _ _ Hc1 (proj1 (proj2 (proj1 X))))) as X5.
  pose proof (Vd_rel _ _ _ _ _ _ _ _ _ _ (sim_sym _ _ _ Hs) Hc1 X5 (proj1 X)) as K; rewrite (inst_wkE _ _ r5) in K; exact K. }
pose proof (proj1 (Pi_ok _ _ _ _ _ _ _ HP H3 _ _ Hr')) as Hc2.
pose proof (out_V2 hid s (Cn r (prd b) v0) (fun D w b v => cc (c3 D (bnd cb r' D w b v))) s (Pi_SC _ _ _ _ _ _ _ _ _ HP H3 Hr') r2 _ _ _ A1) as A1'.
pose proof (app_V2 G r2 _ _ _ _ s G hid _ (Cn r (prd b) v0) _ (fun D w b v => cc (c3 D (bnd cb r' D w b v))) (pout s (Pi s cb c3 r') (Fs r G hid (prd b) v0)) (natv r v0 (prd b)) (elt s r P hz hs (prd b))
  Hr2 Hc2 A1' (V2_rhid _ _ _ _ _ _ _ Hr2 Hc1 X) (T_rhid _ _ _ _ _ _ _ B)) as A2.
refine (V2_cst _ _ _ _ _ _ _ _ _ Hr2 _ A2).
assert (V3 : VE (Γ ,, tNat @ set ,, P @ s) (bnd cb r' G hid (elt s r P hz hs (prd b)) (natv r v0 (prd b)))).
{ refine (bnd_VE _ _ _ _ HP _ _ _ hid _ _ Hr' (conj (Q_rst _ _ _ _ _ _ hid Hc1) _)); exact (T_rhid _ _ _ _ _ _ _ (e_l _ _ _ Hc1 B)). }
refine (irr_sim _ _ _ _ _ _ _ _ _ _ (HP _ _ (sgE_ok _ _ V3)) (HP _ _ (bN_VE _ _ _ _ Hr (nl _ _ _ Hb)))).
apply sim_cons; [|intros k; exact (rstE_id _ _ (sim_rst _ _ hid _ _ (proj1 Hr) k))].
assert (E0 : nrel (vS v0) (tSucc (Rh (@hid G) (prd b))) b) by (rewrite Rh_id; exact (nrel_trans _ _ _ _ (succ_nrel _ _ _ Hp) (nrel_sym _ _ _ Hb))).
exact (okN G _ (vS v0) _ E0).
Qed.

Lemma Cz_Q G (r : env G) b : VE Γ r -> nrel vZ b tZero -> Q (pc0 (tmc eZ G r)) (Cn r b vZ).
Proof.
intros Hr Hb; pose proof (Cn_LR _ r (fun k => k) tZero b vZ P HP (proj1 Hr) Hr (proj2 (proj1 (V2_zero _ r))) Hb) as H; rewrite upid in H.
exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok eZ _ _ Hr)) _ _ (proj1 Hr) H).
Qed.
Lemma HP' : LRf (Γ ,, tNat @ set) s P' cb. Proof. intros G r Hr; exact (proj1 (proj2 (ty_ok eP _ _ Hr))). Qed.
Theorem elim_all v : KK v.
Proof.
induction v as [|v0 IH|]; intros G r1 x n n' b Hr1 Hr Hn Hn' Hnn Hb; pose proof (Cn_wf _ _ _ _ Hr (nl _ _ _ Hb)) as Hc.
- refine (V2_red2 _ _ _ _ None None _ _ _ _ _ Hr1 Hc Hr1 (rZ _ _ _ _ _ _ Hn) (rZ _ _ _ _ _ _ Hn') _).
  pose proof (tm_ok eZ _ _ Hr) as [Z1 Z2]; refine (V2_cst _ _ _ _ _ _ _ _ _ Hr1 _ (V2_wk _ _ x _ _ _ _ _ Hr1 (LR_wf _ _ _ _ _ _ Z1) Z2)).
  apply (Cz_Q _ _ _ Hr); split; [exact (proj1 Hb)|constructor; reflexivity].
- pose proof Hnn as (m&m'&[Rm]&[Rm']&Hm); assert (Hb' : nrel (vS v0) b (tSucc m)) by exact (nrel_trans _ _ _ _ Hb (nrel_exp _ _ _ _ _ Rm ltac:(reflexivity) (succ_nrel _ _ _ (nl _ _ _ Hm)))).
  refine (V2_red2 _ _ _ _ (Some (m, v0)) (Some (m', v0)) _ _ _ _ _ Hr1 Hc _ (rS _ _ _ _ _ _ _ _ Hn (inhabits Rm)) (rS _ _ _ _ _ _ _ _ Hn' (inhabits Rm')) (elim_step _ IH _ _ _ _ _ Hr1 Hr Hb')).
  apply sim_cons; [exact (okN _ _ _ _ Hm)|exact Hr1].
- destruct (wkE_CVS _ _ _ _ Hr1 Hr Hn) as [C1 _], (wkE_CVS _ _ _ _ Hr1 Hr Hn') as [_ C2].
  assert (Hb' : nrel vN b (inst r1 n')) by exact (nrel_trans _ _ _ _ Hb Hnn).
  pose proof (neutral _ _ _ Hc (nl _ _ _ Hb)) as Hd0.
  assert (E : Pred.N0r (inst r1 (wkE s x P hz hs n)) (inst r1 (wkE s x P' hz' hs' n'))).
  { refine (Pred.N0_elim _ _ _ _ _ _ _ _ _ Hnn _); exact (eq_ind_r (fun z => cv z _) (eq_ind_r (fun z => cv _ z) (elt_cv _ _ _ _ _ Hr (proj1 Hr) Hnn) (inst_wkE _ _ _ _ _ _ _ _)) (inst_wkE _ _ _ _ _ _ _ _)). }
  split; [split; [|exact (STB_stk _ _ _ _ _ _ _ _ _ Hr1 Hc Hn C1)]|split; [split; [|exact (STB_stk _ _ _ _ _ _ _ _ _ Hr1 Hc Hn' C2)]|exact (neutral _ _ _ Hc E)]].
  + apply reflect; [exact Hr1|]; refine (neStk _ _ _ _ _ _ _ _ _ _ _ _ Hn (Cn_LR _ _ _ _ _ _ _ HP Hr1 Hr Hn Hb) C1 (EQ_refl _ _ _ _ Hc _)).
    exact (neutral _ _ _ Hc (Pred.N0_trans _ _ _ E (Pred.N0_sym _ _ E))).
  + apply reflect; [exact Hr1|]; refine (neStk _ _ _ _ _ _ _ _ _ _ _ _ Hn' (Cn_LR _ _ _ _ _ _ _ HP' Hr1 Hr Hn' Hb') C2 (EQ_refl _ _ _ _ Hc _)).
    exact (neutral _ _ _ Hc (Pred.N0_trans _ _ _ (Pred.N0_sym _ _ E) E)).
Qed.

(** ** The rules *)
Definition nv {n n'} (e : ETm Γ set n n' tNat) G (r : env G) : num := cst (pc0 (tmc e G r)) (cN U_leaf G) (pv0 (tmc e G r)).
Lemma nv_V2 n n' (e : ETm Γ set n n' tNat) G (r : env G) : VE Γ r -> V2 r n n' (cN U_leaf G) (nv e G r).
Proof.
intros Hr; destruct (tm_ok e _ _ Hr) as [H1 H2].
exact (V2_cst _ _ _ _ _ _ _ _ _ (proj1 Hr) (proj1 irr _ _ _ _ _ _ H1 _ _ (proj1 Hr) (HN Γ _ _ Hr)) H2).
Qed.
Definition elim_tm n n' (e : ETm Γ set n n' tNat) : ETm Γ s (tNatElim s P hz hs n) (tNatElim s P' hz' hs' n') P[n..].
Proof.
refine {| tmc := fun G r => mkPt (Cn r (inst r n) (nv e G r)) (natv r (nv e G r) (inst r n)) |}.
intros G r Hr; destruct (nv_V2 _ _ e _ _ Hr) as (H1&H2&H3'); destruct H3' as [_ H4]; split.
- pose proof (Cn_LR _ r (fun k => k) n (inst r n) _ P HP (proj1 Hr) Hr (proj2 H1) (nl _ _ _ H4)) as H; rewrite upid in H; exact H.
- pose proof (elim_all (nv e G r) G r (fun k => k) n n' (inst r n) (proj1 Hr) Hr (proj2 H1) (proj2 H2) H4 (nl _ _ _ H4)) as H; rewrite !wkE_id in H; exact H.
Defined.
Definition elim_zero : ETm Γ s (tNatElim s P hz hs tZero) hz P[tZero..].
Proof.
refine {| tmc := tmc eZ |}.
intros G r Hr; destruct (tm_ok eZ _ _ Hr) as [H1 (H2&_&_)]; split; [exact H1|].
exact (V2_red _ _ _ _ _ _ _ (proj1 Hr) (LR_wf _ _ _ _ _ _ H1) (rZ _ _ _ _ _ _ (proj2 (proj1 (V2_zero _ r)))) H2).
Defined.
Definition elim_succ n n' (e : ETm Γ set n n' tNat) : ETm Γ s (tNatElim s P hz hs (tSucc n)) (tApp (tApp hs n set) (tNatElim s P hz hs n) s) P[(tSucc n)..].
Proof.
refine {| tmc := fun G r => mkPt (Cn r (inst r (tSucc n)) (vS (nv e G r))) (natv r (vS (nv e G r)) (inst r (tSucc n))) |}.
intros G r Hr; pose proof (nv_V2 _ _ e _ _ Hr) as N; pose proof (proj1 (V2_succ _ _ _ _ _ N)) as NS; destruct N as (H1&_&_); set (v0 := nv e G r) in *.
pose proof (proj2 (proj1 (proj2 NS))) as Hb; pose proof (Cn_wf _ _ _ _ Hr Hb) as Hc; split.
- pose proof (Cn_LR _ r (fun k => k) (tSucc n) _ _ P HP (proj1 Hr) Hr (proj2 NS) Hb) as H; rewrite upid in H; exact H.
- pose proof (proj1 (elim_step v0 (elim_all v0) G r (fun k => k) (inst r (tSucc n)) (inst r n) (proj1 Hr) Hr Hb)) as H.
  assert (R : red r (wkE s (fun k => k) P hz hs (tSucc n)) (Some (inst r n, v0)) (stp s (ren_term (upRen_term_term (fun k => k)) P) (ren_term (fun k => k) hz) (ren_term (fun k => k) hs)))
    by (constructor; [exact (proj2 NS)|constructor; reflexivity]).
  pose proof (Vd_red _ _ _ _ _ _ _ _ (proj1 Hr) Hc R H) as L; pose proof (Vd_subst _ _ _ _ _ _ _ _ _ _ (proj1 Hr) (I : wf (cN U_leaf G)) Hc H1 H) as M.
  assert (e1 : (stp s (ren_term (upRen_term_term (fun k => k)) P) (ren_term (fun k => k) hz) (ren_term (fun k => k) hs))[n..] = tApp (tApp hs n set) (tNatElim s P hz hs n) s).
  { rewrite upid; rewrite (rinstId'_term hz : ren_term (fun k => k) hz = hz), (rinstId'_term hs : ren_term (fun k => k) hs = hs); unfold stp; cbn.
    rewrite !Pred.shf_one; f_equal; f_equal; rewrite renSubst_term; rewrite <- (instId'_term P) at 2; apply ext_term; intros [|k]; reflexivity. }
  destruct (red_inst _ _ _ _ _ R) as [R1].
  assert (e2 : inst (ext (Some (inst r n, v0)) r) (stp s (ren_term (upRen_term_term (fun k => k)) P) (ren_term (fun k => k) hz) (ren_term (fun k => k) hs)) = inst r (tApp (tApp hs n set) (tNatElim s P hz hs n) s)).
  { rewrite <- e1; unfold inst; rewrite substSubst_term; apply ext_term; intros [|k]; reflexivity. }
  rewrite e2 in R1; rewrite e1 in M; rewrite wkE_id in L, R1.
  split; [exact L|split; [exact M|]]; refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc R1 _ (proj1 (proj2 M))); reflexivity.
Defined.
End Elim.
