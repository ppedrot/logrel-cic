(* Semantic rules: natural numbers and their eliminator. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes AccRel LR Subst Irr Valid Sem Rules.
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
Definition caN {Γ} : cfam Γ := fun G _ _ => mkCd (cN U_leaf G).
Lemma HN Γ : LRf Γ set tNat caN. Proof. intros G r Hr; exact (lrNat G r _ (cN U_leaf G) I). Qed.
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
Lemma nl v a b : nrel v a b -> nrel v a a. Proof. intros H; exact (nrel_trans _ _ _ _ H (nrel_sym _ _ _ H)). Qed.
Lemma nr v a b : nrel v a b -> nrel v b b. Proof. intros H; exact (nrel_trans _ _ _ _ (nrel_sym _ _ _ H) H). Qed.
Lemma prd_nrel v b : nrel (vS v) b b -> nrel v (prd b) (prd b).
Proof. intros H; pose proof H as (n&n'&_&[H']&_); exact (nl _ _ _ (prd_ok _ _ _ _ H H')). Qed.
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

Lemma num_Q {Γ G} {r : env G} : VE (Γ ,, tNat @ set) r -> Q (ec (r 0)) (cN U_leaf G).
Proof. intros H; exact (proj1 irr _ _ _ _ _ _ (proj2 (proj2 H)) _ _ (proj1 (VE_tl _ _ _ _ _ H)) (HN Γ _ _ (VE_tl _ _ _ _ _ H))). Qed.
(* the value of the last variable, in a context ending with a natural number *)
Definition gn {Γ G} {r : env G} (H : VE (Γ ,, tNat @ set) r) : num := cst (num_Q H) (ev (r 0)).
Lemma gn_ok Γ G (r : env G) (H : VE (Γ ,, tNat @ set) r) : nrel (gn H) (et (r 0)) (et (r 0)).
Proof. pose proof (proj2 (proj1 H 0)) as K; exact (proj2 (EQ_T _ _ _ _ _ _ _ _ (cst_EQ _ _ _ _ _ _ _ (num_Q H) K) K)). Qed.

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
Notation ΓN := (Γ ,, tNat @ set). Notation ΓP := (Γ ,, tNat @ set ,, P @ s).
Notation cb := (tyc eP).
Lemma HP : LRf ΓN s P cb. Proof. intros G r Hr; exact (proj1 (ty_ok eP _ _ Hr)). Qed.
Lemma HP' : LRf ΓN s P' cb. Proof. intros G r Hr; exact (proj1 (proj2 (ty_ok eP _ _ Hr))). Qed.
Lemma succ_nrel v a b : nrel v a b -> nrel (vS v) (tSucc a) (tSucc b).
Proof. intros H; exists a, b; split; [constructor; reflexivity|split; [constructor; reflexivity|exact H]]. Qed.
Definition sgE {G} {r : env G} (Hr : VE ΓP r) : env G := cons (Ent (tSucc (et (r 1))) (cN U_leaf G) (vS (gn (VE_tl _ _ _ _ _ Hr)))) (fun n => r (S (S n))).
Lemma sgE_ok {G} {r : env G} (Hr : VE ΓP r) : VE ΓN (sgE Hr).
Proof.
pose proof (VE_tl _ _ _ _ _ Hr) as H1; pose proof (VE_tl _ _ _ _ _ H1) as H2.
exact (VE_cons _ _ _ _ _ _ (cN U_leaf G) _ _ H2 (HN _ _ _ H2) (okN _ _ _ _ (succ_nrel _ _ _ (gn_ok _ _ _ (VE_tl _ _ _ _ _ Hr))))).
Qed.
Definition c3 : cfam ΓP := fun G r Hr => cb G (sgE Hr) (sgE_ok Hr).
Lemma H3 : LRf ΓP s P[tSucc (tRel 0)]⇑⟨↑⟩ c3.
Proof.
intros G r Hr; pose proof (sgE_ok Hr) as Hs; rewrite succ_ty.
refine (proj1 substitution_all _ _ _ _ _ _ (HP _ _ (sgE_ok Hr)) _ r (proj1 Hs) (proj1 Hr) _).
intros [|n]; [|split; [reflexivity|left; exists (S (S n)); split; [reflexivity|exact (proj1 Hr (S (S n)))]]].
pose proof (num_Q (VE_tl _ _ _ _ _ Hr)) as K.
split; [reflexivity|right]; split; [exact (HS_wf _ _ (cN U_leaf G) I)|].
destruct (VAL_var _ r 1 (proj1 Hr)) as [V1 V2]; pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) (conj V1 V2) (cst_EQ _ _ _ _ _ _ _ (num_Q (VE_tl _ _ _ _ _ Hr)) (proj2 (proj1 Hr 1)))) as W.
refine (proj1 (V2_succ _ _ _ (tRel 1) _ (V2_N _ _ _ _ _ W W (proj2 (proj1 (proj2 W)))))).
Qed.
Definition cpi : cfam ΓN := fun G r Hr => mkCd (pc s (Pi HP c3 Hr)).
Lemma Hpi : LRf ΓN s (tProd P s P[tSucc (tRel 0)]⇑⟨↑⟩) cpi.
Proof. intros G r Hr; exact (proj2 (Pi_ok HP _ H3 _ _ Hr)). Qed.

Definition bN_VE {G} {r : env G} (Hr : VE Γ r) b v (Hb : nrel v b b) : VE ΓN (bnd caN Hr G hid b v) := bnd_VE (HN Γ) Hr hid (okN _ _ _ _ Hb).
Definition Cn {G} {r : env G} (Hr : VE Γ r) b v Hb := cc (cb G (bnd caN Hr G hid b v) (bN_VE Hr b v Hb)).
Definition Fs {G} {r : env G} (Hr : VE Γ r) := fnv (HN Γ) Hpi Hr (proj1 (tm_ok eS G r Hr)) (pv0 (tmc eS G r Hr)).
Lemma bN_sim G (r : env G) (Hr : VE Γ r) b b' v : nrel v b b' -> sim (bnd caN Hr G hid b v) (cons (Ent b' (cN U_leaf G) v) r).
Proof. intros H; apply sim_cons; [exact (okN _ _ _ _ H)|intros n; exact (rstE_id _ _ (proj1 Hr n))]. Qed.
(* the code of the motive, for a term in an extended environment *)
Lemma Cn_LR G (r1 : env G) x n b v P0 : (forall G (r : env G) (H : VE ΓN r), LR s G r P0 _ (cc (cb G r H))) ->
  okenv r1 -> forall (Hr : VE Γ (fun k => r1 (x k))) Hb0, NRS r1 n v -> nrel v b (inst r1 n) -> LR s G r1 (ren_term (upRen_term_term x) P0)[n..] _ (Cn Hr b v Hb0).
Proof.
intros H0 Hr1 Hr Hb0 Hn Hb; set (r := fun k => r1 (x k)) in *.
pose proof (LR_sim _ _ _ _ _ _ _ (bN_sim _ _ Hr _ _ _ Hb) (H0 _ _ (bN_VE Hr _ _ Hb0))) as H.
assert (He : okE (Ent (inst r1 n) (cN U_leaf G) v)) by exact (okN _ _ _ _ (nr _ _ _ Hb)).
refine (substitution _ _ _ _ _ _ (cN U_leaf G) v _ _ Hr1 I (vlN _ _ _ _) Hn _).
refine (proj1 renaming _ _ _ _ _ _ H _ hid (upRen_term_term x) _ _ _ (sim_cons _ _ _ _ _ He (proj1 Hr)) (sim_cons _ _ _ _ _ He Hr1) _ _).
- intros [|k]; [exact (rstE_id _ _ He)|exact (rstE_id _ _ (proj1 Hr k))].
- exact (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H)).
Qed.
Lemma Cn_wf G (r : env G) (Hr : VE Γ r) b v Hb : wf (Cn Hr b v Hb).
Proof. exact (LR_wf _ _ _ _ _ _ (HP _ _ (bN_VE Hr _ _ Hb))). Qed.

(* neutral scrutinee *)
Lemma elt_cv G (r r' : env G) n n' : VE Γ r -> sim r r' -> Pred.N0r n n' -> cv (elt s r P hz hs n) (elt s r' P' hz' hs' n').
Proof.
intros Hr Hs [m m' R R' W W' K].
refine (Pred.cv_exp _ _ _ _ (redalg_natElim R) (redalg_natElim R') _).
destruct (tm_cv _ _ _ _ _ eZ _ _ _ Hr Hs) as [Kz], (tm_cv _ _ _ _ _ eS _ _ _ Hr Hs) as [Ks], K as [K].
set (u := of_wk (Pred.nxt G)); assert (V0 : nrel vN (tRel 0) (tRel 0)) by exact (Pred.N0_var 0).
pose proof (VE_sim _ _ _ _ Hr Hs) as Hr'.
pose proof (bnd_VE (HN Γ) Hr u (okN _ _ _ _ V0)) as Hu.
destruct (ty_cv _ _ _ _ eP _ _ (bnd caN Hr' _ u (tRel 0) vN) Hu (sim_cons _ _ _ _ _ (okN _ _ _ _ V0) (sim_rst _ _ u _ _ Hs))) as [KP].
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

(** ** Correct values *)
(* [x] is a value of the eliminator at the numeral [v], of which [b] is a representative.
   The step at a successor applies functions to the recursive value, hence needs it to be valid: values are built together with this property. *)
Definition KK {G} {r : env G} (Hr : VE Γ r) b v Hb (x : cV (cb G (bnd caN Hr G hid b v) (bN_VE Hr b v Hb)) G hid) : Prop :=
  forall (r1 : env G) y n n', okenv r1 -> (fun k => r1 (y k)) = r -> NRS r1 n v -> NRS r1 n' v -> nrel v (inst r1 n) (inst r1 n') -> nrel v b (inst r1 n) ->
  V2 r1 (wkE s y P hz hs n) (wkE s y P' hz' hs' n') (Cn Hr b v Hb) x.
Lemma KK_T G (r : env G) (Hr : VE Γ r) b v Hb x : KK Hr b v Hb x -> T (Cn Hr b v Hb) (Cn Hr b v Hb) (elt s r P hz hs b) x (elt s r P hz hs b) x.
Proof.
intros H; pose (r5 := cons (numE (G := G) (b, v)) r); assert (Hr5 : okenv r5) by (apply sim_cons; [exact (okN _ _ _ _ Hb)|exact (proj1 Hr)]).
assert (N0 : NRS r5 (tRel 0) v) by exact (STB_var _ r5 0 Hr5).
pose proof (proj1 (proj2 (proj1 (H r5 S (tRel 0) (tRel 0) Hr5 eq_refl N0 N0 Hb Hb)))) as K; rewrite (inst_wkE _ _ r5) in K; exact K.
Qed.
Lemma rec_ok G (r : env G) (Hr : VE Γ r) b v Hb x : KK Hr b v Hb x -> okE (Ex (elt s r P hz hs b) (cb G (bnd caN Hr G hid b v) (bN_VE Hr b v Hb)) hid x).
Proof. intros H; exact (conj (Q_rst _ _ _ _ _ _ hid (Cn_wf _ _ Hr b v Hb)) (T_rhid _ _ _ _ _ _ _ (KK_T _ _ _ _ _ _ _ H))). Qed.
Lemma step_Q G (r : env G) (Hr : VE Γ r) b v0 Hb Hp b2 x k2 :
  Q (cc (c3 G (bnd cb (bN_VE Hr (prd b) v0 Hp) G hid b2 x) (bnd_VE HP (bN_VE Hr (prd b) v0 Hp) hid k2))) (Cn Hr b (vS v0) Hb).
Proof.
set (V3 := bnd_VE HP (bN_VE Hr (prd b) v0 Hp) hid k2).
refine (irr_sim _ _ _ _ _ _ _ _ _ _ (HP _ _ (sgE_ok V3)) (HP _ _ (bN_VE Hr _ _ Hb))).
apply sim_cons; [|intros k; exact (rstE_id _ _ (sim_rst _ _ hid _ _ (proj1 Hr) k))].
assert (E0 : nrel (vS v0) (tSucc (Rh (@hid G) (prd b))) b).
{ rewrite Rh_id; pose proof Hb as (n&n'&[R]&[R']&_); pose proof (prd_ok _ _ _ _ Hb R') as Hn.
  exact (nrel_trans _ _ _ _ (succ_nrel _ _ _ Hn) (nrel_exp _ _ _ _ _ ltac:(reflexivity) R' (succ_nrel _ _ _ (nr _ _ _ Hn)))). }
exact (okN G _ (vS v0) _ E0).
Qed.
Definition stepv {G} {r : env G} (Hr : VE Γ r) b v0 (Hb : nrel (vS v0) b b) x (H : KK Hr (prd b) v0 (prd_nrel _ _ Hb) x) : cV (cb G (bnd caN Hr G hid b (vS v0)) (bN_VE Hr b (vS v0) Hb)) G hid :=
  let Hp := prd_nrel _ _ Hb in
  cst (step_Q _ _ Hr b v0 Hb Hp _ x (rec_ok _ _ _ _ _ _ _ H))
    (pout s (Pi HP c3 (bN_VE Hr (prd b) v0 Hp)) (Fs Hr G hid (prd b) v0 (okN _ _ _ _ Hp)) G hid (elt s r P hz hs (prd b)) x (rec_ok _ _ _ _ _ _ _ H)).

Lemma elim_step G (r : env G) (Hr : VE Γ r) b v0 Hb x (IH : KK Hr (prd b) v0 (prd_nrel _ _ Hb) x) : forall (r1 : env G) y m, okenv r1 -> (fun k => r1 (y k)) = r -> nrel (vS v0) b (tSucc m) ->
  V2 (cons (numE (m, v0)) r1) (stp s (ren_term (upRen_term_term y) P) (ren_term y hz) (ren_term y hs)) (stp s (ren_term (upRen_term_term y) P') (ren_term y hz') (ren_term y hs'))
    (Cn Hr b (vS v0) Hb) (stepv Hr b v0 Hb x IH).
Proof.
intros r1 y m Hr1 e Hbm; pose proof (prd_ok _ _ _ m Hbm ltac:(reflexivity)) as Hpm; unfold stepv; cbv zeta; set (Hp := prd_nrel _ _ Hb) in *.
rewrite !stp_wkE; set (r2 := cons (numE (m, v0)) r1); set (x2 := fun n => S (y n)).
assert (Hr2 : okenv r2) by (apply sim_cons; [exact (okN _ _ _ _ (nr _ _ _ Hpm))|exact Hr1]).
assert (e2 : (fun k => r2 (x2 k)) = r) by exact e.
pose proof (tm_ok eS _ _ Hr) as [_ S2].
pose proof (fn_V2 (HN Γ) Hpi Hr _ _ _ _ _ (proj1 (tm_ok eS _ _ Hr)) S2) as F; pose proof (proj1 (Pi_ok (HN Γ) _ Hpi _ _ Hr)) as Hc.
assert (F2 : V2 r2 (ren_term x2 hs) (ren_term x2 hs') (Pi (HN Γ) cpi Hr) (Fs Hr)) by (apply V2_wk; [exact Hr2|exact Hc|rewrite e2; exact F]).
assert (N0 : V2 r2 (tRel 0) (tRel 0) (cN U_leaf G) v0) by (destruct (VAL_var _ r2 0 Hr2) as [V1 V2]; exact (V2_N _ _ _ _ _ (conj V1 V2) (conj V1 V2) (nr _ _ _ Hpm))).
pose proof (app_V2 G r2 _ _ (tRel 0) (tRel 0) set G hid _ (cc (caN G r Hr)) _ _ (fun D w b v (k : okE (Ex b (caN G r Hr) w v)) => cc (cpi D (bnd caN Hr D w b v) (bnd_VE (HN Γ) Hr w k))) (Fs Hr) v0 (prd b)
  Hr2 Hc F2 N0 (conj eq_refl Hpm) (okN _ _ _ _ Hp)) as A1.
pose proof (IH r2 x2 (tRel 0) (tRel 0) Hr2 e2 (proj2 (proj1 N0)) (proj2 (proj1 N0)) (nr _ _ _ Hpm) Hpm) as X.
set (V' := bN_VE Hr (prd b) v0 Hp) in *; pose proof (Cn_wf _ _ Hr _ _ Hp) as Hc1.
assert (B : T (Cn Hr (prd b) v0 Hp) (Cn Hr (prd b) v0 Hp) (elt s r P hz hs (prd b)) x (inst r2 (wkE s x2 P hz hs (tRel 0))) x).
{ pose (r5 := cons (numE (G := G) (prd b, v0)) r1); assert (Hs : sim r2 r5) by (apply sim_cons; [exact (okN _ _ _ _ (nrel_sym _ _ _ Hpm))|exact Hr1]).
  pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hs (proj1 X) (EQ_refl _ _ _ _ Hc1 (proj1 (proj2 (proj1 X))))) as X5.
  pose proof (Vd_rel _ _ _ _ _ _ _ _ _ _ (sim_sym _ _ _ Hs) Hc1 X5 (proj1 X)) as K; rewrite (inst_wkE _ _ r5) in K; change (fun k => r5 (x2 k)) with (fun k => r1 (y k)) in K; rewrite e in K; exact K. }
pose proof (proj1 (Pi_ok HP _ H3 _ _ V')) as Hc2.
pose proof (out_V2 hid s (Cn Hr (prd b) v0 Hp) (fun D w b v (k : okE (Ex b (cb G _ V') w v)) => cc (c3 D (bnd cb V' D w b v) (bnd_VE HP V' w k))) s (Pi_SC _ _ _ _ _ _ _ _ _ HP H3 V') r2 _ _ _ A1) as A1'.
pose proof (app_V2 G r2 _ _ _ _ s G hid _ (Cn Hr (prd b) v0 Hp) _ _ (fun D w b v (k : okE (Ex b (cb G _ V') w v)) => cc (c3 D (bnd cb V' D w b v) (bnd_VE HP V' w k)))
  (pout s (Pi HP c3 V') (Fs Hr G hid (prd b) v0 (okN _ _ _ _ Hp))) x (elt s r P hz hs (prd b)) Hr2 Hc2 A1' (V2_rhid _ _ _ _ _ _ _ Hr2 Hc1 X) (T_rhid _ _ _ _ _ _ _ B) (rec_ok _ _ _ _ _ _ _ IH)) as A2.
exact (V2_cst _ _ _ _ _ _ _ _ _ (step_Q _ _ Hr b v0 Hb Hp _ x (rec_ok _ _ _ _ _ _ _ IH)) Hr2 A2).
Qed.
Lemma KK_succ G (r : env G) (Hr : VE Γ r) b v0 Hb x (IH : KK Hr (prd b) v0 (prd_nrel _ _ Hb) x) : KK Hr b (vS v0) Hb (stepv Hr b v0 Hb x IH).
Proof.
intros r1 y n n' Hr1 e Hn Hn' Hnn Hbn; pose proof (Cn_wf _ _ Hr _ _ Hb) as Hc.
pose proof Hnn as (m&m'&[Rm]&[Rm']&Hm); assert (Hb' : nrel (vS v0) b (tSucc m)) by exact (nrel_trans _ _ _ _ Hbn (nrel_exp _ _ _ _ _ Rm ltac:(reflexivity) (succ_nrel _ _ _ (nl _ _ _ Hm)))).
refine (V2_red2 _ _ _ _ (Some (numE (m, v0))) (Some (numE (m', v0))) _ _ _ _ _ Hr1 Hc _ (rS _ _ _ _ _ _ _ _ Hn (inhabits Rm)) (rS _ _ _ _ _ _ _ _ Hn' (inhabits Rm')) (elim_step _ _ Hr _ _ Hb _ IH _ _ _ Hr1 e Hb')).
apply sim_cons; [exact (okN _ _ _ _ Hm)|exact Hr1].
Qed.
Lemma Cz_Q G (r : env G) (Hr : VE Γ r) b (Hb : nrel vZ b b) : Q (pc0 (tmc eZ G r Hr)) (Cn Hr b vZ Hb).
Proof.
assert (Hb' : nrel vZ b tZero) by (split; [exact (proj1 Hb)|constructor; reflexivity]).
pose proof (Cn_LR _ r (fun k => k) tZero b vZ P HP (proj1 Hr) Hr Hb (proj2 (proj1 (V2_zero _ r))) Hb') as H; rewrite upid in H.
exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok eZ _ _ Hr)) _ _ (proj1 Hr) H).
Qed.
Lemma KK_zero G (r : env G) (Hr : VE Γ r) b Hb : KK Hr b vZ Hb (cst (Cz_Q _ _ Hr b Hb) (pv0 (tmc eZ G r Hr))).
Proof.
intros r1 y n n' Hr1 e Hn Hn' _ _; pose proof (Cn_wf _ _ Hr _ _ Hb) as Hc.
refine (V2_red2 _ _ _ _ None None _ _ _ _ _ Hr1 Hc Hr1 (rZ _ _ _ _ _ _ Hn) (rZ _ _ _ _ _ _ Hn') _).
pose proof (tm_ok eZ _ _ Hr) as [Z1 Z2]; refine (V2_cst _ _ _ _ _ _ _ _ _ (Cz_Q _ _ Hr b Hb) Hr1 _); apply V2_wk; [exact Hr1|exact (LR_wf _ _ _ _ _ _ Z1)|rewrite e; exact Z2].
Qed.
Lemma KK_neu G (r : env G) (Hr : VE Γ r) b Hb : KK Hr b vN Hb (dv0 (Cn Hr b vN Hb)).
Proof.
intros r1 y n n' Hr1 e Hn Hn' Hnn Hbn; subst r; pose proof (Cn_wf _ _ Hr _ _ Hb) as Hc.
destruct (wkE_CVS _ _ _ _ Hr1 Hr Hn) as [C1 _], (wkE_CVS _ _ _ _ Hr1 Hr Hn') as [_ C2].
assert (Hb' : nrel vN b (inst r1 n')) by exact (nrel_trans _ _ _ _ Hbn Hnn).
assert (E : Pred.N0r (inst r1 (wkE s y P hz hs n)) (inst r1 (wkE s y P' hz' hs' n'))).
{ refine (Pred.N0_elim _ _ _ _ _ _ _ _ _ Hnn _); exact (eq_ind_r (fun z => cv z _) (eq_ind_r (fun z => cv _ z) (elt_cv _ _ _ _ _ Hr (proj1 Hr) Hnn) (inst_wkE _ _ _ _ _ _ _ _)) (inst_wkE _ _ _ _ _ _ _ _)). }
split; [split; [|exact (STB_stk _ _ _ _ _ _ _ _ _ Hr1 Hc Hn C1)]|split; [split; [|exact (STB_stk _ _ _ _ _ _ _ _ _ Hr1 Hc Hn' C2)]|exact (neutral _ _ _ Hc E)]].
- apply reflect; [exact Hr1|]; refine (neStk _ _ _ _ _ _ _ _ _ _ _ _ Hn (Cn_LR _ _ _ _ _ _ _ HP Hr1 Hr Hb Hn Hbn) C1 (EQ_refl _ _ _ _ Hc _)).
  exact (neutral _ _ _ Hc (Pred.N0_trans _ _ _ E (Pred.N0_sym _ _ E))).
- apply reflect; [exact Hr1|]; refine (neStk _ _ _ _ _ _ _ _ _ _ _ _ Hn' (Cn_LR _ _ _ _ _ _ _ HP' Hr1 Hr Hb Hn' Hb') C2 (EQ_refl _ _ _ _ Hc _)).
  exact (neutral _ _ _ Hc (Pred.N0_trans _ _ _ (Pred.N0_sym _ _ E) E)).
Qed.

(* the value, by recursion on the numeral *)
Fixpoint natS {G} {r : env G} (Hr : VE Γ r) (v : num) {struct v} : forall b (Hb : nrel v b b), { x | KK Hr b v Hb x } :=
match v return forall b (Hb : nrel v b b), { x | KK Hr b v Hb x } with
| vZ => fun b Hb => exist _ _ (KK_zero _ _ Hr b Hb)
| vN => fun b Hb => exist _ _ (KK_neu _ _ Hr b Hb)
| vS v0 => fun b Hb => let p := natS Hr v0 (prd b) (prd_nrel _ _ Hb) in exist _ _ (KK_succ _ _ Hr b v0 Hb (proj1_sig p) (proj2_sig p))
end.
Definition natv {G} {r : env G} (Hr : VE Γ r) b v Hb := proj1_sig (natS Hr v b Hb).
Theorem elim_all G (r : env G) (Hr : VE Γ r) b v Hb : KK Hr b v Hb (natv Hr b v Hb).
Proof. exact (proj2_sig (natS Hr v b Hb)). Qed.

(** ** The rules *)
Lemma nv_Q n n' (e : ETm Γ set n n' tNat) G (r : env G) (Hr : VE Γ r) : Q (pc0 (tmc e G r Hr)) (cN U_leaf G).
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok e _ _ Hr)) _ _ (proj1 Hr) (HN Γ _ _ Hr)). Qed.
Definition nv {n n'} (e : ETm Γ set n n' tNat) G (r : env G) (Hr : VE Γ r) : num := cst (nv_Q _ _ e G r Hr) (pv0 (tmc e G r Hr)).
Lemma nv_V2 n n' (e : ETm Γ set n n' tNat) G (r : env G) (Hr : VE Γ r) : V2 r n n' (cN U_leaf G) (nv e G r Hr).
Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ (nv_Q _ _ e G r Hr) (proj1 Hr) (proj2 (tm_ok e _ _ Hr))). Qed.
Lemma nv_ok n n' (e : ETm Γ set n n' tNat) G (r : env G) (Hr : VE Γ r) : nrel (nv e G r Hr) (inst r n) (inst r n).
Proof. exact (proj2 (proj1 (proj2 (proj1 (nv_V2 _ _ e _ _ Hr))))). Qed.
Definition elim_tm n n' (e : ETm Γ set n n' tNat) : ETm Γ s (tNatElim s P hz hs n) (tNatElim s P' hz' hs' n') P[n..].
Proof.
refine {| tmc := fun G r Hr => mkPt (Cn Hr (inst r n) (nv e G r Hr) (nv_ok _ _ e G r Hr)) (natv Hr (inst r n) (nv e G r Hr) (nv_ok _ _ e G r Hr)) |}.
intros G r Hr; destruct (nv_V2 _ _ e _ _ Hr) as (H1&H2&H3'); destruct H3' as [_ H4]; split.
- pose proof (Cn_LR _ r (fun k => k) n (inst r n) _ P HP (proj1 Hr) Hr (nv_ok _ _ e _ _ Hr) (proj2 H1) (nl _ _ _ H4)) as H; rewrite upid in H; exact H.
- pose proof (elim_all G r Hr _ _ (nv_ok _ _ e _ _ Hr) r (fun k => k) n n' (proj1 Hr) eq_refl (proj2 H1) (proj2 H2) H4 (nl _ _ _ H4)) as H; rewrite !wkE_id in H; exact H.
Defined.
Definition elim_zero : ETm Γ s (tNatElim s P hz hs tZero) hz P[tZero..].
Proof.
refine {| tmc := tmc eZ |}.
intros G r Hr; destruct (tm_ok eZ _ _ Hr) as [H1 (H2&_&_)]; split; [exact H1|].
exact (V2_red _ _ _ _ _ _ _ (proj1 Hr) (LR_wf _ _ _ _ _ _ H1) (rZ _ _ _ _ _ _ (proj2 (proj1 (V2_zero _ r)))) H2).
Defined.
Definition elim_succ n n' (e : ETm Γ set n n' tNat) : ETm Γ s (tNatElim s P hz hs (tSucc n)) (tApp (tApp hs n set) (tNatElim s P hz hs n) s) P[(tSucc n)..].
Proof.
refine {| tmc := fun G r Hr => mkPt (Cn Hr (inst r (tSucc n)) (vS (nv e G r Hr)) (succ_nrel _ _ _ (nv_ok _ _ e _ _ Hr))) (natv Hr (inst r (tSucc n)) (vS (nv e G r Hr)) (succ_nrel _ _ _ (nv_ok _ _ e _ _ Hr))) |}.
intros G r Hr; pose proof (nv_V2 _ _ e _ _ Hr) as N; pose proof (proj1 (V2_succ _ _ _ _ _ N)) as NS; destruct N as (H1&_&_).
set (Hb := succ_nrel _ _ _ (nv_ok _ _ e _ _ Hr)); set (v0 := nv e G r Hr) in *; pose proof (Cn_wf _ _ Hr _ _ Hb) as Hc; split.
- pose proof (Cn_LR _ r (fun k => k) (tSucc n) _ _ P HP (proj1 Hr) Hr Hb (proj2 NS) Hb) as H; rewrite upid in H; exact H.
- pose proof (proj1 (elim_step G r Hr (inst r (tSucc n)) v0 Hb _ (proj2_sig (natS Hr v0 _ (prd_nrel _ _ Hb))) r (fun k => k) (inst r n) (proj1 Hr) eq_refl Hb)) as H.
  assert (R : red r (wkE s (fun k => k) P hz hs (tSucc n)) (Some (numE (inst r n, v0))) (stp s (ren_term (upRen_term_term (fun k => k)) P) (ren_term (fun k => k) hz) (ren_term (fun k => k) hs)))
    by (constructor; [exact (proj2 NS)|constructor; reflexivity]).
  pose proof (Vd_red _ _ _ _ _ _ _ _ (proj1 Hr) Hc R H) as L; pose proof (Vd_subst _ _ _ _ _ _ _ _ _ _ (proj1 Hr) (I : wf (cN U_leaf G)) Hc H1 H) as M.
  assert (e1 : (stp s (ren_term (upRen_term_term (fun k => k)) P) (ren_term (fun k => k) hz) (ren_term (fun k => k) hs))[n..] = tApp (tApp hs n set) (tNatElim s P hz hs n) s).
  { rewrite upid; rewrite (rinstId'_term hz : ren_term (fun k => k) hz = hz), (rinstId'_term hs : ren_term (fun k => k) hs = hs); unfold stp; cbn.
    rewrite !Pred.shf_one; f_equal; f_equal; rewrite renSubst_term; rewrite <- (instId'_term P) at 2; apply ext_term; intros [|k]; reflexivity. }
  destruct (red_inst _ _ _ _ _ R) as [R1].
  assert (e2 : inst (ext (Some (numE (inst r n, v0))) r) (stp s (ren_term (upRen_term_term (fun k => k)) P) (ren_term (fun k => k) hz) (ren_term (fun k => k) hs)) = inst r (tApp (tApp hs n set) (tNatElim s P hz hs n) s)).
  { rewrite <- e1; unfold inst; rewrite substSubst_term; apply ext_term; intros [|k]; reflexivity. }
  rewrite e2 in R1; rewrite e1 in M; rewrite wkE_id in L, R1.
  split; [exact L|split; [exact M|]]; refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc R1 _ (proj1 (proj2 M))); reflexivity.
Defined.
End Elim.
