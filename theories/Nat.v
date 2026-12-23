(* Semantic rules: natural numbers and their eliminator. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel IdRel LR Subst Irr Valid Sem Rules.
Section Gt.
Context {GT : GenTyping}.


(** * Convertibility of instances *)
Lemma tm_tcv Γ s t u A (e : ETm Γ s t u A) G (r r' : env G) : VE Γ r -> sim r r' -> tcv G (inst r A) (inst r t) (inst r' u).
Proof.
intros Hr Hs; destruct (tm_ok e _ _ Hr) as [H1 H2]; refine (tcv_trans _ _ _ _ _ (V2_tcv _ _ _ _ _ _ _ _ _ (proj1 Hr) H1 H2) _); destruct H2 as (_&H3&_).
pose proof (proj2 (proj2 H3) G hid r' (fun n => eqE_trans _ _ _ _ (rstE_id _ _ (proj1 Hr n)) (Hs n))) as K; rewrite Rh_id in K.
pose proof (escape _ _ _ (Q_rst _ _ _ _ _ _ hid (LR_wf _ _ _ _ _ _ H1)) K) as K'; rewrite ty_rc in K'; exact (tcv_conv _ _ _ _ _ K' (Tcv_sym _ _ _ (LR_Tcv _ _ _ _ _ _ (proj1 Hr) H1))).
Qed.
Lemma ty_tcv Γ s A B (e : ETy Γ s A B) G (r r' : env G) : VE Γ r -> sim r r' -> Tcv G (inst r A) (inst r' B).
Proof.
intros Hr Hs; destruct (ty_ok e _ _ Hr) as (_&H2&H3); refine (Tcv_trans _ _ _ _ H3 (Tcv_trans _ _ _ _ (LR_Tcv _ _ _ _ _ _ (proj1 Hr) H2) (Tcv_sym _ _ _ _))).
exact (LR_TS _ _ _ _ _ _ H2 (proj1 Hr) G hid r' (fun n => eqE_trans _ _ _ _ (rstE_id _ _ (proj1 Hr n)) (Hs n))).
Qed.
Lemma LR2_Tcv s s' G (r : env G) A B V (c : bcode G V) : okenv r -> LR s G r A _ c -> LR s' G r B _ c -> Tcv G (inst r A) (inst r B).
Proof. intros Hr H H'; exact (Tcv_trans _ _ _ _ (LR_Tcv _ _ _ _ _ _ Hr H) (Tcv_sym _ _ _ (LR_Tcv _ _ _ _ _ _ Hr H'))). Qed.
(* two related environments, extended by the same variable *)
Lemma fresh_sim G (r r' : env G) C KC (r1 : env (cex G C KC)) : okenv r1 -> et (r1 0) = tRel 0 -> (forall n, r1 (S n) = rstE (nxt G C KC) (r n)) -> sim r r' ->
  exists r1' : env (cex G C KC), sim r1 r1' /\ (forall n, r1' (S n) = rstE (nxt G C KC) (r' n)) /\ forall t, inst r1' t = upi r' t.
Proof.
intros Ho E0 E1 Hs; exists (cons (r1 0) (rste (nxt G C KC) r')); split; [|split; [reflexivity|]].
- intros [|n]; [exact (Ho 0)|rewrite E1; exact (eqE_rst _ _ _ _ _ (Hs n))].
- intros t; rewrite inst_sb, E0; apply sb_nxt.
Qed.
Lemma under_ty Γ sA A (ca : cfam Γ) s B C (HA : LRf Γ sA A ca) (e : ETy (Γ ,, A @ sA) s B C) G (r r' : env G) X : VE Γ r -> sim r r' -> Tcv G X (inst r A) -> Tcv (ct G ,, X @ set) (upi r B) (upi r' C).
Proof.
intros Hr Hs HX; destruct (fresh _ _ _ _ _ _ _ X Hr (HA _ _ Hr) HX) as (KC&r1&V1&E1&E2).
destruct (fresh_sim _ _ _ _ _ _ (proj1 V1) (E2 (tRel 0)) E1 Hs) as (r1'&S1&_&E3); pose proof (ty_tcv _ _ _ _ e _ _ _ V1 S1) as K; rewrite E2, E3 in K; exact K.
Qed.
Lemma inst_one G (r : env G) P t : inst r P[t..] = (upi r P)[(inst r t)..].
Proof. unfold inst, upi; now asimpl. Qed.
Lemma sim_rhid G D (w : D ⊑ G) (r : env G) r' : okenv r -> sim (rste w r) r' -> sim (rste w (rste hid r)) r'.
Proof. intros Hr H n; exact (eqE_trans _ _ _ _ (rstE_comp _ _ _ w hid _ (Hr n)) (H n)). Qed.

(** * Stuck terms *)
Lemma neu_EQ G V (c : bcode G V) t t' : wf c -> N0r G (ty c G hid) t t' -> EQ t c (dvt c t) c (dvt c t').
Proof.
intros Hc N; pose proof (neu _ _ _ Hc _ _ N) as K; split; [exact Hc|].
exact (e_trans _ _ _ _ Hc Hc K (e_sym _ _ _ Hc (e_sym _ _ _ Hc (mix2 _ _ Hc (e_sym _ _ _ Hc K))))).
Qed.
Lemma Vd_neu G (r : env G) t V (c : bcode G V) x : okenv r -> wf c -> NS r t c -> (forall v, EQ (inst r t) c (dvt c (inst r t)) c v -> NE G r t _ c v) -> N0r G (ty c G hid) (inst r t) x -> Vd r t c (dvt c x).
Proof.
intros Hr Hc HS HN N; pose proof (neu_EQ _ _ c _ _ Hc N) as E; split; [apply reflect; [exact Hr|exact (HN _ E)]|exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_neu _ _ _ _ _ Hr Hc HS) E)].
Qed.
Lemma T_neu G V (c : bcode G V) t t' x : wf c -> N0r G (ty c G hid) t x -> N0r G (ty c G hid) t' x -> T c c t (dvt c x) t' (dvt c x).
Proof.
intros Hc N N'; pose proof (mix2 _ _ Hc (e_sym _ _ _ Hc (neu _ _ _ Hc _ _ N))) as K; pose proof (mix2 _ _ Hc (e_sym _ _ _ Hc (neu _ _ _ Hc _ _ N'))) as K'.
exact (e_trans _ _ _ _ Hc Hc (e_sym _ _ _ Hc K) K').
Qed.

(** * Numerals *)
Definition caN {Γ} : cfam Γ := fun G _ _ => mkCd (cN U_leaf G).
Lemma HN Γ : LRf Γ set tNat caN. Proof. intros G r Hr; exact (lrNat G r _ (cN U_leaf G) I). Qed.
Lemma okN (G : con) b v b' : nrel G v b b' -> eqE (Ent b (cN U_leaf G) v) (Ent b' (cN U_leaf G) v). Proof. intros H; exact (conj I (conj eq_refl H)). Qed.
(* the predecessor, as a term *)
Definition prd b := tNatElim tNat tZero (tLambda tNat (tLambda tNat (tRel 1))) b.
Lemma nl G v a b : nrel G v a b -> nrel G v a a. Proof. intros H; exact (nrel_trans _ _ _ _ _ H (nrel_sym _ _ _ _ H)). Qed.
Lemma nr G v a b : nrel G v a b -> nrel G v b b. Proof. intros H; exact (nrel_trans _ _ _ _ _ (nrel_sym _ _ _ _ H) H). Qed.
Lemma nrel_ttm (G : con) v a b : nrel G v a b -> ttm G tNat a. Proof. intros H; exact (tcv_l _ _ _ _ (nrel_esc _ _ (cwf G) _ _ H)). Qed.
Lemma prd_red (G : con) b m : trd G tNat b (tSucc m) -> ttm G tNat m -> trd G tNat (prd b) m.
Proof.
set (F := tLambda tNat (tLambda tNat (tRel 1))); intros H Hm; set (x := tNatElim tNat tZero F m).
assert (N : forall D, wfc D -> Tcv D tNat tNat) by (intros D HD; exact (Tcv_tm _ _ _ _ (tcv_nat _ HD))).
assert (W1 : wfc (ct G ,, tNat @ set)) by exact (wfc_ext _ _ (N _ (cwf G))); assert (W2 : wfc (ct G ,, tNat @ set ,, tNat @ set)) by exact (wfc_ext _ _ (N _ W1)).
assert (V : ttm (ct G ,, tNat @ set ,, tNat @ set) tNat (tRel 1)).
{ refine (ncv_l _ _ _ _ (ncv_var _ 1 tNat set W2 _)); exact (in_there (ct G ,, tNat @ set) tNat set _ 0 (in_here (ct G) tNat set)). }
assert (HF1 : ttm (ct G ,, tNat @ set) (tProd tNat tNat) (tLambda tNat (tRel 1))) by exact (ttm_lam _ _ _ _ (N _ W1) (N _ W2) V).
assert (P1 : Tcv (ct G ,, tNat @ set) (tProd tNat tNat) (tProd tNat tNat)) by exact (Tcv_prod _ _ _ _ _ (N _ W1) (N _ W2) (N _ W2)).
assert (HF : ttm G (elimSuccHypTy tNat) F) by exact (ttm_lam _ _ _ _ (N _ (cwf G)) P1 HF1).
assert (HZ : ttm G tNat tZero) by exact (tcv_l _ _ _ _ (tcv_zero _ (cwf G))).
assert (P0 : Tcv G (tProd tNat tNat) (tProd tNat tNat)) by exact (Tcv_prod _ _ _ _ _ (N _ (cwf G)) (N _ W1) (N _ W1)).
assert (Hx : ttm G tNat x) by exact (trd_l _ _ _ _ (trd_natElim (ct G) tNat _ _ _ _ (N _ W1) HZ HF (trd_refl _ _ _ Hm) (N _ (cwf G)))).
assert (Hfm : ttm G (tProd tNat tNat) (tApp F m)) by exact (ttm_app (ct G) tNat (tProd tNat tNat) F m (N _ (cwf G)) P1 HF Hm).
assert (Hsm : ttm (ct G ,, tNat @ set) tNat (shf m)).
{ pose proof (ttm_Rh _ _ (nxt G tNat (N _ (cwf G))) _ _ Hm) as K; rewrite !Rh_nxt in K; exact K. }
refine (trd_trans _ _ _ _ _ (trd_natElim (ct G) tNat _ _ _ _ (N _ W1) HZ HF H (N _ (cwf G))) _).
refine (trd_trans _ _ _ _ _ (trd_natElimS (ct G) tNat _ _ _ (N _ W1) HZ HF Hm (ttm_app (ct G) tNat tNat _ _ (N _ (cwf G)) (N _ W1) Hfm Hx)) _).
refine (trd_trans _ _ _ _ _ (trd_app (ct G) tNat tNat _ (tLambda tNat (shf m)) _ (N _ (cwf G)) (N _ W1) _ Hx) _).
- exact (trd_beta (ct G) tNat (tProd tNat tNat) (tLambda tNat (tRel 1)) m (N _ (cwf G)) P1 HF1 Hm (ttm_lam (ct G) tNat tNat (shf m) (N _ (cwf G)) (N _ W1) Hsm)).
- refine (eq_ind _ (fun z => trd G tNat _ z) (trd_beta (ct G) tNat tNat (shf m) x (N _ (cwf G)) (N _ W1) Hsm Hx _) _ (Pred.shf_one _ _)).
  refine (eq_ind_r (fun z => ttm G tNat z) Hm (Pred.shf_one _ _)).
Qed.
Lemma nrel_Str (G : con) v a b m : nrel G (vS v) a b -> [b ⤳* tSucc m] -> trd G tNat b (tSucc m) /\ nrel G v m m.
Proof.
intros (n&n'&_&H&K) L; pose proof (trd_red _ _ _ _ H) as [H']; pose proof (Pred.wh_det _ _ _ H' L ltac:(constructor) ltac:(constructor)) as e; injection e; intros; subst; exact (conj H (nr _ _ _ _ K)).
Qed.
Lemma prd_ok (G : con) v b b' m : nrel G (vS v) b b' -> [b' ⤳* tSucc m] -> nrel G v (prd b) m.
Proof.
intros (n&n'&H&H'&K) L; pose proof (trd_red _ _ _ _ H') as [R]; pose proof (Pred.wh_det _ _ _ R L ltac:(constructor) ltac:(constructor)) as e; injection e; intros; subst.
exact (nrel_exp _ _ _ _ _ _ (prd_red _ _ _ H (nrel_ttm _ _ _ _ K)) (trd_refl _ _ _ (nrel_ttm _ _ _ _ (nrel_sym _ _ _ _ K))) K).
Qed.
Lemma prd_nrel (G : con) v b : nrel G (vS v) b b -> nrel G v (prd b) (prd b).
Proof. intros H; pose proof H as (n&n'&_&H'&_); destruct (trd_red _ _ _ _ H') as [R]; exact (nl _ _ _ _ (prd_ok _ _ _ _ _ H R)). Qed.
Lemma V2_N G (r : env G) t u v : Vd r t (cN U_leaf G) v -> Vd r u (cN U_leaf G) v -> nrel G v (inst r t) (inst r u) -> V2 r t u (cN U_leaf G) v.
Proof. intros H H' K; split; [exact H|split; [exact H'|exact (conj eq_refl K)]]. Qed.
Lemma trd_zero (G : con) : trd G tNat tZero tZero. Proof. exact (trd_refl _ _ _ (tcv_l _ _ _ _ (tcv_zero _ (cwf G)))). Qed.
Lemma V2_zero G (r : env G) : V2 r tZero tZero (cN U_leaf G) vZ.
Proof.
assert (K : forall D : con, nrel D vZ tZero tZero) by (intros D; split; apply trd_zero).
assert (H : Vd r tZero (cN U_leaf G) vZ) by (split; [constructor|split; [exact (conj eq_refl (K G))|intros D w r' _; exact (conj eq_refl (K D))]]).
exact (V2_N _ _ _ _ _ H H (K G)).
Qed.
Lemma ttm_succ (G : con) m : ttm G tNat m -> trd G tNat m m -> forall v, nrel G v m m -> ttm G tNat (tSucc m).
Proof. intros _ _ v H; exact (tcv_l _ _ _ _ (tcv_succ _ _ _ (nrel_esc _ _ (cwf G) _ _ H))). Qed.
Lemma succ_nrel (G : con) v a b : nrel G v a b -> nrel G (vS v) (tSucc a) (tSucc b).
Proof.
intros H; pose proof (tcv_succ _ _ _ (nrel_esc _ _ (cwf G) _ _ H)) as K; exists a, b; split; [exact (trd_refl _ _ _ (tcv_l _ _ _ _ K))|split; [exact (trd_refl _ _ _ (tcv_r _ _ _ _ K))|exact H]].
Qed.
Lemma V2_succ G (r : env G) t u v : V2 r t u (cN U_leaf G) v -> V2 r (tSucc t) (tSucc u) (cN U_leaf G) (vS v).
Proof.
intros (H&H'&K); assert (B : forall t, Vd r t (cN U_leaf G) v -> Vd r (tSucc t) (cN U_leaf G) (vS v)).
{ intros x [_ [L1 L2]]; split; [constructor|split; [exact (conj eq_refl (succ_nrel _ _ _ _ (proj2 L1)))|]]; intros D w r' Hs; exact (conj eq_refl (succ_nrel _ _ _ _ (proj2 (L2 D w r' Hs)))). }
exact (V2_N _ _ _ _ _ (B _ H) (B _ H') (succ_nrel _ _ _ _ (proj2 K))).
Qed.

Lemma num_Q {Γ G} {r : env G} : VE (Γ ,, tNat @ set) r -> Q (ec (r 0)) (cN U_leaf G).
Proof. intros H; exact (proj1 irr _ _ _ _ _ _ (proj2 (proj2 H)) _ _ (proj1 (VE_tl _ _ _ _ _ H)) (HN Γ _ _ (VE_tl _ _ _ _ _ H))). Qed.
(* the value of the last variable, in a context ending with a natural number *)
Definition gn {Γ G} {r : env G} (H : VE (Γ ,, tNat @ set) r) : num := cst (num_Q H) (ev (r 0)).
Lemma gn_ok Γ G (r : env G) (H : VE (Γ ,, tNat @ set) r) : nrel G (gn H) (et (r 0)) (et (r 0)).
Proof. pose proof (proj2 (proj1 H 0)) as K; exact (proj2 (EQ_T _ _ _ _ _ _ _ _ (cst_EQ _ _ _ _ _ _ _ (num_Q H) K) K)). Qed.

(** * Eliminator *)
Lemma succ_ty P : P[tSucc (tRel 0)]⇑⟨↑⟩ = subst_term (fun n => match n with 0 => tSucc (tRel 1) | S n => tRel (S (S n)) end) P.
Proof. rewrite substRen_term; apply ext_term; intros [|n]; reflexivity. Qed.
(* instances of the eliminator *)
Definition elt {G} (r : env G) P a b n := tNatElim (subst_term (up_term_term (sub r)) P) (inst r a) (inst r b) n.
Definition wkE x P a b n := tNatElim (ren_term (upRen_term_term x) P) (ren_term x a) (ren_term x b) n.
Lemma inst_wkE G (r : env G) x P a b n : inst r (wkE x P a b n) = elt (fun k => r (x k)) P a b (inst r n).
Proof.
refine (f_equal3 (fun p q q' => tNatElim p q q' (inst r n)) _ (inst_x _ _ _ _) (inst_x _ _ _ _)).
rewrite renSubst_term; apply ext_term; intros [|n']; reflexivity.
Qed.
Lemma stp_wkE x P a b : stp (ren_term (upRen_term_term x) P) (ren_term x a) (ren_term x b) =
  tApp (tApp (ren_term (fun n => S (x n)) b) (tRel 0)) (wkE (fun n => S (x n)) P a b (tRel 0)).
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
  TR r t o t1 c -> (Vd (ext o' r) u1 c v -> TR r u o' u1 c) -> V2 (ext o r) t1 u1 c v -> V2 r t u c v.
Proof.
intros Hr Hc Hs R R' HT HT' (H1&H2&H3); pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hs H2 (EQ_refl _ _ _ _ Hc (proj1 (proj2 H2)))) as H2'; specialize (HT' H2').
split; [exact (Vd_red _ _ _ _ _ _ _ _ Hr Hc R HT H1)|split; [exact (Vd_red _ _ _ _ _ _ _ _ Hr Hc R' HT' H2')|]].
exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc (TR_id _ _ _ _ _ _ _ Hr R HT) (TR_id _ _ _ _ _ _ _ Hr R' HT') (e_trans _ _ _ _ Hc Hc H3 (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs Hc H2 H2'))).
Qed.
(* the reduct has the type of the code, in all related environments *)
Lemma STB_reduct G (r : env G) o t1 V (c : bcode G V) v : okenv r -> wf c -> oko o -> STB (ext o r) t1 c v -> forall D (w : D ⊑ G) r' o', sim (rste w r) r' -> orel w o o' ->
  ttm D (ty c D w) (inst (ext o' r') (ren_term (shr o id) t1)).
Proof.
intros Hr Hc Ho [_ H] D w r' o' Hs Hoo; pose proof (H D w _ (REN_ext _ _ w id r r' o o' Hs Hoo)) as K; rewrite inst_x.
pose proof (tcv_r _ _ _ _ (escape _ _ _ (Q_rst _ _ _ _ _ _ w Hc) K)) as K'; rewrite ty_rc in K'; exact K'.
Qed.
Lemma T_rhid G V (c : bcode G V) t v t' v' : T c c t v t' v' -> T (rc hid c) (rc hid c) t v t' v'.
Proof. destruct c; exact (fun H => H). Qed.
Lemma upid P : ren_term (upRen_term_term (fun k => k)) P = P.
Proof. rewrite <- (rinstId'_term P) at 2; apply extRen_term; intros [|n]; reflexivity. Qed.
Lemma wkE_id P a b n : wkE (fun k => k) P a b n = tNatElim P a b n.
Proof. unfold wkE; rewrite upid; f_equal; apply rinstId'_term. Qed.
Section Elim.
(* [s] is the sort of the motive *)
Context {Γ : context} {s : sort} {P P' hz hz' hs hs' : term} (eP : ETy (Γ ,, tNat @ set) s P P').
Context (eZ : ETm Γ s hz hz' P[tZero..]) (eS : ETm Γ s hs hs' (elimSuccHypTy P)).
Notation ΓN := (Γ ,, tNat @ set). Notation ΓP := (Γ ,, tNat @ set ,, P @ s).
Notation cb := (tyc eP).
Lemma HP : LRf ΓN s P cb. Proof. intros G r Hr; exact (proj1 (ty_ok eP _ _ Hr)). Qed.
Lemma HP' : LRf ΓN s P' cb. Proof. intros G r Hr; exact (proj1 (proj2 (ty_ok eP _ _ Hr))). Qed.
Definition sgE {G} {r : env G} (Hr : VE ΓP r) : env G := cons (Ent (tSucc (et (r 1))) (cN U_leaf G) (vS (gn (VE_tl _ _ _ _ _ Hr)))) (fun n => r (S (S n))).
Lemma sgE_ok {G} {r : env G} (Hr : VE ΓP r) : VE ΓN (sgE Hr).
Proof.
pose proof (VE_tl _ _ _ _ _ Hr) as H1; pose proof (VE_tl _ _ _ _ _ H1) as H2.
exact (VE_cons _ _ _ _ _ _ (cN U_leaf G) _ _ H2 (HN _ _ _ H2) (okN _ _ _ _ (succ_nrel _ _ _ _ (gn_ok _ _ _ (VE_tl _ _ _ _ _ Hr))))).
Qed.
Definition c3 : cfam ΓP := fun G r Hr => cb G (sgE Hr) (sgE_ok Hr).
Lemma H3_ P0 : LRf ΓN s P0 cb -> LRf ΓP s P0[tSucc (tRel 0)]⇑⟨↑⟩ c3.
Proof.
intros H0 G r Hr; pose proof (sgE_ok Hr) as Hs; rewrite succ_ty.
refine (proj1 substitution_all _ _ _ _ _ _ (H0 _ _ (sgE_ok Hr)) _ r (proj1 Hs) (proj1 Hr) _).
intros [|n]; [|split; [reflexivity|left; exists (S (S n)); split; [reflexivity|exact (proj1 Hr (S (S n)))]]].
pose proof (num_Q (VE_tl _ _ _ _ _ Hr)) as K.
split; [reflexivity|right]; split; [exact (HS_wf _ _ (cN U_leaf G) I)|].
destruct (VAL_var _ r 1 (proj1 Hr)) as [V1 V2]; pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) (conj V1 V2) (cst_EQ _ _ _ _ _ _ _ (num_Q (VE_tl _ _ _ _ _ Hr)) (proj2 (proj1 Hr 1)))) as W.
refine (proj1 (V2_succ _ _ _ (tRel 1) _ (V2_N _ _ _ _ _ W W (proj2 (proj1 (proj2 W)))))).
Qed.
Definition H3 : LRf ΓP s P[tSucc (tRel 0)]⇑⟨↑⟩ c3 := H3_ P HP.
Definition cpi : cfam ΓN := fun G r Hr => mkCd (pc s (Pi HP c3 P[tSucc (tRel 0)]⇑⟨↑⟩ Hr)).
Lemma Hpi : LRf ΓN s (tProd P P[tSucc (tRel 0)]⇑⟨↑⟩) cpi.
Proof. intros G r Hr; exact (proj2 (Pi_ok HP _ _ H3 _ _ Hr)). Qed.

Definition bN_VE {G} {r : env G} (Hr : VE Γ r) b v (Hb : nrel G v b b) : VE ΓN (bnd caN Hr G hid b v) := bnd_VE (HN Γ) Hr hid (okN _ _ _ _ Hb).
Definition Cn {G} {r : env G} (Hr : VE Γ r) b v Hb := cc (cb G (bnd caN Hr G hid b v) (bN_VE Hr b v Hb)).
Definition Fs {G} {r : env G} (Hr : VE Γ r) := fnv (HN Γ) Hpi Hr (proj1 (tm_ok eS G r Hr)) (pv0 (tmc eS G r Hr)).
Lemma bN_sim G (r : env G) (Hr : VE Γ r) b b' v : nrel G v b b' -> sim (bnd caN Hr G hid b v) (cons (Ent b' (cN U_leaf G) v) r).
Proof. intros H; apply sim_cons; [exact (okN _ _ _ _ H)|intros n; exact (rstE_id _ _ (proj1 Hr n))]. Qed.
(* the code of the motive, for a term in an extended environment *)
Lemma Cn_LR G (r1 : env G) x n b v P0 : (forall G (r : env G) (H : VE ΓN r), LR s G r P0 _ (cc (cb G r H))) ->
  okenv r1 -> forall (Hr : VE Γ (fun k => r1 (x k))) Hb0, NRS r1 n v -> nrel G v b (inst r1 n) -> LR s G r1 (ren_term (upRen_term_term x) P0)[n..] _ (Cn Hr b v Hb0).
Proof.
intros H0 Hr1 Hr Hb0 Hn Hb; set (r := fun k => r1 (x k)) in *.
pose proof (LR_sim _ _ _ _ _ _ _ (bN_sim _ _ Hr _ _ _ Hb) (H0 _ _ (bN_VE Hr _ _ Hb0))) as H.
assert (He : okE (Ent (inst r1 n) (cN U_leaf G) v)) by exact (okN _ _ _ _ (nr _ _ _ _ Hb)).
refine (substitution _ _ _ _ _ _ (cN U_leaf G) v _ _ Hr1 I (vlN _ _ _ _) Hn _).
refine (proj1 renaming _ _ _ _ _ _ H _ hid (upRen_term_term x) _ _ _ (sim_cons _ _ _ _ _ He (proj1 Hr)) (sim_cons _ _ _ _ _ He Hr1) _ _).
- intros [|k]; [exact (rstE_id _ _ He)|exact (rstE_id _ _ (proj1 Hr k))].
- exact (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H)).
Qed.
Lemma Cn_wf G (r : env G) (Hr : VE Γ r) b v Hb : wf (Cn Hr b v Hb).
Proof. exact (LR_wf _ _ _ _ _ _ (HP _ _ (bN_VE Hr _ _ Hb))). Qed.

(** ** Typing of the instances *)
Lemma inst_esh G (r : env G) P0 : inst r (elimSuccHypTy P0) = elimSuccHypTy (upi r P0).
Proof.
unfold elimSuccHypTy; rewrite !succ_ty; unfold inst, upi; cbn; f_equal; f_equal; rewrite !substSubst_term; apply ext_term; intros [|n]; [reflexivity|].
cbn; unfold funcomp; cbn; rewrite !renSubst_term, !renRen_term; symmetry; rewrite (rinstInst'_term _ (sub r n)); now apply ext_term.
Qed.
Lemma Hesh : ETy Γ s (elimSuccHypTy P) (elimSuccHypTy P').
Proof.
refine {| tyc := fun G r Hr => mkCd (pc s (Pi (HN Γ) cpi (tProd P P[tSucc (tRel 0)]⇑⟨↑⟩) Hr)) |}; intros G r Hr.
refine (Pi_cong (HN Γ) (HN Γ) Hpi _ _ _ _ _ Hr).
- intros X x Hx; exact (proj1 (proj2 (Pi_cong HP HP' H3 (H3_ P' HP') (fun Y y Hy => proj2 (proj2 (ty_ok eP _ _ Hy))) (fun Y y Hy => LR2_Tcv _ _ _ _ _ _ _ _ (proj1 Hy) (H3 _ _ Hy) (H3_ P' HP' _ _ Hy)) _ _ Hx))).
- intros X x _; exact (Tcv_tm _ _ _ _ (tcv_nat _ (cwf X))).
- intros X x Hx; exact (proj2 (proj2 (Pi_cong HP HP' H3 (H3_ P' HP') (fun Y y Hy => proj2 (proj2 (ty_ok eP _ _ Hy))) (fun Y y Hy => LR2_Tcv _ _ _ _ _ _ _ _ (proj1 Hy) (H3 _ _ Hy) (H3_ P' HP' _ _ Hy)) _ _ Hx))).
Defined.
(* the type of an instance is that of its code *)
Lemma Cn_TS P0 (H0 : LRf ΓN s P0 cb) G (r : env G) (Hr : VE Γ r) b v Hb D (w : D ⊑ G) r' b' : sim (rste w r) r' -> nrel D v (Rh w b) b' -> Tcv D (upi r' P0)[b'..] (ty (Cn Hr b v Hb) D w).
Proof.
intros Hs Hn; pose proof (LR_TS _ _ _ _ _ _ (H0 _ _ (bN_VE Hr b v Hb)) (proj1 (bN_VE Hr b v Hb)) D w (cons (Ent b' (cN U_leaf D) v) r')) as K; rewrite inst_cons in K; apply K.
exact (sim_rcons _ _ w (Ent b (cN U_leaf G) v) (Ent b' (cN U_leaf D) v) _ _ (okN _ _ _ _ Hn) (sim_rhid _ _ w _ _ (proj1 Hr) Hs)).
Qed.
Lemma mot_cv P0 P1 (H0 : LRf ΓN s P0 cb) (H1 : LRf ΓN s P1 cb) G (r r' : env G) b b' v : VE Γ r -> sim r r' -> nrel G v b b' -> Tcv G (upi r P0)[b..] (upi r' P1)[b'..].
Proof.
intros Hr Hs Hn; pose proof (nl _ _ _ _ Hn) as Hb; pose proof (sim_rst _ _ hid _ _ (proj1 Hr)) as _.
refine (Tcv_trans _ _ _ _ (Cn_TS P0 H0 _ r Hr b v Hb _ hid r b (fun n => rstE_id _ _ (proj1 Hr n)) _) (Tcv_sym _ _ _ (Cn_TS P1 H1 _ r Hr b v Hb _ hid r' b' (fun n => eqE_trans _ _ _ _ (rstE_id _ _ (proj1 Hr n)) (Hs n)) _))); rewrite Rh_id; assumption.
Qed.
Lemma mot_ty G (r r' : env G) : VE Γ r -> sim r r' -> Tcv (ct G ,, tNat @ set) (upi r P) (upi r' P').
Proof. intros Hr Hs; exact (under_ty _ _ _ _ _ _ _ (HN Γ) eP _ _ _ _ Hr Hs (Tcv_tm _ _ _ _ (tcv_nat _ (cwf G)))). Qed.
Lemma esh_cv G (r r' : env G) : VE Γ r -> sim r r' -> Tcv G (elimSuccHypTy (upi r P)) (elimSuccHypTy (upi r' P')).
Proof. intros Hr Hs; rewrite <- !inst_esh; exact (ty_tcv _ _ _ _ Hesh _ _ _ Hr Hs). Qed.
(* both sides of the hypotheses are well-typed *)
Definition wtE P0 z0 s0 : Prop := LRf ΓN s P0 cb /\ forall G (r : env G), VE Γ r ->
  Tcv (ct G ,, tNat @ set) (upi r P0) (upi r P0) /\ ttm G (upi r P0)[tZero..] (inst r z0) /\ ttm G (elimSuccHypTy (upi r P0)) (inst r s0).
Lemma nrel0 (G : con) : nrel G vZ tZero tZero. Proof. split; apply trd_zero. Qed.
Lemma wt_l : wtE P hz hs.
Proof.
split; [exact HP|]; intros G r Hr; pose proof (tm_tcv _ _ _ _ _ eZ _ _ _ Hr (proj1 Hr)) as Z; pose proof (tm_tcv _ _ _ _ _ eS _ _ _ Hr (proj1 Hr)) as Y; rewrite inst_one in Z; rewrite inst_esh in Y.
exact (conj (Tcv_l _ _ _ (mot_ty _ _ _ Hr (proj1 Hr))) (conj (tcv_l _ _ _ _ Z) (tcv_l _ _ _ _ Y))).
Qed.
Lemma wt_r : wtE P' hz' hs'.
Proof.
split; [exact HP'|]; intros G r Hr; pose proof (tm_tcv _ _ _ _ _ eZ _ _ _ Hr (proj1 Hr)) as Z; pose proof (tm_tcv _ _ _ _ _ eS _ _ _ Hr (proj1 Hr)) as Y; rewrite inst_one in Z; rewrite inst_esh in Y.
split; [exact (Tcv_r _ _ _ (mot_ty _ _ _ Hr (proj1 Hr)))|split].
- exact (ttm_conv _ _ _ _ (tcv_r _ _ _ _ Z) (mot_cv _ _ HP HP' _ _ _ _ _ _ Hr (proj1 Hr) (nrel0 G))).
- exact (ttm_conv _ _ _ _ (tcv_r _ _ _ _ Y) (esh_cv _ _ _ Hr (proj1 Hr))).
Qed.
Lemma elt_trd P0 z0 s0 : wtE P0 z0 s0 -> forall G (r : env G) n n' v, VE Γ r -> trd G tNat n n' -> nrel G v n n' -> trd G (upi r P0)[n..] (elt r P0 z0 s0 n) (elt r P0 z0 s0 n').
Proof. intros [H0 W] G r n n' v Hr R Hn; destruct (W _ _ Hr) as (K1&K2&K3); exact (trd_natElim _ _ _ _ _ _ K1 K2 K3 R (mot_cv _ _ H0 H0 _ _ _ _ _ _ Hr (proj1 Hr) Hn)). Qed.
Lemma nrel_l (G : con) v n n' : trd G tNat n n' -> nrel G v n' n' -> nrel G v n n'.
Proof. intros R H; exact (nrel_exp _ _ _ _ _ _ R (trd_refl _ _ _ (trd_r _ _ _ _ R)) H). Qed.

(* neutral scrutinee *)
Lemma elt_N0 G (r r' : env G) n n' : VE Γ r -> sim r r' -> N0r G tNat n n' -> N0r G (upi r P)[n..] (elt r P hz hs n) (elt r' P' hz' hs' n').
Proof.
intros Hr Hs N; pose proof (VE_sim _ _ _ _ Hr Hs) as Hr'; pose proof (mot_cv _ _ HP HP' _ _ _ _ _ vN Hr Hs N) as E1; destruct N as [m m' R R' K].
assert (Km : nrel G vN m m) by exact (N0_ne _ _ _ _ (ncv_trans _ _ _ _ _ K (ncv_sym _ _ _ _ K))); assert (Km' : nrel G vN m' m') by exact (N0_ne _ _ _ _ (ncv_trans _ _ _ _ _ (ncv_sym _ _ _ _ K) K)).
exists (elt r P hz hs m) (elt r' P' hz' hs' m'); [exact (elt_trd _ _ _ wt_l _ _ _ _ vN Hr R (nrel_l _ _ _ _ R Km))|exact (trd_conv _ _ _ _ _ (elt_trd _ _ _ wt_r _ _ _ _ vN Hr' R' (nrel_l _ _ _ _ R' Km')) (Tcv_sym _ _ _ E1))|].
pose proof (tm_tcv _ _ _ _ _ eZ _ _ _ Hr Hs) as Kz; pose proof (tm_tcv _ _ _ _ _ eS _ _ _ Hr Hs) as Ks; rewrite inst_one in Kz; rewrite inst_esh in Ks.
refine (ncv_conv _ _ _ _ _ (ncv_natElim _ _ _ _ _ _ _ _ _ (mot_ty _ _ _ Hr Hs) (mot_cv _ _ HP HP' _ _ _ _ _ _ Hr Hs (nrel0 G)) (esh_cv _ _ _ Hr Hs) Kz Ks K (mot_cv _ _ HP HP' _ _ _ _ _ vN Hr Hs (N0_ne _ _ _ _ K))) _).
exact (Tcv_sym _ _ _ (mot_cv _ _ HP HP _ _ _ _ _ vN Hr (proj1 Hr) (nrel_l _ _ _ _ R Km))).
Qed.
Lemma elt_l G (r r' : env G) n n' : VE Γ r -> sim r r' -> N0r G tNat n n' -> N0r G (upi r P)[n..] (elt r P hz hs n) (elt r' P hz hs n').
Proof.
intros Hr Hs N; pose proof (VE_sim _ _ _ _ Hr Hs) as Hr'; refine (N0_trans _ _ _ _ _ (elt_N0 _ _ _ _ _ Hr Hs N) (N0_sym _ _ _ _ (N0_conv _ _ _ _ _ (elt_N0 _ _ _ _ _ Hr' (proj1 Hr') (nr _ vN _ _ N)) _))).
exact (Tcv_sym _ _ _ (mot_cv _ _ HP HP _ _ _ _ _ vN Hr Hs N)).
Qed.
Lemma elt_r G (r r' : env G) n n' : VE Γ r -> sim r r' -> N0r G tNat n n' -> N0r G (upi r P)[n..] (elt r P' hz' hs' n) (elt r' P' hz' hs' n').
Proof. intros Hr Hs N; exact (N0_trans _ _ _ _ _ (N0_sym _ _ _ _ (elt_N0 _ _ _ _ _ Hr (proj1 Hr) (nl _ vN _ _ N))) (elt_N0 _ _ _ _ _ Hr Hs N)). Qed.
Lemma N0_NRS G (r : env G) n D (w : D ⊑ G) r' : NRS r n vN -> sim (rste w r) r' -> N0r D tNat (inst (rste w r) n) (inst r' n).
Proof. intros H Hs; rewrite inst_rst; exact (proj2 (proj2 H D w r' Hs)). Qed.
Lemma wkE_NS G (r1 : env G) x n b (Hr : VE Γ (fun k => r1 (x k))) Hb : okenv r1 -> NRS r1 n vN -> nrel G vN b (inst r1 n) -> NS r1 (wkE x P hz hs n) (Cn Hr b vN Hb) /\ NS r1 (wkE x P' hz' hs' n) (Cn Hr b vN Hb).
Proof.
intros Hr1 Hn Hbn; split; intros D w r' Hs; rewrite <- inst_rst, !inst_wkE; pose proof (VE_rst _ _ _ _ w Hr) as Hw; pose proof (N0_NRS _ _ _ _ w _ Hn Hs) as N;
  assert (Hs' : sim (rste w (fun k => r1 (x k))) (fun k => r' (x k))) by (intros k; exact (Hs (x k)));
  pose proof (Cn_TS P HP _ _ Hr b vN Hb _ w (rste w (fun k => r1 (x k))) (inst (rste w r1) n) (proj1 Hw) ltac:(rewrite inst_rst; exact (nrel_mono _ _ _ w _ _ Hbn))) as E.
- exact (N0_conv _ _ _ _ _ (elt_l _ _ _ _ _ Hw Hs' N) E).
- exact (N0_conv _ _ _ _ _ (elt_r _ _ _ _ _ Hw Hs' N) E).
Qed.

(** ** Correct values *)
(* [x] is a value of the eliminator at the numeral [v], of which [b] is a representative.
   The step at a successor applies functions to the recursive value, hence needs it to be valid: values are built together with this property. *)
Definition KK {G} {r : env G} (Hr : VE Γ r) b v Hb (x : cV (cb G (bnd caN Hr G hid b v) (bN_VE Hr b v Hb)) G hid) : Prop :=
  forall (r1 : env G) y n n', okenv r1 -> (fun k => r1 (y k)) = r -> NRS r1 n v -> NRS r1 n' v -> nrel G v (inst r1 n) (inst r1 n') -> nrel G v b (inst r1 n) ->
  V2 r1 (wkE y P hz hs n) (wkE y P' hz' hs' n') (Cn Hr b v Hb) x.
Lemma KK_T G (r : env G) (Hr : VE Γ r) b v Hb x : KK Hr b v Hb x -> T (Cn Hr b v Hb) (Cn Hr b v Hb) (elt r P hz hs b) x (elt r P hz hs b) x.
Proof.
intros H; pose (r5 := cons (numE (G := G) (b, v)) r); assert (Hr5 : okenv r5) by (apply sim_cons; [exact (okN _ _ _ _ Hb)|exact (proj1 Hr)]).
assert (N0 : NRS r5 (tRel 0) v) by exact (STB_var _ r5 0 Hr5).
pose proof (proj1 (proj2 (proj1 (H r5 S (tRel 0) (tRel 0) Hr5 eq_refl N0 N0 Hb Hb)))) as K; rewrite (inst_wkE _ r5) in K; exact K.
Qed.
Lemma rec_ok G (r : env G) (Hr : VE Γ r) b v Hb x : KK Hr b v Hb x -> okE (Ex (elt r P hz hs b) (cb G (bnd caN Hr G hid b v) (bN_VE Hr b v Hb)) hid x).
Proof. intros H; exact (conj (Q_rst _ _ _ _ _ _ hid (Cn_wf _ _ Hr b v Hb)) (T_rhid _ _ _ _ _ _ _ (KK_T _ _ _ _ _ _ _ H))). Qed.
Lemma step_Q G (r : env G) (Hr : VE Γ r) b v0 Hb Hp b2 x k2 :
  Q (cc (c3 G (bnd cb (bN_VE Hr (prd b) v0 Hp) G hid b2 x) (bnd_VE HP (bN_VE Hr (prd b) v0 Hp) hid k2))) (Cn Hr b (vS v0) Hb).
Proof.
set (V3 := bnd_VE HP (bN_VE Hr (prd b) v0 Hp) hid k2).
refine (irr_sim _ _ _ _ _ _ _ _ _ _ (HP _ _ (sgE_ok V3)) (HP _ _ (bN_VE Hr _ _ Hb))).
apply sim_cons; [|intros k; exact (rstE_id _ _ (sim_rst _ _ hid _ _ (proj1 Hr) k))].
assert (E0 : nrel G (vS v0) (tSucc (Rh (@hid _ G) (prd b))) b).
{ rewrite Rh_id; pose proof Hb as (n&n'&_&R'&_); pose proof (trd_red _ _ _ _ R') as [R]; pose proof (prd_ok _ _ _ _ _ Hb R) as Hn.
  exact (nrel_trans _ _ _ _ _ (succ_nrel _ _ _ _ Hn) (nrel_exp _ _ _ _ _ _ (trd_refl _ _ _ (trd_r _ _ _ _ R')) R' (succ_nrel _ _ _ _ (nr _ _ _ _ Hn)))). }
exact (okN G _ (vS v0) _ E0).
Qed.
Definition stepv {G} {r : env G} (Hr : VE Γ r) b v0 (Hb : nrel G (vS v0) b b) x (H : KK Hr (prd b) v0 (prd_nrel _ _ _ Hb) x) : cV (cb G (bnd caN Hr G hid b (vS v0)) (bN_VE Hr b (vS v0) Hb)) G hid :=
  let Hp := prd_nrel _ _ _ Hb in
  cst (step_Q _ _ Hr b v0 Hb Hp _ x (rec_ok _ _ _ _ _ _ _ H))
    (pout s (Pi HP c3 P[tSucc (tRel 0)]⇑⟨↑⟩ (bN_VE Hr (prd b) v0 Hp)) (Fs Hr G hid (prd b) v0 (okN _ _ _ _ Hp)) G hid (elt r P hz hs (prd b)) x (rec_ok _ _ _ _ _ _ _ H)).

Lemma elim_step G (r : env G) (Hr : VE Γ r) b v0 Hb x (IH : KK Hr (prd b) v0 (prd_nrel _ _ _ Hb) x) : forall (r1 : env G) y m, okenv r1 -> (fun k => r1 (y k)) = r -> nrel G (vS v0) b (tSucc m) ->
  V2 (cons (numE (m, v0)) r1) (stp (ren_term (upRen_term_term y) P) (ren_term y hz) (ren_term y hs)) (stp (ren_term (upRen_term_term y) P') (ren_term y hz') (ren_term y hs'))
    (Cn Hr b (vS v0) Hb) (stepv Hr b v0 Hb x IH).
Proof.
intros r1 y m Hr1 e Hbm; pose proof (prd_ok _ _ _ _ m Hbm ltac:(reflexivity)) as Hpm; unfold stepv; cbv zeta; set (Hp := prd_nrel _ _ _ Hb) in *.
rewrite !stp_wkE; set (r2 := cons (numE (m, v0)) r1); set (x2 := fun n => S (y n)).
assert (Hr2 : okenv r2) by (apply sim_cons; [exact (okN _ _ _ _ (nr _ _ _ _ Hpm))|exact Hr1]).
assert (e2 : (fun k => r2 (x2 k)) = r) by exact e.
pose proof (tm_ok eS _ _ Hr) as [_ S2].
pose proof (fn_V2 (HN Γ) Hpi Hr _ _ _ _ _ (proj1 (tm_ok eS _ _ Hr)) S2) as F; pose proof (proj1 (Pi_ok (HN Γ) _ _ Hpi _ _ Hr)) as Hc.
assert (F2 : V2 r2 (ren_term x2 hs) (ren_term x2 hs') (Pi (HN Γ) cpi (tProd P P[tSucc (tRel 0)]⇑⟨↑⟩) Hr) (Fs Hr)) by (apply V2_wk; [exact Hr2|exact (S_Q _ _ _ _ _ _ Hc)|rewrite e2; exact F]).
assert (N0 : V2 r2 (tRel 0) (tRel 0) (cN U_leaf G) v0) by (destruct (VAL_var _ r2 0 Hr2) as [V1 V2]; exact (V2_N _ _ _ _ _ (conj V1 V2) (conj V1 V2) (nr _ _ _ _ Hpm))).
pose proof (app_V2 G r2 _ _ (tRel 0) (tRel 0) _ G hid _ (cc (caN G r Hr)) _ _ (fun D w b v (k : KX b (caN G r Hr) w v) => cc (cpi D (bnd caN Hr D w b v) (bnd_VE (HN Γ) Hr w k))) (Fs Hr) v0 (prd b)
  Hr2 Hc F2 N0 (conj eq_refl Hpm) (okN _ _ _ _ Hp)) as A1.
pose proof (IH r2 x2 (tRel 0) (tRel 0) Hr2 e2 (proj2 (proj1 N0)) (proj2 (proj1 N0)) (nr _ _ _ _ Hpm) Hpm) as X.
set (V' := bN_VE Hr (prd b) v0 Hp) in *; pose proof (Cn_wf _ _ Hr _ _ Hp) as Hc1.
assert (B : T (Cn Hr (prd b) v0 Hp) (Cn Hr (prd b) v0 Hp) (elt r P hz hs (prd b)) x (inst r2 (wkE x2 P hz hs (tRel 0))) x).
{ pose (r5 := cons (numE (G := G) (prd b, v0)) r1); assert (Hs : sim r2 r5) by (apply sim_cons; [exact (okN _ _ _ _ (nrel_sym _ _ _ _ Hpm))|exact Hr1]).
  pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hs (proj1 X) (EQ_refl _ _ _ _ Hc1 (proj1 (proj2 (proj1 X))))) as X5.
  pose proof (Vd_rel _ _ _ _ _ _ _ _ _ _ (sim_sym _ _ _ Hs) Hc1 X5 (proj1 X)) as K; rewrite (inst_wkE _ r5) in K; change (fun k => r5 (x2 k)) with (fun k => r1 (y k)) in K; rewrite e in K; exact K. }
pose proof (proj1 (Pi_ok HP _ _ H3 _ _ V')) as Hc2.
pose proof (out_V2 (Pi HP c3 P[tSucc (tRel 0)]⇑⟨↑⟩ V') s (S_Q _ _ _ _ _ _ Hc2) (Pi_plo HP _ _ H3 _ _ V') r2 _ _ _ A1) as A1'.
pose proof (app_V2 G r2 _ _ _ _ _ G hid _ (Cn Hr (prd b) v0 Hp) _ _ (fun D w b v (k : KX b (cb G _ V') w v) => cc (c3 D (bnd cb V' D w b v) (bnd_VE HP V' w k)))
  (pout s (Pi HP c3 P[tSucc (tRel 0)]⇑⟨↑⟩ V') (Fs Hr G hid (prd b) v0 (okN _ _ _ _ Hp))) x (elt r P hz hs (prd b)) Hr2 Hc2 A1' (V2_rhid _ _ _ _ _ _ _ Hr2 Hc1 X) (T_rhid _ _ _ _ _ _ _ B) (rec_ok _ _ _ _ _ _ _ IH)) as A2.
exact (V2_cst _ _ _ _ _ _ _ _ _ (step_Q _ _ Hr b v0 Hb Hp _ x (rec_ok _ _ _ _ _ _ _ IH)) Hr2 A2).
Qed.
(* the two rules, in related environments *)
Lemma wk_env G (r1 : env G) y (Hr : VE Γ (fun k => r1 (y k))) D (w : D ⊑ G) (r' : env D) : sim (rste w r1) r' -> sim (rste w (fun k => r1 (y k))) (fun k => r' (y k)) /\ VE Γ (fun k => r' (y k)).
Proof. intros Hs; assert (H : sim (rste w (fun k => r1 (y k))) (fun k => r' (y k))) by (intros k; exact (Hs (y k))); split; [exact H|exact (VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) H)]. Qed.
Lemma TR_Z P0 z0 s0 (W : wtE P0 z0 s0) G (r1 : env G) y n b (Hr : VE Γ (fun k => r1 (y k))) Hb : okenv r1 -> NRS r1 n vZ -> nrel G vZ b (inst r1 n) ->
  TR r1 (wkE y P0 z0 s0 n) None (ren_term y z0) (Cn Hr b vZ Hb).
Proof.
intros Hr1 Hn Hbn; apply TR_none; intros D w r' Hs; rewrite inst_wkE, inst_x; destruct (wk_env _ _ _ Hr _ w _ Hs) as [Hs' Hr'].
pose proof (proj2 (proj2 Hn D w r' Hs)) as [N1 N2]; pose proof (nrel_trans _ vZ _ _ _ (nrel_wk _ _ _ vZ (cwf D) _ _ Hbn : nrel D vZ (Rh w b) (Rh w (inst r1 n))) (conj N1 N2)) as Hbn'.
refine (trd_conv _ _ _ _ _ _ (Cn_TS P0 (proj1 W) _ _ Hr b vZ Hb _ w _ _ Hs' Hbn')).
destruct (proj2 W _ _ Hr') as (K1&K2&K3).
refine (trd_trans _ _ _ _ _ (elt_trd _ _ _ W _ _ _ _ vZ Hr' N2 (conj N2 (trd_zero D))) _).
exact (trd_conv _ _ _ _ _ (trd_natElimZ _ _ _ _ K1 K2 K3) (Tcv_sym _ _ _ (mot_cv _ _ (proj1 W) (proj1 W) _ _ _ _ _ vZ Hr' (proj1 Hr') (conj N2 (trd_zero D))))).
Qed.
Lemma TR_S P0 z0 s0 (W : wtE P0 z0 s0) G (r1 : env G) y n m b v0 (Hr : VE Γ (fun k => r1 (y k))) Hb v : okenv r1 -> NRS r1 n (vS v0) -> nrel G (vS v0) b (inst r1 n) -> okE (numE (G := G) (m, v0)) ->
  STB (cons (numE (m, v0)) r1) (stp (ren_term (upRen_term_term y) P0) (ren_term y z0) (ren_term y s0)) (Cn Hr b (vS v0) Hb) v ->
  TR r1 (wkE y P0 z0 s0 n) (Some (numE (m, v0))) (stp (ren_term (upRen_term_term y) P0) (ren_term y z0) (ren_term y s0)) (Cn Hr b (vS v0) Hb).
Proof.
intros Hr1 Hn Hbn Hm HB D w r' o' Hs Ho Hred.
pose proof (STB_reduct _ r1 (Some (numE (m, v0))) _ _ _ _ Hr1 (Cn_wf _ _ Hr b (vS v0) Hb) Hm HB D w r' o' Hs Ho) as Ht.
destruct (wk_env _ _ _ Hr _ w _ Hs) as [Hs' Hr'].
pose proof (proj2 (proj2 Hn D w r' Hs)) as N; pose proof (nrel_trans _ (vS v0) _ _ _ (nrel_wk _ _ _ (vS v0) (cwf D) _ _ Hbn : nrel D (vS v0) (Rh w b) (Rh w (inst r1 n))) N) as Hbn'.
unfold wkE in Hred; remember (ren_term (shr (Some (numE (m, v0))) id) (stp (ren_term (upRen_term_term y) P0) (ren_term y z0) (ren_term y s0))) as t1 eqn:e1; inversion Hred; subst o'; [exfalso; inversion Ho|].
match goal with H : inhabited _ |- _ => destruct H as [Rm] end.
match goal with H : Some (numE (?mm, ?vv)) = _ |- _ => idtac | _ => idtac end.
inversion Ho as [|e2 e3 He3]; subst; clear Hred.
match goal with H : stp _ _ _ = _ |- _ => rewrite <- H in Ht; clear H end.
destruct He3 as [_ [ev Hm0]]; cbn in ev, Hm0; subst v1; destruct (nrel_Str _ _ _ _ _ Hbn' Rm) as [R Hm1].
rewrite inst_wkE; rewrite stp_wkE in *; set (r2 := fun k => r' (y k)) in *.
assert (e2 : inst (ext (Some (numE (m0, v0))) r') (tApp (tApp (ren_term (fun n => S (y n)) s0) (tRel 0)) (wkE (fun n => S (y n)) P0 z0 s0 (tRel 0))) = tApp (tApp (inst r2 s0) m0) (elt r2 P0 z0 s0 m0)).
{ exact (f_equal2 tApp (f_equal (fun z => tApp z m0) (inst_x _ _ _ _)) (inst_wkE _ (cons (numE (m0, v0)) r') _ _ _ _ (tRel 0))). }
rewrite e2 in Ht |- *; pose proof (Cn_TS P0 (proj1 W) _ _ Hr b (vS v0) Hb _ w r2 _ Hs' (nrel_trans _ (vS v0) _ _ _ Hbn' (nrel_exp _ (vS v0) _ _ _ _ R (trd_refl _ _ _ (trd_r _ _ _ _ R)) (succ_nrel _ _ _ _ Hm1)))) as E2.
destruct (proj2 W _ _ Hr') as (K1&K2&K3); pose proof (Cn_TS P0 (proj1 W) _ _ Hr b (vS v0) Hb _ w r2 _ Hs' Hbn') as E1.
refine (trd_trans _ _ _ _ _ (trd_conv _ _ _ _ _ (elt_trd _ _ _ W _ _ _ _ (vS v0) Hr' R (nrel_l _ _ _ _ R (succ_nrel _ _ _ _ Hm1))) E1) _).
exact (trd_conv _ _ _ _ _ (trd_natElimS _ _ _ _ _ K1 K2 K3 (nrel_ttm _ _ _ _ Hm1) (ttm_conv _ _ _ _ Ht (Tcv_sym _ _ _ E2))) E2).
Qed.
Lemma KK_succ G (r : env G) (Hr : VE Γ r) b v0 Hb x (IH : KK Hr (prd b) v0 (prd_nrel _ _ _ Hb) x) : KK Hr b (vS v0) Hb (stepv Hr b v0 Hb x IH).
Proof.
intros r1 y n n' Hr1 e Hn Hn' Hnn Hbn; pose proof (Cn_wf _ _ Hr _ _ Hb) as Hc.
assert (Hbn' : nrel G (vS v0) b (inst r1 n')) by exact (nrel_trans _ _ _ _ _ Hbn Hnn).
pose proof Hnn as (m&m'&Tm&Tm'&Hm); pose proof (trd_red _ _ _ _ Tm) as [Rm]; pose proof (trd_red _ _ _ _ Tm') as [Rm'].
assert (Hb' : nrel G (vS v0) b (tSucc m)) by exact (nrel_trans _ _ _ _ _ Hbn (nrel_exp _ _ _ _ _ _ Tm (trd_refl _ _ _ (trd_r _ _ _ _ Tm)) (succ_nrel _ _ _ _ (nl _ _ _ _ Hm)))).
pose proof (elim_step _ _ Hr _ _ Hb _ IH _ _ _ Hr1 e Hb') as K; subst r.
refine (V2_red2 _ _ _ _ (Some (numE (m, v0))) (Some (numE (m', v0))) _ _ _ _ _ Hr1 Hc _ (rS _ _ _ _ _ _ _ Hn (inhabits Rm)) (rS _ _ _ _ _ _ _ Hn' (inhabits Rm')) _ _ K).
- apply sim_cons; [exact (okN _ _ _ _ Hm)|exact Hr1].
- exact (TR_S _ _ _ wt_l _ _ _ _ _ _ _ Hr Hb _ Hr1 Hn Hbn (okN _ _ _ _ (nl _ _ _ _ Hm)) (proj2 (proj1 K))).
- intros K'; exact (TR_S _ _ _ wt_r _ _ _ _ _ _ _ Hr Hb _ Hr1 Hn' Hbn' (okN _ _ _ _ (nr _ _ _ _ Hm)) (proj2 K')).
Qed.
Lemma Cz_Q G (r : env G) (Hr : VE Γ r) b (Hb : nrel G vZ b b) : Q (pc0 (tmc eZ G r Hr)) (Cn Hr b vZ Hb).
Proof.
assert (Hb' : nrel G vZ b tZero) by (split; [exact (proj1 Hb)|exact (trd_zero G)]).
pose proof (Cn_LR _ r (fun k => k) tZero b vZ P HP (proj1 Hr) Hr Hb (proj2 (proj1 (V2_zero _ r))) Hb') as H; rewrite upid in H.
exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok eZ _ _ Hr)) _ _ (proj1 Hr) H).
Qed.
Lemma KK_zero G (r : env G) (Hr : VE Γ r) b Hb : KK Hr b vZ Hb (cst (Cz_Q _ _ Hr b Hb) (pv0 (tmc eZ G r Hr))).
Proof.
intros r1 y n n' Hr1 e Hn Hn' Hnn Hbn; pose proof (Cn_wf _ _ Hr _ _ Hb) as Hc.
assert (K : V2 r1 (ren_term y hz) (ren_term y hz') (Cn Hr b vZ Hb) (cst (Cz_Q _ _ Hr b Hb) (pv0 (tmc eZ G r Hr)))).
{ pose proof (tm_ok eZ _ _ Hr) as [Z1 Z2]; refine (V2_cst _ _ _ _ _ _ _ _ _ (Cz_Q _ _ Hr b Hb) Hr1 _); apply V2_wk; [exact Hr1|exact (LR_wf _ _ _ _ _ _ Z1)|rewrite e; exact Z2]. }
subst r; refine (V2_red2 _ _ _ _ None None _ _ _ _ _ Hr1 Hc Hr1 (rZ _ _ _ _ _ Hn) (rZ _ _ _ _ _ Hn') _ (fun _ => _) K).
- exact (TR_Z _ _ _ wt_l _ _ _ _ _ Hr Hb Hr1 Hn Hbn).
- exact (TR_Z _ _ _ wt_r _ _ _ _ _ Hr Hb Hr1 Hn' (nrel_trans _ vZ _ _ _ Hbn Hnn)).
Qed.
Lemma KK_neu G (r : env G) (Hr : VE Γ r) b Hb : KK Hr b vN Hb (dvt (Cn Hr b vN Hb) (elt r P hz hs b)).
Proof.
intros r1 y n n' Hr1 e Hn Hn' Hnn Hbn; subst r; pose proof (Cn_wf _ _ Hr _ _ Hb) as Hc.
assert (Hb' : nrel G vN b (inst r1 n')) by exact (nrel_trans _ vN _ _ _ Hbn Hnn).
pose proof (proj1 (wkE_NS _ _ _ _ _ Hr Hb Hr1 Hn Hbn)) as C1; pose proof (proj2 (wkE_NS _ _ _ _ _ Hr Hb Hr1 Hn' Hb')) as C2.
pose proof (Cn_TS P HP _ _ Hr b vN Hb _ hid _ b (fun k => rstE_id _ _ (proj1 Hr k)) ltac:(rewrite Rh_id; exact Hb)) as E0.
assert (E1 : N0r G (ty (Cn Hr b vN Hb) G hid) (inst r1 (wkE y P hz hs n)) (elt (fun k => r1 (y k)) P hz hs b)).
{ rewrite inst_wkE; exact (N0_sym _ _ _ _ (N0_conv _ _ _ _ _ (elt_l _ _ _ _ _ Hr (proj1 Hr) Hbn) E0)). }
assert (E2 : N0r G (ty (Cn Hr b vN Hb) G hid) (inst r1 (wkE y P' hz' hs' n')) (elt (fun k => r1 (y k)) P hz hs b)).
{ rewrite inst_wkE; exact (N0_sym _ _ _ _ (N0_conv _ _ _ _ _ (elt_N0 _ _ _ _ _ Hr (proj1 Hr) Hb') E0)). }
split; [|split; [|exact (T_neu _ _ _ _ _ _ Hc E1 E2)]].
- exact (Vd_neu _ _ _ _ _ _ Hr1 Hc C1 (fun v => neStk s _ _ _ _ _ _ _ _ _ _ _ Hn (Cn_LR _ _ _ _ _ _ _ HP Hr1 Hr Hb Hn Hbn) C1) E1).
- exact (Vd_neu _ _ _ _ _ _ Hr1 Hc C2 (fun v => neStk s _ _ _ _ _ _ _ _ _ _ _ Hn' (Cn_LR _ _ _ _ _ _ _ HP' Hr1 Hr Hb Hn' Hb') C2) E2).
Qed.

(* the value, by recursion on the numeral *)
Fixpoint natS {G} {r : env G} (Hr : VE Γ r) (v : num) {struct v} : forall b (Hb : nrel G v b b), { x | KK Hr b v Hb x } :=
match v return forall b (Hb : nrel G v b b), { x | KK Hr b v Hb x } with
| vZ => fun b Hb => exist _ _ (KK_zero _ _ Hr b Hb)
| vN => fun b Hb => exist _ _ (KK_neu _ _ Hr b Hb)
| vS v0 => fun b Hb => let p := natS Hr v0 (prd b) (prd_nrel _ _ _ Hb) in exist _ _ (KK_succ _ _ Hr b v0 Hb (proj1_sig p) (proj2_sig p))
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
Lemma nv_ok n n' (e : ETm Γ set n n' tNat) G (r : env G) (Hr : VE Γ r) : nrel G (nv e G r Hr) (inst r n) (inst r n).
Proof. exact (proj2 (proj1 (proj2 (proj1 (nv_V2 _ _ e _ _ Hr))))). Qed.
Definition elim_tm n n' (e : ETm Γ set n n' tNat) : ETm Γ s (tNatElim P hz hs n) (tNatElim P' hz' hs' n') P[n..].
Proof.
refine {| tmc := fun G r Hr => mkPt (Cn Hr (inst r n) (nv e G r Hr) (nv_ok _ _ e G r Hr)) (natv Hr (inst r n) (nv e G r Hr) (nv_ok _ _ e G r Hr)) |}.
intros G r Hr; destruct (nv_V2 _ _ e _ _ Hr) as (H1&H2&H3'); destruct H3' as [_ H4]; split.
- pose proof (Cn_LR _ r (fun k => k) n (inst r n) _ P HP (proj1 Hr) Hr (nv_ok _ _ e _ _ Hr) (proj2 H1) (nl _ _ _ _ H4)) as H; rewrite upid in H; exact H.
- pose proof (elim_all G r Hr _ _ (nv_ok _ _ e _ _ Hr) r (fun k => k) n n' (proj1 Hr) eq_refl (proj2 H1) (proj2 H2) H4 (nl _ _ _ _ H4)) as H; rewrite !wkE_id in H; exact H.
Defined.
Definition elim_zero : ETm Γ s (tNatElim P hz hs tZero) hz P[tZero..].
Proof.
refine {| tmc := tmc eZ |}.
intros G r Hr; destruct (tm_ok eZ _ _ Hr) as [H1 (H2&_&_)]; split; [exact H1|].
refine (V2_red _ _ _ _ _ _ _ (proj1 Hr) (LR_wf _ _ _ _ _ _ H1) (rZ _ _ _ _ _ (proj2 (proj1 (V2_zero _ r)))) _ H2).
apply TR_none; intros D w r' Hs; pose proof (VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) Hs) as Hr'; destruct (proj2 wt_l _ _ Hr') as (K1&K2&K3).
pose proof (LR_TS _ _ _ _ _ _ H1 (proj1 Hr) D w r' Hs) as K; rewrite inst_one in K; exact (trd_conv _ _ _ _ _ (trd_natElimZ _ _ _ _ K1 K2 K3) K).
Defined.
Definition elim_succ n n' (e : ETm Γ set n n' tNat) : ETm Γ s (tNatElim P hz hs (tSucc n)) (tApp (tApp hs n) (tNatElim P hz hs n)) P[(tSucc n)..].
Proof.
refine {| tmc := fun G r Hr => mkPt (Cn Hr (inst r (tSucc n)) (vS (nv e G r Hr)) (succ_nrel _ _ _ _ (nv_ok _ _ e _ _ Hr))) (natv Hr (inst r (tSucc n)) (vS (nv e G r Hr)) (succ_nrel _ _ _ _ (nv_ok _ _ e _ _ Hr))) |}.
intros G r Hr; pose proof (nv_V2 _ _ e _ _ Hr) as N; pose proof (proj1 (V2_succ _ _ _ _ _ N)) as NS; destruct N as (H1&_&_).
set (Hb := succ_nrel _ _ _ _ (nv_ok _ _ e _ _ Hr)); set (v0 := nv e G r Hr) in *; pose proof (Cn_wf _ _ Hr _ _ Hb) as Hc; split.
- pose proof (Cn_LR _ r (fun k => k) (tSucc n) _ _ P HP (proj1 Hr) Hr Hb (proj2 NS) Hb) as H; rewrite upid in H; exact H.
- pose proof (proj1 (elim_step G r Hr (inst r (tSucc n)) v0 Hb _ (proj2_sig (natS Hr v0 _ (prd_nrel _ _ _ Hb))) r (fun k => k) (inst r n) (proj1 Hr) eq_refl Hb)) as H.
  assert (R : red r (wkE (fun k => k) P hz hs (tSucc n)) (Some (numE (inst r n, v0))) (stp (ren_term (upRen_term_term (fun k => k)) P) (ren_term (fun k => k) hz) (ren_term (fun k => k) hs)))
    by (constructor; [exact (proj2 NS)|constructor; reflexivity]).
  assert (HTR : TR r (wkE (fun k => k) P hz hs (tSucc n)) (Some (numE (inst r n, v0))) (stp (ren_term (upRen_term_term (fun k => k)) P) (ren_term (fun k => k) hz) (ren_term (fun k => k) hs)) (Cn Hr (inst r (tSucc n)) (vS v0) Hb))
    by exact (TR_S _ _ _ wt_l _ r (fun k => k) _ _ _ _ Hr Hb _ (proj1 Hr) (proj2 NS) Hb (okN _ _ _ _ (nv_ok _ _ e _ _ Hr)) (proj2 H)).
  pose proof (Vd_red _ _ _ _ _ _ _ _ (proj1 Hr) Hc R HTR H) as L; pose proof (Vd_subst _ _ _ _ _ _ _ _ _ _ (proj1 Hr) (I : wf (cN U_leaf G)) Hc H1 H) as M.
  assert (e1 : (stp (ren_term (upRen_term_term (fun k => k)) P) (ren_term (fun k => k) hz) (ren_term (fun k => k) hs))[n..] = tApp (tApp hs n) (tNatElim P hz hs n)).
  { rewrite upid; rewrite (rinstId'_term hz : ren_term (fun k => k) hz = hz), (rinstId'_term hs : ren_term (fun k => k) hs = hs); unfold stp; cbn.
    rewrite !Pred.shf_one; f_equal; f_equal; rewrite renSubst_term; rewrite <- (instId'_term P) at 2; apply ext_term; intros [|k]; reflexivity. }
  pose proof (TR_id _ _ _ _ _ _ _ (proj1 Hr) R HTR) as R1.
  assert (e2 : inst (ext (Some (numE (inst r n, v0))) r) (stp (ren_term (upRen_term_term (fun k => k)) P) (ren_term (fun k => k) hz) (ren_term (fun k => k) hs)) = inst r (tApp (tApp hs n) (tNatElim P hz hs n))).
  { rewrite <- e1; unfold inst; rewrite substSubst_term; apply ext_term; intros [|k]; reflexivity. }
  rewrite e2 in R1; rewrite e1 in M; rewrite wkE_id in L, R1.
  split; [exact L|split; [exact M|]]; exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc R1 (trd_refl _ _ _ (trd_r _ _ _ _ R1)) (proj1 (proj2 M))).
Defined.
End Elim.

End Gt.
