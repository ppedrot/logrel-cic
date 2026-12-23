(* Semantic rules: the empty type, at both sorts, and its eliminator into both sorts. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel IdRel LR Subst Irr Valid Sem Rules Nat.
Section Gt.
Context {GT : GenTyping}.


Definition caE {Γ} s : cfam Γ := fun G _ _ => mkCd (cE s G).
Lemma HE Γ s : LRf Γ s (tEmpty s) (caE s). Proof. intros G r Hr; exact (lrEmp s G r _ (cE s G) (wfE s G)). Qed.
Definition ty_empty Γ s : ETy Γ s (tEmpty s) (tEmpty s).
Proof. refine {| tyc := caE s |}; intros G r Hr; split; [exact (HE _ _ _ _ Hr)|split; [exact (HE _ _ _ _ Hr)|exact (Tcv_tm _ _ _ _ (tcv_empty _ s (cwf G)))]]. Defined.
(* its elements are the neutral terms *)
Lemma empty_V2 Γ s n n' (e : ETm Γ s n n' (tEmpty s)) G (r : env G) : VE Γ r -> V2 r n n' (cE s G) tt.
Proof.
intros Hr; destruct (tm_ok e _ _ Hr) as [H1 H2].
pose proof (V2_cst _ _ _ _ _ _ _ _ _ (proj1 irr _ _ _ _ _ _ H1 _ _ (proj1 Hr) (HE Γ s _ _ Hr)) (proj1 Hr) H2) as K.
assert (U : forall x : unit, V2 r n n' (cE s G) x -> V2 r n n' (cE s G) tt) by (intros []; exact (fun H => H)); exact (U _ K).
Qed.

Section Elim.
Context {Γ : context} {s s' : sort} {P P' : term} (eP : ETy (Γ ,, tEmpty s @ s) s' P P').
Notation cb := (tyc eP).
Lemma HP : LRf (Γ ,, tEmpty s @ s) s' P cb. Proof. intros X x Hx; exact (proj1 (ty_ok eP _ _ Hx)). Qed.
Lemma HP' : LRf (Γ ,, tEmpty s @ s) s' P' cb. Proof. intros X x Hx; exact (proj1 (proj2 (ty_ok eP _ _ Hx))). Qed.
Lemma ok0 (G : con) b b' : N0r G (tEmpty s) b b' -> eqE (Ent b (cE s G) tt) (Ent b' (cE s G) tt).
Proof. intros H; exact (conj (wfE s G) (conj H H)). Qed.
Lemma emp_mot P0 P1 (H0 : LRf (Γ ,, tEmpty s @ s) s' P0 cb) (H1 : LRf (Γ ,, tEmpty s @ s) s' P1 cb) G (r r' : env G) b b' : VE Γ r -> sim r r' -> N0r G (tEmpty s) b b' -> Tcv G (upi r P0)[b..] (upi r' P1)[b'..].
Proof.
intros Hr Hs Hn; assert (Hb : okE (Ent b (cE s G) tt)) by exact (ok0 _ _ _ (N0_trans _ _ _ _ _ Hn (N0_sym _ _ _ _ Hn))).
assert (V : VE (Γ ,, tEmpty s @ s) (cons (Ent b (cE s G) tt) r)) by exact (VE_cons _ _ _ _ _ _ (cE s G) _ _ Hr (HE _ _ _ _ Hr) Hb).
rewrite <- (inst_cons _ _ (Ent b (cE s G) tt)), <- (inst_cons _ _ (Ent b' (cE s G) tt)).
refine (Tcv_trans _ _ _ _ (LR2_Tcv _ _ _ _ _ _ _ _ (proj1 V) (H0 _ _ V) (H1 _ _ V)) (Tcv_trans _ _ _ _ (LR_Tcv _ _ _ _ _ _ (proj1 V) (H1 _ _ V)) (Tcv_sym _ _ _ _))).
refine (LR_TS _ _ _ _ _ _ (H1 _ _ V) (proj1 V) G hid _ (sim_rcons _ _ hid (Ent b (cE s G) tt) (Ent b' (cE s G) tt) _ _ _ (fun n => eqE_trans _ _ _ _ (rstE_id _ _ (proj1 Hr n)) (Hs n)))).
exact (eqE_trans _ _ _ _ (rstE_id _ _ Hb) (ok0 _ _ _ Hn)).
Qed.
Lemma emp_N0 G (r r' : env G) n n' : VE Γ r -> sim r r' -> N0r G (tEmpty s) n n' ->
  N0r G (upi r P)[n..] (tEmptyElim (upi r P) n) (tEmptyElim (upi r' P') n').
Proof.
intros Hr Hs N; pose proof (VE_sim _ _ _ _ Hr Hs) as Hr'; pose proof (emp_mot _ _ HP HP' _ _ _ _ _ Hr Hs N) as E1; destruct N as [m m' R R' K].
pose proof (under_ty _ _ _ _ _ _ _ (HE Γ s) eP _ _ _ _ Hr Hs (Tcv_tm _ _ _ _ (tcv_empty _ s (cwf G)))) as KP.
pose proof (under_ty _ _ _ _ _ _ _ (HE Γ s) eP _ _ _ _ Hr' (proj1 Hr') (Tcv_tm _ _ _ _ (tcv_empty _ s (cwf G)))) as KP'.
assert (Km : N0r G (tEmpty s) n m) by exact (N0i _ _ _ _ m m R (trd_refl _ _ _ (trd_r _ _ _ _ R)) (ncv_trans _ _ _ _ _ K (ncv_sym _ _ _ _ K))).
assert (Km' : N0r G (tEmpty s) n' m') by exact (N0i _ _ _ _ m' m' R' (trd_refl _ _ _ (trd_r _ _ _ _ R')) (ncv_trans _ _ _ _ _ (ncv_sym _ _ _ _ K) K)).
exists (tEmptyElim (upi r P) m) (tEmptyElim (upi r' P') m').
- exact (trd_emptyElim _ s _ _ _ (Tcv_l _ _ _ KP) R (emp_mot _ _ HP HP _ _ _ _ _ Hr (proj1 Hr) Km)).
- exact (trd_conv _ _ _ _ _ (trd_emptyElim _ s _ _ _ (Tcv_r _ _ _ KP') R' (emp_mot _ _ HP' HP' _ _ _ _ _ Hr' (proj1 Hr') Km')) (Tcv_sym _ _ _ E1)).
- exact (ncv_conv _ _ _ _ _ (ncv_emptyElim _ s _ _ _ _ KP K (emp_mot _ _ HP HP' _ _ _ _ _ Hr Hs (N0_ne _ _ _ _ K))) (Tcv_sym _ _ _ (emp_mot _ _ HP HP _ _ _ _ _ Hr (proj1 Hr) Km))).
Qed.
Lemma emp_l G (r r' : env G) n n' : VE Γ r -> sim r r' -> N0r G (tEmpty s) n n' -> N0r G (upi r P)[n..] (tEmptyElim (upi r P) n) (tEmptyElim (upi r' P) n').
Proof.
intros Hr Hs N; pose proof (VE_sim _ _ _ _ Hr Hs) as Hr'; refine (N0_trans _ _ _ _ _ (emp_N0 _ _ _ _ _ Hr Hs N) (N0_sym _ _ _ _ (N0_conv _ _ _ _ _ (emp_N0 _ _ _ _ _ Hr' (proj1 Hr') (N0_trans _ _ _ _ _ (N0_sym _ _ _ _ N) N)) _))).
exact (Tcv_sym _ _ _ (emp_mot _ _ HP HP _ _ _ _ _ Hr Hs N)).
Qed.
Lemma emp_r G (r r' : env G) n n' : VE Γ r -> sim r r' -> N0r G (tEmpty s) n n' -> N0r G (upi r P)[n..] (tEmptyElim (upi r P') n) (tEmptyElim (upi r' P') n').
Proof. intros Hr Hs N; exact (N0_trans _ _ _ _ _ (N0_sym _ _ _ _ (emp_N0 _ _ _ _ _ Hr (proj1 Hr) (N0_trans _ _ _ _ _ N (N0_sym _ _ _ _ N)))) (emp_N0 _ _ _ _ _ Hr Hs N)). Qed.
(* proofs of the empty type are stably neutral *)
Lemma N0_neu1 G A t t' : N0r G A t t' -> neu1 t'.
Proof. intros N; destruct (N0_whd _ _ _ _ N) as (n&n'&_&R&_&W); exists n'; exact (conj R W). Qed.
Lemma emp_NEs G (r : env G) n : Vd r n (cE s G) tt -> NEs r n.
Proof. intros [_ [_ H]] D w r' Hs; exact (N0_neu1 _ _ _ _ (proj1 (H D w r' Hs))). Qed.
Lemma emp_NS G (r : env G) n V (c : bcode G V) : VE Γ r -> Vd r n (cE s G) tt -> LR s' G r P[n..] _ c -> NS r (tEmptyElim P n) c /\ NS r (tEmptyElim P' n) c.
Proof.
intros Hr [_ [H0 H]] HL; split; intros D w r' Hs; rewrite <- inst_rst; pose proof (VE_rst _ _ _ _ w Hr) as Hw; pose proof (H D w r' Hs) as [N _];
  change (N0r D (tEmpty s) (Rh w (inst r n)) (inst r' n)) in N; rewrite <- inst_rst in N;
  assert (E : Tcv D (upi (rste w r) P)[(inst (rste w r) n)..] (ty c D w)) by (rewrite <- inst_one; exact (LR_TS _ _ _ _ _ _ HL (proj1 Hr) D w _ (proj1 Hw))).
- exact (N0_conv _ _ _ _ _ (emp_l _ _ _ _ _ Hw Hs N) E).
- exact (N0_conv _ _ _ _ _ (emp_r _ _ _ _ _ Hw Hs N) E).
Qed.
Lemma ea_ok {n n'} (e : ETm Γ s n n' (tEmpty s)) {G} {r : env G} (Hr : VE Γ r) : okE (Ex (inst r n) (caE s G r Hr) hid tt).
Proof. exact (conj (wfE s G) (proj1 (proj2 (proj1 (empty_V2 _ _ _ _ e _ _ Hr))))). Qed.
Definition empty_elim n n' (e : ETm Γ s n n' (tEmpty s)) : ETm Γ s' (tEmptyElim P n) (tEmptyElim P' n') P[n..].
Proof.
refine {| tmc := fun G r Hr => let c := cc (cb G (bnd (caE s) Hr G hid (inst r n) tt) (bnd_VE (HE Γ s) Hr hid (ea_ok e Hr))) in mkPt c (dvt c (inst r (tEmptyElim P n))) |}; intros G r Hr; cbv zeta.
destruct (empty_V2 _ _ _ _ e _ _ Hr) as (H1&H2&H3); set (k := ea_ok e Hr).
assert (k' : okE (Ex (inst r n') (caE s G r Hr) hid tt)) by exact (conj (wfE s G) (proj1 (proj2 H2))).
pose proof (inst_LR (HE Γ s) HP Hr n tt H1 k) as L; pose proof (inst_LR (HE Γ s) HP' Hr n' tt H2 k') as L'.
assert (HQ : Q (cc (cb G (bnd (caE s) Hr G hid (inst r n') tt) (bnd_VE (HE Γ s) Hr hid k'))) (cc (cb G (bnd (caE s) Hr G hid (inst r n) tt) (bnd_VE (HE Γ s) Hr hid k)))).
{ refine (irr_sim _ _ _ _ _ _ _ _ _ _ (HP _ _ _) (HP _ _ _)); apply sim_cons; [exact (conj (wfE s G) (e_sym _ (cE s G) (cE s G) (wfE s G) H3))|exact (sim_rst _ _ hid _ _ (proj1 Hr))]. }
pose proof (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) L' HQ) as L2; pose proof (LR_wf _ _ _ _ _ _ L) as Hc; split; [exact L|].
pose proof (proj1 (emp_NS _ _ _ _ _ Hr H1 L)) as C1; pose proof (proj2 (emp_NS _ _ _ _ _ Hr H1 L)) as C1'.
assert (E : Tcv G (upi r P)[(inst r n)..] (ty (cc (cb G (bnd (caE s) Hr G hid (inst r n) tt) (bnd_VE (HE Γ s) Hr hid k))) G hid)) by (rewrite <- inst_one; exact (LR_Tcv _ _ _ _ _ _ (proj1 Hr) L)).
pose proof (proj1 H3) as N; change (N0r G (tEmpty s) (inst r n) (inst r n')) in N.
assert (C2 : NS r (tEmptyElim P' n') (cc (cb G (bnd (caE s) Hr G hid (inst r n) tt) (bnd_VE (HE Γ s) Hr hid k)))).
{ intros D w r' Hs; pose proof (VE_rst _ _ _ _ w Hr) as Hw; destruct H2 as [_ [_ H2]]; pose proof (H2 D w r' Hs) as [N2 _]; change (N0r D (tEmpty s) (Rh w (inst r n')) (inst r' n')) in N2.
  pose proof (N0_Rh _ _ w _ _ _ N) as Nw; change (N0r D (tEmpty s) (Rh w (inst r n)) (Rh w (inst r n'))) in Nw; rewrite <- !inst_rst in *.
  refine (N0_conv _ _ _ _ _ (N0_conv _ _ _ _ _ (emp_r _ _ _ _ _ Hw Hs N2) (Tcv_sym _ _ _ (emp_mot _ _ HP HP _ _ _ _ _ Hw (proj1 Hw) Nw))) _).
  rewrite <- inst_one; exact (LR_TS _ _ _ _ _ _ L (proj1 Hr) D w _ (proj1 Hw)). }
pose proof (N0_conv _ _ _ _ _ (emp_l _ _ _ _ _ Hr (proj1 Hr) (N0_trans _ _ _ _ _ N (N0_sym _ _ _ _ N))) E) as E1.
pose proof (N0_sym _ _ _ _ (N0_conv _ _ _ _ _ (emp_N0 _ _ _ _ _ Hr (proj1 Hr) N) E)) as E2.
split; [|split; [|exact (T_neu _ _ _ _ _ _ Hc E1 E2)]].
- exact (Vd_neu _ _ _ _ _ _ (proj1 Hr) Hc C1 (fun v => neEmp s' _ _ _ _ _ _ _ _ _ (emp_NEs _ _ _ H1) L C1) E1).
- exact (Vd_neu _ _ _ _ _ _ (proj1 Hr) Hc C2 (fun v => neEmp s' _ _ _ _ _ _ _ _ _ (emp_NEs _ _ _ H2) L2 C2) E2).
Defined.
End Elim.

End Gt.
