(* The eliminator of accessibility, by recursion on the environments of its motive. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel IdRel LR Subst Irr Valid Sem Rules Nat Empty Id Prod Acc.
Section Gt.
Context {GT : GenTyping}.

(** * Syntax *)
Notation up2 ρ := (upRen_term_term (upRen_term_term ρ)).
Notation shf2 t := (shf (shf t)).
Notation shf4 t := (shf2 (shf2 t)).
Notation up4 P := (ren_term (up2 shift) (ren_term (up2 shift) P)).
Lemma shf_one' t u : (shf t)[u..] = t. Proof. exact (Pred.shf_one t u). Qed.
Lemma accRelTy_shf A : shf (accRelTy A) = accRelTy (shf A).
Proof. unfold accRelTy; cbn; change (@ren1 _ _ _ Ren_term) with ren_term; now rewrite !Pred.shf_ren. Qed.
Lemma accInvTy_shf A R x : shf (accInvTy A R x) = accInvTy (shf A) (shf R) (shf x).
Proof. unfold accInvTy; cbn; repeat change (@ren1 _ _ _ Ren_term) with ren_term; now rewrite !Pred.shf_ren. Qed.
Lemma sb_ren (x : nat -> nat) t : subst_term (fun n => tRel (x n)) t = ren_term x t. Proof. symmetry; apply (rinstInst'_term x t). Qed.
Lemma sb_shf2 t : subst_term (fun n => tRel (S (S n))) t = shf2 t. Proof. rewrite (sb_ren (fun n => S (S n))); unfold shf; rewrite renRen_term; now apply extRen_term. Qed.
Lemma sb_shf4 t : subst_term (fun n => tRel (S (S (S (S n))))) t = shf4 t. Proof. rewrite (sb_ren (fun n => S (S (S (S n))))); unfold shf; rewrite !renRen_term; now apply extRen_term. Qed.
(* the eliminator in the context of its motive, the type of recursive calls, and the reduct *)
Definition elT A R P F := tAccElim (shf2 A) (shf2 R) (up4 P) (shf2 F) (tRel 1) (tRel 0).
Definition s4 : nat -> term := tApp (tApp (tRel 2) (tRel 1)) (tRel 0) .: (tRel 1 .: (fun n => tRel (S (S (S (S n)))))).
Definition s1 A R : nat -> term := tAccIntro (shf2 A) (shf2 R) (tRel 1) (tRel 0) .: (tRel 1 .: (fun n => tRel (S (S n)))).
Definition relT R := tApp (tApp (shf2 (shf R)) (tRel 0)) (tRel 2).
Definition ihT A R P := tProd (shf2 A) (tProd (relT R) (subst_term s4 P)).
Definition ihL A R P F := tLambda (shf2 A) (tLambda (relT R) (subst_term s4 (elT A R P F))).
Definition rdT A R P F := tApp (tApp (tApp (shf2 F) (tRel 1)) (tRel 0)) (ihL A R P F).
Definition hypT A R P := tProd A (tProd (accInvTy (shf A) (shf R) (tRel 0)) (tProd (ihT A R P) (shf (subst_term (s1 A R) P)))).
Lemma hyp_eq A R P : elimAccHypTy A R P = hypT A R P.
Proof.
unfold elimAccHypTy, hypT, ihT, relT, accIhTy, s4, s1, shf; f_equal; f_equal; f_equal; [f_equal; f_equal|].
- cbn -[ren_term subst_term]; repeat change (@ren1 _ _ _ Ren_term) with ren_term; repeat change (@subst1 _ _ _ Subst_term) with subst_term.
  rewrite !renSubst_term; apply ext_term; intros [|[|n]]; reflexivity.
- cbn -[ren_term subst_term]; repeat change (@ren1 _ _ _ Ren_term) with ren_term; repeat change (@subst1 _ _ _ Subst_term) with subst_term.
  rewrite !renSubst_term, substRen_term; apply ext_term; intros [|[|n]]; [|reflexivity|reflexivity]; reflexivity.
Qed.
Lemma rd_eq A R P F : accRed (shf2 A) (shf2 R) (up4 P) (shf2 F) (tRel 1) (tRel 0) = rdT A R P F.
Proof.
unfold accRed, accIh, rdT, ihL, relT; f_equal; f_equal; f_equal; unfold elT; cbn [subst_term]; repeat change (@ren1 _ _ _ Ren_term) with ren_term.
assert (E : forall t, subst_term s4 (shf2 t) = shf4 t) by (intros t; rewrite <- (sb_shf4 t); unfold shf; rewrite !renSubst_term; now apply ext_term).
rewrite !E; f_equal; rewrite !renSubst_term, !renRen_term, <- sb_ren; apply ext_term; intros [|[|n]]; reflexivity.
Qed.

(** * Relations and their proofs *)
Section Parts.
Context {Γ : context} {sA : sort} {A A' R R' : term} (eA : ETy Γ sA A A') (eR : ETm Γ set R R' (accRelTy A)).
Definition ty_rel {y y' x x'} (ey : ETm Γ sA y y' A) (ex : ETm Γ sA x x' A) : ETy Γ prop (tApp (tApp R y) x) (tApp (tApp R' y') x').
Proof.
pose (e1 := ty_pi (ty_wk eA) (ty_sort _ prop) : ETy (Γ ,, A @ sA) set (tProd (shf A) (tSort prop)) _).
pose (K := tm_app eA e1 eR ey); assert (E : (tProd (shf A) (tSort prop))[y..] = tProd A (tSort prop)) by (cbn; f_equal; apply Pred.shf_one).
exact (univ_ty (tm_app eA (ty_sort _ prop) (tm_ty E K) ex)).
Defined.
Definition ev0 : ETm (Γ ,, A @ sA) sA (tRel 0) (tRel 0) (shf A) := tm_var _ 0 _ _ (in_here Γ A sA).
Definition wR {C s} : ETm (Γ ,, C @ s) set (shf R) (shf R') (accRelTy (shf A)) := tm_ty (accRelTy_shf A) (tm_wk eR).
End Parts.
Section Inv.
Context {Γ : context} {sA : sort} {A A' R R' : term} (eA : ETy Γ sA A A') (eR : ETm Γ set R R' (accRelTy A)).
Definition tm_inv {x x' f f' y y' q q'} (ex : ETm Γ sA x x' A) (ef : ETm Γ prop f f' (accInvTy A R x)) (ey : ETm Γ sA y y' A) (eq : ETm Γ prop q q' (tApp (tApp R y) x)) :
  ETm Γ prop (tApp (tApp f y) q) (tApp (tApp f' y') q') (tAcc A R y).
Proof.
pose (wA := ty_wk eA : ETy (Γ ,, A @ sA) sA _ _); pose (e1 := ty_rel wA (wR eR) ev0 (tm_wk ex)).
pose (e2 := ty_acc (ty_wk (s' := prop) (C := tApp (tApp (shf R) (tRel 0)) (shf x)) wA) (tm_ty (accRelTy_shf _) (tm_wk (wR eR))) (tm_wk ev0)).
pose (K := tm_app eA (ty_pi e1 e2) ef ey).
assert (E1 : (tProd (tApp (tApp (shf R) (tRel 0)) (shf x)) (tAcc (shf2 A) (shf2 R) (shf (tRel 0))))[y..] = tProd (tApp (tApp R y) x) (tAcc (shf A) (shf R) (shf y))).
{ cbn; repeat change (@subst1 _ _ _ Subst_term) with subst_term; rewrite !Pred.shf_one, !Pred.shf_sub, !Pred.shf_one; reflexivity. }
pose (e3 := ty_acc (ty_wk (s' := prop) (C := tApp (tApp R y) x) eA) (wR eR) (tm_wk ey)).
assert (E2 : (tAcc (shf A) (shf R) (shf y))[q..] = tAcc A R y) by (cbn; repeat change (@subst1 _ _ _ Subst_term) with subst_term; now rewrite !Pred.shf_one).
exact (tm_ty E2 (tm_app (ty_rel eA eR ey ex) e3 (tm_ty E1 K) eq)).
Defined.
End Inv.
Lemma VE_2 {Γ s1 s2 A B} G (r : env G) : VE (Γ ,, A @ s1 ,, B @ s2) r -> VE Γ (fun n => r (S (S n))).
Proof. intros H; exact (VE_tl _ _ _ _ _ (VE_tl _ _ _ _ _ H)). Qed.
Definition es_2 {Γ s1 s2 A B} : ESub (Γ ,, A @ s1 ,, B @ s2) Γ (fun n => tRel (S (S n))) (fun n => tRel (S (S n))) := es_ren (fun n => S (S n)) VE_2.
(* a function applied to the last variable *)
Definition tm_unapp {Γ sA s A A' B B' F F'} (eA : ETy Γ sA A A') (eB : ETy (Γ ,, A @ sA) s B B') (eF : ETm Γ s F F' (tProd A B)) :
  ETm (Γ ,, A @ sA) s (tApp (shf F) (tRel 0)) (tApp (shf F') (tRel 0)) B.
Proof.
pose (es := es_cons es_2 eA (tm_ty (eq_sym (sb_shf2 A)) (ev0 (Γ := Γ ,, A @ sA) (A := shf A))) : ESub (Γ ,, A @ sA ,, shf A @ sA) (Γ ,, A @ sA) _ _).
assert (E1 : shf (tProd A B) = tProd (shf A) (subst_term (tRel 0 .: (fun n => tRel (S (S n)))) B)).
{ unfold shf; cbn [ren_term]; f_equal; rewrite <- sb_ren; apply ext_term; now intros [|n]. }
assert (E2 : (subst_term (tRel 0 .: (fun n => tRel (S (S n)))) B)[(tRel 0)..] = B) by (rewrite substSubst_term; apply idSubst_term; now intros [|n]).
exact (tm_ty E2 (tm_app (ty_wk eA) (ty_sub es eB) (tm_ty E1 (tm_wk eF)) ev0)).
Defined.

(** * The parts of the reduct *)
Section Elim.
Context {Γ : context} {sA s : sort} {A A' R R' P P' : term} (eA : ETy Γ sA A A') (eR : ETm Γ set R R' (accRelTy A)).
Notation I := (tAcc (shf A) (shf R) (tRel 0)). Notation Iv := (accInvTy (shf A) (shf R) (tRel 0)).
Notation ΓA := (Γ ,, A @ sA). Notation ΓI := (Γ ,, A @ sA ,, I @ prop). Notation ΓF := (Γ ,, A @ sA ,, Iv @ prop).
Definition eI : ETy ΓA prop I (tAcc (shf A') (shf R') (tRel 0)) := ty_acc (ty_wk eA) (wR eR) ev0.
Definition eV : ETy ΓA prop Iv (accInvTy (shf A') (shf R') (tRel 0)) := ty_inv (ty_wk eA) (wR eR) ev0.
Context (eP : ETy ΓI s P P').
Definition eA2 : ETy ΓF sA (shf2 A) (shf2 A') := ty_wk (ty_wk eA).
Definition eR2 : ETm ΓF set (shf2 R) (shf2 R') (accRelTy (shf2 A)) := wR (wR eR).
Definition v1 : ETm ΓF sA (tRel 1) (tRel 1) (shf2 A) := tm_wk ev0.
Definition v0 : ETm ΓF prop (tRel 0) (tRel 0) (accInvTy (shf2 A) (shf2 R) (tRel 1)) := tm_ty (accInvTy_shf (shf A) (shf R) (tRel 0)) ev0.
Notation Γ3 := (ΓF ,, shf2 A @ sA). Notation Γ4 := (ΓF ,, shf2 A @ sA ,, relT R @ prop).
Definition erel : ETy Γ3 prop (relT R) (relT R') := ty_rel (ty_wk eA2) (wR eR2) ev0 (tm_wk v1).
Definition eA4 : ETy Γ4 sA (shf4 A) (shf4 A') := ty_wk (ty_wk eA2).
Definition eR4 : ETm Γ4 set (shf4 R) (shf4 R') (accRelTy (shf4 A)) := wR (wR eR2).
Definition y4 : ETm Γ4 sA (tRel 1) (tRel 1) (shf4 A) := tm_wk ev0.
Definition f4 : ETm Γ4 prop (tRel 2) (tRel 2) (accInvTy (shf4 A) (shf4 R) (tRel 3)) := tm_ty (accInvTy_shf (shf2 (shf A)) (shf2 (shf R)) (tRel 2)) (tm_wk (tm_ty (accInvTy_shf (shf2 A) (shf2 R) (tRel 1)) (tm_wk v0))).
Definition fyq : ETm Γ4 prop (tApp (tApp (tRel 2) (tRel 1)) (tRel 0)) (tApp (tApp (tRel 2) (tRel 1)) (tRel 0)) (tAcc (shf4 A) (shf4 R) (tRel 1)) :=
  tm_inv (ty_l eA4) (tm_l eR4) (tm_wk (tm_wk v1)) f4 y4 ev0.
Lemma VE_4 G (r : env G) : VE Γ4 r -> VE Γ (fun n => r (S (S (S (S n))))). Proof. intros H; exact (VE_2 _ _ (VE_2 _ _ H)). Qed.
Definition es4a : ESub Γ4 ΓA (tRel 1 .: (fun n => tRel (S (S (S (S n)))))) (tRel 1 .: (fun n => tRel (S (S (S (S n)))))) :=
  es_cons (es_ren (fun n => S (S (S (S n)))) VE_4) eA (tm_ty (eq_sym (sb_shf4 A)) y4).
Lemma I4_eq : tAcc (shf4 A) (shf4 R) (tRel 1) = subst_term (tRel 1 .: (fun n => tRel (S (S (S (S n)))))) I.
Proof. cbn [subst_term]; unfold shf at 5 6; rewrite !renSubst_term; f_equal; symmetry; apply sb_shf4. Qed.
Definition es4 : ESub Γ4 ΓI s4 s4 := es_cons es4a eI (tm_ty I4_eq fyq).
Definition eIh : ETy ΓF s (ihT A R P) (ihT A' R' P') := ty_pi eA2 (ty_pi erel (ty_sub es4 eP)).
Definition es1a : ESub ΓF ΓA (tRel 1 .: (fun n => tRel (S (S n)))) (tRel 1 .: (fun n => tRel (S (S n)))) := es_cons es_2 eA (tm_ty (eq_sym (sb_shf2 A)) v1).
Lemma I1_eq : tAcc (shf2 A) (shf2 R) (tRel 1) = subst_term (tRel 1 .: (fun n => tRel (S (S n)))) I.
Proof. cbn [subst_term]; unfold shf at 3 4; rewrite !renSubst_term; f_equal; symmetry; apply sb_shf2. Qed.
Definition es1 : ESub ΓF ΓI (s1 A R) (s1 A' R') := es_cons es1a eI (tm_ty I1_eq (tm_accIntro eA2 eR2 v1 v0)).
Definition eB : ETy ΓF s (subst_term (s1 A R) P) (subst_term (s1 A' R') P') := ty_sub es1 eP.
Definition eH : ETy Γ s (hypT A R P) (hypT A' R' P') := ty_pi eA (ty_pi eV (ty_pi eIh (ty_wk eB))).
Context {F F' : term} (eF : ETm Γ s F F' (hypT A R P)).
Definition Fx : ETm ΓF s (tApp (tApp (shf2 F) (tRel 1)) (tRel 0)) (tApp (tApp (shf2 F') (tRel 1)) (tRel 0)) (tProd (ihT A R P) (shf (subst_term (s1 A R) P))) :=
  tm_unapp eV (ty_pi eIh (ty_wk eB)) (tm_unapp eA (ty_pi eV (ty_pi eIh (ty_wk eB))) eF).

(** * The domain of the recursion: environments whose last entry is a proof of accessibility *)
Inductive Dm : forall G (re : env G), Prop := Dm_in G re : wn (et (re 0)) ->
  (forall f, toIu (et (re 0)) f -> forall X (u : X ⊑ G) (r4 : env X) (V4 : VE Γ4 r4), et (r4 2) = Rh u f -> sim (rste u (fun n => re (S n))) (fun n => r4 (S (S (S n)))) -> Dm X (esE es4 V4)) -> Dm G re.
Lemma cst_eqE G t V (c : bcode G V) V' (c' : bcode G V') v (H : Q c c') : okE (Ent t c v) -> eqE (Ent t c v) (Ent t c' (cst H v)).
Proof. intros [_ K]; exact (cst_EQ _ _ _ _ _ _ _ H K). Qed.
Section Dom.
Context {G0 : con} {r0 : env G0} (H0 : VE Γ r0).
Notation a := (cc (tyc eA G0 r0 H0)). Notation Rt := (inst r0 R). Notation vR := (ovr eA eR H0).
Notation Ra := (ord U_leaf a Rt vR).
Lemma aLR D (w : D ⊑ G0) (r : env D) : sim (rste w r0) r -> LR sA D r A _ (rc w a).
Proof.
intros Hs; pose proof (VE_sim _ _ _ _ (VE_rst _ _ _ _ w H0) Hs) as V; exact (LR_Q _ _ _ _ _ _ _ _ (proj1 V) (iLR eA V) (q_sym _ _ _ (fam_Q _ _ _ _ _ _ _ w _ H0 V (fun G r H => iLR eA H) Hs))).
Qed.
Lemma Vx_R D (w : D ⊑ G0) (r : env D) t : okenv r -> sim (rste w r0) (fun n => r (S (S (S n)))) -> t = shf2 (shf R) -> Vx (cRB a) w r t (Rh w Rt) (res (cRB a) w vR).
Proof.
intros Hr Hs ->; pose proof (V2_l _ _ _ _ _ _ _ (ovr_V2 eA eR H0)) as V; pose proof (cR_wf eA H0) as Hc; split.
- pose proof (V2_ren _ r0 _ _ _ _ _ D w (fun n => S (S (S n))) r _ _ _ (proj1 H0) Hr Hc Hs V (EQ_refl _ _ _ _ (Q_rst _ _ _ _ _ _ w Hc) (T_rst _ _ _ _ _ _ w _ _ _ _ Hc (ovr_T eA eR H0)))) as K.
  assert (E : ren_term (fun n => S (S (S n))) R = shf2 (shf R)) by (unfold shf; rewrite !renRen_term; now apply extRen_term); rewrite E in K; exact K.
- pose proof (V2_Tw _ _ _ _ _ _ _ _ w _ Hc V Hs) as K; refine (eq_ind _ (fun z => T _ _ _ _ z _) K _ _); rewrite !inst_x; reflexivity.
Qed.
Lemma Vx_n D (w : D ⊑ G0) (r : env D) n x v : okenv r -> eqE (Ent x (rc w a) v) (r n) -> Vx a w r (tRel n) x v.
Proof.
intros Hr [H1 H2]; pose proof (iWf eA H0) as Ha; pose proof (Q_rst _ _ _ _ _ _ w Ha) as Hw; pose proof (mix2 _ _ H1 H2) as M; split; [|exact M].
refine (var_V2 _ _ _ _ _ _ Hr (conj (q_sym _ _ _ H1) (e_trans _ _ _ _ (q_sym _ _ _ H1) Hw (e_sym _ _ _ H1 H2) M))).
Qed.
(* neutral, or with an argument: the two cases of the relation *)
Lemma Dm_ok D (w : D ⊑ G0) x v p p' : AccC U_leaf a Ra D w x v p p' -> forall re : env D, VE ΓI re -> et (re 0) = p -> eqE (Ent x (rc w a) v) (re 1) -> sim (rste w r0) (fun n => re (S (S n))) -> Dm D re.
Proof.
pose proof (iWf eA H0) as Ha; pose proof (ovr_T eA eR H0) as HvR.
induction 1 as [D w x v p p' N|D w x v p p' f f' H _ _ _ _ IH]; intros re Hre ep Hx Hs; constructor; rewrite ep.
- destruct (N0_whd _ _ _ _ N) as (n&n'&[H]&_&[W]&_); exists n; split; constructor; [now apply whnf_whne|exact H].
- intros f K; destruct (toIu_ne _ _ _ _ _ N K).
- exact (toIu_wn _ _ (toI_u _ _ _ _ _ _ H)).
- intros g K X u r4 V4 e2 Hs3; pose proof (toIu_det _ _ _ (toI_u _ _ _ _ _ _ H) K); subst g.
  pose proof (proj1 V4) as O4; pose proof (VE_tl _ _ _ _ _ V4) as V3; pose proof (proj1 V3) as O3.
  assert (Hs4 : sim (rste (u ∘ w) r0) (fun n => r4 (S (S (S (S n)))))).
  { refine (sim_trans _ _ _ _ (sim_step _ _ _ u w _ _ (proj1 H0) Hs) _); intros n; exact (Hs3 (S n)). }
  assert (Hx4 : eqE (Ent (Rh u x) (rc (u ∘ w) a) (rv U_leaf a D w X u v)) (r4 3)).
  { refine (eqE_trans _ _ _ _ _ (eqE_trans _ _ _ _ (eqE_rst _ _ u _ _ Hx) (Hs3 0))).
    pose proof (eqE_l _ _ _ Hx) as [O1 O2]; exact (EQ_sym _ _ _ _ _ _ _ (EQ_rc2 _ _ a _ w _ u _ _ O1 O2)). }
  (* the value of the smaller element, in the code of the base *)
  pose proof (VE_4 _ _ V4) as Vb; pose proof (fam_Q _ _ _ _ _ _ _ (u ∘ w) _ H0 Vb (fun G r H => iLR eA H) Hs4) as Qb.
  assert (Q1 : Q (ec (r4 1)) (rc (u ∘ w) a)).
  { refine (proj1 irr _ _ _ _ _ _ (proj2 (proj1 (proj2 V4))) _ _ (fun n => O4 (S (S n))) _).
    exact (LR_shf _ _ _ _ _ _ (fun n => O4 (S (S n))) (LR_shf _ (fun n => r4 (S (S (S n)))) _ _ _ _ (fun n => O4 (S (S (S n)))) (aLR _ (u ∘ w) _ Hs4))). }
  set (y := et (r4 1)); pose (vy := cst Q1 (ev (r4 1))).
  assert (Ey : eqE (Ent y (rc (u ∘ w) a) vy) (r4 1)) by exact (eqE_sym _ _ _ (cst_eqE _ _ _ _ _ _ _ Q1 (O4 1))).
  assert (ky : vK a X (u ∘ w) y vy) by exact (T_e a a (proj2 (eqE_l _ _ _ Ey))).
  assert (kx : vK a X (u ∘ w) (Rh u x) (rv U_leaf a D w X u v)) by exact (T_e a a (proj2 (eqE_l _ _ _ Hx4))).
  assert (Hq : ord U_leaf a Rt vR X (u ∘ w) y vy ky (Rh u x) (rv U_leaf a D w X u v) kx X hid (et (r4 0)) (et (r4 0))).
  { pose proof (rel_LR a Rt vR Ha HvR X (u ∘ w) _ (shf2 (shf R)) (tRel 0) (tRel 2) y vy ky _ _ kx O3 (Vx_R _ _ _ _ O3 Hs4 eq_refl) (Vx_n _ _ _ 0 _ _ O3 Ey) (Vx_n _ _ _ 2 _ _ O3 Hx4)) as L.
    pose proof (proj1 irr _ _ _ _ _ _ (proj2 (proj2 V4)) _ _ O3 L) as Qr; pose proof (e_r _ _ _ Qr (proj2 (cst_eqE _ _ _ _ _ _ _ Qr (O4 0)))) as M; exact (proj1 M). }
  destruct (es_ok es4 V4) as [V' _]; refine (IH X u y vy ky kx y vy _ _ ky Hq _ V' _ _ _).
  + change (tApp (tApp (et (r4 2)) y) (et (r4 0)) = tApp (tApp (Rh u f) y) (et (r4 0))); now rewrite e2.
  + refine (eqE_trans _ _ _ _ Ey _); exact (cst_eqE _ _ _ _ _ _ _ _ (O4 1)).
  + exact Hs4.
Qed.
End Dom.
(* the last entry is in the relation given by the environment of the parameters *)
Lemma last_AW G (re : env G) (He : VE ΓI re) (H0 := VE_2 _ _ He : VE Γ (fun n => re (S (S n)))) : exists v, eqE (Ent (et (re 1)) (rc hid (cc (tyc eA G _ H0))) v) (re 1) /\
  AW (cc (tyc eA G _ H0)) (inst (fun n => re (S (S n))) R) (ovr eA eR H0) G hid (et (re 1)) v G hid (et (re 0)) (et (re 0)).
Proof.
pose proof (VE_tl _ _ _ _ _ He) as V1; set (r0 := fun n => re (S (S n))) in *; set (a := cc (tyc eA G r0 H0)); pose proof (iWf eA H0) as Ha.
pose proof (sim_id _ _ (proj1 H0)) as Hs; pose proof (proj1 V1) as O1.
assert (Q1 : Q (ec (re 1)) (rc hid a)) by exact (proj1 irr _ _ _ _ _ _ (proj2 (proj1 (proj2 He))) _ _ (proj1 H0) (aLR H0 _ hid _ Hs)).
pose proof (eqE_sym _ _ _ (cst_eqE _ _ _ _ _ _ _ Q1 (proj1 He 1))) as Hx; exists (cst Q1 (ev (re 1))); split; [exact Hx|].
pose proof (V2_l _ _ _ _ _ _ _ (ovr_V2 eA eR H0)) as V; pose proof (cR_wf eA H0) as Hc.
assert (VR : Vx (cRB a) hid (fun n => re (S n)) (shf R) (Rh (@hid _ G) (inst r0 R)) (res (cRB a) hid (ovr eA eR H0))).
{ split.
  - exact (V2_ren _ r0 _ _ _ _ _ G hid shift _ _ _ _ (proj1 H0) O1 Hc Hs V (EQ_refl _ _ _ _ (Q_rst _ _ _ _ _ _ hid Hc) (T_rst _ _ _ _ _ _ hid _ _ _ _ Hc (ovr_T eA eR H0)))).
  - pose proof (V2_Tw _ _ _ _ _ _ _ _ hid _ Hc V Hs) as K; refine (eq_ind _ (fun z => T _ _ _ _ z _) K _ _); rewrite inst_x; reflexivity. }
pose proof (acc_LR sA a _ _ Ha (ovr_T eA eR H0) G hid (fun n => re (S n)) (shf A) (shf R) (tRel 0) _ _ O1 (LR_shf _ _ _ _ _ _ O1 (aLR H0 _ hid _ Hs)) VR (Vx_n H0 _ hid _ 0 _ _ O1 Hx)) as L.
pose proof (proj1 irr _ _ _ _ _ _ (proj2 (proj2 He)) _ _ O1 L) as Qr; pose proof (e_r _ _ _ Qr (proj2 (cst_eqE _ _ _ _ _ _ _ Qr (proj1 He 0)))) as M; exact (proj1 M).
Qed.
Theorem Dm_all G (re : env G) : VE ΓI re -> Dm G re.
Proof.
intros He; destruct (last_AW G re He) as (v&Hx&Hp); pose proof (VE_2 _ _ He) as H0.
refine (Dm_ok (VE_2 _ _ He) G hid (et (re 1)) v _ _ (AccC_tr _ _ _ _ _ _ _ _ _ _ _ (Rh_id _ _) (rv_id _ _ _ _ _ v) Hp) re He eq_refl Hx (sim_id _ _ (proj1 (VE_2 _ _ He)))).
Qed.

(** * The relation of proofs, at an environment of the motive *)
Section Prf.
Context {G : con} {re : env G} (He : VE ΓI re).
Notation V1 := (VE_tl _ _ _ _ _ He). Notation r1 := (fun n => re (S n)).
Definition pW := aW (ty_wk eA) (wR eR) ev0 V1.
Definition pF := aF (x := tRel 0) (ty_wk eA) (wR eR) V1.
Definition jW := iW (ty_wk eA) (wR eR) ev0 V1.
Definition jF := iF (x := tRel 0) (ty_wk eA) (wR eR) V1.
Lemma pW_Q : Q (ec (re 0)) (cS U_leaf G pF pW).
Proof. exact (proj1 irr _ _ _ _ _ _ (proj2 (proj2 He)) _ _ (proj1 V1) (proj1 (ty_ok eI _ _ V1))). Qed.
Lemma pW_s D (w : D ⊑ G) e : eqE (rstE w (re 0)) e -> pW D w (Rh w (et (re 0))) (et e).
Proof.
intros [E1 E2]; pose proof (Q_rst _ _ _ _ _ _ w pW_Q) as QW; pose proof (mix2 _ _ E1 E2) as M; pose proof (mix2 _ _ E1 E2) as M'; cbn [rstE et ec ev] in *.
pose proof (q_trans _ _ _ _ E1 (q_sym _ _ _ E1)) as Wf; pose proof (e_l _ _ _ Wf M) as Ml; pose proof (e_r _ _ _ Wf M) as Mr.
destruct (e_to _ _ _ QW Ml) as [v1' K1], (e_to _ _ _ QW Mr) as [v2' K2].
exact (proj1 (e_trans _ _ _ _ (q_sym _ _ _ QW) QW (e_sym _ _ _ QW K1) (e_trans _ _ _ _ Wf QW M K2))).
Qed.
Lemma pW_e re' : sim re re' -> pW G hid (et (re 0)) (et (re' 0)).
Proof. intros Hs; pose proof (pW_s G hid (re' 0) (eqE_trans _ _ _ _ (rstE_id _ _ (proj1 He 0)) (Hs 0))) as K; rewrite Rh_id in K; exact K. Qed.
Lemma pW_inv D (w : D ⊑ G) p p' f : pW D w p p' -> toIu p f -> exists f', jW D w f f' /\ toI D (ty (cc (tyc eA G _ (VE_tl _ _ _ _ _ V1))) D w) (Rh w (inst r1 (shf R))) (Rh w (et (re 1))) p f /\ toIu p' f'.
Proof.
intros H Hf; pose proof H as [N|g g' H1 H2 _ _ _]; [destruct (toIu_ne _ _ _ _ _ N Hf)|]; pose proof (toIu_det _ _ _ (toI_u _ _ _ _ _ _ H1) Hf); subst g; exists g'.
split; [exact (AccW_inv _ _ _ _ _ _ _ _ _ _ _ _ _ H H1 H2)|split; [exact H1|exact (toI_u _ _ _ _ _ _ H2)]].
Qed.
(* introductions, for all annotations *)
Lemma pW_in p f A1 R1 x1 : pW G hid p p -> toIu p f -> Tcv G (ty (cc (tyc eA G _ (VE_tl _ _ _ _ _ V1))) G hid) A1 -> tcv G (accRelTy (ty (cc (tyc eA G _ (VE_tl _ _ _ _ _ V1))) G hid)) (Rh (@hid _ G) (inst r1 (shf R))) R1 ->
  tcv G (ty (cc (tyc eA G _ (VE_tl _ _ _ _ _ V1))) G hid) (Rh (@hid _ G) (et (re 1))) x1 -> Tcv G (jF G hid) (accInvTy A1 R1 x1) -> pW G hid p (tAccIntro A1 R1 x1 f).
Proof.
intros Hp Hf P1 P2 P3 P4; destruct (pW_inv G hid _ _ _ Hp Hf) as (f'&Hj&H1&H2); pose proof (toIu_det _ _ _ Hf H2); subst f'.
pose proof (proj1 Hj) as Tf; pose proof (tcv_accIntro _ _ _ _ _ _ _ _ _ P1 P2 P3 P4 Tf) as I1; pose proof H1 as [A2 R2 x2 K1 K2 K3 K4 K5 K6].
pose proof (tcv_accIntro _ _ _ _ _ _ _ _ _ K2 K3 K4 K5 Tf) as I2; pose proof (tcv_refl _ _ _ _ (tcv_sym _ _ _ _ I2)) as I2r.
exact (AccW_in _ _ _ _ _ _ _ _ _ _ _ _ _ Hj H1 (mkI _ _ _ _ _ _ _ _ _ (trd_refl _ _ _ (tcv_r _ _ _ _ I1)) P1 P2 P3 P4 K6) (tcv_trans _ _ _ _ _ (trd_cv _ _ _ _ K1 I2r) (tcv_trans _ _ _ _ _ (tcv_sym _ _ _ _ I2) I1))).
Qed.
(* the environment where the proof is replaced *)
Definition rq q : env G := cons (Ent q (cS U_leaf G pF pW) tt) r1.
Lemma rq_sim q : pW G hid (et (re 0)) q -> sim re (rq q).
Proof.
intros Hq [|n]; [|exact (proj1 V1 n)]; pose proof pW_Q as HQ; split; [exact HQ|].
exact (e_trans _ _ _ _ HQ (q_trans _ _ _ _ (q_sym _ _ _ HQ) HQ) (proj2 (cst_eqE _ _ _ _ _ _ _ HQ (proj1 He 0))) (conj Hq Hq)).
Qed.
End Prf.
Lemma inst_c2 G (r : env G) t : inst r t = (upi2 (fun n => r (S (S n))) t)[(et (r 0)) .: (et (r 1))..].
Proof. rewrite <- (inst_cons2 _ _ (r 1) (r 0)); unfold inst; apply ext_term; now intros [|[|n]]. Qed.

(** * Typing of eliminations *)
Definition elI {G} (r0 : env G) A P R F x p := tAccElim (inst r0 A) (inst r0 R) (upi2 r0 P) (inst r0 F) x p.
Lemma inst_elT G (r : env G) A0 R0 P0 F0 : inst r (elT A0 R0 P0 F0) = elI (fun n => r (S (S n))) A0 P0 R0 F0 (et (r 1)) (et (r 0)).
Proof.
unfold elT, elI; unfold inst at 1; cbn [subst_term]; unfold shf, inst, upi2; rewrite !renSubst_term; f_equal; apply ext_term; try reflexivity; intros [|[|n]]; try reflexivity.
Qed.
Lemma inst_rdT G (r : env G) A0 R0 P0 F0 : inst r (rdT A0 R0 P0 F0) = accRed (inst (fun n => r (S (S n))) A0) (inst (fun n => r (S (S n))) R0) (upi2 (fun n => r (S (S n))) P0) (inst (fun n => r (S (S n))) F0) (et (r 1)) (et (r 0)).
Proof.
rewrite <- rd_eq; unfold inst at 1; rewrite accRed_sub; cbn [subst_term]; unfold shf, inst, upi2; rewrite !renSubst_term; f_equal; apply ext_term; try reflexivity; intros [|[|n]]; try reflexivity.
Qed.
Lemma inst_hyp G (r : env G) A0 R0 P0 : inst r (hypT A0 R0 P0) = elimAccHypTy (inst r A0) (inst r R0) (upi2 r P0).
Proof.
rewrite <- hyp_eq; unfold inst, upi2; set (σ := sub r); rewrite !hyp_eq; unfold hypT, ihT, relT; cbn [subst_term].
assert (U : forall t σ, subst_term (up_term_term σ) (shf t) = shf (subst_term σ t)) by (intros; apply Pred.shf_sub).
assert (E1 : forall A1 R1 t, subst_term (s1 A1 R1) (shf2 t) = shf2 t) by (intros A1 R1 t; rewrite <- (sb_shf2 t) at 2; unfold shf; rewrite !renSubst_term; now apply ext_term).
assert (E4 : forall t, subst_term s4 (shf2 t) = shf4 t) by (intros t; rewrite <- (sb_shf4 t); unfold shf; rewrite !renSubst_term; now apply ext_term).
unfold accInvTy; cbn [subst_term]; repeat change (@ren1 _ _ _ Ren_term) with ren_term; repeat change (@subst1 _ _ _ Subst_term) with subst_term; rewrite !U.
f_equal; f_equal; f_equal; [f_equal; f_equal|f_equal].
- rewrite !substSubst_term; apply ext_term; intros [|[|n]]; [reflexivity|reflexivity|]; change (shf4 (σ n) = subst_term s4 (shf2 (σ n))); now rewrite E4.
- rewrite !substSubst_term; apply ext_term; intros [|[|n]]; [cbn; repeat change (@ren1 _ _ _ Ren_term) with ren_term; repeat change (@subst1 _ _ _ Subst_term) with subst_term; now rewrite !U|reflexivity|]; change (shf2 (σ n) = subst_term (s1 (subst_term σ A0) (subst_term σ R0)) (shf2 (σ n))); now rewrite E1.
Qed.
Lemma inst_rel G (r : env G) A0 : inst r (accRelTy A0) = accRelTy (inst r A0).
Proof. unfold accRelTy, inst; cbn; repeat change (@subst1 _ _ _ Subst_term) with subst_term; repeat change (@ren1 _ _ _ Ren_term) with ren_term; now rewrite Pred.shf_sub. Qed.
(* the typing hypotheses of the rules, for one side of the congruence *)
Definition cA {G} {re : env G} (He : VE ΓI re) : term := ty (cc (tyc eA G _ (VE_tl _ _ _ _ _ (VE_tl _ _ _ _ _ He)))) G hid.
Definition cR {G} (re : env G) : term := Rh (@hid _ G) (inst (fun n => re (S n)) (shf R)).
Definition cx {G} (re : env G) : term := Rh (@hid _ G) (et (re 1)).
Definition Sd A0 R0 P0 F0 := LRf ΓI s P0 (tyc eP) /\
  (forall G (r1 : env G) (V1 : VE ΓA r1) D (w : D ⊑ G) r', sim (rste w r1) r' -> prm (x := tRel 0) (ty_wk eA) (wR eR) V1 D w r' (shf A0) (shf R0) (tRel 0)) /\
  forall G (r0 : env G), VE Γ r0 -> Tcv (ct G ,, inst r0 A0 @ set ,, accMotTy (inst r0 A0) (inst r0 R0) @ set) (upi2 r0 P0) (upi2 r0 P0) /\ ttm G (elimAccHypTy (inst r0 A0) (inst r0 R0) (upi2 r0 P0)) (inst r0 F0).
Lemma HP1 : LRf ΓI s P (tyc eP). Proof. intros X z Hz; exact (proj1 (ty_ok eP _ _ Hz)). Qed.
Lemma HP2 : LRf ΓI s P' (tyc eP). Proof. intros X z Hz; exact (proj1 (proj2 (ty_ok eP _ _ Hz))). Qed.
Lemma cen A0 R0 P0 F0 (W : Sd A0 R0 P0 F0) G (re re' : env G) (He : VE ΓI re) : sim re re' -> Tcv G (cA He) (inst (fun n => re' (S (S n))) A0) /\ tcv G (accRelTy (cA He)) (cR re) (inst (fun n => re' (S (S n))) R0) /\
  tcv G (cA He) (cx re) (et (re' 1)) /\ Tcv G (jF He G hid) (accInvTy (inst (fun n => re' (S (S n))) A0) (inst (fun n => re' (S (S n))) R0) (et (re' 1))).
Proof.
intros Hs; pose proof (VE_tl _ _ _ _ _ He) as V1; assert (S1 : sim (rste hid (fun n => re (S n))) (fun n => re' (S n))) by exact (sim_trans _ _ _ _ (sim_id _ _ (proj1 V1)) (fun n => Hs (S n))).
pose proof (proj1 (proj2 W) _ _ (VE_tl _ _ _ _ _ He) _ hid _ S1) as (K1&K2&K3&K4); rewrite (inst_x _ shift _ A0) in K1, K4; rewrite (inst_x _ shift _ R0) in K2, K4; exact (conj K1 (conj K2 (conj K3 K4))).
Qed.
Lemma cen_acc A0 R0 P0 F0 (W : Sd A0 R0 P0 F0) G (re re' : env G) (He : VE ΓI re) : sim re re' -> Tcv G (tAcc (cA He) (cR re) (cx re)) (tAcc (inst (fun n => re' (S (S n))) A0) (inst (fun n => re' (S (S n))) R0) (et (re' 1))).
Proof. intros Hs; destruct (cen _ _ _ _ W _ _ _ He Hs) as (K1&K2&K3&_); exact (Tcv_tm _ _ _ _ (tcv_acc _ _ _ _ _ _ _ K1 K2 K3)). Qed.
Lemma mtq A0 R0 P0 F0 (W : Sd A0 R0 P0 F0) G (re : env G) (He : VE ΓI re) q : pW He G hid (et (re 0)) q -> Tcv G (inst re P) (upi2 (fun n => re (S (S n))) P0)[q .: (et (re 1))..].
Proof. intros H; pose proof (TS2 _ _ _ _ _ HP1 (proj1 W) _ _ _ He (rq_sim He q H)) as K; rewrite (inst_c2 _ (rq He q) P0) in K; exact K. Qed.
Lemma elI_red A0 R0 P0 F0 (W : Sd A0 R0 P0 F0) G (re : env G) (He : VE ΓI re) n : trd G (tAcc (cA He) (cR re) (cx re)) (et (re 0)) n -> pW He G hid (et (re 0)) n ->
  trd G (inst re P) (elI (fun n => re (S (S n))) A0 P0 R0 F0 (et (re 1)) (et (re 0))) (elI (fun n => re (S (S n))) A0 P0 R0 F0 (et (re 1)) n).
Proof.
intros Hn Hp; destruct (cen _ _ _ _ W _ _ _ He (proj1 He)) as (K1&K2&K3&K4); destruct (proj2 (proj2 W) _ _ (VE_2 _ _ He)) as [W1 W2].
pose proof (mtq _ _ _ _ W _ _ He _ (pW_e He _ (proj1 He))) as M1; pose proof (mtq _ _ _ _ W _ _ He _ Hp) as M2.
refine (trd_conv _ _ _ _ _ _ (Tcv_sym _ _ _ M1)).
exact (trd_accElim _ _ _ _ _ _ _ _ (Tcv_r _ _ _ K1) (ttm_conv _ _ _ _ (tcv_r _ _ _ _ K2) (RelT_cv _ _ _ K1)) W1 W2 (ttm_conv _ _ _ _ (tcv_r _ _ _ _ K3) K1)
  (trd_conv _ _ _ _ _ Hn (cen_acc _ _ _ _ W _ _ _ He (proj1 He))) (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ M1) M2)).
Qed.
Lemma elI_beta A0 R0 P0 F0 (W : Sd A0 R0 P0 F0) G (re : env G) (He : VE ΓI re) f (rd := accRed (inst (fun n => re (S (S n))) A0) (inst (fun n => re (S (S n))) R0) (upi2 (fun n => re (S (S n))) P0) (inst (fun n => re (S (S n))) F0) (et (re 1)) f) :
  toIu (et (re 0)) f -> ttm G (inst re P) rd -> trd G (inst re P) (elI (fun n => re (S (S n))) A0 P0 R0 F0 (et (re 1)) (et (re 0))) rd.
Proof.
intros Hf Hrd; pose proof (pW_e He _ (proj1 He)) as Hp; destruct (pW_inv He G hid _ _ _ Hp Hf) as (f'&_&[A2 R2 x2 K1 K2 K3 K4 K5 K6]&_); clear f'.
pose proof (pW_in He _ _ _ _ _ Hp Hf K2 K3 K4 K5) as I2; destruct (cen _ _ _ _ W _ _ _ He (proj1 He)) as (C1&C2&C3&C4); pose proof (pW_in He _ _ _ _ _ Hp Hf C1 C2 C3 C4) as I0.
pose proof (mtq _ _ _ _ W _ _ He _ I2) as M2; pose proof (mtq _ _ _ _ W _ _ He _ I0) as M0; destruct (proj2 (proj2 W) _ _ (VE_2 _ _ He)) as [W1 W2].
refine (trd_trans _ _ _ _ _ (elI_red _ _ _ _ W _ _ He _ K1 I2) (trd_conv _ _ _ _ _ _ (Tcv_sym _ _ _ M2))); unfold elI, rd.
refine (trd_accBeta _ _ _ _ _ _ _ _ _ _ (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ C1) K2) (tcv_conv _ _ _ _ _ (tcv_trans _ _ _ _ _ (tcv_sym _ _ _ _ C2) K3) (RelT_cv _ _ _ C1))
  (tcv_conv _ _ _ _ _ (tcv_trans _ _ _ _ _ (tcv_sym _ _ _ _ C3) K4) C1) W1 W2 (ttm_conv _ _ _ _ K6 C4) (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ C4) K5) (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ M0) M2) (ttm_conv _ _ _ _ Hrd M0)).
Qed.
(* both sides *)
Lemma sd_l : Sd A R P F.
Proof.
split; [exact HP1|split; [intros G r1 V1 D w r' Hs; exact (prm_l (ty_wk eA) (wR eR) ev0 V1 _ w _ Hs)|]]; intros G r0 H0.
pose proof (Tcv_l _ _ _ (ty_tcv _ _ _ _ eA _ _ _ H0 (proj1 H0))) as K; split.
- refine (Tcv_l _ _ _ (under2_ty _ _ _ _ _ _ _ _ _ _ (fun G r H => proj1 (ty_ok eA G r H)) (fun G r H => proj1 (ty_ok eI G r H)) eP _ _ _ _ _ H0 (proj1 H0) K _)).
  pose proof (Tcv_l _ _ _ (under_ty _ _ _ _ _ _ _ (fun G r H => proj1 (ty_ok eA G r H)) eI _ _ _ _ H0 (proj1 H0) K)) as K'.
  refine (eq_ind _ (fun z => Tcv _ z _) K' _ _); exact (f_equal2 (fun a b => tAcc a b (tRel 0)) (upi_shf _ r0 A) (upi_shf _ r0 R)).
- rewrite <- inst_hyp; exact (tcv_l _ _ _ _ (tm_tcv _ _ _ _ _ eF _ _ _ H0 (proj1 H0))).
Qed.
Lemma sd_r : Sd A' R' P' F'.
Proof.
split; [exact HP2|split; [intros G r1 V1 D w r' Hs; exact (prm_r (ty_wk eA) (wR eR) ev0 V1 _ w _ Hs)|]]; intros G r0 H0.
pose proof (Tcv_sym _ _ _ (ty_tcv _ _ _ _ eA _ _ _ H0 (proj1 H0))) as K; split.
- refine (Tcv_r _ _ _ (under2_ty _ _ _ _ _ _ _ _ _ _ (fun G r H => proj1 (ty_ok eA G r H)) (fun G r H => proj1 (ty_ok eI G r H)) eP _ _ _ _ _ H0 (proj1 H0) K _)).
  pose proof (Tcv_sym _ _ _ (under_ty _ _ _ _ _ _ _ (fun G r H => proj1 (ty_ok eA G r H)) eI _ _ _ _ H0 (proj1 H0) K)) as K'.
  refine (eq_ind _ (fun z => Tcv _ z _) K' _ _); exact (f_equal2 (fun a b => tAcc a b (tRel 0)) (upi_shf _ r0 A') (upi_shf _ r0 R')).
- rewrite <- inst_hyp; exact (ttm_conv _ _ _ _ (tcv_r _ _ _ _ (tm_tcv _ _ _ _ _ eF _ _ _ H0 (proj1 H0))) (ty_tcv _ _ _ _ eH _ _ _ H0 (proj1 H0))).
Qed.
(* eliminations of neutral proofs *)
Lemma pW_N G (re : env G) (He : VE ΓI re) q q' : N0r G (tAcc (cA He) (cR re) (cx re)) q q' -> pW He G hid q q'.
Proof. intros N; unfold pW, aW, AW, AccW; apply acN; exact N. Qed.
Lemma elI_N G (re re' : env G) (He : VE ΓI re) : sim re re' -> N0r G (tAcc (cA He) (cR re) (cx re)) (et (re 0)) (et (re' 0)) ->
  N0r G (inst re P) (elI (fun n => re (S (S n))) A P R F (et (re 1)) (et (re 0))) (elI (fun n => re' (S (S n))) A' P' R' F' (et (re' 1)) (et (re' 0))).
Proof.
intros Hs N; pose proof (VE_sim _ _ _ _ He Hs) as He'; pose proof N as [n n' H H' K].
pose proof (cen_acc _ _ _ _ sd_l _ _ _ He (proj1 He)) as T0; pose proof (Tcv_trans _ _ _ _ (cen_acc _ _ _ _ sd_l _ _ _ He Hs) (Tcv_sym _ _ _ (cen_acc _ _ _ _ sd_l _ _ _ He' (proj1 He')))) as T1.
assert (Nn : N0r G (tAcc (cA He) (cR re) (cx re)) (et (re 0)) n) by exact (N0i _ _ _ _ n n H (trd_refl _ _ _ (trd_r _ _ _ _ H)) (ncv_trans _ _ _ _ _ K (ncv_sym _ _ _ _ K))).
assert (Nn' : N0r G (tAcc (cA He') (cR re') (cx re')) (et (re' 0)) n').
{ refine (N0_conv _ _ _ _ _ (N0i _ _ _ _ n' n' H' (trd_refl _ _ _ (trd_r _ _ _ _ H')) (ncv_trans _ _ _ _ _ (ncv_sym _ _ _ _ K) K)) T1). }
pose proof (pW_N _ _ He _ _ Nn) as W1; pose proof (pW_N _ _ He' _ _ Nn') as W2; pose proof (mtq _ _ _ _ sd_l _ _ He _ W1) as M1; pose proof (mtq _ _ _ _ sd_r _ _ He' _ W2) as M2.
pose proof (TS2 _ _ _ _ _ HP1 HP1 _ _ _ He Hs) as TP; pose proof (VE_2 _ _ He) as H0.
refine (N0i _ _ _ _ _ _ (elI_red _ _ _ _ sd_l _ _ He _ H W1) (trd_conv _ _ _ _ _ (elI_red _ _ _ _ sd_r _ _ He' _ (trd_conv _ _ _ _ _ H' T1) W2) (Tcv_sym _ _ _ TP)) (ncv_conv _ _ _ _ _ _ (Tcv_sym _ _ _ M1))).
destruct (cen _ _ _ _ sd_l _ _ _ He (proj1 He)) as (C1&C2&C3&_), (cen _ _ _ _ sd_l _ _ _ He Hs) as (D1&D2&D3&_).
pose proof (tm_tcv _ _ _ _ _ eF _ _ _ H0 (fun n => Hs (S (S n)))) as KF; rewrite inst_hyp in KF; pose proof (ty_tcv _ _ _ _ eH _ _ _ H0 (fun n => Hs (S (S n)))) as KH; rewrite !inst_hyp in KH.
refine (ncv_accElim _ _ _ _ _ _ _ _ _ _ _ _ _ (ty_tcv _ _ _ _ eA _ _ _ H0 (fun n => Hs (S (S n)))) _ _ (proj1 (proj2 (proj2 sd_r) _ _ (VE_2 _ _ He'))) KH KF _ (ncv_conv _ _ _ _ _ K T0) (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ M1) (Tcv_trans _ _ _ _ TP M2))).
- pose proof (tm_tcv _ _ _ _ _ eR _ _ _ H0 (fun n => Hs (S (S n)))) as L; rewrite inst_rel in L; exact L.
- pose proof (Tcv_l _ _ _ (ty_tcv _ _ _ _ eA _ _ _ H0 (proj1 H0))) as K0.
  refine (under2_ty _ _ _ _ _ _ _ _ _ _ (fun G r H => proj1 (ty_ok eA G r H)) (fun G r H => proj1 (ty_ok eI G r H)) eP _ _ _ _ _ H0 (fun n => Hs (S (S n))) K0 _).
  pose proof (Tcv_l _ _ _ (under_ty _ _ _ _ _ _ _ (fun G r H => proj1 (ty_ok eA G r H)) eI _ _ _ _ H0 (proj1 H0) K0)) as K'.
  refine (eq_ind _ (fun z => Tcv _ z _) K' _ _); exact (f_equal2 (fun a b => tAcc a b (tRel 0)) (upi_shf _ _ A) (upi_shf _ _ R)).
- exact (tcv_conv _ _ _ _ _ (tcv_trans _ _ _ _ _ (tcv_sym _ _ _ _ C3) D3) C1).
Qed.

(** * One step of the recursion *)
(* the shape of proofs is decidable *)
Lemma prf_dec G (re : env G) (He : VE ΓI re) : wn (et (re 0)) -> { f | toIu (et (re 0)) f } + { N0r G (tAcc (cA He) (cR re) (cx re)) (et (re 0)) (et (re 0)) }.
Proof.
intros Hw; pose proof (pW_e He _ (proj1 He)) as Hp; set (p := et (re 0)) in *; destruct (wh p Hw) as (n&Wn&Rn).
assert (S1 : (exists f, toIu p f) \/ N0r G (tAcc (cA He) (cR re) (cx re)) p p) by (destruct Hp as [N|f f' H _ _ _]; [now right|left; exact (ex_intro _ f (toI_u _ _ _ _ _ _ H))]).
assert (D1 : { f & ∑ A0 R0 x1, n = tAccIntro A0 R0 x1 f } + { forall A0 R0 x1 f, n <> tAccIntro A0 R0 x1 f }).
{ destruct n; try (right; intros; discriminate); left; eexists; do 3 eexists; reflexivity. }
destruct D1 as [(f&A0&R0&x1&e)|D1].
- left; exists f; exists A0, R0, x1; constructor; rewrite <- e; exact Rn.
- right; destruct S1 as [[f (A0&R0&x1&[RI])]|N]; [|exact N].
  destruct (D1 A0 R0 x1 f); exact (Pred.wh_det _ _ _ Rn RI Wn ltac:(constructor)).
Defined.
Lemma up4_two P0 : (up4 P0)[(tRel 0) .: (tRel 1)..] = P0.
Proof. rewrite !renSubst_term; apply idSubst_term; now intros [|[|n]]. Qed.
Notation cP He := (cc (tyc eP _ _ He)).
(* neutral proofs *)
Section Neu.
Context {G : con} {re : env G} (He : VE ΓI re) (N : N0r G (tAcc (cA He) (cR re) (cx re)) (et (re 0)) (et (re 0))).
Lemma neu_s D (w : D ⊑ G) r' : sim (rste w re) r' -> N0r D (tAcc (cA (VE_rst _ _ _ _ w He)) (cR (rste w re)) (cx (rste w re))) (et (rste w re 0)) (et (r' 0)).
Proof.
intros Hs; pose proof (pW_e (VE_rst _ _ _ _ w He) _ Hs) as K; destruct K as [N'|f f' H _ _ _]; [exact N'|].
destruct (toIu_ne _ _ _ _ _ (N0_Rh _ _ w _ _ _ N) (toI_u _ _ _ _ _ _ H)).
Qed.
Lemma neu_el D (w : D ⊑ G) r' : sim (rste w re) r' -> N0r D (ty (cP He) D w) (Rh w (inst re (elT A R P F))) (inst r' (elT A R P F)) /\ N0r D (ty (cP He) D w) (Rh w (inst re (elT A' R' P' F'))) (inst r' (elT A' R' P' F')) /\
  N0r D (ty (cP He) D w) (Rh w (inst re (elT A R P F))) (inst r' (elT A' R' P' F')).
Proof.
intros Hs; pose proof (VE_rst _ _ _ _ w He) as Hw; pose proof (VE_sim _ _ _ _ Hw Hs) as He'; pose proof (proj1 Hw) as Ow; pose proof (proj1 He') as O'.
assert (K : forall r1 r2 (V1 : VE ΓI r1), sim (rste w re) r1 -> sim r1 r2 -> N0r D (ty (cP He) D w) (inst r1 (elT A R P F)) (inst r2 (elT A' R' P' F'))).
{ intros r1 r2 V1 S1 S2; rewrite !inst_elT; refine (N0_conv _ _ _ _ _ (elI_N _ r1 r2 V1 S2 _) (LR_TS _ _ _ _ _ _ (HP1 _ _ He) (proj1 He) D w _ S1)).
  pose proof (neu_s D w r1 S1) as N1; pose proof (neu_s D w r2 (sim_trans _ _ _ _ S1 S2)) as N2.
  refine (N0_conv _ _ _ _ _ (N0_trans _ _ _ _ _ (N0_sym _ _ _ _ N1) N2) _).
  exact (Tcv_trans _ _ _ _ (cen_acc _ _ _ _ sd_l _ _ _ (VE_rst _ _ _ _ w He) S1) (Tcv_sym _ _ _ (cen_acc _ _ _ _ sd_l _ _ _ V1 (proj1 V1)))). }
pose proof (K _ _ Hw Ow Hs) as K1; pose proof (K _ _ He' Hs O') as K2; pose proof (K _ _ Hw Ow Ow) as K3; rewrite inst_rst in K1; repeat rewrite inst_rst in K3.
split; [exact (N0_trans _ _ _ _ _ K1 (N0_sym _ _ _ _ K2))|split; [exact (N0_trans _ _ _ _ _ (N0_sym _ _ _ _ K3) K1)|exact K1]].
Qed.
Lemma KA_neu : V2 re (elT A R P F) (elT A' R' P' F') (cP He) (dvt (cP He) (inst re (elT A R P F))).
Proof.
pose proof (LR_wf _ _ _ _ _ _ (HP1 _ _ He)) as Hc; pose proof (sim_id _ _ (proj1 He)) as Hi.
assert (Ns : NEs re (tRel 0)) by (intros D w r' Hs; exact (N0_neu1 _ _ _ _ (neu_s D w r' Hs))).
destruct (neu_el G hid re Hi) as (K1&K2&K3); rewrite Rh_id in K1, K2, K3.
assert (S1 : NS re (elT A R P F) (cP He)) by (intros D w r' Hs; exact (proj1 (neu_el D w r' Hs))).
assert (S2 : NS re (elT A' R' P' F') (cP He)) by (intros D w r' Hs; exact (proj1 (proj2 (neu_el D w r' Hs)))).
pose proof (N0_sym _ _ _ _ K3) as K3'.
split; [|split; [|exact (T_neu _ _ _ _ _ _ Hc K1 K3')]].
- refine (Vd_neu _ _ _ _ _ _ (proj1 He) Hc S1 (fun v => neAcc s _ _ _ _ _ _ _ _ _ (cP He) _ _ _ Ns _ S1) K1); rewrite up4_two; exact (HP1 _ _ He).
- refine (Vd_neu _ _ _ _ _ _ (proj1 He) Hc S2 (fun v => neAcc s _ _ _ _ _ _ _ _ _ (cP He) _ _ _ Ns _ S2) K3'); rewrite up4_two; exact (HP2 _ _ He).
Qed.
End Neu.
(* introductions: the environment of the argument, and the reduct *)
Section Intro.
Context {G : con} {re : env G} (He : VE ΓI re) {f : term} (Hf : toIu (et (re 0)) f).
Notation r1 := (fun n => re (S n)). Notation V1 := (VE_tl _ _ _ _ _ He).
Notation cV0 := (cc (tyc eV G r1 V1)).
Lemma f_ok : okE (Ent f cV0 tt).
Proof.
destruct (pW_inv He G hid _ _ _ (pW_e He _ (proj1 He)) Hf) as (f'&Hj&_&H2); pose proof (toIu_det _ _ _ Hf H2); subst f'.
exact (conj (LR_wf _ _ _ _ _ _ (proj1 (ty_ok eV _ _ V1))) (conj Hj Hj)).
Qed.
Definition rf : env G := cons (Ent f cV0 tt) r1.
Lemma Vf : VE ΓF rf. Proof. exact (VE_cons _ _ _ _ _ _ cV0 _ _ V1 (proj1 (ty_ok eV _ _ V1)) f_ok). Qed.
Lemma jW_cand : cand (jF He) (jW He).
Proof. exact (proj1 (LR_wf _ _ _ _ _ _ (proj1 (ty_ok eV _ _ V1)))). Qed.
Lemma jF_rf : Tcv G (jF He G hid) (jF He G hid). Proof. exact (Tcv_l _ _ _ (proj2 (proj2 (proj2 (cen _ _ _ _ sd_l _ _ _ He (proj1 He)))))). Qed.
Lemma jF_h : Tcv G (jF He G hid) (Rh (@hid _ G) (jF He G hid)). Proof. rewrite Rh_id; exact jF_rf. Qed.
Lemma inst_2 D (r : env D) t : inst r (shf2 t) = inst (fun n => r (S (S n))) t. Proof. rewrite !inst_x; reflexivity. Qed.
(* the arguments in related environments *)
Lemma f_rel D (w : D ⊑ G) r' : sim (rste w re) r' -> exists f', toIu (et (r' 0)) f' /\ jW He D w (Rh w f) f'.
Proof.
intros Hs; pose proof (pW_s He D w (r' 0) (Hs 0)) as K; destruct (pW_inv He G hid _ _ _ (pW_e He _ (proj1 He)) Hf) as (_&_&H1&_).
destruct (pW_inv He D w _ _ _ K (toI_u _ _ _ _ _ _ (toI_ren _ _ w _ _ _ _ _ H1))) as (f'&K1&_&K2); exact (ex_intro _ f' (conj K2 K1)).
Qed.
Lemma IRS_ok A0 R0 P0 F0 (W : Sd A0 R0 P0 F0) : IRS re (shf2 A0) (shf2 R0) (tRel 1) (tRel 0) (jF He G hid) f (jW He).
Proof.
assert (J : forall D (w : D ⊑ G) r', sim (rste w re) r' -> Tcv D (jF He D w) (LR.Iv r' (shf2 A0) (shf2 R0) (tRel 1))).
{ intros D w r' Hs; pose proof (proj1 (proj2 W) _ _ V1 _ w (fun n => r' (S n)) (fun n => Hs (S n))) as (_&_&_&K); unfold LR.Iv; rewrite !inst_2; rewrite !(inst_x _ shift) in K; exact K. }
pose proof (J G hid re (sim_id _ _ (proj1 He))) as J0; split; [exact J0|split; [|split; [exact (proj1 (proj2 f_ok))|split; [exact Hf|]]]].
- refine (cand_cv _ (jF He) (tmf (jF He G hid)) _ jF_h jW_cand).
- intros D w r' Hs; split; [|exact (f_rel D w r' Hs)]; rewrite (fn (jF He) G hid D w); exact (J D w r' Hs).
Qed.
Notation fe := (accE (jF He G hid) f (jW He)).
Lemma fe_eq : eqE (Ent f cV0 tt) fe.
Proof.
split; [|exact (proj2 f_ok)]; exact (cS_Q _ (jF He) (tmf (jF He G hid)) _ _ jW_cand (eqr_refl _ _) jF_h).
Qed.
Definition rd1 A0 R0 P0 F0 := accRed (shf (shf2 A0)) (shf (shf2 R0)) (ren_term (up2 shift) (up4 P0)) (shf (shf2 F0)) (shf (tRel 1)) (tRel 0).
Lemma rd1_eq A0 R0 P0 F0 : rd1 A0 R0 P0 F0 = ren_term (upRen_term_term shift) (rdT A0 R0 P0 F0).
Proof.
unfold rd1; rewrite <- rd_eq, accRed_ren; cbn [ren_term]; unfold shf; rewrite !renRen_term; f_equal; apply extRen_term; now intros [|[|n]].
Qed.
Lemma red_i A0 R0 P0 F0 (W : Sd A0 R0 P0 F0) : red re (elT A0 R0 P0 F0) (Some fe) (rd1 A0 R0 P0 F0).
Proof. exact (rI _ _ _ _ _ _ _ _ _ _ (IRS_ok _ _ _ _ W)). Qed.
Lemma red_inv D (r : env D) t o u : red r t o u -> match t with tAccElim A0 R0 P0 F0 b p => exists T' f' C', IRS r A0 R0 b p T' f' C' /\ o = Some (accE T' f' C') | _ => True end.
Proof. intros []; try exact Logic.I; do 3 eexists; split; [eassumption|reflexivity]. Qed.
Lemma TR_i A0 R0 P0 F0 (W : Sd A0 R0 P0 F0) z : Vd rf (rdT A0 R0 P0 F0) (cP He) z -> TR re (elT A0 R0 P0 F0) (Some fe) (rd1 A0 R0 P0 F0) (cP He).
Proof.
intros Hv D w r' o' Hs _ Hr; pose proof (red_inv _ _ _ _ _ Hr) as (T'&f'&C'&HI&->); clear Hr; cbn [shr].
pose proof (VE_sim _ _ _ _ (VE_rst _ _ _ _ w He) Hs) as He'; pose proof (LR_wf _ _ _ _ _ _ (HP1 _ _ He)) as Hc.
destruct (f_rel D w r' Hs) as (g&Hg&Jg); pose proof (toIu_det _ _ _ Hg (proj1 (proj2 (proj2 (proj2 HI))))); subst g.
pose (rf' := cons (Ent f' (rc w cV0) tt) (fun n => r' (S n))).
assert (S' : sim (rste w rf) rf').
{ intros [|n]; [|exact (Hs (S n))]; exact (conj (Q_rst _ _ _ _ _ _ w (proj1 f_ok)) (conj Jg Jg)). }
assert (E : inst (ext (Some (accE T' f' C')) r') (ren_term (upRen_term_term id) (rd1 A0 R0 P0 F0)) = inst rf' (rdT A0 R0 P0 F0)).
{ rewrite rd1_eq, !inst_x; unfold inst; apply ext_term; now intros [|n]. }
rewrite E; pose proof (escape _ _ _ (Q_rst _ _ _ _ _ _ w Hc) (proj2 (proj2 Hv) D w rf' S')) as K; rewrite ty_rc in K; apply tcv_r in K.
pose proof (LR_TS _ _ _ _ _ _ (HP1 _ _ He) (proj1 He) D w r' Hs) as KT; rewrite inst_rdT in K |- *; rewrite inst_elT.
exact (trd_conv _ _ _ _ _ (elI_beta _ _ _ _ W _ _ He' f' Hg (ttm_conv _ _ _ _ K (Tcv_sym _ _ _ KT))) KT).
Qed.
(* the value of the reduct is that of the eliminator *)
Lemma red_V2 z : V2 rf (rdT A R P F) (rdT A' R' P' F') (cP He) z -> V2 re (elT A R P F) (elT A' R' P' F') (cP He) z.
Proof.
intros H; pose proof (LR_wf _ _ _ _ _ _ (HP1 _ _ He)) as Hc; pose proof (eqE_r _ _ _ fe_eq) as Oe.
assert (Hs : sim (ext (Some fe) re) (ext (Some fe) re)) by (apply sim_cons; [exact Oe|exact (proj1 He)]).
refine (V2_red2 _ _ _ _ (Some fe) (Some fe) _ _ _ _ _ (proj1 He) Hc Hs (red_i _ _ _ _ sd_l) (red_i _ _ _ _ sd_r) (TR_i _ _ _ _ sd_l z (proj1 H)) (fun _ => TR_i _ _ _ _ sd_r z (proj1 (proj2 H))) _).
rewrite !rd1_eq; refine (V2_ren _ rf _ _ _ _ _ G hid (upRen_term_term shift) _ _ _ _ (proj1 Vf) Hs Hc _ H _).
- intros [|n]; [exact (eqE_trans _ _ _ _ (rstE_id _ _ f_ok) fe_eq)|exact (rstE_id _ _ (proj1 He (S n)))].
- rewrite Rh_id; pose proof (proj1 (proj2 (proj1 H))) as K; pose proof (EQ_hid _ _ _ _ Hc K) as M; exact M.
Qed.
End Intro.

(** * The recursion *)
Notation HA2 := (fun G r H => proj1 (ty_ok eA2 G r H)). Notation Hrel := (fun G r H => proj1 (ty_ok erel G r H)).
Definition eP4 : ETy Γ4 s (subst_term s4 P) (subst_term s4 P') := ty_sub es4 eP.
Definition eI3 : ETy Γ3 s (tProd (relT R) (subst_term s4 P)) (tProd (relT R') (subst_term s4 P')) := ty_pi erel eP4.
Notation HP4 := (fun G r H => proj1 (ty_ok eP4 G r H)). Notation HI3 := (fun G r H => proj1 (ty_ok eI3 G r H)).
Definition KV {G} {re : env G} (He : VE ΓI re) (z : cV (tyc eP G re He) G hid) : Prop := V2 re (elT A R P F) (elT A' R' P' F') (cP He) z.
Section Rec.
Context {G : con} {re : env G} (He : VE ΓI re) {f : term} (Hf : toIu (et (re 0)) f).
Notation r1 := (fun n => re (S n)). Notation rf := (rf He (f := f)). Notation Vf := (Vf He Hf).
Context (Z : forall X (u : X ⊑ G) (r4 : env X) (V4 : VE Γ4 r4), et (r4 2) = Rh u f -> sim (rste u r1) (fun n => r4 (S (S (S n)))) -> { z | KV (proj1 (es_ok es4 V4)) z }).
Section Args.
Context {X} (u : X ⊑ G) {y : term} {vy : cV (tyc eA2 G rf Vf) X u} (k : okE (Ex y (tyc eA2 G rf Vf) u vy)) {Y} (z : Y ⊑ X).
Notation V3 := (bnd_VE HA2 Vf u k).
Context {q : term} {vq : cV (tyc erel X _ V3) Y z} (kq : okE (Ex q (tyc erel X _ V3) z vq)).
Lemma arg_e : et (bnd (tyc erel) V3 Y z q vq 2) = Rh (z ∘ u) f. Proof. exact (Rh_comp _ _ _ z u f). Qed.
Lemma arg_s : sim (rste (z ∘ u) r1) (fun n => bnd (tyc erel) V3 Y z q vq (S (S (S n)))).
Proof. intros n; exact (eqE_sym _ _ _ (rstE_comp _ _ _ z u _ (proj1 (VE_tl _ _ _ _ _ He) n))). Qed.
Definition argv := Z Y (z ∘ u) _ (bnd_VE Hrel V3 z kq) arg_e arg_s.
End Args.
Definition ihv3 X (u : X ⊑ G) y vy (k : okE (Ex y (tyc eA2 G rf Vf) u vy)) : cV (tyc eI3 X _ (bnd_VE HA2 Vf u k)) X hid :=
  pin s (G := X) (V := cV (mkCd (Pi Hrel (tyc eP4) (subst_term s4 P) (bnd_VE HA2 Vf u k)))) (fun Y z q vq kq => proj1_sig (argv u k z kq)).
Definition ihv : cV (tyc eIh G rf Vf) G hid := pin s (G := G) (V := cV (mkCd (Pi HA2 (tyc eI3) (tProd (relT R) (subst_term s4 P)) Vf))) (fun X u y vy k => ihv3 X u y vy k).
Lemma TS_h {D} (r : env D) A0 s0 V (c : bcode D V) : okenv r -> LR s0 D r A0 _ c -> TS r A0 (rc hid c).
Proof. intros Hr H; exact (LR_TS _ _ _ _ _ _ (LR_Q _ _ _ _ _ _ _ _ Hr H (q_sym _ _ _ (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H)))) Hr). Qed.
Lemma ihv3_V2 X (u : X ⊑ G) y vy (k : okE (Ex y (tyc eA2 G rf Vf) u vy)) :
  V2 (bnd (tyc eA2) Vf X u y vy) (tLambda (relT R) (subst_term s4 (elT A R P F))) (tLambda (relT R') (subst_term s4 (elT A' R' P' F'))) (cc (tyc eI3 X _ (bnd_VE HA2 Vf u k))) (ihv3 X u y vy k).
Proof.
pose proof (bnd_VE HA2 Vf u k) as V3; pose proof (proj1 V3) as O3; destruct (Pi_ok Hrel _ _ HP4 _ _ (bnd_VE HA2 Vf u k)) as [Hc _].
refine (in_V2 _ s (S_Q _ _ _ _ _ _ Hc) (Pi_plo Hrel _ _ HP4 _ _ (bnd_VE HA2 Vf u k)) _ _ _ _ _).
refine (ll_V2 _ _ _ _ hid _ (cc (tyc erel X _ (bnd_VE HA2 Vf u k))) _ _ _ _ _ _ _ _ Hc O3 (TS_h _ _ _ _ _ O3 (Hrel _ _ _)) (TS_h _ _ _ _ _ O3 (proj1 (proj2 (ty_ok erel _ _ _)))) _).
intros Y z q vq kq _; pose (V4 := bnd_VE Hrel (bnd_VE HA2 Vf u k) z kq); destruct (proj2 (es_ok es4 V4)) as (S1&re'&Hs&S2).
exact (V2_sub _ _ _ _ _ _ _ _ _ _ _ (LR_wf _ _ _ _ _ _ (HP1 _ _ (proj1 (es_ok es4 V4)))) (proj1 V4) Hs S1 S2 (proj2_sig (argv u k z kq))).
Qed.
Lemma ihv_V2 : V2 rf (ihL A R P F) (ihL A' R' P' F') (cc (tyc eIh G rf Vf)) ihv.
Proof.
pose proof (proj1 Vf) as O; destruct (Pi_ok HA2 _ _ HI3 _ _ Vf) as [Hc _].
refine (in_V2 _ s (S_Q _ _ _ _ _ _ Hc) (Pi_plo HA2 _ _ HI3 _ _ Vf) _ _ _ _ _).
refine (ll_V2 _ _ _ _ hid _ (cc (tyc eA2 G _ Vf)) _ _ _ _ _ _ _ _ Hc O (TS_h _ _ _ _ _ O (HA2 _ _ _)) (TS_h _ _ _ _ _ O (proj1 (proj2 (ty_ok eA2 _ _ _)))) _).
intros X u y vy k _; exact (ihv3_V2 X u y vy k).
Qed.
(* the code of the result is that of the motive *)
Notation HIh := (fun G r H => proj1 (ty_ok eIh G r H)). Notation HB1 := (fun G r H => proj1 (ty_ok (ty_wk (s' := s) (C := ihT A R P) eB) G r H)).
Lemma ihv_ok : okE (Ex (inst rf (ihL A R P F)) (tyc eIh G rf Vf) hid ihv).
Proof. exact (arg_ok HIh Vf _ _ (proj1 (V2_rhid _ _ _ _ _ _ _ (proj1 Vf) (LR_wf _ _ _ _ _ _ (HIh _ _ Vf)) ihv_V2))). Qed.
Lemma res_Q : Q (cc (tyc (ty_wk (s' := s) (C := ihT A R P) eB) G _ (bnd_VE HIh Vf hid ihv_ok))) (cP He).
Proof.
set (V' := VE_tl _ _ _ _ _ (bnd_VE HIh Vf hid ihv_ok)); set (E := esE es1 V'); pose (VE1 := proj1 (es_ok es1 V')); pose proof (proj1 VE1) as OE; pose proof (proj1 He) as O.
assert (S1 : sim r1 (fun n => E (S n))).
{ intros [|n]; [|exact (eqE_sym _ _ _ (rstE_id _ _ (O (S (S n)))))].
  exact (eqE_trans _ _ _ _ (eqE_sym _ _ _ (rstE_id _ _ (O 1))) (cst_eqE _ _ _ _ _ _ _ _ (eqE_rst _ _ hid _ _ (O 1)))). }
assert (S0 : sim re E).
{ intros [|n]; [|exact (S1 n)]; pose proof (OE 0) as [Q0 T0].
  assert (Hi : sim re (rste hid re)) by (intros n; exact (eqE_sym _ _ _ (rstE_id _ _ (O n)))).
  destruct (cen _ _ _ _ sd_l _ _ _ He Hi) as (C1&C2&C3&C4); pose proof (pW_in He _ _ _ _ _ (pW_e He _ O) Hf C1 C2 C3 C4) as I0.
  assert (e : et (E 0) = tAccIntro (inst (fun n => rste hid re (S (S n))) A) (inst (fun n => rste hid re (S (S n))) R) (et (rste hid re 1)) f).
  { change (inst (rste hid rf) (tAccIntro (shf2 A) (shf2 R) (tRel 1) (tRel 0)) = tAccIntro (inst (fun n => rste hid re (S (S n))) A) (inst (fun n => rste hid re (S (S n))) R) (et (rste hid re 1)) f).
    change (tAccIntro (inst (rste hid rf) (shf2 A)) (inst (rste hid rf) (shf2 R)) (et (rste hid re 1)) (Rh (@hid _ G) f) = tAccIntro (inst (fun n => rste hid re (S (S n))) A) (inst (fun n => rste hid re (S (S n))) R) (et (rste hid re 1)) f).
    rewrite !inst_2, Rh_id; reflexivity. }
  rewrite <- e in I0; pose proof (rq_sim He _ I0 0) as K0; refine (eqE_trans _ _ _ _ K0 _).
  assert (Qc : Q (ec (E 0)) (cS U_leaf G (pF He) (pW He))).
  { exact (q_trans _ _ _ _ (proj1 irr _ _ _ _ _ _ (proj2 (proj2 VE1)) _ _ (fun n => OE (S n)) (proj1 (ty_ok eI _ _ (VE_tl _ _ _ _ _ VE1))))
      (irr_sim _ _ _ _ _ _ _ _ _ (sim_sym _ _ _ S1) (proj1 (ty_ok eI _ _ (VE_tl _ _ _ _ _ VE1))) (proj1 (ty_ok eI _ _ (VE_tl _ _ _ _ _ He))))). }
  destruct (e_to _ _ _ Qc T0) as [[] K]; exact (conj (q_sym _ _ _ Qc) (e_sym _ _ _ Qc K)). }
exact (irr_sim _ _ _ _ _ _ _ _ _ (sim_sym _ _ _ S0) (HP1 _ _ VE1) (HP1 _ _ He)).
Qed.
Definition redv : cV (tyc eP G re He) G hid := cst res_Q (fv eIh (ty_wk eB) Fx Vf G hid (inst rf (ihL A R P F)) ihv ihv_ok).
Lemma redv_V2 : V2 rf (rdT A R P F) (rdT A' R' P' F') (cP He) redv.
Proof.
pose proof (proj1 Vf) as O; refine (V2_cst _ _ _ _ _ _ _ _ _ res_Q O _).
pose proof (V2_rhid _ _ _ _ _ _ _ O (LR_wf _ _ _ _ _ _ (HIh _ _ Vf)) ihv_V2) as V.
pose proof (fn_V2 HIh HB1 Vf _ _ _ _ _ (proj1 (tm_ok Fx _ _ Vf)) (proj2 (tm_ok Fx _ _ Vf))) as W.
exact (app_V2 _ _ _ _ _ _ _ _ hid _ (cc (tyc eIh G _ Vf)) _ _ (fun D w b v (k : KX b (tyc eIh G _ Vf) w v) => cc (tyc (ty_wk eB) D (bnd (tyc eIh) Vf D w b v) (bnd_VE HIh Vf w k))) _ _ _
  O (proj1 (Pi_ok HIh _ _ HB1 _ _ Vf)) W V (proj1 (proj2 (proj1 V))) ihv_ok).
Qed.
End Rec.
(* the value, with its equation *)
Definition KB {G} {re : env G} (He : VE ΓI re) (z : cV (tyc eP G re He) G hid) : Prop :=
  forall f, toIu (et (re 0)) f -> V2 (rf He (f := f)) (rdT A R P F) (rdT A' R' P' F') (cP He) z.
Theorem KA_ex : forall G (re : env G), Dm G re -> forall He : VE ΓI re, { z | KV He z /\ KB He z }.
Proof.
fix IH 3; intros G re Hd He; assert (Hw : wn (et (re 0))) by (destruct Hd as [? ? Hw _]; exact Hw).
destruct (prf_dec G re He Hw) as [[f Hf]|N].
- assert (Hd' : forall X (u : X ⊑ G) r4 (V4 : VE Γ4 r4), et (r4 2) = Rh u f -> sim (rste u (fun n => re (S n))) (fun n => r4 (S (S (S n)))) -> Dm X (esE es4 V4)) by (destruct Hd as [? ? _ K]; exact (K f Hf)).
  pose (Z := fun X (u : X ⊑ G) r4 (V4 : VE Γ4 r4) e1 e2 => let (z, Hz) := IH X _ (Hd' X u r4 V4 e1 e2) (proj1 (es_ok es4 V4)) in exist (fun z => KV (proj1 (es_ok es4 V4)) z) z (proj1 Hz)).
  exists (redv He Hf Z); pose proof (redv_V2 He Hf Z) as K; split; [exact (red_V2 He Hf _ K)|].
  intros g Hg; pose proof (toIu_det _ _ _ Hf Hg); subst g; exact K.
- exists (dvt (cP He) (inst re (elT A R P F))); split; [exact (KA_neu He N)|intros f Hf; destruct (toIu_ne _ _ _ _ _ N Hf)].
Defined.
(** * The semantic rules, in the context of the motive *)
Definition el_val {G} {re : env G} (He : VE ΓI re) := KA_ex G re (Dm_all G re He) He.
Definition tm_el0 : ETm ΓI s (elT A R P F) (elT A' R' P' F') P.
Proof.
refine {| tmc := fun G re He => mkPt (cP He) (proj1_sig (el_val He)) |}; intros G re He.
exact (conj (HP1 _ _ He) (proj1 (proj2_sig (el_val He)))).
Defined.
(* the value at an introduction is that of the reduct *)
Definition tm_beta0 : ETm ΓF s (subst_term (s1 A R) (elT A R P F)) (rdT A R P F) (subst_term (s1 A R) P).
Proof.
refine {| tmc := tmc (tm_sub es1 tm_el0) |}; intros G r Hr; destruct (tm_ok (tm_sub es1 tm_el0) _ _ Hr) as [H1 H2]; split; [exact H1|]; split; [exact (proj1 H2)|].
pose (He := proj1 (es_ok es1 Hr)); destruct (proj2 (es_ok es1 Hr)) as (SB&_); set (re := esE es1 Hr) in *; pose proof (proj1 Hr) as O; pose proof (LR_wf _ _ _ _ _ _ H1) as Hc.
assert (Hf : toIu (et (re 0)) (et (r 0))) by (exists (inst r (shf2 A)), (inst r (shf2 R)), (inst r (tRel 1)); constructor; reflexivity).
pose proof (proj2 (proj2_sig (el_val He)) _ Hf) as K.
assert (S1 : sim (fun n => re (S n)) (fun n => r (S n))) by (intros [|n]; [exact (eqE_sym _ _ _ (cst_eqE _ _ _ _ _ _ _ _ (O 1)))|exact (O (S (S n)))]).
assert (S0 : sim (rf He (f := et (r 0))) r).
{ intros [|n]; [|exact (S1 n)]; pose proof (O 0) as [Q0 T0].
  assert (Qc : Q (ec (r 0)) (cc (tyc eV G _ (VE_tl _ _ _ _ _ He)))).
  { exact (q_trans _ _ _ _ (proj1 irr _ _ _ _ _ _ (proj2 (proj2 Hr)) _ _ (fun n => O (S n)) (proj1 (ty_ok eV _ _ (VE_tl _ _ _ _ _ Hr))))
      (irr_sim _ _ _ _ _ _ _ _ _ (sim_sym _ _ _ S1) (proj1 (ty_ok eV _ _ (VE_tl _ _ _ _ _ Hr))) (proj1 (ty_ok eV _ _ (VE_tl _ _ _ _ _ He))))). }
  destruct (e_to _ _ _ Qc T0) as [[] K0]; exact (conj (q_sym _ _ _ Qc) (e_sym _ _ _ Qc K0)). }
pose proof (proj1 (V2_sim _ _ _ _ _ _ _ _ Hc S0 K)) as V; split; [exact V|].
pose proof (Vd_ttm _ _ _ _ _ _ _ _ O H1 V) as Tr; rewrite (SUB_inst _ _ _ _ P SB) in Tr; rewrite (SUB_inst _ _ _ _ _ SB); rewrite inst_rdT in Tr.
pose proof (elI_beta _ _ _ _ sd_l _ _ He _ Hf Tr) as RD; rewrite <- inst_elT in RD.
pose proof (LR_Tcv _ _ _ _ _ _ (proj1 He) (HP1 _ _ He)) as KT; pose proof (trd_conv _ _ _ _ _ RD KT) as RD'; rewrite <- (inst_rdT _ r) in RD'.
exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc RD' (trd_refl _ _ _ (trd_r _ _ _ _ RD')) (proj1 (proj2 V))).
Qed.
End Elim.

(** * The semantic rules *)
Section Rules.
Context {Γ : context} {sA s : sort} {A A' R R' P P' F F' : term} (eA : ETy Γ sA A A') (eR : ETm Γ set R R' (accRelTy A)).
Notation I := (tAcc (shf A) (shf R) (tRel 0)).
Context (eP : ETy (Γ ,, A @ sA ,, I @ prop) s P P') (eF : ETm Γ s F F' (elimAccHypTy A R P)).
Definition es_x {x x'} (ex : ETm Γ sA x x' A) : ESub Γ (Γ ,, A @ sA) (x..) (x'..) :=
  es_cons (es_ren (fun n => n) (fun G r H => H)) eA (tm_ty (eq_sym (idSubst_term tRel (fun _ => eq_refl) A)) ex).
Lemma shf_x t u : subst_term (u..) (shf t) = t. Proof. exact (Pred.shf_one t u). Qed.
Lemma elT_two A0 R0 P0 F0 x p : (elT A0 R0 P0 F0)[p .: x..] = tAccElim A0 R0 P0 F0 x p.
Proof.
assert (E : forall t, (shf2 t)[p .: x..] = t) by (intros t; unfold shf; rewrite !renSubst_term; now apply idSubst_term).
unfold elT; cbn [subst_term]; change (tAccElim ((shf2 A0)[p .: x..]) ((shf2 R0)[p .: x..]) (subst_term (up_term_term (up_term_term (p .: x..))) (up4 P0)) ((shf2 F0)[p .: x..]) x p = tAccElim A0 R0 P0 F0 x p); rewrite !E; f_equal.
rewrite !renSubst_term; apply idSubst_term; now intros [|[|n]].
Qed.
Definition tm_accElim {x x' p p'} (ex : ETm Γ sA x x' A) (ep : ETm Γ prop p p' (tAcc A R x)) : ETm Γ s (tAccElim A R P F x p) (tAccElim A' R' P' F' x' p') P[p .: x..].
Proof.
assert (E : tAcc A R x = subst_term (x..) I) by (cbn [subst_term]; now rewrite !shf_x).
exact (tm_tm (elT_two _ _ _ _ _ _) (elT_two _ _ _ _ _ _) (tm_sub (es_cons (es_x ex) (eI eA eR) (tm_ty E ep)) (tm_el0 eA eR eP (tm_ty (hyp_eq A R P) eF)))).
Defined.
Definition tm_accBeta {x f} (ex : ETm Γ sA x x A) (ef : ETm Γ prop f f (accInvTy A R x)) :
  ETm Γ s (tAccElim A R P F x (tAccIntro A R x f)) (accRed A R P F x f) P[(tAccIntro A R x f) .: x..].
Proof.
assert (U2 : forall t, (shf2 t)[f .: x..] = t) by (intros t; unfold shf; rewrite !renSubst_term; now apply idSubst_term).
assert (E : accInvTy A R x = subst_term (x..) (accInvTy (shf A) (shf R) (tRel 0))).
{ unfold accInvTy; cbn [subst_term]; repeat change (@ren1 _ _ _ Ren_term) with ren_term; rewrite !Pred.shf_sub, !shf_x; reflexivity. }
assert (E0 : forall t, subst_term (f .: x..) (subst_term (s1 A R) t) = t[(tAccIntro A R x f) .: x..]).
{ intros t; rewrite substSubst_term; apply ext_term; intros [|[|n]]; [|reflexivity|reflexivity].
  change (tAccIntro ((shf2 A)[f .: x..]) ((shf2 R)[f .: x..]) x f = tAccIntro A R x f); now rewrite !U2. }
assert (E2 : subst_term (f .: x..) (rdT A R P F) = accRed A R P F x f).
{ rewrite <- rd_eq, accRed_sub; cbn [subst_term]; change (accRed ((shf2 A)[f .: x..]) ((shf2 R)[f .: x..]) (subst_term (up_term_term (up_term_term (f .: x..))) (up4 P)) ((shf2 F)[f .: x..]) x f = accRed A R P F x f); rewrite !U2; f_equal.
  rewrite !renSubst_term; apply idSubst_term; now intros [|[|n]]. }
exact (tm_ty (E0 P) (tm_tm (eq_trans (E0 _) (elT_two _ _ _ _ _ _)) E2 (tm_sub (es_cons (es_x ex) (eV eA eR) (tm_ty E ef)) (tm_beta0 eA eR eP (tm_ty (hyp_eq A R P) eF))))).
Defined.
End Rules.
End Gt.
