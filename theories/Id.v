(* Semantic rules: equality, reflexivity and its eliminator, whose motive depends on the proof. *)
From Stdlib Require Import ConstructiveEpsilon.
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Import LR Subst Irr Valid Sem Rules Nat.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, sc, bot, bot_dec).

(** * Variables and weakening *)
Polymorphic Lemma rv_hid {σ} G V (c : bcode σ G V) D (w : D ⊑ G) v : rv U_leaf c D w D hid v = v. Proof. destruct c; try reflexivity; apply (Lr_id U_leaf). Qed.
Lemma UIP_sort (s s' : sort) (p q : s = s') : p = q.
Proof. apply Eqdep_dec.UIP_dec; decide equality. Qed.
Lemma var_s Γ n A s (H : in_ctx Γ n A s) G (r : env G) : VE Γ r -> es (r n) = s. Proof. intros Hr; destruct (VE_var _ _ _ _ H _ _ Hr) as [q _]; exact q. Qed.
Definition tm_var Γ n A s (H : in_ctx Γ n A s) : ETm Γ s (tRel n) (tRel n) A.
Proof.
refine {| tmc := fun G r Hr => mkPt (ecs (r n) (var_s _ _ _ _ H _ _ Hr)) (ev (r n)) |}; intros G r Hr; generalize (var_s _ _ _ _ H _ _ Hr); intros q.
destruct (VE_var _ _ _ _ H _ _ Hr) as [q' L]; rewrite (UIP_sort _ _ q' q) in L; clear q'; split; [exact L|].
destruct (VAL_var _ r n (proj1 Hr)) as [H1 H2]; clear L; destruct q; split; [exact (conj H1 H2)|split; [exact (conj H1 H2)|exact (proj1 H2)]].
Defined.
Lemma LR_shf G (r : env G) A s V (c : bcode s G V) : okenv r -> LR s G (fun n => r (S n)) A _ c -> LR s G r (shf A) _ c.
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
(** * Values of terms, at the code of their type *)
Section Vof.
Context {Γ : context} {sA : sort} {A A' : term} (eA : ETy Γ sA A A') {G : context} {r : env G} (Hr : VE Γ r).
Notation a := (cc (tyc eA G r Hr)).
Lemma iLR : LR sA G r A _ a. Proof. exact (proj1 (ty_ok eA G r Hr)). Qed.
Lemma iWf : wf a. Proof. exact (LR_wf _ _ _ _ _ _ iLR). Qed.
Lemma vof_Q {y y'} (ey : ETm Γ sA y y' A) : Q (pc0 (tmc ey G r Hr)) a.
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok ey G r Hr)) _ _ (proj1 Hr) iLR). Qed.
Definition vof {y y'} (ey : ETm Γ sA y y' A) := cst (vof_Q ey) (pv0 (tmc ey G r Hr)).
Lemma vof_V2 {y y'} (ey : ETm Γ sA y y' A) : V2 r y y' a (vof ey).
Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ (vof_Q ey) (proj1 Hr) (proj2 (tm_ok ey G r Hr))). Qed.
End Vof.
Definition ty_r {Γ s A B} (e : ETy Γ s A B) : ETy Γ s B B.
Proof.
refine {| tyc := tyc e |}; intros G r Hr; destruct (ty_ok e _ _ Hr) as (H1&H2&H3); exact (conj H2 (conj H2 (cv_r _ _ H3))).
Defined.
Definition ty_l {Γ s A B} (e : ETy Γ s A B) : ETy Γ s A A.
Proof. refine {| tyc := tyc e |}; intros G r Hr; destruct (ty_ok e _ _ Hr) as (H1&H2&H3); exact (conj H1 (conj H1 (cv_l _ _ H3))). Defined.
Definition tm_conv {Γ s t u A B} (e : ETm Γ s t u A) (eA : ETy Γ s A B) : ETm Γ s t u B.
Proof.
refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2], (ty_ok eA _ _ Hr) as (K1&K2&_); split; [|exact H2].
exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) K2 (proj1 irr _ _ _ _ _ _ K1 _ _ (proj1 Hr) H1)).
Defined.

(** * Equality: a truth value *)
Section IdTy.
Context {Γ : context} {A A' : term} (eA : ETy Γ set A A') {G : context} {r : env G} (Hr : VE Γ r).
Notation a := (cc (tyc eA G r Hr)).
Definition iP {y y' z z'} (ey : ETm Γ set y y' A) (ez : ETm Γ set z z' A) : prp G := IdP a (inst r y) (vof eA Hr ey) (inst r z) (vof eA Hr ez).
Lemma id_ok {y y' z z'} (ey : ETm Γ set y y' A) (ez : ETm Γ set z z' A) :
  LR prop G r (tId A y z) _ (cS U_leaf G (iP ey ez)) /\ LR prop G r (tId A' y' z') _ (cS U_leaf G (iP ey ez)) /\ cv G (inst r (tId A y z)) (inst r (tId A' y' z')).
Proof.
destruct (ty_ok eA G r Hr) as (HA&HA'&_); pose proof (iWf eA Hr) as Hw; destruct (vof_V2 eA Hr ey) as ([Y1 Y2]&[Y1' Y2']&Y3), (vof_V2 eA Hr ez) as ([Z1 Z2]&[Z1' Z2']&Z3).
split; [|split].
- exact (lrId G r A y z _ a (vof eA Hr ey) (vof eA Hr ez) _ (cS U_leaf G (iP ey ez)) HA Y1 Y2 Z1 Z2 (id_Q _ _ _ _ _ _ _ _ _ _ _ _ _ Hw Hw Hw (proj1 Y2) (proj1 Z2))).
- exact (lrId G r A' y' z' _ a (vof eA Hr ey) (vof eA Hr ez) _ (cS U_leaf G (iP ey ez)) HA' Y1' Y2' Z1' Z2' (id_Q _ _ _ _ _ _ _ _ _ _ _ _ _ Hw Hw Hw (e_sym Hw Y3) (e_sym Hw Z3))).
- exact (cv_tId _ _ _ _ _ _ _ (ty_cv _ _ _ _ eA _ _ _ Hr (proj1 Hr)) (tm_cv _ _ _ _ ey _ _ _ Hr (proj1 Hr)) (tm_cv _ _ _ _ ez _ _ _ Hr (proj1 Hr))).
Qed.
Lemma iP_holds {y y' z z'} (ey : ETm Γ set y y' A) (ez : ETm Γ set z z' A) : holds (cS U_leaf G (iP ey ez)) <-> bot G \/ T a a (inst r y) (vof eA Hr ey) (inst r z) (vof eA Hr ez).
Proof.
pose proof (rv_hid _ _ a G hid (vof eA Hr ey)) as q; pose proof (rv_hid _ _ a G hid (vof eA Hr ez)) as q'.
change (bot G \/ E (rl U_leaf a _ _ a) G hid hid (Rh (@hid G) (inst r y)) (rv U_leaf a G hid G hid (vof eA Hr ey)) (Rh (@hid G) (inst r z)) (rv U_leaf a G hid G hid (vof eA Hr ez)) <-> bot G \/ T a a (inst r y) (vof eA Hr ey) (inst r z) (vof eA Hr ez)).
rewrite !Rh_id, q, q'; reflexivity.
Qed.
End IdTy.
Definition ty_id {Γ A A' y y' z z'} (eA : ETy Γ set A A') (ey : ETm Γ set y y' A) (ez : ETm Γ set z z' A) : ETy Γ prop (tId A y z) (tId A' y' z').
Proof. exact {| tyc := fun G r Hr => mkCd (cS U_leaf G (iP eA Hr ey ez)); ty_ok := fun G r Hr => id_ok eA Hr ey ez |}. Defined.
(* related terms are equal *)
Definition tm_idR {Γ A A' y y' z z'} (eA : ETy Γ set A A') (ey : ETm Γ set y y' A) (ez : ETm Γ set z z' A) (eyz : ETm Γ set y z A) t u : ETm Γ prop t u (tId A y z).
Proof.
refine (tm_pf (tyc (ty_id eA ey ez)) (fun G r Hr => proj1 (id_ok eA Hr ey ez)) _); intros G r Hr; apply iP_holds; right; pose proof (iWf eA Hr) as Hw.
destruct (vof_V2 eA Hr eyz) as (V1&V2'&V3), (vof_V2 eA Hr ey) as (Y1&_&_), (vof_V2 eA Hr ez) as (Z1&_&_).
exact (e_trans Hw Hw (Vd_rel _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Hw Y1 V1) (e_trans Hw Hw V3 (Vd_rel _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Hw V2' Z1))).
Defined.
Definition tm_refl {Γ A A' x x'} (eA : ETy Γ set A A') (ex : ETm Γ set x x' A) t u : ETm Γ prop t u (tId A x x) := tm_idR eA ex ex (tm_l ex) t u.

(** * Convertibility of normalizing terms is decidable *)
Lemma isNf_det t u u' : isNf t u -> isNf t u' -> u = u'.
Proof. intros [H D] [H' D']; exact (bigstep_det _ _ _ _ (dredalg_bigstep _ _ H D) (dredalg_bigstep _ _ H' D')). Qed.
Definition nf_of G t (H : cv G t t) : { u : term & isNf t u }.
Proof.
assert (Hk : exists k, eval true t k <> None).
{ destruct H as (_&_&[[u ? [R D] _ _]]); destruct (bigstep_eval _ _ _ (dredalg_bigstep _ _ R D)) as [k e]; exists k; rewrite e; discriminate. }
apply constructive_indefinite_ground_description_nat in Hk; [|intros k; destruct (eval true t k); [left; discriminate|now right]].
destruct Hk as [k Hk]; destruct (eval true t k) as [u|] eqn:e; [|now destruct Hk]; apply eval_bigstep in e; exists u; split; [exact (bigstep_dredalg _ _ _ e)|exact (bigstep_dnf _ _ e)].
Defined.
Definition cv_dec G t u (H : cv G t t) (K : cv G u u) : { cv G t u } + { ~ cv G t u }.
Proof.
destruct (nf_of _ _ H) as [t0 Ht], (nf_of _ _ K) as [u0 Hu]; destruct (eqnf_dec t0 u0) as [e|e]; [left|right].
- apply Basics.cv_i; [apply H|apply K|exists t0 u0; assumption].
- intros (_&_&[[t1 u1 Ht1 Hu1 e1]]); apply e; now rewrite (isNf_det _ _ _ Ht Ht1), (isNf_det _ _ _ Hu Hu1).
Defined.

(** * Elimination *)
Lemma inst_up2 G (r : env G) s s' e e' B : et e = tRel 0 -> et e' = tRel 0 ->
  inst (cons e' (rste (of_wk (Basics.nxt s' (G ,, tNat @ s))) (cons e (rste (of_wk (Basics.nxt s G)) r)))) B = subst_term (up_term_term (up_term_term (sub r))) B.
Proof.
intros H H'; rewrite inst_up by exact H'; apply ext_term; intros [|[|n]]; [reflexivity| |].
- change (shf (et e) = tRel 1); now rewrite H.
- change (shf (Rh (of_wk (Basics.nxt s G)) (et (r n))) = shf (shf (et (r n)))); now rewrite Rh_nxt.
Qed.
Lemma tm_CVS Γ t u A (e : ETm Γ set t u A) G (r : env G) : VE Γ r -> CVS r t /\ CVS r u.
Proof.
intros Hr; split; intros D w r' Hs; pose proof (VE_rst _ _ _ _ w Hr) as Hw; rewrite <- inst_rst.
- exact (tm_cv _ _ _ _ (tm_l e) _ _ _ Hw Hs).
- exact (tm_cv _ _ _ _ (tm_r e) _ _ _ Hw Hs).
Qed.
Section Elim.
Context {Γ : context} {s : sort} {A A' x x' : term} (eA : ETy Γ set A A') (ex : ETm Γ set x x' A).
Notation HA := (fun G r H => proj1 (ty_ok eA G r H)).
(* the type of proofs in the context of the motive *)
Notation I := (tId (shf A) (shf x) (tRel 0)).
Definition ev0 : ETm (Γ ,, A @ set) set (tRel 0) (tRel 0) (shf A) := tm_var _ 0 _ _ (in_here Γ A set).
Definition eI : ETy (Γ ,, A @ set) prop I (tId (shf A') (shf x') (tRel 0)) := ty_id (ty_wk eA) (tm_wk ex) ev0.
Notation HI := (fun G r H => proj1 (ty_ok eI G r H)).
Context {P P' : term} (eP : ETy (Γ ,, A @ set ,, I @ prop) s P P').
Lemma HP1 : LRf (Γ ,, A @ set ,, I @ prop) s P (tyc eP). Proof. intros X z Hz; exact (proj1 (ty_ok eP _ _ Hz)). Qed.
Lemma HP2 : LRf (Γ ,, A @ set ,, I @ prop) s P' (tyc eP). Proof. intros X z Hz; exact (proj1 (proj2 (ty_ok eP _ _ Hz))). Qed.
Lemma mot_cv G (r r' : env G) : VE Γ r -> sim r r' ->
  cv (G ,, tNat @ set ,, tNat @ prop) (subst_term (up_term_term (up_term_term (sub r))) P) (subst_term (up_term_term (up_term_term (sub r'))) P').
Proof.
intros Hr Hs; set (u := of_wk (Basics.nxt set G)); set (c := cc (tyc eA G r Hr)); assert (Hc : wf (rc u c)) by exact (Q_rst _ _ _ _ _ _ u (iWf eA Hr)).
pose proof (okE_var G set G u _ c Hc) as He; pose proof (bnd_VE HA Hr u He) as H1; pose proof (sim_cons _ _ _ _ _ He (sim_rst _ _ u _ _ Hs)) as S1.
set (u2 := of_wk (Basics.nxt prop (G ,, tNat @ set))); pose proof (Q_rst _ _ _ _ _ _ u2 (LR_wf _ _ _ _ _ _ (HI _ _ H1))) as HcI.
pose proof (okE_var (G ,, tNat @ set) prop _ u2 _ (cc (tyc eI _ _ H1)) HcI) as He2.
pose proof (ty_cv _ _ _ _ eP _ _ _ (bnd_VE HI H1 u2 He2) (sim_cons _ _ _ _ _ He2 (sim_rst _ _ u2 _ _ S1))) as KP.
unfold bnd in KP; unfold u, u2 in KP; rewrite !inst_up2 in KP by reflexivity; exact KP.
Qed.

Section Env.
Context {G : context} {r : env G} (Hr : VE Γ r).
Notation a := (cc (tyc eA G r Hr)).
Definition ok1 b v := okE (Ex b (tyc eA G r Hr) hid v).
Definition E1 {b v} (k : ok1 b v) : VE (Γ ,, A @ set) (bnd (tyc eA) Hr G hid b v) := bnd_VE HA Hr hid k.
Definition ok2' {b v} (k : ok1 b v) q := okE (Ex q (tyc eI G _ (E1 k)) hid tt).
Definition r2 {b v} (k : ok1 b v) q : env G := bnd (tyc eI) (E1 k) G hid q tt.
Definition E2 {b v} (k : ok1 b v) {q} (l : ok2' k q) : VE (Γ ,, A @ set ,, I @ prop) (r2 k q) := bnd_VE HI (E1 k) hid l.
(* the code of the motive, at an element and a proof *)
Definition cM {b v} (k : ok1 b v) {q} (l : ok2' k q) := cc (tyc eP G _ (E2 k l)).
Lemma tyI y vy (Vy : Vd r y (rc hid a) vy) (k : ok1 (inst r y) vy) : LR prop G r (tId A x y) _ (cc (tyc eI G _ (E1 k))).
Proof.
pose proof (inst_LR HA Hr HI y vy Vy k) as H.
assert (E : I[y..] = tId A x y) by (cbn; now rewrite !Basics.shf_one).
exact (eq_ind _ (fun t => LR prop G r t _ _) H _ E).
Qed.
Lemma ok2_holds {b v} (k : ok1 b v) q : holds (cc (tyc eI G _ (E1 k))) -> ok2' k q.
Proof.
intros H; pose proof (LR_wf _ _ _ _ _ _ (HI _ _ (E1 k))) as Hc.
exact (conj (Q_rst _ _ _ _ _ _ hid Hc) (proj2 (T_holds _ _ _ _ _) (holds_rst _ _ hid Hc H))).
Qed.
(* the substitution of both variables *)
Lemma P_LR P0 y e vy (Vy : Vd r y (rc hid a) vy) (k : ok1 (inst r y) vy) (l : ok2' k (inst r e)) :
  LRf (Γ ,, A @ set ,, I @ prop) s P0 (tyc eP) -> LR s G r P0[e .: y..] _ (cM k l).
Proof.
intros HP; refine (proj1 substitution_all _ _ _ _ _ _ (HP _ _ (E2 k l)) (e .: y..) r (proj1 (E2 k l)) (proj1 Hr) _).
intros [|[|n]].
- split; [reflexivity|right; split; [exact (HS_wf _ _ _ (proj1 l))|]].
  exact (proj1 (V2_holds r e e _ tt (proj1 l) (proj1 (T_holds _ _ _ _ _) (proj2 l)))).
- split; [symmetry; apply Rh_id|]; right.
  pose proof (Q_hid _ _ _ (proj1 k)) as K.
  pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Vy (EQ_sym _ _ _ _ _ _ _ (EQ_hid _ _ _ _ (proj1 k) (proj1 (proj2 Vy))))) as [V1 V2].
  split; [exact (HS_wf _ _ _ (q_l K))|split; [exact V1|exact V2]].
- split; [exact (eq_trans (eq_sym (Rh_id _ _)) (f_equal (Rh hid) (eq_sym (Rh_id _ _))))|left; exists n; split; [reflexivity|]].
  exact (eqE_trans _ _ _ _ (rstE_id _ _ (eqE_rst _ _ hid _ _ (proj1 Hr n))) (rstE_id _ _ (proj1 Hr n))).
Qed.
(* related arguments give equivalent codes: the proofs do not matter *)
Lemma cM_Q {b v b' v'} (k : ok1 b v) (k' : ok1 b' v') q q' (l : ok2' k q) (l' : ok2' k' q') : T (rc hid a) (rc hid a) b v b' v' -> Q (cM k l) (cM k' l').
Proof.
intros Hb; assert (H1 : sim (bnd (tyc eA) Hr G hid b v) (bnd (tyc eA) Hr G hid b' v')) by (apply sim_cons; [exact (conj (proj1 k) Hb)|exact (sim_rst _ _ hid _ _ (proj1 Hr))]).
pose proof (irr_sim _ _ _ _ _ _ _ _ _ H1 (HI _ _ (E1 k)) (HI _ _ (E1 k'))) as HQ; pose proof (Q_rst _ _ _ _ _ _ hid HQ) as HQ'.
refine (irr_sim _ _ _ _ _ _ _ _ _ _ (HP1 _ _ (E2 k l)) (HP1 _ _ (E2 k' l'))); apply sim_cons; [|exact (sim_rst _ _ hid _ _ H1)].
exact (conj HQ' (conj (proj1 (proj2 l)) (proj1 (proj2 l')))).
Qed.
Section Args.
Context {y y' : term} (ey : ETm Γ set y y' A).
Notation vy := (vof eA Hr ey).
Lemma yV2 : V2 r y y' (rc hid a) vy. Proof. exact (V2_rhid _ _ _ _ _ _ _ (proj1 Hr) (iWf eA Hr) (vof_V2 eA Hr ey)). Qed.
Lemma ky : ok1 (inst r y) vy. Proof. exact (arg_ok HA Hr _ _ (proj1 yV2)). Qed.
Lemma ke {e e'} (ee : ETm Γ prop e e' (tId A x y)) q : ok2' ky q.
Proof. exact (ok2_holds ky q (pf_LR _ _ _ _ ee _ _ _ _ Hr (tyI y vy (proj1 yV2) ky))). Qed.
(* a proof of equality gives a relation, in the empty context *)
Lemma e_T {e e'} (ee : ETm Γ prop e e' (tId A x y)) : bot G \/ T a a (inst r x) (vof eA Hr ex) (inst r y) vy.
Proof. exact (proj1 (iP_holds eA Hr ex ey) (pf_LR _ _ _ _ ee _ _ _ _ Hr (proj1 (id_ok eA Hr ex ey)))). Qed.
(* so terms which are provably equal and have the same normal form are related, in all contexts *)
Lemma cv_T {e e'} (ee : ETm Γ prop e e' (tId A x y)) : cv G (inst r x) (inst r y) -> T a a (inst r x) (vof eA Hr ex) (inst r y) vy.
Proof.
intros K; destruct (e_T ee) as [B|H]; [|exact H]; pose proof (iWf eA Hr) as Hw.
exact (cpl _ _ _ _ _ _ _ _ _ _ _ _ _ B Hw (proj1 (proj2 (proj1 (vof_V2 eA Hr ex)))) (proj1 (proj2 (proj1 (vof_V2 eA Hr ey)))) (fun _ => K)).
Qed.
End Args.
Section Value.
Context {y y' e e' hr hr' : term} (ey : ETm Γ set y y' A) (ee : ETm Γ prop e e' (tId A x y)) (eh : ETm Γ s hr hr' P[(tRefl A x) .: x..]).
Notation vy := (vof eA Hr ey).
(* the codes of the motive, for the branch and for the elimination *)
Definition cR := cM (ky ex) (ke ex (tm_refl eA ex (tRefl A x) (tRefl A x)) (inst r (tRefl A x))).
Definition cJ := cM (ky ey) (ke ey ee (inst r e)).
Lemma J_LR : LR s G r P[e .: y..] _ cJ.
Proof. exact (P_LR P y e _ (proj1 (yV2 ey)) (ky ey) _ HP1). Qed.
Lemma vh_Q : Q (pc0 (tmc eh G r Hr)) cR.
Proof.
refine (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok eh G r Hr)) _ _ (proj1 Hr) _).
exact (P_LR P x (tRefl A x) _ (proj1 (yV2 ex)) (ky ex) _ HP1).
Qed.
(* if both sides are related, both codes are equivalent *)
Lemma J_Q : T a a (inst r x) (vof eA Hr ex) (inst r y) vy -> Q cR cJ.
Proof. intros K; apply cM_Q; exact (T_rhid _ _ a _ _ _ _ K). Qed.
Lemma J_LR' : LR s G r P'[e' .: y'..] _ cJ.
Proof.
pose (ey' := tm_r ey); pose (ee' := tm_conv (tm_r ee) (ty_id (ty_l eA) (tm_l ex) ey)).
pose proof (P_LR P' y' e' _ (proj1 (yV2 ey')) (ky ey') (ke ey' ee' (inst r e')) HP2) as H.
refine (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) H (q_sym (cM_Q _ _ _ _ _ _ _))).
pose proof (Q_rst _ _ _ _ _ _ hid (iWf eA Hr)) as Hc; destruct (yV2 ey) as (_&Y2&Y3).
exact (e_trans Hc Hc Y3 (Vd_rel _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Hc Y2 (proj1 (yV2 ey')))).
Qed.
End Value.
End Env.
End Elim.

(** ** Relevant motives *)
Section ElimSet.
Context {Γ : context} {A A' x x' : term} (eA : ETy Γ set A A') (ex : ETm Γ set x x' A).
Context {P P' : term} (eP : ETy (Γ ,, A @ set ,, tId (shf A) (shf x) (tRel 0) @ prop) set P P').
Context {y y' hr hr' B : term} (ey : ETm Γ set y y' A) (eh : ETm Γ set hr hr' B).
Lemma el_sc G (r : env G) e : VE Γ r -> sc G (inst r (tIdElim A x P hr y e)) /\ sc G (inst r (tIdElim A' x' P' hr' y' e)).
Proof.
intros Hr; destruct (ty_cv _ _ _ _ eA _ _ _ Hr (proj1 Hr)) as (A1&A2&_), (tm_cv _ _ _ _ ex _ _ _ Hr (proj1 Hr)) as (X1&X2&_), (tm_cv _ _ _ _ ey _ _ _ Hr (proj1 Hr)) as (Y1&Y2&_),
  (tm_cv _ _ _ _ eh _ _ _ Hr (proj1 Hr)) as (H1&H2&_), (mot_cv eA ex eP _ _ _ Hr (proj1 Hr)) as (P1&P2&_).
split; [exact (conj A1 (conj X1 (conj P1 (conj H1 (conj Y1 eq_refl)))))|exact (conj A2 (conj X2 (conj P2 (conj H2 (conj Y2 eq_refl)))))].
Qed.
Lemma el_SC G (r : env G) e e' : VE Γ r -> SC r (tIdElim A x P hr y e) /\ SC r (tIdElim A' x' P' hr' y' e').
Proof. intros Hr; split; intros D w r' Hs; apply el_sc; exact (VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) Hs). Qed.
(* eliminations between distinct normal forms *)
Lemma id_cv G (r r' : env G) e e' : VE Γ r -> sim r r' -> ~ cv G (inst r x) (inst r y) -> cv G (inst r (tIdElim A x P hr y e)) (inst r' (tIdElim A' x' P' hr' y' e')).
Proof.
intros Hr Hs Hn; pose proof (proj1 (el_sc _ _ e Hr)) as S1; pose proof (proj2 (el_sc _ _ e' (VE_sim _ _ _ _ Hr Hs))) as S2.
destruct (ty_cv _ _ _ _ eA _ _ _ Hr Hs) as (_&_&[KA]), (tm_cv _ _ _ _ eh _ _ _ Hr Hs) as (_&_&[Kh]), (mot_cv eA ex eP _ _ _ Hr Hs) as (_&_&[KP]).
destruct (tm_cv _ _ _ _ ex _ _ _ Hr Hs) as (X1&X2&[[x0 x1 [Rx Dx] [Rx' Dx'] Ex0]]), (tm_cv _ _ _ _ ey _ _ _ Hr Hs) as (Y1&Y2&[[y0 y1 [Ry Dy] [Ry' Dy'] Ey0]]).
assert (N : ~ eqnf x0 y0) by (intros K; apply Hn, Basics.cv_i; [exact X1|exact Y1|exists x0 y0; [now split|now split|exact K]]).
assert (N' : ~ eqnf x1 y1) by (intros K; apply N; exact (eq_trans Ex0 (eq_trans K (eq_sym Ey0)))).
pose proof (redalg_idElim (A := inst r A) (P := subst_term (up_term_term (up_term_term (sub r))) P) (hr := inst r hr) (e := inst r e) Rx Dx Ry) as R.
pose proof (redalg_idElim (A := inst r' A') (P := subst_term (up_term_term (up_term_term (sub r'))) P') (hr := inst r' hr') (e := inst r' e') Rx' Dx' Ry') as R'.
exact (Basics.cv_exp _ _ _ _ S1 S2 R R' (Basics.cv_i _ _ _ (Basics.sc_red _ _ _ R S1) (Basics.sc_red _ _ _ R' S2) (eqNf_tIdElim _ _ _ _ _ _ _ _ _ _ _ _ Dx Dx' Dy Dy' N N' Ex0 Ey0 KA KP Kh))).
Qed.
End ElimSet.
Section JSet.
Context {Γ : context} {A A' x x' : term} (eA : ETy Γ set A A') (ex : ETm Γ set x x' A).
Context {P P' : term} (eP : ETy (Γ ,, A @ set ,, tId (shf A) (shf x) (tRel 0) @ prop) set P P').
Context {y y' e e' hr hr' : term} (ey : ETm Γ set y y' A) (ee : ETm Γ prop e e' (tId A x y)) (eh : ETm Γ set hr hr' P[(tRefl A x) .: x..]).
Context {G : context} {r : env G} (Hr : VE Γ r).
Notation cJ' := (cJ eA ex eP Hr ey ee).
Definition Jhr (K : cv G (inst r x) (inst r y)) := cst (J_Q eA ex eP Hr ey ee (cv_T eA ex Hr ey ee K)) (cst (vh_Q eA ex eP Hr eh) (pv0 (tmc eh G r Hr))).
Definition Jv := match cv_dec G (inst r x) (inst r y) (CVS_i _ _ _ (proj1 Hr) (proj1 (tm_CVS _ _ _ _ ex _ _ Hr))) (CVS_i _ _ _ (proj1 Hr) (proj1 (tm_CVS _ _ _ _ ey _ _ Hr))) with
  | left K => Jhr K | right _ => dv0 cJ' end.
Lemma Jhr_V2 K : V2 r hr hr' cJ' (Jhr K).
Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ _ (proj1 Hr) (V2_cst _ _ _ _ _ _ _ _ _ (vh_Q eA ex eP Hr eh) (proj1 Hr) (proj2 (tm_ok eh G r Hr)))). Qed.
Lemma J_V2 : V2 r (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e') cJ' Jv.
Proof.
pose proof (J_LR eA ex eP Hr ey ee) as L; pose proof (J_LR' eA ex eP Hr ey ee) as L'; pose proof (LR_wf _ _ _ _ _ _ L) as Hc.
destruct (tm_CVS _ _ _ _ ex _ _ Hr) as [X1 X2], (tm_CVS _ _ _ _ ey _ _ Hr) as [Y1 Y2].
pose proof (tm_cv _ _ _ _ ex _ _ _ Hr (proj1 Hr)) as KX; pose proof (tm_cv _ _ _ _ ey _ _ _ Hr (proj1 Hr)) as KY.
unfold Jv; destruct (cv_dec _ _ _ _ _) as [K|K].
- pose proof (cv_trans _ _ _ (cv_sym _ _ KX) (cv_trans _ _ _ K KY)) as K'.
  exact (V2_red2 _ _ _ _ None None _ _ _ _ _ (proj1 Hr) Hc (fun _ => el_SC eA ex eP ey eh _ _ _ _ Hr) (proj1 Hr) (rR _ _ _ _ _ _ _ (conj X1 (conj Y1 K))) (rR _ _ _ _ _ _ _ (conj X2 (conj Y2 K'))) (Jhr_V2 K)).
- assert (K' : ~ cv G (inst r x') (inst r y')) by (intros K'; apply K; exact (cv_trans _ _ _ KX (cv_trans _ _ _ K' (cv_sym _ _ KY)))).
  assert (B : bot G) by (destruct (bot_dec G) as [B|B]; [exact B|]; destruct (e_T eA ex Hr ey ee) as [B'|H]; [exact B'|destruct (K (escape _ _ _ (iWf eA Hr) H))]).
  assert (C : forall D (w : D ⊑ G) r', sim (rste w r) r' -> cv D (Rh w (inst r (tIdElim A x P hr y e))) (inst r' (tIdElim A x P hr y e)) /\ cv D (Rh w (inst r (tIdElim A' x' P' hr' y' e'))) (inst r' (tIdElim A' x' P' hr' y' e'))).
  { intros D w r' Hs; pose proof (VE_rst _ _ _ _ w Hr) as Hw; rewrite <- !inst_rst.
    assert (N : ~ cv D (inst (rste w r) x) (inst (rste w r) y)) by (intros q; exact (K (proj2 (cid_iff _ _ w r _ x y (sim_rst _ _ w _ _ (proj1 Hr)) (proj1 Hr) X1 Y1) q))).
    pose proof (id_cv eA ex eP ey eh _ _ _ e e' Hw Hs N) as M; pose proof (id_cv eA ex eP ey eh _ _ _ e e' Hw (proj1 Hw) N) as M'.
    assert (N2 : ~ cv D (inst r' x) (inst r' y)) by (intros q; exact (K (proj2 (cid_iff _ _ w r _ x y Hs (proj1 Hr) X1 Y1) q))).
    pose proof (id_cv eA ex eP ey eh _ _ _ e e' (VE_sim _ _ _ _ Hw Hs) (sim_r _ _ _ Hs) N2) as M2.
    split; [exact (cv_trans _ _ _ M (cv_sym _ _ M2))|exact (cv_trans _ _ _ (cv_sym _ _ M') M)]. }
  assert (C1 : CVS r (tIdElim A x P hr y e)) by (intros D w r' Hs; exact (proj1 (C D w r' Hs))).
  assert (C2 : CVS r (tIdElim A' x' P' hr' y' e')) by (intros D w r' Hs; exact (proj2 (C D w r' Hs))).
  assert (N : NID r x y) by exact (conj X1 (conj Y1 K)); assert (N' : NID r x' y') by exact (conj X2 (conj Y2 K')).
  pose proof (STB_id _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Hc B N C1) as S1; pose proof (STB_id _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Hc B N' C2) as S2.
  split; [split; [|exact S1]|split; [split; [|exact S2]|]].
  + apply reflect; [exact (proj1 Hr)|]; exact (neId _ _ _ _ _ _ _ _ _ _ _ _ _ B N L C1 (EQ_refl _ _ _ _ Hc (proj1 S1))).
  + apply reflect; [exact (proj1 Hr)|]; exact (neId _ _ _ _ _ _ _ _ _ _ _ _ _ B N' L' C2 (EQ_refl _ _ _ _ Hc (proj1 S2))).
  + pose proof (N0_id _ _ _ _ _ _ _ _ _ _ _ _ _ B (CVS_i _ _ _ (proj1 Hr) X1) (CVS_i _ _ _ (proj1 Hr) Y1) K (CVS_i _ _ _ (proj1 Hr) X2) (CVS_i _ _ _ (proj1 Hr) Y2) K' (id_cv eA ex eP ey eh _ _ _ e e' Hr (proj1 Hr) K)) as M.
    exact (neutral _ _ _ Hc B (fun _ => M)).
Qed.
End JSet.

(** ** The rules *)
Section JR.
Context {Γ : context} {A A' x x' : term} (eA : ETy Γ set A A') (ex : ETm Γ set x x' A).
Notation ΓI := (Γ ,, A @ set ,, tId (shf A) (shf x) (tRel 0) @ prop).
Context {y y' e e' : term} (ey : ETm Γ set y y' A) (ee : ETm Γ prop e e' (tId A x y)).
Definition J_prop {P P' hr hr'} (eP : ETy ΓI prop P P') (eh : ETm Γ prop hr hr' P[(tRefl A x) .: x..]) t u : ETm Γ prop t u P[e .: y..].
Proof.
refine (tm_pf (fun G r Hr => mkCd (cJ eA ex eP Hr ey ee)) (fun G r Hr => J_LR eA ex eP Hr ey ee) _); intros G r Hr.
pose proof (LR_wf _ _ _ _ _ _ (J_LR eA ex eP Hr ey ee)) as Hc; destruct (e_T eA ex Hr ey ee) as [B|H]; [exact (holds_bot _ Hc B)|].
exact (holds_Q _ _ (J_Q eA ex eP Hr ey ee H) (holds_Q _ _ (vh_Q eA ex eP Hr eh) (pf_ok _ _ _ _ eh _ _ Hr))).
Defined.
Definition tm_idElim {s P P' hr hr'} : ETy ΓI s P P' -> ETm Γ s hr hr' P[(tRefl A x) .: x..] -> ETm Γ s (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e') P[e .: y..].
Proof.
destruct s; intros eP eh; [|exact (J_prop eP eh _ _)].
exact {| tmc := fun G r Hr => mkPt (cJ eA ex eP Hr ey ee) (Jv eA ex eP ey ee eh Hr); tm_ok := fun G r Hr => conj (J_LR eA ex eP Hr ey ee) (J_V2 eA ex eP ey ee eh Hr) |}.
Defined.
(* the computation rule: whatever the proof, as soon as both sides are convertible *)
Definition tm_idBeta {s P P' hr hr'} (exy : ETm Γ set x y A) : ETy ΓI s P P' -> ETm Γ s hr hr' P[(tRefl A x) .: x..] -> ETm Γ s (tIdElim A x P hr y e) hr P[e .: y..].
Proof.
destruct s; intros eP eh; [|exact (J_prop eP eh _ _)].
refine {| tmc := fun G r Hr => mkPt (cJ eA ex eP Hr ey ee) (Jhr eA ex eP ey ee eh Hr (tm_cv _ _ _ _ exy _ _ _ Hr (proj1 Hr))) |}; intros G r Hr.
pose proof (J_LR eA ex eP Hr ey ee) as L; split; [exact L|]; pose proof (LR_wf _ _ _ _ _ _ L) as Hc.
refine (V2_red _ _ _ _ _ _ _ (proj1 Hr) Hc (fun _ => proj1 (el_SC eA ex eP ey eh _ _ e e Hr)) (rR _ _ _ _ _ _ _ _) (proj1 (Jhr_V2 eA ex eP ey ee eh Hr _))).
exact (conj (proj1 (tm_CVS _ _ _ _ ex _ _ Hr)) (conj (proj1 (tm_CVS _ _ _ _ ey _ _ Hr)) (tm_cv _ _ _ _ exy _ _ _ Hr (proj1 Hr)))).
Defined.
End JR.
