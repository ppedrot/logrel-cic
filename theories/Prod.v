(* Semantic rules: equality of types and terms, products, and substitution below two variables. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel IdRel LR Subst Irr Valid Sem Rules Nat Id.
Section Gt.
Context {GT : GenTyping}.

(** * Types *)
Definition ty_ty {Γ s A B A' B'} (e : A = A') (e' : B = B') (eA : ETy Γ s A B) : ETy Γ s A' B'.
Proof. refine {| tyc := tyc eA |}; intros G r Hr; rewrite <- e, <- e'; exact (ty_ok eA G r Hr). Defined.
Definition tm_ty {Γ s t u A B} (e : A = B) (et : ETm Γ s t u A) : ETm Γ s t u B.
Proof. refine {| tmc := tmc et |}; intros G r Hr; rewrite <- e; exact (tm_ok et G r Hr). Defined.
Definition tm_tm {Γ s t u t' u' A} (e : t = t') (e' : u = u') (et : ETm Γ s t u A) : ETm Γ s t' u' A.
Proof. refine {| tmc := tmc et |}; intros G r Hr; rewrite <- e, <- e'; exact (tm_ok et G r Hr). Defined.
Definition ty_pi {Γ sA sB A C B D} (eA : ETy Γ sA A C) (eB : ETy (Γ ,, A @ sA) sB B D) : ETy Γ sB (tProd A B) (tProd C D).
Proof.
refine {| tyc := fun G r Hr => mkCd (pc sB (Pi (fun G r H => proj1 (ty_ok eA G r H)) (tyc eB) B Hr)) |}; intros G r Hr.
exact (Pi_cong (fun G r H => proj1 (ty_ok eA G r H)) (fun G r H => proj1 (proj2 (ty_ok eA G r H))) (fun G r H => proj1 (ty_ok eB G r H)) (fun G r H => proj1 (proj2 (ty_ok eB G r H)))
  (fun G r H => proj2 (proj2 (ty_ok eA G r H))) (fun G r H => proj2 (proj2 (ty_ok eB G r H))) _ _ Hr).
Defined.
Definition ty_sort Γ s : ETy Γ set (tSort s) (tSort s).
Proof. refine {| tyc := fun G r _ => mkCd (ucd s G) |}; intros G r Hr; pose proof (ucd_LR s G r) as H; exact (conj H (conj H (LR2_Tcv _ _ _ _ _ _ _ _ (proj1 Hr) H H))). Defined.
Definition ty_sym {Γ s A B} (e : ETy Γ s A B) : ETy Γ s B A.
Proof. refine {| tyc := tyc e |}; intros G r Hr; destruct (ty_ok e _ _ Hr) as (H1&H2&H3); exact (conj H2 (conj H1 (Tcv_sym _ _ _ H3))). Defined.
Definition ty_trans {Γ s A B C} (e : ETy Γ s A B) (e' : ETy Γ s B C) : ETy Γ s A C.
Proof.
refine {| tyc := tyc e |}; intros G r Hr; destruct (ty_ok e _ _ Hr) as (H1&H2&H3), (ty_ok e' _ _ Hr) as (K1&K2&K3).
split; [exact H1|split; [exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) K2 (proj1 irr _ _ _ _ _ _ K1 _ _ (proj1 Hr) H2))|exact (Tcv_trans _ _ _ _ H3 K3)]].
Defined.
Lemma ty_LRf {Γ s A B C} (e : ETy Γ s A B) (e' : ETy Γ s A C) : LRf Γ s C (tyc e).
Proof.
intros G r Hr; destruct (ty_ok e' _ _ Hr) as (K1&K2&_); exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) K2 (proj1 irr _ _ _ _ _ _ K1 _ _ (proj1 Hr) (proj1 (ty_ok e _ _ Hr)))).
Qed.

(** * Terms *)
Definition tm_sym {Γ s t u A} (e : ETm Γ s t u A) : ETm Γ s u t A.
Proof. refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2]; split; [exact H1|exact (V2_sym _ _ _ _ _ _ _ (LR_wf _ _ _ _ _ _ H1) H2)]. Defined.
Definition tm_trans {Γ s t u w A} (e : ETm Γ s t u A) (e' : ETm Γ s u w A) : ETm Γ s t w A.
Proof.
refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2], (tm_ok e' _ _ Hr) as [K1 K2]; split; [exact H1|]; pose proof (LR_wf _ _ _ _ _ _ H1) as Hc.
pose proof (proj1 irr _ _ _ _ _ _ K1 _ _ (proj1 Hr) H1) as HQ; pose proof (V2_cst _ _ _ _ _ _ _ _ _ HQ (proj1 Hr) K2) as M.
pose proof (proj2 (proj2 irr) _ _ _ _ _ _ (proj1 (proj1 M)) _ _ _ (proj1 Hr) Hc (proj1 (proj2 (proj1 M))) (proj1 (proj2 (proj1 (proj2 H2)))) (proj1 (proj1 (proj2 H2)))) as E.
exact (V2_trans _ _ _ _ _ _ _ _ Hc H2 (V2_EQ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) M E)).
Defined.

Section Products.
Context {Γ : context} {sA s : sort} {A A' : term} (eA : ETy Γ sA A A').
Notation HA := (fun G r H => proj1 (ty_ok eA G r H)).
Definition tm_lam {t u B A1 A2} (e1 : ETy Γ sA A A1) (e2 : ETy Γ sA A A2) (e : ETm (Γ ,, A @ sA) s t u B) : ETm Γ s (tLambda A1 t) (tLambda A2 u) (tProd A B).
Proof.
refine {| tmc := fun G r Hr => mkPt (pc s (Pi HA (fun G r H => mkCd (pc0 (tmc e G r H))) B Hr)) (pin s (lamv HA (tmc e) Hr)) |}; intros G r Hr.
assert (HB : LRf (Γ ,, A @ sA) s B (fun G r H => mkCd (pc0 (tmc e G r H)))) by (intros X x Hx; exact (proj1 (tm_ok e _ _ Hx))).
destruct (Pi_ok HA _ _ HB _ _ Hr) as [Hc HL]; split; [exact HL|].
exact (in_V2 _ s (S_Q _ _ _ _ _ _ Hc) (Pi_plo HA _ _ HB _ _ Hr) _ _ _ _ (lam_V2 HA _ HB _ _ A1 A2 _ _ Hr (ty_LRf eA e1) (ty_LRf eA e2) (fun X x Hx => proj2 (tm_ok e X x Hx)))).
Defined.
(* the value of an argument, and its validity *)
Definition av {a b} (ea : ETm Γ sA a b A) {G} {r : env G} (Hr : VE Γ r) := arg HA Hr (proj1 (tm_ok ea G r Hr)) (pv0 (tmc ea G r Hr)).
Lemma av_V2 a b (ea : ETm Γ sA a b A) G (r : env G) (Hr : VE Γ r) : V2 r a b (rc hid (cc (tyc eA G r Hr))) (av ea Hr).
Proof. exact (arg_V2 HA Hr _ _ _ _ _ (proj1 (tm_ok ea G r Hr)) (proj2 (tm_ok ea G r Hr))). Qed.
Lemma av_ok {a b} (ea : ETm Γ sA a b A) {G} {r : env G} (Hr : VE Γ r) : okE (Ex (inst r a) (tyc eA G r Hr) hid (av ea Hr)).
Proof. exact (arg_ok HA Hr _ _ (proj1 (av_V2 _ _ ea _ _ Hr))). Qed.
Context {B B' : term} (eB : ETy (Γ ,, A @ sA) s B B').
Notation HB := (fun G r H => proj1 (ty_ok eB G r H)).
Definition ty_subst {a b} (ea : ETm Γ sA a b A) : ETy Γ s B[a..] B'[b..].
Proof.
refine {| tyc := fun G r Hr => tyc eB G (bnd (tyc eA) Hr G hid (inst r a) (av ea Hr)) (bnd_VE HA Hr hid (av_ok ea Hr)) |}; intros G r Hr.
pose proof (av_V2 _ _ ea _ _ Hr) as V; pose proof (inst_LR HA HB Hr _ _ (proj1 V) (av_ok ea Hr)) as L; pose proof (Q_rst _ _ _ _ _ _ hid (LR_wf _ _ _ _ _ _ (HA _ _ Hr))) as Ha.
assert (E2 : okE (Ex (inst r b) (tyc eA G r Hr) hid (av ea Hr))) by exact (conj Ha (proj1 (proj2 (proj1 (proj2 V))))).
pose proof (inst_LR HA (fun G r H => proj1 (proj2 (ty_ok eB G r H))) Hr _ _ (proj1 (proj2 V)) E2) as L2.
assert (HS : sim (bnd (tyc eA) Hr G hid (inst r a) (av ea Hr)) (bnd (tyc eA) Hr G hid (inst r b) (av ea Hr))).
{ apply sim_cons; [exact (conj Ha (proj2 (proj2 V)))|exact (proj1 (VE_rst _ _ _ _ hid Hr))]. }
pose proof (irr_sim _ _ _ _ _ _ _ _ _ HS (HB _ _ (bnd_VE HA Hr hid (av_ok ea Hr))) (HB _ _ (bnd_VE HA Hr hid E2))) as HQ.
pose proof (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) L2 (q_sym _ _ _ HQ)) as L3; exact (conj L (conj L3 (LR2_Tcv _ _ _ _ _ _ _ _ (proj1 Hr) L L3))).
Defined.
Definition fv {f g} (ef : ETm Γ s f g (tProd A B)) {G} {r : env G} (Hr : VE Γ r) := fnv HA HB Hr (proj1 (tm_ok ef G r Hr)) (pv0 (tmc ef G r Hr)).
Definition tm_app {f g a b} (ef : ETm Γ s f g (tProd A B)) (ea : ETm Γ sA a b A) : ETm Γ s (tApp f a) (tApp g b) B[a..].
Proof.
refine {| tmc := fun G r Hr => @mkPt _ G _ (cc (tyc eB G (bnd (tyc eA) Hr G hid (inst r a) (av ea Hr)) (bnd_VE HA Hr hid (av_ok ea Hr)))) (fv ef Hr G hid (inst r a) (av ea Hr) (av_ok ea Hr)) |}; intros G r Hr.
pose proof (av_V2 _ _ ea _ _ Hr) as V; pose proof (fn_V2 HA HB Hr _ _ _ _ _ (proj1 (tm_ok ef _ _ Hr)) (proj2 (tm_ok ef _ _ Hr))) as F.
split; [exact (inst_LR HA HB Hr _ _ (proj1 V) (av_ok ea Hr))|].
exact (app_V2 _ _ _ _ _ _ _ _ hid _ (cc (tyc eA G r Hr)) _ _ (fun D w b v (k : KX b (tyc eA G r Hr) w v) => cc (tyc eB D (bnd (tyc eA) Hr D w b v) (bnd_VE HA Hr w k))) _ _ _
  (proj1 Hr) (proj1 (Pi_ok HA _ _ HB _ _ Hr)) F V (proj1 (proj2 (proj1 V))) (av_ok ea Hr)).
Defined.
Definition tm_eta {f A1} (e1 : ETy Γ sA A A1) (ef : ETm Γ s f f (tProd A B)) : ETm Γ s (tLambda A1 (tApp (shf f) (tRel 0))) f (tProd A B).
Proof.
refine {| tmc := fun G r Hr => mkPt (pc s (Pi HA (tyc eB) B Hr)) (pin s (fv ef Hr)) |}; intros G r Hr.
pose proof (fn_V2 HA HB Hr _ _ _ _ _ (proj1 (tm_ok ef _ _ Hr)) (proj2 (tm_ok ef _ _ Hr))) as F.
destruct (Pi_ok HA _ _ HB _ _ Hr) as [Hc HL]; split; [exact HL|].
refine (in_V2 _ s (S_Q _ _ _ _ _ _ Hc) (Pi_plo HA _ _ HB _ _ Hr) _ _ _ _ (eta_V2 _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Hc _ (proj1 F))).
exact (LR_TS _ _ _ _ _ _ (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (ty_LRf eA e1 _ _ Hr) (q_sym _ _ _ (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HA _ _ Hr))))) (proj1 Hr)).
Defined.
Definition tm_beta {t a A1} (e1 : ETy Γ sA A A1) (e : ETm (Γ ,, A @ sA) s t t B) (ea : ETm Γ sA a a A) : ETm Γ s (tApp (tLambda A1 t) a) t[a..] B[a..].
Proof.
refine {| tmc := fun G r Hr => tmc e G (bnd (tyc eA) Hr G hid (inst r a) (av ea Hr)) (bnd_VE HA Hr hid (av_ok ea Hr)) |}; intros G r Hr.
assert (HB0 : LRf (Γ ,, A @ sA) s B (fun G r H => mkCd (pc0 (tmc e G r H)))) by (intros X x Hx; exact (proj1 (tm_ok e _ _ Hx))).
pose proof (proj1 (av_V2 _ _ ea _ _ Hr)) as V1; pose proof (Q_rst _ _ _ _ _ _ hid (LR_wf _ _ _ _ _ _ (HA _ _ Hr))) as Ha.
destruct (tm_ok e _ _ (bnd_VE HA Hr hid (av_ok ea Hr))) as [L1 L2].
pose proof (inst_LR HA HB0 Hr _ _ V1 (av_ok ea Hr)) as L; split; [exact L|]; pose proof (LR_wf _ _ _ _ _ _ L1) as Hc.
refine (V2_red _ _ _ _ _ _ _ (proj1 Hr) Hc (rBeta _ _ _ _) _ (Vd_subst _ _ _ _ _ _ _ _ _ _ (proj1 Hr) Ha Hc V1 _)).
- apply TR_none; intros D w r' Hs; pose proof (VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) Hs) as Hr'.
  assert (Oa : okE (Ent (inst r' a) (cc (tyc eA D r' Hr')) (av ea Hr'))) by exact (conj (LR_wf _ _ _ _ _ _ (HA _ _ Hr')) (T_hid _ _ _ _ _ _ _ (proj2 (av_ok ea Hr')))).
  pose proof (beta_trd HA (tmc e) HB0 t A1 (ty_LRf eA e1) (fun X x Hx => proj2 (tm_ok e X x Hx)) _ _ (VE_cons _ _ _ _ _ _ _ _ _ Hr' (HA _ _ Hr') Oa)) as K; rewrite (inst_cons _ _ _ B), (inst_cons _ _ _ t) in K.
  pose proof (LR_TS _ _ _ _ _ _ L (proj1 Hr) D w r' Hs) as KT; rewrite inst_one in KT |- *; exact (trd_conv _ _ _ _ _ K KT).
- refine (Vd_EQ _ _ _ _ _ _ _ _ _ _ _ (proj1 L2) (EQ_refl _ _ _ _ Hc (proj1 (proj2 (proj1 L2))))).
  apply sim_cons; [exact (av_ok ea Hr)|intros n; exact (rstE_id _ _ (proj1 Hr n))].
Defined.
End Products.

(** * Valid substitutions *)
Definition Sbo Δ Γ (σ σ' : nat -> term) G (r : env G) (Hr : VE Δ r) (re : env G) : Prop := VE Γ re /\ SUB σ re r /\ exists re' : env G, sim re re' /\ SUB σ' re' r.
Record ESub Δ Γ σ σ' := { esE : forall G (r : env G), VE Δ r -> env G; es_ok : forall G r Hr, Sbo Δ Γ σ σ' G r Hr (esE G r Hr) }.
Arguments esE {_ _ _ _} _ {_ _} _. Arguments es_ok {_ _ _ _} _ {_ _} _.
Lemma V2_sub G (re re' r : env G) σ σ' t t' V (c : bcode G V) v : wf c -> okenv r -> sim re re' -> SUB σ re r -> SUB σ' re' r -> V2 re t t' c v -> V2 r (subst_term σ t) (subst_term σ' t') c v.
Proof.
intros Hc Hr Hs S1 S2 (H1&H2&H3); pose proof (EQ_refl _ _ _ _ Hc (proj1 (proj2 H2))) as E2; pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hs H2 E2) as H2'.
pose proof (sim_r _ _ _ (sim_sym _ _ _ Hs)) as O1; pose proof (sim_r _ _ _ Hs) as O2.
split; [exact (conj (proj2 (proj2 substitution_all) _ _ _ _ _ _ (proj1 H1) _ _ O1 Hr S1) (STB_sub _ _ _ _ _ _ _ _ O1 Hr S1 Hc (proj2 H1)))|split].
- exact (conj (proj2 (proj2 substitution_all) _ _ _ _ _ _ (proj1 H2') _ _ O2 Hr S2) (STB_sub _ _ _ _ _ _ _ _ O2 Hr S2 Hc (proj2 H2'))).
- rewrite (SUB_inst _ _ _ _ _ S1), (SUB_inst _ _ _ _ _ S2); exact (e_trans _ _ _ _ Hc Hc H3 (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs Hc H2 H2')).
Qed.
Lemma LR_sb so G (re r : env G) σ A V (c : bcode G V) : okenv re -> okenv r -> SUB σ re r -> LR so G re A _ c -> LR so G r (subst_term σ A) _ c.
Proof. intros H1 H2 H3 H; exact (proj1 substitution_all _ _ _ _ _ _ H _ _ H1 H2 H3). Qed.
Section Sb.
Context {Δ Γ : context} {σ σ' : nat -> term} (es : ESub Δ Γ σ σ').
Definition ty_sub {s P P'} (eP : ETy Γ s P P') : ETy Δ s (subst_term σ P) (subst_term σ' P').
Proof.
refine {| tyc := fun G r Hr => tyc eP G (esE es Hr) (proj1 (es_ok es Hr)) |}; intros G r Hr; pose (V1 := proj1 (es_ok es Hr)); destruct (proj2 (es_ok es Hr)) as (S1&re'&Hs&S2); destruct (ty_ok eP _ _ V1) as (H1&H2&_).
pose proof (LR_sb _ _ _ _ _ _ _ _ (proj1 V1) (proj1 Hr) S1 H1) as L1.
assert (H2' : LR s G re' P' _ (cc (tyc eP G _ V1))).
{ pose proof (VE_sim _ _ _ _ V1 Hs) as V2'; destruct (ty_ok eP _ _ V2') as (_&K2&_); exact (LR_Q _ _ _ _ _ _ _ _ (proj1 V2') K2 (q_sym _ _ _ (irr_sim _ _ _ _ _ _ _ _ _ Hs H2 K2))). }
pose proof (LR_sb _ _ _ _ _ _ _ _ (sim_r _ _ _ Hs) (proj1 Hr) S2 H2') as L2; exact (conj L1 (conj L2 (LR2_Tcv _ _ _ _ _ _ _ _ (proj1 Hr) L1 L2))).
Defined.
Definition tm_sub {s t t' A} (et : ETm Γ s t t' A) : ETm Δ s (subst_term σ t) (subst_term σ' t') (subst_term σ A).
Proof.
refine {| tmc := fun G r Hr => tmc et G (esE es Hr) (proj1 (es_ok es Hr)) |}; intros G r Hr; pose (V1 := proj1 (es_ok es Hr)); destruct (proj2 (es_ok es Hr)) as (S1&re'&Hs&S2); destruct (tm_ok et _ _ V1) as (H1&H2).
split; [exact (LR_sb _ _ _ _ _ _ _ _ (proj1 V1) (proj1 Hr) S1 H1)|exact (V2_sub _ _ _ _ _ _ _ _ _ _ _ (LR_wf _ _ _ _ _ _ H1) (proj1 Hr) Hs S1 S2 H2)].
Defined.
Section Cons.
Context {sA : sort} {A A' u u' : term} (eA : ETy Γ sA A A') (eu : ETm Δ sA u u' (subst_term σ A)).
Section Env.
Context {G} {r : env G} (Hr : VE Δ r).
Notation V1 := (proj1 (es_ok es Hr)).
Lemma esc_Q : Q (pc0 (tmc eu G r Hr)) (cc (tyc eA G _ V1)).
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok eu _ _ Hr)) _ _ (proj1 Hr) (LR_sb _ _ _ _ _ _ _ _ (proj1 V1) (proj1 Hr) (proj1 (proj2 (es_ok es Hr))) (proj1 (ty_ok eA _ _ V1)))). Qed.
Definition esc_e : ent G := Ent (inst r u) (cc (tyc eA G _ V1)) (cst esc_Q (pv0 (tmc eu G r Hr))).
Lemma esc_ok : Sbo Δ (Γ ,, A @ sA) (u .: σ) (u' .: σ') G r Hr (cons esc_e (esE es Hr)).
Proof.
pose proof (V2_cst _ _ _ _ _ _ _ _ _ esc_Q (proj1 Hr) (proj2 (tm_ok eu _ _ Hr))) as (H1&H2&H3); pose (V1 := proj1 (es_ok es Hr)); destruct (proj2 (es_ok es Hr)) as (S1&re'&Hs&S2); pose proof (proj1 (ty_ok eA _ _ V1)) as HL; pose proof (LR_wf _ _ _ _ _ _ HL) as Hc.
split; [exact (VE_cons _ _ _ _ _ _ _ _ _ V1 HL (conj Hc (proj1 (proj2 H1))))|split].
- intros [|n]; [|exact (S1 n)]; split; [reflexivity|right; exact (conj (HS_wf _ _ _ Hc) H1)].
- exists (cons (Ent (inst r u') (cc (tyc eA G _ V1)) (cst esc_Q (pv0 (tmc eu G r Hr)))) re'); split; [apply sim_cons; [exact (conj Hc H3)|exact Hs]|].
  intros [|n]; [|exact (S2 n)]; split; [reflexivity|right; exact (conj (HS_wf _ _ _ Hc) H2)].
Qed.
End Env.
Definition es_cons : ESub Δ (Γ ,, A @ sA) (u .: σ) (u' .: σ').
Proof. exact {| esE := fun G r Hr => cons (esc_e Hr) (esE es Hr); es_ok := fun G r Hr => esc_ok Hr |}. Defined.
End Cons.
End Sb.
Definition es_ren {Δ Γ} (ρ : nat -> nat) (H : forall G (r : env G), VE Δ r -> VE Γ (fun n => r (ρ n))) : ESub Δ Γ (fun n => tRel (ρ n)) (fun n => tRel (ρ n)).
Proof.
refine {| esE := fun G r _ => fun n => r (ρ n) |}; intros G r Hr.
assert (K : SUB (fun n => tRel (ρ n)) (fun n => r (ρ n)) r) by (intros n; split; [reflexivity|left; exact (ex_intro _ (ρ n) (conj eq_refl (proj1 Hr (ρ n))))]).
exact (conj (H _ _ Hr) (conj K (ex_intro _ _ (conj (proj1 (H _ _ Hr)) K)))).
Defined.
End Gt.
Arguments ESub {GT} Δ Γ σ σ'.
Arguments esE {GT _ _ _ _} _ {_ _} _. Arguments es_ok {GT _ _ _ _} _ {_ _} _.
