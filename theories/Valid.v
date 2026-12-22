(* Closure properties of valid terms, on the way to the fundamental lemma. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes LR Subst.
Import Pred (cv, cv_sym, cv_trans).

(** * Valid terms, and pairs of convertible valid terms *)
Definition Vd {G} (r : env G) t {V} (c : bcode G V) (v : V G hid) : Prop := VAL G r t _ c v /\ STB r t c v.
Definition V2 {G} (r : env G) t u {V} (c : bcode G V) (v : V G hid) : Prop := Vd r t c v /\ Vd r u c v /\ T c c (inst r t) v (inst r u) v.

Lemma T_EQ G t t' V (c : bcode G V) v V' (c' : bcode G V') v' : Q c c' -> T c c' t v t' v' -> EQ t c v c' v'.
Proof.
intros H K; split; [exact H|]; pose proof (q_sym _ _ _ H) as Hs; pose proof (e_sym _ _ _ H K) as K'.
exact (e_trans _ _ _ _ H (q_r _ _ _ H) K (mix2 _ _ Hs K')).
Qed.
Lemma T_Ql G V (c : bcode G V) v V' (c' : bcode G V') v' t t' u : EQ t c v c' v' -> T c c t v u v -> T c' c' t v' t' v' -> T c c' u v t' v'.
Proof.
intros [H K] H1 H2; exact (e_trans _ _ _ _ H (q_r _ _ _ H) (e_trans _ _ _ _ (q_l _ _ _ H) H (e_sym _ _ _ (q_l _ _ _ H) H1) K) H2).
Qed.
Lemma Vd_EQ G (r r' : env G) t V (c : bcode G V) v V' (c' : bcode G V') v' : sim r r' -> Vd r t c v -> EQ (inst r t) c v c' v' -> Vd r' t c' v'.
Proof.
intros Hr [H1 H2] He; split; [exact (VAL_sim _ _ _ _ _ _ _ _ _ _ Hr He H1)|].
pose proof (sim_r _ _ _ (sim_sym _ _ _ Hr)) as Ho; pose proof (q_l _ _ _ (proj1 He)) as Hc.
rewrite <- (rinstId'_term t).
exact (STB_ren _ _ hid id r r' t _ _ _ _ _ _ Ho (sim_r _ _ _ Hr) Hc (sim_REN _ _ _ Ho Hr) H2 (EQ_hidl _ _ _ _ _ _ _ _ He)).
Qed.
(* two valid instances of a term are related *)
Lemma Vd_rel G (r r' : env G) t V (c : bcode G V) v V' (c' : bcode G V') v' : sim r r' -> Q c c' -> Vd r t c v -> Vd r' t c' v' -> T c c' (inst r t) v (inst r' t) v'.
Proof.
intros Hr HQ H H'; pose proof (sim_r _ _ _ (sim_sym _ _ _ Hr)) as Ho.
pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ (sim_sym _ _ _ Hr) H' (EQ_refl _ _ _ _ (q_r _ _ _ HQ) (proj1 (proj2 H')))) as H2.
pose proof (proj2 (proj2 irr) _ _ _ _ _ _ (proj1 H) _ _ _ Ho HQ (proj1 (proj2 H)) (proj1 (proj2 H2)) (proj1 H2)) as [_ E].
pose proof (proj2 (proj2 H2) G hid r' (fun n => eqE_trans _ _ _ _ (rstE_id _ _ (Ho n)) (Hr n))) as K; rewrite Rh_id in K.
pose proof (EQ_T _ _ _ _ _ _ _ _ (EQ_hid _ _ _ _ (q_r _ _ _ HQ) (proj1 (proj2 H2))) K) as K'.
exact (e_trans _ _ _ _ HQ (q_r _ _ _ HQ) E K').
Qed.
Lemma V2_l G r t u V (c : bcode G V) v : V2 r t u c v -> V2 r t t c v. Proof. intros (H&_&_); split; [exact H|split; [exact H|apply H]]. Qed.
Lemma V2_sym G r t u V (c : bcode G V) v : wf c -> V2 r t u c v -> V2 r u t c v.
Proof. intros Hc (H&H'&K); split; [exact H'|split; [exact H|exact (e_sym _ _ _ Hc K)]]. Qed.
Lemma V2_trans G r t u w V (c : bcode G V) v : wf c -> V2 r t u c v -> V2 r u w c v -> V2 r t w c v.
Proof. intros Hc (H&_&K) (_&H'&K'); split; [exact H|split; [exact H'|exact (e_trans _ _ _ _ Hc Hc K K')]]. Qed.
Lemma V2_EQ G (r : env G) t u V (c : bcode G V) v V' (c' : bcode G V') v' : okenv r -> V2 r t u c v -> EQ (inst r t) c v c' v' -> V2 r t u c' v'.
Proof.
intros Hr (H&H'&K) He; pose proof (q_l _ _ _ (proj1 He)) as Hc.
split; [exact (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hr H He)|split; [exact (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hr H' (EQ_tm _ _ _ _ _ _ _ _ _ _ _ He Hc K))|exact (EQ_T _ _ _ _ _ _ _ _ He K)]].
Qed.

(** total casts between the values of two codes *)
Definition cst {G V} (c : bcode G V) {V'} (c' : bcode G V') (v : V G hid) : V' G hid := cl _ _ (cast U_leaf c _ _ c') G hid hid v.
Lemma cst_EQ G t V (c : bcode G V) V' (c' : bcode G V') v : Q c c' -> T c c t v t v -> EQ t c v c' (cst c c' v).
Proof. intros H K; split; [exact H|exact (@l_cl _ _ _ _ (laws U_leaf c) _ _ _ _ _ _ _ _ _ _ _ _ (q_l _ _ _ H) H K)]. Qed.
Lemma V2_cst G (r : env G) t u V (c : bcode G V) V' (c' : bcode G V') v : okenv r -> Q c c' -> V2 r t u c v -> V2 r t u c' (cst c c' v).
Proof. intros Hr HQ H; exact (V2_EQ _ _ _ _ _ _ _ _ _ _ Hr H (cst_EQ _ _ _ _ _ _ _ HQ (proj1 (proj2 (proj1 H))))). Qed.
Lemma T_cst G t t' V (c : bcode G V) v V' (c' : bcode G V') v' W (d : bcode G W) W' (d' : bcode G W') :
  Q c d -> Q c' d' -> Q c c' -> T c c' t v t' v' -> T d d' t (cst c d v) t' (cst c' d' v').
Proof.
intros H H' HQ K; pose proof (cst_EQ _ _ _ _ _ _ _ H (e_l _ _ _ HQ K)) as [_ E]; pose proof (cst_EQ _ _ _ _ _ _ _ H' (e_r _ _ _ HQ K)) as [_ E'].
exact (e_trans _ _ _ _ (q_sym _ _ _ H) (q_trans _ _ _ _ HQ H') (e_sym _ _ _ H E) (e_trans _ _ _ _ HQ H' K E')).
Qed.

(** * Restriction *)
Lemma LR_rst so G r A V (c : bcode G V) D (w : D ⊑ G) : okenv r -> LR so G r A _ c -> LR so D (rste w r) A _ (rc w c).
Proof.
intros Hr H; pose proof (sim_rst _ _ w _ _ Hr) as Hw; rewrite <- (rinstId'_term A).
exact (proj1 renaming _ _ _ _ _ _ H _ w id _ _ _ Hr Hw Hw (Q_rst _ _ _ _ _ _ w (LR_wf _ _ _ _ _ _ H))).
Qed.
Lemma Vd_ren G (r : env G) t V (c : bcode G V) v D (w : D ⊑ G) x r' V' (c' : bcode D V') v' : okenv r -> okenv r' -> wf c -> REN w x r r' -> Vd r t c v ->
  EQ (Rh w (inst r t)) (rc w c) (res c w v) c' v' -> Vd r' (ren_term x t) c' v'.
Proof.
intros Hr Hr' Hc H [H1 H2] He; split; [exact (proj2 (proj2 renaming) _ _ _ _ _ _ H1 _ w x _ _ _ _ Hr Hr' H He)|].
exact (STB_ren _ _ w x r r' t _ _ _ _ _ _ Hr Hr' Hc H H2 He).
Qed.
Lemma Vd_rst G (r : env G) t V (c : bcode G V) v D (w : D ⊑ G) : okenv r -> wf c -> Vd r t c v -> Vd (rste w r) t (rc w c) (res c w v).
Proof.
intros Hr Hc H; pose proof (sim_rst _ _ w _ _ Hr) as Hw; rewrite <- (rinstId'_term t).
exact (Vd_ren _ _ _ _ _ _ _ w id _ _ _ _ Hr Hw Hc Hw H (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Hc (proj1 (proj2 H))))).
Qed.
Lemma Vd_subst G (r : env G) u V (d : bcode G V) v t V' (c : bcode G V') g : okenv r -> wf d -> wf c -> Vd r u d v ->
  Vd (cons (Ent (inst r u) d v) r) t c g -> Vd r t[u..] c g.
Proof.
intros Hr Hd Hc [H1 H2] [K1 K2]; split; [exact (substitution_VAL _ _ _ _ _ _ _ _ _ _ Hr Hd H1 H2 K1)|].
refine (STB_sub _ _ _ _ _ _ _ _ _ Hr (SUB_one _ _ _ _ _ _ Hr (HS_wf _ _ _ Hd) H1 H2) Hc K2).
apply sim_cons; [exact (conj Hd (proj1 H2))|exact Hr].
Qed.

(** * Anti-reduction *)
Lemma red_inst G (r : env G) A o A' : red r A o A' -> inhabited ([inst r A ⤳* inst (ext o r) A']).
Proof.
induction 1 as [A s t a|f o f' u s H [IH]|s P a b n [[_ [[Hn] _]] _]|s P a b n m v Hn [Hm]]; constructor.
- replace (inst (ext None r) t[a..]) with ((subst_term (up_term_term (sub r)) t)[(inst r a)..]) by (unfold inst; now asimpl).
  apply redalg_one_step; constructor.
- replace (inst (ext o r) (tApp f' (sh o u) s)) with (tApp (inst (ext o r) f') (inst r u) s); [now apply (redalg_app (s := s) (u := inst r u))|].
  destruct o; [|reflexivity]; cbn; f_equal; unfold inst; rewrite renSubst_term; now apply ext_term.
- etransitivity; [exact (redalg_natElim Hn)|]; apply redalg_one_step; constructor.
- etransitivity; [exact (redalg_natElim Hm)|].
  replace (inst (ext (Some (m, v)) r) _) with (tApp (tApp (inst r b) m set) (tNatElim s (subst_term (up_term_term (sub r)) P) (inst r a) (inst r b) m) s).
  + apply redalg_one_step; constructor.
  + unfold inst, stp; cbn; rewrite !renSubst_term; f_equal; f_equal; apply ext_term; intros [|q]; reflexivity.
Qed.
Lemma STB_red G (r : env G) t o t' V (c : bcode G V) v : okenv r -> wf c -> red r t o t' -> STB (ext o r) t' c v -> STB r t c v.
Proof.
intros Hr Hc Hred [H1 H2]; destruct (red_inst _ _ _ _ _ Hred) as [R1]; split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc R1 R1 H1)|].
intros D w r' H; destruct (red_ren _ _ w id r r' _ _ _ Hr (sim_r _ _ _ H) H Hred) as (o'&Ho&Hred'); rewrite rinstId'_term in Hred'.
destruct (red_inst _ _ _ _ _ Hred') as [R2]; pose proof (REN_ext _ _ w id r r' o o' H Ho) as H3.
refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Q_rst _ _ _ _ _ _ w Hc) (Rh_red _ _ w _ _ R1) R2 _).
rewrite inst_x; exact (H2 D w (fun n => ext o' r' (shr o id n)) H3).
Qed.
Lemma VAL_red_gen G r0 t' V (c : bcode G V) v : VAL G r0 t' _ c v -> okenv r0 -> forall r t o x, okenv r -> red r t o (ren_term x t') -> REN hid x r0 (ext o r) -> VAL G r t _ c v.
Proof.
induction 1 as [G r0 u0 P v|G r0 u0 v|G r0 t' so C H|G r0 t' l S H|G r0 t' G0 w0 so Va a Vf f g _ IH]; intros Hr0 r t o x Hr Hred Hx; try constructor.
- eapply lrRed; [exact Hred|].
  exact (proj1 renaming _ _ _ _ _ _ H _ hid x _ _ _ Hr0 (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) Hx (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H))).
- eapply lrRed; [exact Hred|].
  exact (proj1 renaming _ _ _ _ _ _ H _ hid x _ _ _ Hr0 (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) Hx (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H))).
- intros D w b v Hb; set (e := Ent b (rc (w ∘ w0) a) v).
  assert (Ho : okenv (cons e (rste w r))) by (apply sim_cons; [exact Hb|now apply sim_rst]).
  assert (Ho0 : okenv (cons e (rste w r0))) by (apply sim_cons; [exact Hb|now apply sim_rst]).
  destruct (red_ren _ _ w shift _ (cons e (rste w r)) _ _ _ Hr Ho (REN_shift _ _ w e _ Hr) Hred) as (o'&Horel&Hred').
  pose (x' := fun n => match n with 0 => match o' with None => 0 | Some _ => 1 end | S n => shr o shift (x n) end).
  refine (IH D w b v Hb Ho0 (cons e (rste w r)) _ o' x' Ho _ _).
  + refine (eq_ind _ (fun z => red (cons e (rste w r)) (tApp (shf t) (tRel 0) so) o' z) (rApp _ _ _ _ (tRel 0) so Hred') _ _).
    refine (f_equal2 (fun a b => tApp a b so) _ _); [rewrite !renRen_term; now apply extRen_term|destruct o'; reflexivity].
  + intros [|n].
    * eapply eqE_trans; [exact (rstE_id _ _ Hb)|]; unfold x'; destruct o'; exact Hb.
    * eapply eqE_trans; [exact (rstE_id _ _ (Ho0 (S n)))|].
      pose proof (REN_ext _ _ w shift _ _ o o' (REN_shift _ _ w e _ Hr) Horel (x n)) as K.
      refine (eqE_trans _ _ _ _ (eqE_rst _ _ w _ _ _) K); exact (eqE_trans _ _ _ _ (eqE_sym _ _ _ (rstE_id _ _ (Hr0 n))) (Hx n)).
Qed.
Lemma Vd_red G (r : env G) t o t' V (c : bcode G V) v : okenv r -> wf c -> red r t o t' -> Vd (ext o r) t' c v -> Vd r t c v.
Proof.
intros Hr Hc Hred [H1 H2]; split; [|exact (STB_red _ _ _ _ _ _ _ _ Hr Hc Hred H2)].
pose proof (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) as Ho; refine (VAL_red_gen _ _ _ _ _ _ H1 Ho r t o id Hr _ (sim_REN _ _ _ Ho Ho)).
now rewrite rinstId'_term.
Qed.
Lemma V2_red G (r : env G) t t' V (c : bcode G V) v : okenv r -> wf c -> red r t None t' -> Vd r t' c v -> V2 r t t' c v.
Proof.
intros Hr Hc Hred H; split; [exact (Vd_red _ _ _ _ _ _ _ _ Hr Hc Hred H)|split; [exact H|]].
destruct (red_inst _ _ _ _ _ Hred) as [R]; refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc R _ (proj1 (proj2 H))); reflexivity.
Qed.
