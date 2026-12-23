(* Closure properties of valid terms, on the way to the fundamental lemma. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Import Values Codes Escape Levels Env LR Subst Irr.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, sc, bot, bot_dec).

(** * Valid terms, and pairs of convertible valid terms *)
Definition Vd {G} (r : env G) t {σ V} (c : bcode σ G V) (v : V G hid) : Prop := VAL G r t _ c v /\ STB r t c v.
Definition V2 {G} (r : env G) t u {σ V} (c : bcode σ G V) (v : V G hid) : Prop := Vd r t c v /\ Vd r u c v /\ T c c (inst r t) v (inst r u) v.

Lemma T_EQ G t t' {σ} V (c : bcode σ G V) v {σ'} V' (c' : bcode σ' G V') v' : Q c c' -> T c c' t v t' v' -> EQ t c v c' v'.
Proof.
intros H K; split; [exact H|]; pose proof (q_sym H) as Hs; pose proof (e_sym H K) as K'.
exact (e_trans H (q_r H) K (mix2 Hs K')).
Qed.
Lemma T_Ql {σ} G V (c : bcode σ G V) v {σ'} V' (c' : bcode σ' G V') v' t t' u : EQ t c v c' v' -> T c c t v u v -> T c' c' t v' t' v' -> T c c' u v t' v'.
Proof.
intros [H K] H1 H2; exact (e_trans H (q_r H) (e_trans (q_l H) H (e_sym (q_l H) H1) K) H2).
Qed.
Lemma Vd_EQ G (r r' : env G) t {σ} V (c : bcode σ G V) v {σ'} V' (c' : bcode σ' G V') v' : sim r r' -> Vd r t c v -> EQ (inst r t) c v c' v' -> Vd r' t c' v'.
Proof.
intros Hr [H1 H2] He; split; [exact (VAL_sim _ _ _ _ _ _ _ _ _ _ Hr He H1)|].
pose proof (sim_r _ _ _ (sim_sym _ _ _ Hr)) as Ho; pose proof (q_l (proj1 He)) as Hc.
rewrite <- (rinstId'_term t).
exact (STB_ren _ _ hid id r r' t _ _ _ _ _ _ Ho (sim_r _ _ _ Hr) Hc (sim_REN _ _ _ Ho Hr) H2 (EQ_hidl _ _ _ _ _ _ _ _ He)).
Qed.
(* two valid instances of a term are related *)
Lemma Vd_rel G (r r' : env G) t {σ} V (c : bcode σ G V) v {σ'} V' (c' : bcode σ' G V') v' : sim r r' -> Q c c' -> Vd r t c v -> Vd r' t c' v' -> T c c' (inst r t) v (inst r' t) v'.
Proof.
intros Hr HQ H H'; pose proof (sim_r _ _ _ (sim_sym _ _ _ Hr)) as Ho.
pose proof (Vd_EQ _ _ _ _ _ _ _ _ _ _ (sim_sym _ _ _ Hr) H' (EQ_refl _ _ _ _ (q_r HQ) (proj1 (proj2 H')))) as H2.
pose proof (proj2 (proj2 irr) _ _ _ _ _ _ _ (proj1 H) _ _ _ _ Ho HQ (proj1 (proj2 H)) (proj1 (proj2 H2)) (proj1 H2)) as [_ E].
pose proof (proj2 (proj2 H2) G hid r' (fun n => eqE_trans _ _ _ _ (rstE_id _ _ (Ho n)) (Hr n))) as K; rewrite Rh_id in K.
pose proof (EQ_T _ _ _ _ _ _ _ _ (EQ_hid _ _ _ _ (q_r HQ) (proj1 (proj2 H2))) K) as K'.
exact (e_trans HQ (q_r HQ) E K').
Qed.
Lemma V2_l G r t u {σ} V (c : bcode σ G V) v : V2 r t u c v -> V2 r t t c v. Proof. intros (H&_&_); split; [exact H|split; [exact H|apply H]]. Qed.
Lemma V2_sym G r t u {σ} V (c : bcode σ G V) v : wf c -> V2 r t u c v -> V2 r u t c v.
Proof. intros Hc (H&H'&K); split; [exact H'|split; [exact H|exact (e_sym Hc K)]]. Qed.
Lemma V2_trans G r t u w {σ} V (c : bcode σ G V) v : wf c -> V2 r t u c v -> V2 r u w c v -> V2 r t w c v.
Proof. intros Hc (H&_&K) (_&H'&K'); split; [exact H|split; [exact H'|exact (e_trans Hc Hc K K')]]. Qed.
Lemma V2_EQ G (r : env G) t u {σ} V (c : bcode σ G V) v {σ'} V' (c' : bcode σ' G V') v' : okenv r -> V2 r t u c v -> EQ (inst r t) c v c' v' -> V2 r t u c' v'.
Proof.
intros Hr (H&H'&K) He; pose proof (q_l (proj1 He)) as Hc.
split; [exact (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hr H He)|split; [exact (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hr H' (EQ_tm _ _ _ _ _ _ _ _ _ _ _ He Hc K))|exact (EQ_T _ _ _ _ _ _ _ _ He K)]].
Qed.

(** casts between the values of two equivalent codes *)
Definition cst {σ G V} {c : bcode σ G V} {σ' V'} {c' : bcode σ' G V'} (H : Q c c') (v : V G hid) : V' G hid := up U_leaf c (laws U_leaf c) G hid G V' c' hid H v.
Lemma cst_EQ G t {σ} V (c : bcode σ G V) {σ'} V' (c' : bcode σ' G V') v (H : Q c c') : T c c t v t v -> EQ t c v c' (cst H v).
Proof. intros K; split; [exact H|exact (l_up (laws U_leaf c) H K)]. Qed.
Lemma V2_cst G (r : env G) t u {σ} V (c : bcode σ G V) {σ'} V' (c' : bcode σ' G V') v (HQ : Q c c') : okenv r -> V2 r t u c v -> V2 r t u c' (cst HQ v).
Proof. intros Hr H; exact (V2_EQ _ _ _ _ _ _ _ _ _ _ Hr H (cst_EQ _ _ _ _ _ _ _ HQ (proj1 (proj2 (proj1 H))))). Qed.

(** * Restriction *)
Lemma LR_rst so G r A V (c : bcode so G V) D (w : D ⊑ G) : okenv r -> LR so G r A _ c -> LR so D (rste w r) A _ (rc w c).
Proof.
intros Hr H; pose proof (sim_rst _ _ w _ _ Hr) as Hw; rewrite <- (rinstId'_term A).
exact (proj1 renaming _ _ _ _ _ _ H _ w id _ _ _ Hr Hw Hw (Q_rst _ _ _ _ _ _ w (LR_wf _ _ _ _ _ _ H))).
Qed.
Lemma Vd_ren G (r : env G) t {σ} V (c : bcode σ G V) v D (w : D ⊑ G) x r' {σ'} V' (c' : bcode σ' D V') v' : okenv r -> okenv r' -> wf c -> REN w x r r' -> Vd r t c v ->
  EQ (Rh w (inst r t)) (rc w c) (res c w v) c' v' -> Vd r' (ren_term x t) c' v'.
Proof.
intros Hr Hr' Hc H [H1 H2] He; split; [exact (proj2 (proj2 renaming) _ _ _ _ _ _ _ H1 _ w x _ _ _ _ _ Hr Hr' H He)|].
exact (STB_ren _ _ w x r r' t _ _ _ _ _ _ Hr Hr' Hc H H2 He).
Qed.
Lemma Vd_rst G (r : env G) t {σ} V (c : bcode σ G V) v D (w : D ⊑ G) : okenv r -> wf c -> Vd r t c v -> Vd (rste w r) t (rc w c) (res c w v).
Proof.
intros Hr Hc H; pose proof (sim_rst _ _ w _ _ Hr) as Hw; rewrite <- (rinstId'_term t).
exact (Vd_ren _ _ _ _ _ _ _ w id _ _ _ _ Hr Hw Hc Hw H (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Hc (proj1 (proj2 H))))).
Qed.
Lemma Vd_subst G (r : env G) u {σ} V (d : bcode σ G V) v t {σ'} V' (c : bcode σ' G V') g : okenv r -> wf d -> wf c -> Vd r u d v ->
  Vd (cons (Ent (inst r u) d v) r) t c g -> Vd r t[u..] c g.
Proof.
intros Hr Hd Hc [H1 H2] [K1 K2]; split; [exact (substitution_VAL _ _ _ _ _ _ _ _ _ _ Hr Hd H1 H2 K1)|].
refine (STB_sub _ _ _ _ _ _ _ _ _ Hr (SUB_one _ _ _ _ _ _ Hr (HS_wf _ _ _ Hd) H1 H2) Hc K2).
apply sim_cons; [exact (conj Hd (proj1 H2))|exact Hr].
Qed.

(** * Scoping of the instances *)
Lemma sc_code G {σ V} (c : bcode σ G V) {σ' V'} (c' : bcode σ' G V') t v t' v' : σ = set -> Q c c' -> T c c' t v t' v' -> sc G t /\ sc G t'.
Proof. intros e H K; pose proof (escape' _ _ _ H e K) as (S1&S2&_); exact (conj S1 S2). Qed.
Lemma SC_rel G (r : env G) n : es (r n) = set -> SC r (tRel n).
Proof. intros e D w r' H; destruct (H n) as [K1 K2]; exact (proj2 (sc_code _ _ _ _ _ _ _ e K1 K2)). Qed.
Lemma SC_app G (r : env G) t u s : SC r t -> (s = set -> SC r u) -> SC r (tApp t u s).
Proof. intros H H' D w r' Hr; apply Basics.sc_app; [exact (H D w r' Hr)|intros e; exact (H' e D w r' Hr)]. Qed.
Lemma SC_STB G (r : env G) t {σ V} (c : bcode σ G V) v : σ = set -> wf c -> STB r t c v -> SC r t.
Proof. intros e Hc [_ H] D w r' Hr; exact (proj2 (sc_code _ _ _ _ _ _ _ e (Q_rst _ _ _ _ _ _ w Hc) (H D w r' Hr))). Qed.

(** * Anti-reduction *)
Lemma STB_red G (r : env G) t o t' {σ} V (c : bcode σ G V) v : okenv r -> wf c -> (σ = set -> SC r t) -> red r t o t' -> STB (ext o r) t' c v -> STB r t c v.
Proof.
intros Hr Hc HS Hred [H1 H2]; destruct (red_inst _ _ _ _ _ Hred) as [R1]; split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc (fun e => conj (SC_i _ _ _ Hr (HS e)) (SC_i _ _ _ Hr (HS e))) R1 R1 H1)|].
intros D w r' H; destruct (red_ren _ _ w id r r' _ _ _ Hr (sim_r _ _ _ H) H Hred) as (o'&Ho&Hred'); rewrite rinstId'_term in Hred'.
destruct (red_inst _ _ _ _ _ Hred') as [R2]; pose proof (REN_ext _ _ w id r r' o o' H Ho) as H3.
refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Q_rst _ _ _ _ _ _ w Hc) (fun e => conj (sc_Rh _ _ w _ (SC_i _ _ _ Hr (HS e))) (HS e D w r' H)) (Rh_red _ _ w _ _ R1) R2 _).
rewrite inst_x; exact (H2 D w (fun n => ext o' r' (shr o id n)) H3).
Qed.
(* up to a renaming, with the relation between the two instances *)
Lemma STB_red_ren G (r0 r : env G) t t' o x {σ} V (c : bcode σ G V) v : okenv r0 -> okenv r -> wf c -> (σ = set -> SC r t) -> red r t o (ren_term x t') -> REN hid x r0 (ext o r) -> STB r0 t' c v ->
  STB r t c v /\ T c c (inst r0 t') v (inst r t) v.
Proof.
intros Hr0 Hr Hc HS Hred Hx Hu; pose proof (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) as Ho; split.
- refine (STB_red _ _ _ _ _ _ _ _ Hr Hc HS Hred _).
  exact (STB_ren _ _ hid x r0 (ext o r) t' _ c v _ c v Hr0 Ho Hc Hx Hu (EQ_hidl _ _ _ _ _ _ _ _ (EQ_refl _ _ _ _ Hc (proj1 Hu)))).
- pose proof (proj2 Hu G hid (fun n => ext o r (x n)) Hx) as K; rewrite Rh_id in K.
  pose proof (EQ_T _ _ _ _ _ _ _ _ (EQ_hid _ _ _ _ Hc (proj1 Hu)) K) as K'; destruct (red_inst _ _ _ _ _ Hred) as [R]; rewrite inst_x in R.
  refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc (fun e => conj (proj1 (sc_code _ _ _ _ _ _ _ e Hc (proj1 Hu))) (SC_i _ _ _ Hr (HS e))) _ R K'); reflexivity.
Qed.
Lemma VAL_red_gen G r0 t' s V (c : bcode s G V) v : VAL G r0 t' V c v -> okenv r0 -> forall r t o x, okenv r -> (s = set -> SC r t) -> red r t o (ren_term x t') -> REN hid x r0 (ext o r) -> VAL G r t V c v.
Proof.
induction 1 as [G r0 u0 P v|G r0 u0 v|G r0 u0 v|G r0 t' C H|G r0 t' l S H|G r0 t' G0 w0 so Va a Ka Vf f g _ IH|G r0 t' G0 w0 Va a Ka Vf f g Hs Hu _ IH1 _ IH2]; intros Hr0 r t o x Hr HS Hred Hx.
- apply vlS.
- apply vlE.
- apply vlN.
- apply vlT; eapply lrRed; [exact Hred|exact (HS eq_refl)|].
  exact (proj1 renaming _ _ _ _ _ _ H _ hid x _ _ _ Hr0 (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) Hx (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H))).
- apply vlU; eapply lrRed; [exact Hred|exact (HS eq_refl)|].
  exact (proj1 renaming _ _ _ _ _ _ H _ hid x _ _ _ Hr0 (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) Hx (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H))).
- apply vlA; intros D w b v k Hb; set (e := Ent b (rc (w ∘ w0) a) v).
  assert (Ho : okenv (cons e (rste w r))) by (apply sim_cons; [exact Hb|now apply sim_rst]).
  assert (Ho0 : okenv (cons e (rste w r0))) by (apply sim_cons; [exact Hb|now apply sim_rst]).
  destruct (red_ren _ _ w shift _ (cons e (rste w r)) _ _ _ Hr Ho (REN_shift _ _ w e _ Hr) Hred) as (o'&Horel&Hred').
  pose (x' := fun n => match n with 0 => match o' with None => 0 | Some _ => 1 end | S n => shr o shift (x n) end).
  refine (IH D w b v k Hb Ho0 (cons e (rste w r)) _ o' x' Ho _ _ _).
  + intros es; apply SC_app; [exact (SC_ren _ _ w shift r _ _ Hr (REN_shift _ _ w e _ Hr) (HS eq_refl))|intros eso; exact (SC_rel _ (cons e (rste w r)) 0 eso)].
  + refine (eq_ind _ (fun z => red (cons e (rste w r)) (tApp (shf t) (tRel 0) so) o' z) (rApp _ _ _ _ (tRel 0) so Hred') _ _).
    refine (f_equal2 (fun a b => tApp a b so) _ _); [rewrite !renRen_term; now apply extRen_term|destruct o'; reflexivity].
  + intros [|n].
    * eapply eqE_trans; [exact (rstE_id _ _ Hb)|]; unfold x'; destruct o'; exact Hb.
    * eapply eqE_trans; [exact (rstE_id _ _ (Ho0 (S n)))|].
      pose proof (REN_ext _ _ w shift _ _ o o' (REN_shift _ _ w e _ Hr) Horel (x n)) as K.
      refine (eqE_trans _ _ _ _ (eqE_rst _ _ w _ _ _) K); exact (eqE_trans _ _ _ _ (eqE_sym _ _ _ (rstE_id _ _ (Hr0 n))) (Hx n)).
- pose proof (HS eq_refl) as HS'; destruct (STB_red_ren _ _ _ _ _ _ _ _ (cSg G G0 w0 a f) g Hr0 Hr Hs HS Hred Hx Hu) as [Hv HT]; pose proof (proj1 Hv) as Ht; apply vlG.
  + exact Hs.
  + exact Hv.
  + exact (IH1 Hr0 r (tFst t) o x Hr (fun _ => HS') (rFc _ _ _ _ Hred) Hx).
  + intros k q.
    pose proof (sg_k _ _ _ Hs (proj1 Hu)) as k0; pose proof (sg_q _ _ _ _ _ _ (proj1 Hu) (sg_A _ _ _ _ _ _ (proj1 Hu))) as q0.
    refine (VAL_sim _ r r _ _ _ _ _ _ _ Hr _ (IH2 k0 q0 Hr0 r (tSnd t) o x Hr (fun _ => HS') (rGc _ _ _ _ Hred) Hx)).
    exact (sg_B _ _ _ _ _ _ Hs Ht (sg_A _ _ _ _ _ _ HT) (sg_A _ _ _ _ _ _ Ht) k0 q0 k q).
Qed.
Lemma Vd_red G (r : env G) t o t' {σ} V (c : bcode σ G V) v : okenv r -> wf c -> (σ = set -> SC r t) -> red r t o t' -> Vd (ext o r) t' c v -> Vd r t c v.
Proof.
intros Hr Hc HS Hred [H1 H2]; split; [|exact (STB_red _ _ _ _ _ _ _ _ Hr Hc HS Hred H2)].
pose proof (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) as Ho; refine (VAL_red_gen _ _ _ _ _ _ _ H1 Ho r t o id Hr HS _ (sim_REN _ _ _ Ho Ho)).
now rewrite rinstId'_term.
Qed.
Lemma V2_red G (r : env G) t t' {σ} V (c : bcode σ G V) v : okenv r -> wf c -> (σ = set -> SC r t) -> red r t None t' -> Vd r t' c v -> V2 r t t' c v.
Proof.
intros Hr Hc HS Hred H; split; [exact (Vd_red _ _ _ _ _ _ _ _ Hr Hc HS Hred H)|split; [exact H|]].
destruct (red_inst _ _ _ _ _ Hred) as [R]; refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc _ R _ (proj1 (proj2 H))); [|reflexivity].
intros e; exact (conj (SC_i _ _ _ Hr (HS e)) (proj1 (sc_code _ _ _ _ _ _ _ e Hc (proj1 (proj2 H))))).
Qed.

(** * Proofs *)
(* the truth value of a proposition; validity of proofs is its truth, and does not depend on them *)
Definition trv {s G V} (c : bcode s G V) : prp G := match c with cS _ _ P => P | _ => fun _ _ => True end.
Definition holds {s G V} (c : bcode s G V) : Prop := trv c G hid.
Lemma T_holds {G V} (c : bcode prop G V) t v t' v' : T c c t v t' v' <-> holds c.
Proof.
assert (A : forall s (c : bcode s G V) v v', s = prop -> T c c t v t' v' <-> holds c); [|exact (A _ c v v' eq_refl)].
clear; intros s c; destruct c; intros v v' e; try discriminate e; split; [intros H; exact (proj1 H)|intros H; exact (conj H H)].
Qed.
Lemma Q_trv {G V} (c : bcode prop G V) : wf c -> tv (trv c) /\ Q c (cS U_leaf G (trv c)).
Proof.
assert (A : forall s (c : bcode s G V), s = prop -> wf c -> tv (trv c) /\ Q c (cS U_leaf G (trv c))); [|exact (A _ c eq_refl)].
clear; intros s c; destruct c; intros e H; try discriminate e; exact (conj (proj1 (wfS _ _) H) H).
Qed.
Lemma holds_rst {G V} (c : bcode prop G V) D (w : D ⊑ G) : wf c -> holds c -> holds (rc w c).
Proof.
assert (A : forall s (c : bcode s G V), s = prop -> wf c -> holds c -> holds (rc w c)); [|exact (A _ c eq_refl)].
clear; intros s c; destruct c; intros e H X; try discriminate e; exact (p_mono _ (proj1 (wfS _ _) H) G hid D w X).
Qed.
Lemma holds_bot {G V} (c : bcode prop G V) : wf c -> bot G -> holds c.
Proof. intros H B; exact (p_bot _ (proj1 (Q_trv c H)) G hid B). Qed.
Lemma holds_Q {G V} (c : bcode prop G V) {V'} (c' : bcode prop G V') : Q c c' -> holds c -> holds c'.
Proof.
assert (A : forall s (c : bcode s G V) s' (c' : bcode s' G V'), Q c c' -> holds c -> holds c'); [|exact (A _ c _ c')].
clear; intros s c s' c' H; destruct c, c'; try contradiction; try exact (fun K => K); exact (proj1 (proj2 (proj2 H) G hid)).
Qed.
Lemma V2_holds {G} (r : env G) t u {V} (c : bcode prop G V) v : wf c -> holds c -> V2 r t u c v.
Proof.
intros Hc H; assert (A : forall t, Vd r t c v).
{ intros x; split; [|split; [now apply T_holds|intros D w r' _; apply T_holds; now apply holds_rst]].
  assert (A : forall s (c : bcode s G V) v, s = prop -> VAL G r x V c v) by (clear; intros s c v e; destruct c; try discriminate e; apply vlS); exact (A _ c v eq_refl). }
split; [apply A|split; [apply A|now apply T_holds]].
Qed.
Lemma holds_V2 {G} (r : env G) t u {V} (c : bcode prop G V) v : V2 r t u c v -> holds c.
Proof. intros (_&_&H); exact (proj1 (T_holds _ _ _ _ _) H). Qed.
