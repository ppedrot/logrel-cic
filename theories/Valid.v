(* Closure properties of valid terms, on the way to the fundamental lemma. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel IdRel LR Subst Irr.
Section Gt.
Context {GT : GenTyping}.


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

(** casts between the values of two equivalent codes *)
Definition cst {G V} {c : bcode G V} {V'} {c' : bcode G V'} (H : Q c c') (v : V G hid) : V' G hid := up U_leaf c (laws U_leaf c) G hid G V' c' hid H v.
Lemma cst_EQ G t V (c : bcode G V) V' (c' : bcode G V') v (H : Q c c') : T c c t v t v -> EQ t c v c' (cst H v).
Proof. intros K; split; [exact H|exact (l_up U_leaf c (laws U_leaf c) G hid G V' c' hid H t v K)]. Qed.
Lemma V2_cst G (r : env G) t u V (c : bcode G V) V' (c' : bcode G V') v (HQ : Q c c') : okenv r -> V2 r t u c v -> V2 r t u c' (cst HQ v).
Proof. intros Hr H; exact (V2_EQ _ _ _ _ _ _ _ _ _ _ Hr H (cst_EQ _ _ _ _ _ _ _ HQ (proj1 (proj2 (proj1 H))))). Qed.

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
(* reductions of closures are not typed; this is the missing condition, that the corresponding reductions of their instances are *)
Definition TR {G} (r : env G) t (o : option (ent G)) t' {V} (c : bcode G V) : Prop :=
  forall D (w : D ⊑ G) r' o', sim (rste w r) r' -> orel w o o' -> red r' t o' (ren_term (shr o id) t') -> trd D (ty c D w) (inst r' t) (inst (ext o' r') (ren_term (shr o id) t')).
Lemma TR_none G (r : env G) t t' V (c : bcode G V) : (forall D (w : D ⊑ G) r', sim (rste w r) r' -> trd D (ty c D w) (inst r' t) (inst r' t')) -> TR r t None t' c.
Proof. intros H D w r' o' Hr Ho _; inversion Ho; subst; cbn [ext shr]; rewrite rinstId'_term; exact (H D w r' Hr). Qed.
Lemma TR_id G (r : env G) t o t' V (c : bcode G V) : okenv r -> red r t o t' -> TR r t o t' c -> trd G (ty c G hid) (inst r t) (inst (ext o r) t').
Proof.
intros Hr Hred H; pose proof (red_ok _ _ _ _ _ Hred) as Ho; assert (Ho' : orel hid o o) by (destruct o; constructor; exact (rstE_id _ _ Ho)).
pose proof (H G hid r o (fun n => rstE_id _ _ (Hr n)) Ho') as K; replace (ren_term (shr o id) t') with t' in K; [exact (K Hred)|].
symmetry; destruct o; cbn [shr]; [|apply rinstId'_term]; rewrite <- (rinstId'_term t') at 2; apply extRen_term; now intros [|].
Qed.
Lemma TR_Q G (r : env G) t o t' V (c : bcode G V) V' (c' : bcode G V') : Q c c' -> TR r t o t' c -> TR r t o t' c'.
Proof. intros Hc H D w r' o' Hr Ho Hred; exact (trd_conv _ _ _ _ _ (H D w r' o' Hr Ho Hred) (Eq_ty _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ w Hc))). Qed.
Lemma STB_red G (r : env G) t o t' V (c : bcode G V) v : okenv r -> wf c -> red r t o t' -> TR r t o t' c -> STB (ext o r) t' c v -> STB r t c v.
Proof.
intros Hr Hc Hred HT [H1 H2]; pose proof (TR_id _ _ _ _ _ _ _ Hr Hred HT) as R1; split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc R1 R1 H1)|].
intros D w r' H; destruct (red_ren _ _ w id r r' _ _ _ Hr (sim_r _ _ _ H) H Hred) as (o'&Ho&Hred').
rewrite (rinstId'_term t) in Hred'; pose proof (HT D w r' o' H Ho Hred') as R2; pose proof (REN_ext _ _ w id r r' o o' H Ho) as H3.
refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Q_rst _ _ _ _ _ _ w Hc) _ _ (H2 D w (fun n => ext o' r' (shr o id n)) H3)).
- rewrite ty_rc; exact (trd_fn (ty c) _ _ _ w _ _ R1).
- rewrite ty_rc; rewrite inst_x in R2; exact R2.
Qed.
(* up to a renaming, with the relation between the two instances *)
Lemma STB_red_ren G (r0 r : env G) t t' o x V (c : bcode G V) v : okenv r0 -> okenv r -> wf c -> red r t o (ren_term x t') -> TR r t o (ren_term x t') c -> REN hid x r0 (ext o r) -> STB r0 t' c v ->
  STB r t c v /\ T c c (inst r0 t') v (inst r t) v.
Proof.
intros Hr0 Hr Hc Hred HT Hx Hu; pose proof (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) as Ho; split.
- refine (STB_red _ _ _ _ _ _ _ _ Hr Hc Hred HT _).
  exact (STB_ren _ _ hid x r0 (ext o r) t' _ c v _ c v Hr0 Ho Hc Hx Hu (EQ_hidl _ _ _ _ _ _ _ _ (EQ_refl _ _ _ _ Hc (proj1 Hu)))).
- pose proof (proj2 Hu G hid (fun n => ext o r (x n)) Hx) as K; rewrite Rh_id in K.
  pose proof (EQ_T _ _ _ _ _ _ _ _ (EQ_hid _ _ _ _ Hc (proj1 Hu)) K) as K'; pose proof (TR_id _ _ _ _ _ _ _ Hr Hred HT) as R; rewrite inst_x in R.
  refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc _ R K'); exact (trd_refl _ _ _ (tcv_l _ _ _ _ (escape _ _ _ Hc K'))).
Qed.
(* a function, applied to a fresh argument *)
Polymorphic Lemma STB_appv G (r : env G) t (Bf : bfam G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g :
  okenv r -> Sq (cPi G Bf G0 w0 a f) (cPi G Bf G0 w0 a f) -> STB r t (cPi G Bf G0 w0 a f) g -> forall D (w : D ⊑ G) b v k, okE (Ent b (rc (w ∘ w0) a) v) ->
  STB (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) (tApp (shf t) (tRel 0)) (f D (w ∘ w0) b v k) (g D w b v k).
Proof.
intros Hr Hc Hst D w b v k Hb; set (e := Ent b (rc (w ∘ w0) a) v); assert (Ho : okenv (cons e (rste w r))) by (apply sim_cons; [exact Hb|now apply sim_rst]).
pose proof (STB_ren _ _ w shift r (cons e (rste w r)) t _ _ _ _ _ _ Hr Ho (S_Q _ _ _ _ _ _ Hc) (REN_shift _ _ w e _ Hr) Hst (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ (S_Q _ _ _ _ _ _ Hc) (proj1 Hst)))) as Hs'.
exact (STB_app _ _ (shf t) (tRel 0) (rstb w Bf) G0 (w ∘ w0) _ a _ _ f (res (cPi G Bf G0 w0 a f) w g) v (S_rst _ _ _ _ _ _ _ w Hc) Hs' (STB_var _ (cons e (rste w r)) 0 Ho) k).
Qed.
(* candidates for neutral propositions *)
Lemma cT_Q G so t C t' C' : T (cT U_leaf G so) (cT U_leaf G so) t C t' C' -> Q (cS U_leaf G (tmf t) C) (cS U_leaf G (tmf t') C').
Proof.
intros (E0&E1&E2&E3); pose proof (Tcv_tm _ _ _ _ E0) as E4.
split; [exact (cand_rst _ _ hid _ _ E1)|split; [exact (cand_rst _ _ hid _ _ E2)|split; [exact (eqr_rst _ _ hid _ _ E3)|]]].
change (Tcv G (Rh (@hid _ G) t) (Rh (@hid _ G) t')); rewrite !Rh_id; exact E4.
Qed.
Lemma VAL_red_gen G r0 t' V (c : bcode G V) v : VAL G r0 t' _ c v -> okenv r0 -> forall r t o x, okenv r -> red r t o (ren_term x t') -> REN hid x r0 (ext o r) ->
  wf c -> STB r t c v -> T c c (inst r0 t') v (inst r t) v -> VAL G r t _ c v.
Proof.
induction 1 as [G r0 u0 T0 P v|G r0 u0 v|G r0 t' so C H|G r0 t' l S H|G r0 t' Bf G0 w0 Va a Ka Vf f g _ IH|G r0 t' Bf G0 w0 Va a Ka Vf f g Hs Hu _ IH1 _ IH2]; intros Hr0 r t o x Hr Hred Hx Hc Hst HT; try constructor.
- eapply lrRed; [exact Hred| |].
  + intros D w r1 Hr1; exact (Tcv_sym _ _ _ (Tcv_tm _ _ _ _ (proj1 (proj2 Hst D w r1 Hr1)))).
  + refine (proj1 renaming _ _ _ _ _ _ H _ hid x _ _ _ Hr0 (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) Hx (Q_hidl G _ (cS U_leaf G (tmf (inst r0 t')) C) _ (cS U_leaf G (tmf (inst r t)) C) (cT_Q _ _ _ _ _ _ HT))).
- eapply lrRed; [exact Hred| |].
  + intros D w r1 Hr1; pose proof (proj2 (proj2 (proj2 (proj2 Hst D w r1 Hr1)))) as K; cbn in K; rewrite ty_rc in K; rewrite ty_El; exact K.
  + exact (proj1 renaming _ _ _ _ _ _ H _ hid x _ _ _ Hr0 (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) Hx (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H))).
- intros D w b v k Hb; destruct Hc as [Hc|Hc]; [exact (VAL_pl _ _ _ (proj1 Hc D w b v k) _ _ _)|]; set (e := Ent b (rc (w ∘ w0) a) v).
  assert (Ho : okenv (cons e (rste w r))) by (apply sim_cons; [exact Hb|now apply sim_rst]).
  assert (Ho0 : okenv (cons e (rste w r0))) by (apply sim_cons; [exact Hb|now apply sim_rst]).
  destruct (red_ren _ _ w shift _ (cons e (rste w r)) _ _ _ Hr Ho (REN_shift _ _ w e _ Hr) Hred) as (o'&Horel&Hred').
  pose (x' := fun n => match n with 0 => match o' with None => 0 | Some _ => 1 end | S n => shr o shift (x n) end).
  pose proof (pi_Q _ _ _ _ _ _ D w _ _ _ _ Hc (proj2 Hb) k k) as Hf.
  refine (IH D w b v k Hb Ho0 (cons e (rste w r)) _ o' x' Ho _ _ Hf _ _).
  + refine (eq_ind _ (fun z => red (cons e (rste w r)) (tApp (shf t) (tRel 0)) o' z) (rApp _ _ _ _ (tRel 0) Hred') _ _).
    refine (f_equal2 (fun a b => tApp a b) _ _); [rewrite !renRen_term; now apply extRen_term|destruct o'; reflexivity].
  + intros [|n].
    * eapply eqE_trans; [exact (rstE_id _ _ Hb)|]; unfold x'; destruct o'; exact Hb.
    * eapply eqE_trans; [exact (rstE_id _ _ (Ho0 (S n)))|].
      pose proof (REN_ext _ _ w shift _ _ o o' (REN_shift _ _ w e _ Hr) Horel (x n)) as K.
      refine (eqE_trans _ _ _ _ (eqE_rst _ _ w _ _ _) K); exact (eqE_trans _ _ _ _ (eqE_sym _ _ _ (rstE_id _ _ (Hr0 n))) (Hx n)).
  + exact (STB_appv _ _ _ _ _ _ _ _ _ _ _ _ Hr Hc Hst D w b v k Hb).
  + rewrite !inst_eta; exact (pi_T _ _ _ _ _ _ Hc _ _ _ _ D w _ _ _ _ HT (proj2 Hb) k k).
- exact Hs.
- exact Hst.
- exact (IH1 Hr0 r (tFst t) o x Hr (rFc _ _ _ _ Hred) Hx (sg_a _ _ _ Hc) (STB_fst _ _ _ _ _ _ _ _ _ _ _ _ Hc Hst) (sg_A _ _ _ _ _ _ HT)).
- intros k q; pose proof (proj1 Hst) as Ht.
  pose proof (sg_k _ _ _ Hs (proj1 Hu)) as k0; pose proof (sg_q _ _ _ _ _ _ (proj1 Hu) (sg_A _ _ _ _ _ _ (proj1 Hu))) as q0.
  pose proof (sg_B _ _ _ _ _ _ Hs HT (sg_A _ _ _ _ _ _ HT) (sg_A _ _ _ _ _ _ HT) k0 q0 k q) as [HQ1 HT1].
  pose proof (sg_B _ _ _ _ _ _ Hs Ht (sg_A _ _ _ _ _ _ HT) (sg_A _ _ _ _ _ _ Ht) k0 q0 k q) as HE.
  refine (VAL_sim G r r (tSnd t) _ _ _ _ _ _ Hr HE (IH2 k0 q0 Hr0 r (tSnd t) o x Hr (rGc _ _ _ _ Hred) Hx (q_l _ _ _ HQ1) _ _)).
  + exact (STB_eq G r (tSnd t) _ _ _ _ _ _ (STB_snd _ _ _ _ _ _ _ _ _ _ _ _ Hs Hst k q) (EQ_sym (inst r (tSnd t)) _ _ _ _ _ _ HE)).
  + refine (e_trans _ _ _ _ HQ1 (q_sym _ _ _ HQ1) HT1 (e_sym _ _ _ HQ1 (proj2 HE))).
Qed.
Lemma Vd_red G (r : env G) t o t' V (c : bcode G V) v : okenv r -> wf c -> red r t o t' -> TR r t o t' c -> Vd (ext o r) t' c v -> Vd r t c v.
Proof.
intros Hr Hc Hred HTR [H1 H2]; pose proof (STB_red _ _ _ _ _ _ _ _ Hr Hc Hred HTR H2) as H3; split; [|exact H3].
pose proof (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) as Ho; assert (e : ren_term id t' = t') by apply rinstId'_term; rewrite <- e in Hred, HTR.
refine (VAL_red_gen _ _ _ _ _ _ H1 Ho r t o id Hr Hred (sim_REN _ _ _ Ho Ho) Hc H3 _).
exact (proj2 (STB_red_ren _ _ _ _ _ _ _ _ _ _ Ho Hr Hc Hred HTR (sim_REN _ _ _ Ho Ho) H2)).
Qed.
Lemma V2_red G (r : env G) t t' V (c : bcode G V) v : okenv r -> wf c -> red r t None t' -> TR r t None t' c -> Vd r t' c v -> V2 r t t' c v.
Proof.
intros Hr Hc Hred HT H; split; [exact (Vd_red _ _ _ _ _ _ _ _ Hr Hc Hred HT H)|split; [exact H|]].
pose proof (TR_id _ _ _ None _ _ _ Hr Hred HT) as R; exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc R (trd_refl _ _ _ (trd_r _ _ _ _ R)) (proj1 (proj2 H))).
Qed.

End Gt.
