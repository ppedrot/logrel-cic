(* The fundamental lemma for the typed part of the model: well-typed terms are strongly typed. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Import LR Subst Irr Valid Sem Rules Nat Empty Id Sig Typing Fund Main.
From ImpredToy Require Import Decl Strong Presup Typed.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, sc, bot, bot_dec).

(** * The two levels *)
Polymorphic Lemma TY_rc {L LT s G V} (c : code L s G V) D (w : D ⊑ G) X (u : X ⊑ D) t : TY L LT (rc w c) X u t <-> TY L LT c X (u ∘ w) t.
Proof. destruct c; reflexivity. Qed.
Polymorphic Lemma TR_rc {L LT s G V} (c : code L s G V) D (w : D ⊑ G) X (u : X ⊑ D) A t (v : V X (u ∘ w)) : TR L LT (rc w c) X u A t v <-> TR L LT c X (u ∘ w) A t v.
Proof. destruct c; reflexivity. Qed.
Definition nT (D : context) (t : term) (v : LV no_leaf D) : Prop := False.
Notation sTY := (TY no_leaf nT). Notation sTR := (TR no_leaf nT).
Definition uT (D : context) (t : term) (v : LV U_leaf D) : Prop := sTY (Uc v) D hid t.
Notation bTY := (TY U_leaf uT). Notation bTR := (TR U_leaf uT).
Lemma nT_rst D X (u : X ⊑ D) t v : wfx X -> nT D t v -> nT X (Rh u t) (Lr no_leaf D X u v). Proof. intros _ []. Qed.
Lemma nT_eq D t v v' : LE no_leaf D t v t v' -> nT D t v -> nT D t v'. Proof. intros _ []. Qed.
Lemma uT_rst D X (u : X ⊑ D) t v : wfx X -> uT D t v -> uT X (Rh u t) (Lr U_leaf D X u v).
Proof. intros HX H; apply (proj2 (TY_rc (Uc v) X u X hid _)); exact (TY_rst no_leaf nT (Uc v) u HX H). Qed.
Lemma uT_eq D t v v' : LE U_leaf D t v t v' -> uT D t v -> uT D t v'. Proof. intros (_&K&_); exact (TY_eq no_leaf nT nT_eq (Uc v) (Uc v') K). Qed.
Lemma uT_exp D t t1 v : cE D set (tSort set) t t1 -> rd t t1 -> WT false D set t -> LE U_leaf D t v t1 v -> uT D t1 v -> uT D t v.
Proof. intros H _ W (K&_) M; exact (TY_conv no_leaf nT (Uc v) (CT_sym (conj (cE_univ H) K)) (WT_up W) M). Qed.
Lemma uT_ne D t : wfx D -> WT false D set t -> posT D t -> uT D t (Ld U_leaf D). Proof. intros _ H K; exact (conj (WT_up H) K). Qed.

(* decoding *)
Lemma El_TR {s G V} (c : scode s G V) : forall D (w : D ⊑ G) A t v, sTR c D w A t v <-> bTR (El c) D w A t v.
Proof.
induction c as [G|G P|G|G|G []|G G0 w0 so Va a IHa K Vf f IHf|G G0 w0 Va a IHa K Vf f IHf]; intros D w A t v; try reflexivity; cbn [El TR].
- split; intros (F&B&C&HF&HB&Ht&M); exists F, B; do 4 (split; [assumption|]); intros X u b v0 k HX Hb; apply IHf, M; try assumption; now apply IHa.
- split; intros (F&B&C&HF&HB&Ht&M); exists F, B; do 4 (split; [assumption|]); intros X u HX; destruct (M X u HX) as [M1 M2]; (split; [now apply IHa|]); intros b k q Hb He Hq;
    apply IHf, M2; try assumption; try (now apply IHa); now apply (El_iff _ _ _ a _ _ _ a).
Qed.
Lemma El_TY {s G V} (c : scode s G V) : forall D (w : D ⊑ G) A, sTY c D w A <-> bTY (El c) D w A.
Proof.
induction c as [G|G P|G|G|G []|G G0 w0 so Va a IHa K Vf f IHf|G G0 w0 Va a IHa K Vf f IHf]; intros D w A; try reflexivity; cbn [El TY];
split; intros (W&F&B&C&HB&HF&M); (split; [exact W|]); exists F, B; do 2 (split; [assumption|]); (split; [now apply IHa|]); intros X u b v0 k HX Hb; apply IHf, M; try assumption; now apply El_TR.
Qed.

(** * Typed environments *)
Definition TVE Γ {G} (r : env G) : Prop := VE Γ r /\ wfx G /\ forall n A s, in_ctx Γ n A s -> bTR (ec (r n)) G hid (inst r A) (et (r n)) (ev (r n)).
Lemma TVE_VE {Γ G} {r : env G} : TVE Γ r -> VE Γ r. Proof. intros H; exact (proj1 H). Qed.
Lemma TVE_Sb {Γ G} {r : env G} : TVE Γ r -> inhabited ([ ⊢ G ] * Sb G (sub r) Γ).
Proof.
intros (H&[HG]&K); destruct (ctx_choice (fun n A s => [ G ⊢ sub r n : sb (sub r) A @ s ]) Γ) as [S]; [|constructor; exact (pr HG S)].
intros n A s Hn; pose proof (TR_tm _ _ _ (K n A s Hn)) as T; destruct (VE_var _ _ _ _ Hn _ _ H) as [q _]; rewrite q in T; exact T.
Qed.
Lemma TVE_T {Γ G} {r : env G} {s A} : TVE Γ r -> [ Γ ⊢ A @ s ] -> ty G s (inst r A). Proof. intros H K; destruct (TVE_Sb H) as [(h&S)]; constructor; exact (sb_T K h S). Qed.
Lemma TVE_E {Γ G} {r : env G} {s t A} : TVE Γ r -> [ Γ ⊢ t : A @ s ] -> tm G s (inst r A) (inst r t). Proof. intros H K; destruct (TVE_Sb H) as [(h&S)]; constructor; exact (sb_E K h S). Qed.
Lemma TVE_cT {Γ G} {r : env G} {s A B} : TVE Γ r -> [ Γ ⊢ A @ s ] -> [ Γ ⊢ B @ s ] -> [ Γ ⊢ A ≡ B @ s ] -> cT G s (inst r A) (inst r B).
Proof. intros H H1 H2 K; destruct (TVE_Sb H) as [(h&S)]; constructor; exact (pr (pr (sb_T H1 h S) (sb_T H2 h S)) (sb_cT K h S)). Qed.
Lemma TVE_cE {Γ G} {r : env G} {s t u A} : TVE Γ r -> [ Γ ⊢ t : A @ s ] -> [ Γ ⊢ u : A @ s ] -> [ Γ ⊢ t ≡ u : A @ s ] -> cE G s (inst r A) (inst r t) (inst r u).
Proof. intros H H1 H2 K; destruct (TVE_Sb H) as [(h&S)]; constructor; refine (pr (pr (sb_E H1 h S) (sb_E H2 h S)) _); exact (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd substitution))) _ _ _ _ _ K) _ _ h S). Qed.
Lemma TVE_cE1 {Γ G} {r : env G} {s t u A} : TVE Γ r -> cE Γ s A t u -> cE G s (inst r A) (inst r t) (inst r u). Proof. intros H [((h1&h2)&h3)]; exact (TVE_cE H h1 h2 h3). Qed.
Lemma TVE_wf {Γ G} {r : env G} : TVE Γ r -> wfx G. Proof. intros H; exact (proj1 (proj2 H)). Qed.
Lemma TVE_cons {Γ G} {r : env G} {A s} {V} (c : bcode s G V) {b v} : TVE Γ r -> LR s G r A V c -> okE (Ent b c v) -> bTR c G hid (inst r A) b v -> TVE (Γ ,, A @ s) (cons (Ent b c v) r).
Proof.
intros (H&HG&K) HA Hb T; split; [exact (VE_cons _ _ _ _ _ _ _ _ _ H HA Hb)|split; [exact HG|]]; intros n C s' Hn; inversion Hn; subst; nr; rewrite inst_x; [exact T|].
exact (K _ _ _ ltac:(eassumption)).
Qed.
Lemma TVE_rst {Γ G} {r : env G} {D} (w : D ⊑ G) : wfx D -> TVE Γ r -> TVE Γ (rste w r).
Proof.
intros HD (H&HG&K); split; [exact (VE_rst _ _ _ _ w H)|split; [exact HD|]]; intros n A s Hn; rewrite inst_rst.
apply (proj2 (TR_rc (ec (r n)) D w D hid _ _ _)); exact (TR_rst U_leaf uT uT_rst (ec (r n)) w HD (K n A s Hn)).
Qed.
Lemma TVE_bnd {Γ sA A} {ca : cfam sA Γ} (HA : LRf Γ sA A ca) {G} {r : env G} (Hr : VE Γ r) (Ht : TVE Γ r) {D} (w : D ⊑ G) {b v} : okE (Ex b (ca G r Hr) w v) -> wfx D ->
  bTR (cc (ca G r Hr)) D w (Rh w (inst r A)) b v -> TVE (Γ ,, A @ sA) (bnd ca Hr D w b v).
Proof.
intros k HD T; refine (TVE_cons (rc w (cc (ca G r Hr))) (TVE_rst w HD Ht) (LR_rst _ _ _ _ _ _ _ w (proj1 Hr) (HA _ _ Hr)) k _).
rewrite inst_rst; exact (proj2 (TR_rc (cc (ca G r Hr)) D w D hid _ _ _) T).
Qed.

(** * Typed validity, in a given environment *)
Definition sty {G} (r : env G) s A : Prop := forall V (c : bcode s G V), LR s G r A V c -> bTY c G hid (inst r A).
Definition stm {G} (r : env G) s t A : Prop := forall V (c : bcode s G V) v, LR s G r A V c -> Vd r t c v -> bTR c G hid (inst r A) (inst r t) v.
Lemma sty_i {G} {r : env G} {s A V} (c : bcode s G V) : okenv r -> LR s G r A V c -> bTY c G hid (inst r A) -> sty r s A.
Proof. intros Hr H K V' c' H'; exact (TY_eq U_leaf uT uT_eq c c' (proj1 irr _ _ _ _ _ _ H _ _ Hr H') K). Qed.
Lemma stm_i {G} {r : env G} {s t A V} (c : bcode s G V) v : okenv r -> LR s G r A V c -> Vd r t c v -> bTR c G hid (inst r A) (inst r t) v -> stm r s t A.
Proof.
intros Hr H Ht K V' c' v' H' Ht'; pose proof (proj1 irr _ _ _ _ _ _ H _ _ Hr H') as HQ.
exact (proj1 (TR_eq U_leaf uT uT_eq c c' HQ (Vd_rel _ _ _ _ _ _ _ _ _ _ Hr HQ Ht Ht')) K).
Qed.
Lemma TR_propI {s G V} (c : bcode s G V) {D} {w : D ⊑ G} {A t v} : s = prop -> tm D prop A t -> bTR c D w A t v.
Proof. intros e H; destruct c; try discriminate e; exact H. Qed.
Lemma stm_prop {Γ G} {r : env G} {t A} : TVE Γ r -> [ Γ ⊢ t : A @ prop ] -> stm r prop t A.
Proof. intros Hr H V c v _ _; exact (TR_propI c eq_refl (TVE_E Hr H)). Qed.
Lemma sty_WT {G} {r : env G} {s A V} {c : bcode s G V} : LR s G r A V c -> sty r s A -> WT true G s (inst r A). Proof. intros H K; exact (TY_WT _ _ _ (K _ _ H)). Qed.
(* through a derivation *)
Lemma sty_e {Γ G} {r : env G} {s A B} (e : ETy Γ s A B) (Hr : VE Γ r) : sty r s A -> bTY (cc (tyc e G r Hr)) G hid (inst r A). Proof. intros H; exact (H _ _ (proj1 (ty_ok e _ _ Hr))). Qed.
Lemma sty_wt {Γ G} {r : env G} {s A} : VE Γ r -> [ Γ ⊢ A @ s ] -> sty r s A -> WT true G s (inst r A). Proof. intros Hr e H; exact (sty_WT (proj1 (ty_ok (fund_ty _ _ _ e) _ _ Hr)) H). Qed.
Lemma stm_e {Γ G} {r : env G} {s t u A} (e : ETm Γ s t u A) (Hr : VE Γ r) : stm r s t A -> bTR (pc0 (tmc e G r Hr)) G hid (inst r A) (inst r t) (pv0 (tmc e G r Hr)).
Proof. intros H; destruct (tm_ok e _ _ Hr) as [H1 H2]; exact (H _ _ _ H1 (proj1 H2)). Qed.
Lemma stm_WE {Γ G} {r : env G} {t A} : TVE Γ r -> [ Γ ⊢ t : A @ set ] -> sty r set A -> stm r set t A -> WE G (inst r A) (inst r t).
Proof.
intros Hr e HA Ht; pose (E := fund_tm _ _ _ _ e); destruct (tm_ok E _ _ (proj1 Hr)) as [H1 (H2&_)].
exact (proj1 (TR_rr U_leaf uT uT_ne _ (TVE_wf Hr) (LR_wf _ _ _ _ _ _ H1) (HA _ _ H1)) eq_refl _ _ (proj1 (proj2 H2)) (stm_e E (proj1 Hr) Ht)).
Qed.
Lemma stm_red {Γ G} {r : env G} {t u A} : TVE Γ r -> [ Γ ⊢ t : A @ set ] -> [ Γ ⊢ u : A @ set ] -> [ Γ ⊢ t ≡ u : A @ set ] -> [inst r t ⤳* inst r u] -> stm r set u A -> stm r set t A.
Proof.
intros Hr Ht Hu e R H; pose (E := fund_ctm _ _ _ _ _ e); destruct (tm_ok E _ _ (proj1 Hr)) as [H1 (H2&H3&_)]; refine (stm_i _ _ (proj1 (proj1 Hr)) H1 H2 _).
exact (TR_red U_leaf uT uT_exp _ (LR_wf _ _ _ _ _ _ H1) (TVE_cE Hr Ht Hu e) R (proj1 (proj2 H3)) (H _ _ _ H1 H3)).
Qed.
Lemma stm_conv {Γ G} {r : env G} {s t A B} : TVE Γ r -> [ Γ ⊢ t : A @ s ] -> [ Γ ⊢ A @ s ] -> [ Γ ⊢ B @ s ] -> [ Γ ⊢ A ≡ B @ s ] -> stm r s t A -> stm r s t B.
Proof.
intros Hr Ht HA HB e H; pose (E := Id.tm_conv (fund_tm _ _ _ _ Ht) (fund_cty _ _ _ _ e)); destruct (tm_ok E _ _ (proj1 Hr)) as [H1 (H2&_)]; refine (stm_i _ _ (proj1 (proj1 Hr)) H1 H2 _).
exact (TR_conv U_leaf uT _ (conj (TVE_cT Hr HA HB e) (ty_cv _ _ _ _ (fund_cty _ _ _ _ e) _ _ _ (proj1 Hr) (proj1 (proj1 Hr)))) (stm_e (fund_tm _ _ _ _ Ht) (proj1 Hr) H)).
Qed.
(* weakening of the environment *)
Lemma stm_wk {Γ G} {r : env G} {s t A} (e0 : ent G) : TVE Γ r -> okE e0 -> [ Γ ⊢ t : A @ s ] -> stm r s t A -> stm (cons e0 r) s (shf t) (shf A).
Proof.
intros Hr H0 e H; pose (E := fund_tm _ _ _ _ e); destruct (tm_ok E _ _ (proj1 Hr)) as [H1 H2]; assert (Ho : okenv (cons e0 r)) by exact (sim_cons _ _ _ _ _ H0 (proj1 (proj1 Hr))).
refine (stm_i _ _ Ho (LR_shf _ (cons e0 r) _ _ _ _ Ho H1) (proj1 (V2_wk _ (cons e0 r) shift _ _ _ _ _ Ho (LR_wf _ _ _ _ _ _ H1) H2)) _).
rewrite !inst_x; exact (stm_e E (proj1 Hr) H).
Qed.
Lemma stm_var {Γ G} {r : env G} {n A s} : TVE Γ r -> in_ctx Γ n A s -> stm r s (tRel n) A.
Proof.
intros Hr Hn; destruct (VE_var _ _ _ _ Hn _ _ (proj1 Hr)) as [q L]; pose proof (VAL_var _ r n (proj1 (proj1 Hr))) as H.
pose proof (proj2 (proj2 Hr) _ _ _ Hn) as K; refine (stm_i (ecs (r n) q) (ev (r n)) (proj1 (proj1 Hr)) L _ _); destruct q; [exact H|exact K].
Qed.
(* variables, under a binder *)
Lemma TVE_var {Γ G} {r : env G} {s A B} (e : ETy Γ s A B) (Hr : TVE Γ r) : sty r s A -> let u := of_wk (Basics.nxt s G) in
  exists (D : context) (w : D ⊑ G) v, bot D /\ D = (G ,, inst r A @ s) /\ TVE (Γ ,, A @ s) (bnd (tyc e) (proj1 Hr) D w (tRel 0) v) /\ forall B, inst (bnd (tyc e) (proj1 Hr) D w (tRel 0) v) B = sb (ups (sub r)) B.
Proof.
intros HA u; pose proof (proj1 (ty_ok e _ _ (proj1 Hr))) as L; pose proof (LR_wf _ _ _ _ _ _ L) as Hc; pose proof (sty_e e (proj1 Hr) HA) as T; pose proof (TY_WT _ _ _ T) as W; pose proof (wfx_ext (WT_ty W)) as HD.
set (D := (G ,, inst r A @ s)) in *; set (w := nx G s (inst r A)); pose proof (Eq_rst _ _ _ _ _ _ _ _ _ w Hc) as Hw; assert (BD : bot D) by discriminate.
exists D, w, (dv U_leaf (cc (tyc e G r (proj1 Hr))) D w); split; [exact BD|split; [reflexivity|split]].
- refine (TVE_bnd (fun G r H => proj1 (ty_ok e G r H)) (proj1 Hr) Hr w _ HD _).
  + split; [exact (Q_rst _ _ _ _ _ _ w Hc)|]; apply (T_i (cc (tyc e G r (proj1 Hr))) (cc (tyc e G r (proj1 Hr)))); apply (neutral _ _ _ Hw BD); intros es; clear - es; subst s; exact (Basics.N0_var _ _ 0 (in_here G _ set)).
  + refine (proj2 (TR_rr U_leaf uT uT_ne _ HD Hw (TY_rst U_leaf uT _ w HD T)) BD (tRel 0) _ _); intros es; [clear - W es; subst s; exact (NE_var W)|clear - W es; subst s; exact (tm_var0 (WT_ty W))].
- intros C; unfold bnd, inst; apply ext_term; intros [|n]; [reflexivity|]; exact (Rh_nx G s (inst r A) (et (r n))).
Qed.
Lemma under {Γ G} {r : env G} {s A s' C} : TVE Γ r -> [ Γ ⊢ A @ s ] -> sty r s A -> [ (Γ ,, A @ s) ⊢ C @ s' ] -> (forall D (r' : env D), TVE (Γ ,, A @ s) r' -> sty r' s' C) -> WT true (G ,, inst r A @ s) s' (sb (ups (sub r)) C).
Proof.
intros Hr eA HA eC HC; destruct (TVE_var (fund_ty _ _ _ eA) Hr HA) as (D&w&v&_&->&H&K); rewrite <- K; exact (sty_wt (proj1 H) eC (HC _ _ H)).
Qed.

(* renamings under a binder *)
Lemma LR_x G (r : env G) x A s V (c : bcode s G V) : okenv r -> LR s G (fun n => r (x n)) A _ c -> LR s G r (rn x A) _ c.
Proof.
intros Hr H; assert (Hx : REN hid x (fun n => r (x n)) r) by (intros n; exact (rstE_id _ _ (Hr (x n)))).
exact (proj1 LR.renaming _ _ _ _ _ _ H _ hid x _ _ _ (fun n => Hr (x n)) Hr Hx (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H))).
Qed.
Lemma sty_ren {Γ G} {r : env G} x {s A} : okenv r -> VE Γ (fun n => r (x n)) -> [ Γ ⊢ A @ s ] -> sty (fun n => r (x n)) s A -> sty r s (rn x A).
Proof.
intros Hr Hx e H; pose proof (proj1 (ty_ok (fund_ty _ _ _ e) _ _ Hx)) as L; refine (sty_i _ Hr (LR_x _ _ _ _ _ _ _ Hr L) _); rewrite inst_x; exact (H _ _ L).
Qed.
Lemma TVE_tl {Γ G} {r : env G} {A s} : TVE (Γ ,, A @ s) r -> TVE Γ (fun n => r (S n)).
Proof.
intros (H&HG&T); split; [exact (VE_tl _ _ _ _ _ H)|split; [exact HG|]]; intros n B s' Hn; pose proof (T _ _ _ (in_there _ _ _ _ _ Hn)) as K; rewrite inst_x in K; exact K.
Qed.
Lemma TVE_nat0 {Γ G} {r : env G} : TVE (Γ ,, tNat @ set) r -> exists v, nrel G v (et (r 0)) (et (r 0)) /\ WNt G (et (r 0)) /\ eqE (r 0) (Ent (et (r 0)) (cN U_leaf G) v).
Proof.
intros (H&HG&T); pose (HQ := num_Q H); exists (gn H); split; [exact (gn_ok _ _ _ H)|]; pose proof (cst_EQ _ _ _ _ _ _ _ HQ (proj2 (proj1 H 0))) as E; split; [|split; [exact HQ|exact (proj2 E)]].
pose proof (T _ _ _ (in_here Γ tNat set)) as K; exact (proj2 (proj1 (TR_eq U_leaf uT uT_eq _ (cN U_leaf G) HQ (proj2 E)) K)).
Qed.
Lemma TVE_up {Γ G} {r : env G} : TVE (Γ ,, tNat @ set ,, tNat @ set) r -> TVE (Γ ,, tNat @ set) (fun n => r (up1 shift n)).
Proof.
intros H; pose proof (TVE_tl (TVE_tl H)) as Ht; destruct (TVE_nat0 H) as (v&_&_&e); destruct H as ((Ho&_)&HG&T); split; [split; [exact (fun n => Ho _)|split; [exact (proj2 (proj1 Ht))|]]|split; [exact HG|]].
- refine (LRe_sim _ _ _ _ (Ent (et (r 0)) (cN U_leaf G) v) _ (proj1 (proj1 Ht)) (ex_intro _ eq_refl (HN Γ _ _ (proj1 Ht))) (eqE_sym _ _ _ e)).
- intros n B s Hn; inversion Hn as [|? ? ? ? ? Hm]; subst; [exact (T _ _ _ (in_here (Γ ,, tNat @ set) tNat set))|].
  pose proof (proj2 (proj2 Ht) _ _ _ Hm) as K; nr; rewrite inst_x; exact K.
Qed.

(** * Types *)
Lemma WT_sort {G s} : wfx G -> WT true G set (tSort s). Proof. intros [H]; pose proof (JC_ty (inhabits (tySort _ s H))) as K; exact (WT_h K (hSort _ _ _ K)). Qed.
Lemma WT_nat {G} : wfx G -> WT true G set tNat. Proof. intros [H]; pose proof (JC_ty (inhabits (tyNat _ H))) as K; exact (WT_h K (hNat _ _ K)). Qed.
Lemma WT_empty {G s} : wfx G -> WT true G s (tEmpty s). Proof. intros [H]; pose proof (JC_ty (inhabits (tyEmpty _ s H))) as K; exact (WT_h K (hEmpty _ _ _ K)). Qed.
Lemma CT_sort {G s} : wfx G -> CT G set (tSort s) (tSort s). Proof. intros H; exact (WT_CT (WT_sort H)). Qed.
Lemma CT_nat {G} : wfx G -> CT G set tNat tNat. Proof. intros H; exact (WT_CT (WT_nat H)). Qed.
Section Types.
Context {Γ : context} {G : context} {r : env G} (Hr : TVE Γ r).
Let HG := TVE_wf Hr. Let Ho := proj1 (proj1 Hr).
Lemma sty_sort s : sty r set (tSort s).
Proof. refine (sty_i (ucd s G) Ho (ucd_LR s G r) _); destruct s; exact (conj (WT_sort HG) (CT_sort HG)). Qed.
Lemma sty_nat : sty r set tNat.
Proof. exact (sty_i (cN U_leaf G) Ho (HN _ _ _ (proj1 Hr)) (conj (WT_nat HG) (CT_nat HG))). Qed.
Lemma sty_empty s : sty r s (tEmpty s).
Proof.
refine (sty_i (cE0 s G) Ho (HE _ _ _ _ (proj1 Hr)) _); destruct s; [|exact (WT_empty HG)].
exact (conj (WT_empty HG) (ex_intro _ _ (conj (WT_CT (WT_empty HG)) (or_introl eq_refl)))).
Qed.
Lemma sty_univ {s A} : [ Γ ⊢ A : tSort s @ set ] -> stm r set A (tSort s) -> sty r s A.
Proof.
intros e H; pose (E := fund_tm _ _ _ _ e); pose proof (proj1 (smf_V2 _ _ _ _ E _ _ (proj1 Hr))) as V; set (x := smf E G r (proj1 Hr)) in *.
pose proof (H _ _ _ (ucd_LR s G r) V) as T; refine (sty_i (Els s x) Ho (u_out _ _ _ _ _ (proj1 V)) _); destruct s.
- destruct T as (_&_&T); apply (proj1 (El_TY (Uc x) _ _ _)); exact T.
- exact (WT_up (proj2 T)).
Qed.
Lemma stm_code {s A} : [ Γ ⊢ A : tSort s @ set ] -> sty r s A -> WT false G s (inst r A) -> stm r set A (tSort s).
Proof.
intros e H W; pose (E := fund_tm _ _ _ _ e); pose proof (proj1 (smf_V2 _ _ _ _ E _ _ (proj1 Hr))) as V; set (x := smf E G r (proj1 Hr)) in *.
pose proof (H _ _ (u_out _ _ _ _ _ (proj1 V))) as T; refine (stm_i (ucd s G) x Ho (ucd_LR s G r) V _); destruct s.
- exact (conj (CT_sort HG) (conj W (proj2 (El_TY (Uc x) _ _ _) T))).
- exact (conj (CT_sort HG) W).
Qed.
Lemma stm_WTf {s A} : [ Γ ⊢ A : tSort s @ set ] -> stm r set A (tSort s) -> WT false G s (inst r A).
Proof.
intros e H; pose (E := fund_tm _ _ _ _ e); pose proof (H _ _ _ (ucd_LR s G r) (proj1 (smf_V2 _ _ _ _ E _ _ (proj1 Hr)))) as T; destruct s; exact (proj1 (proj2 T)) || exact (proj2 T).
Qed.
Section Bind.
Context {s : sort} {A : term} (eA : [ Γ ⊢ A @ s ]) (HA : sty r s A).
Lemma sty_prod {s' B} : [ (Γ ,, A @ s) ⊢ B @ s' ] -> (forall D (r' : env D), TVE (Γ ,, A @ s) r' -> sty r' s' B) -> sty r s' (tProd A s B).
Proof.
intros eB HB; pose proof (sty_wt (proj1 Hr) eA HA) as WA; pose proof (under Hr eA HA eB HB) as WB; pose (E := ty_pi (fund_ty _ _ _ eA) (fund_ty _ _ _ eB)).
assert (W : WT true G s' (inst r (tProd A s B))) by (refine (WT_h (JC_ty (TVE_T Hr (tyProd _ _ _ _ _ eA eB))) (hProd _ _ _ _ _ _ _ WB)); destruct s'; exact WA).
refine (sty_i (cc (tyc E G r (proj1 Hr))) Ho (proj1 (ty_ok E _ _ (proj1 Hr))) _); destruct s'; [|exact W].
split; [exact W|exists (inst r A), (sb (ups (sub r)) B); split; [exact (WT_CT W)|split; [exact WB|split; [exact (sty_e (fund_ty _ _ _ eA) (proj1 Hr) HA)|]]]].
intros X u b v k HX Hb; pose proof (TVE_bnd (fun G r H => proj1 (ty_ok (fund_ty _ _ _ eA) G r H)) (proj1 Hr) Hr u k HX Hb) as H'.
pose proof (sty_e (fund_ty _ _ _ eB) (bnd_VE (fun G r H => proj1 (ty_ok (fund_ty _ _ _ eA) G r H)) (proj1 Hr) u k) (HB _ _ H')) as T; unfold bnd in T at 3; rewrite inst_sbs in T; exact T.
Qed.
End Bind.
Lemma sty_sig {A B} : [ Γ ⊢ A @ set ] -> sty r set A -> [ (Γ ,, A @ set) ⊢ B @ set ] -> (forall D (r' : env D), TVE (Γ ,, A @ set) r' -> sty r' set B) -> sty r set (tSig A B).
Proof.
intros eA HA eB HB; pose proof (sty_wt (proj1 Hr) eA HA) as WA; pose proof (under Hr eA HA eB HB) as WB; pose (E := ty_sig (fund_ty _ _ _ eA) (fund_ty _ _ _ eB)).
assert (W : WT true G set (inst r (tSig A B))) by exact (WT_h (JC_ty (TVE_T Hr (tySig _ _ _ eA eB))) (hSig _ _ _ _ WA WB)).
refine (sty_i (cc (tyc E G r (proj1 Hr))) Ho (proj1 (ty_ok E _ _ (proj1 Hr))) _).
split; [exact W|exists (inst r A), (sb (ups (sub r)) B); split; [exact (WT_CT W)|split; [exact WB|split; [exact (sty_e (fund_ty _ _ _ eA) (proj1 Hr) HA)|]]]].
intros X u b v k HX Hb; pose proof (TVE_bnd (fun G r H => proj1 (ty_ok (fund_ty _ _ _ eA) G r H)) (proj1 Hr) Hr u k HX Hb) as H'.
pose proof (sty_e (fund_ty _ _ _ eB) (bnd_VE (fun G r H => proj1 (ty_ok (fund_ty _ _ _ eA) G r H)) (proj1 Hr) u k) (HB _ _ H')) as T; unfold bnd in T at 3; rewrite inst_sbs in T; exact T.
Qed.
End Types.

(** * Terms *)
Lemma Rh_sb X D (u : X ⊑ D) t : Rh u t = rn (wkr u) t. Proof. reflexivity. Qed.
Lemma sbs_hid1 {G : context} {r : env G} B a : sbs (@hid G) (sb (ups (sub r)) B) (inst r a) = inst r B[a..]. Proof. rewrite sbs_hid; symmetry; exact (sb_one (sub r) B a). Qed.
Lemma sbs_Rh {X G} (u : X ⊑ G) (r : env G) B a : Rh u (inst r B[a..]) = sbs u (sb (ups (sub r)) B) (Rh u (inst r a)).
Proof. unfold inst; rewrite sb_one, sbs_eq, !Rh_sb; apply rn_one. Qed.
Section Terms.
Context {Γ : context} {G : context} {r : env G} (Hr : TVE Γ r).
Let HG := TVE_wf Hr. Let Ho := proj1 (proj1 Hr).
Section Bind.
Context {s : sort} {A : term} (eA : [ Γ ⊢ A @ s ]) (HA : sty r s A).
Notation EA := (fund_ty _ _ _ eA).
Notation VA := (fun G r H => proj1 (ty_ok EA G r H)).
Lemma under_tm {s' B t} : [ (Γ ,, A @ s) ⊢ t : B @ s' ] -> tm (G ,, inst r A @ s) s' (sb (ups (sub r)) B) (sb (ups (sub r)) t).
Proof. intros e; destruct (TVE_var EA Hr HA) as (D&w&v&_&->&H&K); rewrite <- !K; exact (TVE_E H e). Qed.
Lemma TR_arg {a} (ea : [ Γ ⊢ a : A @ s ]) : stm r s a A -> bTR (cc (tyc EA G r (proj1 Hr))) G hid (inst r A) (inst r a) (av EA (fund_tm _ _ _ _ ea) (proj1 Hr)).
Proof.
intros Ha; pose proof (proj1 (av_V2 EA _ _ (fund_tm _ _ _ _ ea) _ _ (proj1 Hr))) as V.
exact (proj1 (TR_rc (cc (tyc EA G r (proj1 Hr))) G hid G hid _ _ _) (Ha _ _ _ (dom_LR EA _ _ (proj1 Hr)) V)).
Qed.
Lemma TVE_arg {a v} (k : okE (Ex (inst r a) (tyc EA G r (proj1 Hr)) hid v)) : bTR (cc (tyc EA G r (proj1 Hr))) G hid (inst r A) (inst r a) v ->
  TVE (Γ ,, A @ s) (bnd (tyc EA) (proj1 Hr) G hid (inst r a) v).
Proof. intros T; refine (TVE_bnd VA (proj1 Hr) Hr hid k HG _); rewrite Rh_id; exact T. Qed.
Section Cod.
Context {B : term}.
Lemma inst_arg a v : inst (bnd (tyc EA) (proj1 Hr) G hid (inst r a) v) B = inst r B[a..].
Proof. unfold bnd; rewrite inst_sbs; apply sbs_hid1. Qed.
Lemma sty_sub {s' a} (ea : [ Γ ⊢ a : A @ s ]) : stm r s a A -> [ (Γ ,, A @ s) ⊢ B @ s' ] -> (forall D (r' : env D), TVE (Γ ,, A @ s) r' -> sty r' s' B) -> sty r s' B[a..].
Proof.
intros Ha eB HB; pose (Ea := fund_tm _ _ _ _ ea); pose (EB := fund_ty _ _ _ eB); refine (sty_i _ Ho (app_LR EA (fun G r H => proj1 (ty_ok EB G r H)) Ea _ _ (proj1 Hr)) _).
rewrite <- (inst_arg a (av EA Ea (proj1 Hr))); exact (sty_e EB _ (HB _ _ (TVE_arg (av_ok EA Ea (proj1 Hr)) (TR_arg ea Ha)))).
Qed.
Context (eB : [ (Γ ,, A @ s) ⊢ B @ set ]) (HB : forall D (r' : env D), TVE (Γ ,, A @ s) r' -> sty r' set B).
Notation EB := (fund_ty _ _ _ eB).
Notation VB := (fun G r H => proj1 (ty_ok EB G r H)).
Let WA := sty_wt (proj1 Hr) eA HA. Let WB := under Hr eA HA eB HB.
Lemma pw {X} (u : X ⊑ G) {b v} : okE (Ex b (tyc EA G r (proj1 Hr)) u v) -> wfx X -> bTR (cc (tyc EA G r (proj1 Hr))) X u (Rh u (inst r A)) b v -> WT true X set (sbs u (sb (ups (sub r)) B) b).
Proof.
intros k HX Hb; pose proof (TVE_bnd VA (proj1 Hr) Hr u k HX Hb) as H; pose proof (sty_wt (proj1 H) eB (HB _ _ H)) as W; unfold bnd in W; rewrite inst_sbs in W; exact W.
Qed.
Lemma stm_lam {t} : [ (Γ ,, A @ s) ⊢ t : B @ set ] -> (forall D (r' : env D), TVE (Γ ,, A @ s) r' -> stm r' set t B) -> stm r set (tLambda A s t) (tProd A s B).
Proof.
intros et Ht; pose (Et := fund_tm _ _ _ _ et); pose (E := lam_set EA A A Et); destruct (tm_ok E _ _ (proj1 Hr)) as [L (V&_)]; refine (stm_i _ _ Ho L V _); clear L V.
pose proof (sty_wt (proj1 Hr) (tyProd _ _ _ _ _ eA eB) (sty_prod Hr eA HA eB HB)) as WP; pose proof (under_tm et) as Ut.
exists (inst r A), (sb (ups (sub r)) B); split; [exact (WT_CT WP)|split; [exact WA|split; [exact WB|split; [exact (TVE_E Hr (tmLam _ _ _ _ _ _ eA et))|]]]].
intros X u b v k HX Hb; pose proof (TVE_bnd VA (proj1 Hr) Hr u k HX Hb) as H; destruct (tm_ok Et _ _ (bnd_VE VA (proj1 Hr) u k)) as [L (V&_)]; pose proof (Ht _ _ H _ _ _ L V) as T.
unfold bnd in T at 3 4; rewrite inst_sbs in T.
refine (TR_red U_leaf uT uT_exp _ (LR_wf _ _ _ _ _ _ L) _ (beta_inst _ r _ u A s t (Ex b (tyc EA G r (proj1 Hr)) u v)) (proj1 (proj2 V)) T).
rewrite inst_sbs; destruct (Cw_tm (Cw_WT (WT_rst u HX WA) (Cw_wk u HX)) Ut) as [Ut'], (TR_tm _ _ _ Hb) as [eb], (WT_ty (WT_rst u HX WA)) as [hA'], (WT_ty (WT_rst1 u HX WA WB)) as [hB'].
exact (inhabits (pr (pr (tmApp _ _ _ _ _ _ _ hA' hB' (tmLam _ _ _ _ _ _ hA' Ut') eb) (sb_E Ut' (wf_E eb) (Presup.Sb_one eb))) (cqBeta _ _ _ _ _ _ _ hA' Ut' eb))).
Qed.
Lemma stm_app {f a} : [ Γ ⊢ f : tProd A s B @ set ] -> stm r set f (tProd A s B) -> [ Γ ⊢ a : A @ s ] -> stm r s a A -> stm r set (tApp f a s) B[a..].
Proof.
intros ef Hf ea Ha; pose (Ef := fund_tm _ _ _ _ ef); pose (Ea := fund_tm _ _ _ _ ea); pose (E := app_set EA EB Ef Ea); destruct (tm_ok E _ _ (proj1 Hr)) as [L (V&_)]; refine (stm_i _ _ Ho L V _); clear L V.
pose proof (Pi_ok VA _ VB _ _ (proj1 Hr)) as [Hc L]; pose proof (proj1 (fn_V2 VA (proj1 Hr) VB _ _ _ _ _ (proj1 (tm_ok Ef _ _ (proj1 Hr))) (proj2 (tm_ok Ef _ _ (proj1 Hr))))) as V.
pose proof (TR_prodE U_leaf uT Hc WA WB (fun X u b v k HX Hb => pw u k HX Hb) (Hf _ _ _ L V) G hid (inst r a) (av EA Ea (proj1 Hr)) (av_ok EA Ea (proj1 Hr)) HG) as T.
rewrite !Rh_id, sbs_hid1 in T; exact (T (TR_arg ea Ha)).
Qed.
End Cod.
End Bind.

(** ** Small types *)
Lemma stm_Prop (hΓ : [ ⊢ Γ ]) : stm r set (tSort prop) (tSort set).
Proof. destruct HG as [h]; exact (stm_code Hr (tmProp _ hΓ) (sty_sort Hr prop) (WT_h (JC_tm (inhabits (tmProp _ h))) (hSort _ _ _ (JC_tm (s := set) (inhabits (tmProp _ h)))))). Qed.
Lemma stm_Nat (hΓ : [ ⊢ Γ ]) : stm r set tNat (tSort set).
Proof. destruct HG as [h]; exact (stm_code Hr (tmNat _ hΓ) (sty_nat Hr) (WT_h (JC_tm (inhabits (tmNat _ h))) (hNat _ _ (JC_tm (s := set) (inhabits (tmNat _ h)))))). Qed.
Lemma stm_Empty (hΓ : [ ⊢ Γ ]) s : stm r set (tEmpty s) (tSort s).
Proof. destruct HG as [h]; exact (stm_code Hr (tmEmpty _ s hΓ) (sty_empty Hr s) (WT_h (JC_tm (inhabits (tmEmpty _ s h))) (hEmpty _ _ _ (JC_tm (inhabits (tmEmpty _ s h)))))). Qed.
Lemma under_f {s A s' C} : [ Γ ⊢ A @ s ] -> sty r s A -> [ (Γ ,, A @ s) ⊢ C : tSort s' @ set ] -> (forall D (r' : env D), TVE (Γ ,, A @ s) r' -> stm r' set C (tSort s')) -> WT false (G ,, inst r A @ s) s' (sb (ups (sub r)) C).
Proof.
intros eA HA eC HC; destruct (TVE_var (fund_ty _ _ _ eA) Hr HA) as (D&w&v&_&->&H&K); rewrite <- K; exact (stm_WTf H eC (HC _ _ H)).
Qed.
Lemma stm_Prod {s A B} : [ Γ ⊢ A : tSort s @ set ] -> stm r set A (tSort s) -> [ (Γ ,, A @ s) ⊢ B : tSort set @ set ] -> (forall D (r' : env D), TVE (Γ ,, A @ s) r' -> stm r' set B (tSort set)) ->
  stm r set (tProd A s B) (tSort set).
Proof.
intros eA HA eB HB; pose proof (sty_univ Hr eA HA) as TA; pose proof (tmProdSet _ _ _ _ eA eB) as e; refine (stm_code Hr e (sty_prod Hr (tyUniv _ _ _ eA) TA (tyUniv _ _ _ eB) (fun D r' H => sty_univ H eB (HB _ _ H))) _).
refine (WT_h (JC_tm (TVE_E Hr e)) (hProd _ _ _ _ _ _ _ (under_f (tyUniv _ _ _ eA) TA eB HB))); exact (stm_WTf Hr eA HA).
Qed.
Lemma stm_ProdP {s A B} : [ Γ ⊢ A @ s ] -> sty r s A -> [ (Γ ,, A @ s) ⊢ B : tSort prop @ set ] -> (forall D (r' : env D), TVE (Γ ,, A @ s) r' -> stm r' set B (tSort prop)) ->
  stm r set (tProd A s B) (tSort prop).
Proof.
intros eA TA eB HB; pose proof (tmProdProp _ _ _ _ eA eB) as e; refine (stm_code Hr e (sty_prod Hr eA TA (tyUniv _ _ _ eB) (fun D r' H => sty_univ H eB (HB _ _ H))) _).
refine (WT_h (JC_tm (TVE_E Hr e)) (hProd _ _ _ _ _ _ _ (under_f eA TA eB HB))); exact (sty_wt (proj1 Hr) eA TA).
Qed.
Lemma stm_Sig {A B} : [ Γ ⊢ A : tSort set @ set ] -> stm r set A (tSort set) -> [ (Γ ,, A @ set) ⊢ B : tSort set @ set ] -> (forall D (r' : env D), TVE (Γ ,, A @ set) r' -> stm r' set B (tSort set)) ->
  stm r set (tSig A B) (tSort set).
Proof.
intros eA HA eB HB; pose proof (sty_univ Hr eA HA) as TA; pose proof (tmSig _ _ _ eA eB) as e; refine (stm_code Hr e (sty_sig Hr (tyUniv _ _ _ eA) TA (tyUniv _ _ _ eB) (fun D r' H => sty_univ H eB (HB _ _ H))) _).
exact (WT_h (JC_tm (TVE_E Hr e)) (hSig _ _ _ _ (stm_WTf Hr eA HA) (under_f (tyUniv _ _ _ eA) TA eB HB))).
Qed.
Lemma id_WT {l A x y} : [ Γ ⊢ A @ set ] -> sty r set A -> [ Γ ⊢ x : A @ set ] -> stm r set x A -> [ Γ ⊢ y : A @ set ] -> stm r set y A -> WT l G prop (inst r (tId A x y)).
Proof.
intros eA HA ex Hx ey Hy; refine (WT_h (JC_tm (TVE_E Hr (tmId _ _ _ _ eA ex ey))) (hId _ _ _ _ _ (sty_wt (proj1 Hr) eA HA) _ _)); now apply (stm_WE Hr).
Qed.
Lemma sty_id {A x y} : [ Γ ⊢ A @ set ] -> sty r set A -> [ Γ ⊢ x : A @ set ] -> stm r set x A -> [ Γ ⊢ y : A @ set ] -> stm r set y A -> sty r prop (tId A x y).
Proof.
intros eA HA ex Hx ey Hy; pose (E := fund_ty _ _ _ (tyUniv _ _ _ (tmId _ _ _ _ eA ex ey))); refine (sty_i _ Ho (proj1 (ty_ok E _ _ (proj1 Hr))) _).
pose proof (id_WT (l := true) eA HA ex Hx ey Hy) as W; revert W; generalize (cc (tyc E G r (proj1 Hr))); intros c W.
assert (Z : forall s V (c : bcode s G V), s = prop -> bTY c G hid (inst r (tId A x y))); [|exact (Z _ _ c eq_refl)].
intros s V c1 e; destruct c1; try discriminate e; exact W.
Qed.
Lemma stm_Id {A x y} : [ Γ ⊢ A @ set ] -> sty r set A -> [ Γ ⊢ x : A @ set ] -> stm r set x A -> [ Γ ⊢ y : A @ set ] -> stm r set y A -> stm r set (tId A x y) (tSort prop).
Proof. intros eA HA ex Hx ey Hy; exact (stm_code Hr (tmId _ _ _ _ eA ex ey) (sty_id eA HA ex Hx ey Hy) (id_WT eA HA ex Hx ey Hy)). Qed.

(** ** Pairs *)
Section Pairs.
Context {A B : term} (eA : [ Γ ⊢ A @ set ]) (HA : sty r set A) (eB : [ (Γ ,, A @ set) ⊢ B @ set ]) (HB : forall D (r' : env D), TVE (Γ ,, A @ set) r' -> sty r' set B).
Notation EA := (fund_ty _ _ _ eA). Notation EB := (fund_ty _ _ _ eB).
Notation VA := (fun G r H => proj1 (ty_ok EA G r H)). Notation VB := (fun G r H => proj1 (ty_ok EB G r H)).
Let WA := sty_wt (proj1 Hr) eA HA. Let WB := under Hr eA HA eB HB.
Lemma stm_proj {p} (ep : [ Γ ⊢ p : tSig A B @ set ]) (Hp : stm r set p (tSig A B)) : stm r set (tFst p) A /\ stm r set (tSnd p) B[(tFst p)..].
Proof.
pose (Ep := fund_tm _ _ _ _ ep); destruct (Sg_ok VA (tyc EB) VB _ _ (proj1 Hr)) as [Hc L]; pose proof (spv_V2 EA EB Ep _ _ (proj1 Hr)) as (V&_).
destruct (TR_sigE U_leaf uT Hc WA WB (fun X u b v k HX Hb => pw eA eB HB u k HX Hb) (Hp _ _ _ L V) G hid HG) as [T1 T2]; rewrite !Rh_id in T1, T2.
pose (E1 := tm_fst EA EB Ep); pose (E2 := tm_snd EA EB Ep); destruct (tm_ok E1 _ _ (proj1 Hr)) as [L1 (V1&_)], (tm_ok E2 _ _ (proj1 Hr)) as [L2 (V2&_)]; split.
- refine (stm_i _ _ Ho L1 V1 _); exact (proj2 (TR_rc (cc (tyc EA G r (proj1 Hr))) G hid G hid _ _ _) T1).
- refine (stm_i _ _ Ho L2 V2 _); pose proof (T2 (inst r (tFst p)) (fst_ok EA EB Ep _ _ (proj1 Hr)) (fst_gR EA EB Ep _ _ (proj1 Hr)) T1 (T_e _ _ (proj1 (proj2 V1))) (cE_refl (TR_tm _ _ _ T1))) as T.
  rewrite sbs_hid1 in T; exact T.
Qed.
Lemma stm_pair {a b} (ea : [ Γ ⊢ a : A @ set ]) (Ha : stm r set a A) (eb : [ Γ ⊢ b : B[a..] @ set ]) (Hb : stm r set b B[a..]) : stm r set (tPair A B a b) (tSig A B).
Proof.
pose (Ea := fund_tm _ _ _ _ ea); pose (Eb := fund_tm _ _ _ _ eb); pose (E := tm_pair EA EB Ea Eb A B A B); destruct (tm_ok E _ _ (proj1 Hr)) as [L (V&_)]; refine (stm_i _ _ Ho L V _); clear V.
clear L; pose (Hc := proj1 (Sg_ok VA (tyc EB) VB _ _ (proj1 Hr))); pose proof (tmPair _ _ _ _ _ eA eB ea eb) as ep; pose proof (sty_wt (proj1 Hr) (tySig _ _ _ eA eB) (sty_sig Hr eA HA eB HB)) as WP.
exists (inst r A), (sb (ups (sub r)) B); split; [exact (WT_CT WP)|split; [exact WA|split; [exact WB|split; [exact (TVE_E Hr ep)|]]]]; intros X u HX.
pose proof (TR_arg eA ea Ha) as Ta; pose proof (TR_rst U_leaf uT uT_rst _ u HX Ta) as Tu; pose proof (proj1 (proj2 Hc)) as Hca; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u Hca) as Hcu.
pose proof (sav_V2 EA Ea (proj1 Hr)) as (Va&_); pose proof (T_e _ _ (proj1 (proj2 Va))) as E0; pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ Hca E0) as Eu.
pose proof (tm_rst u HX (TVE_E Hr ep)) as Hp; pose proof (WT_rst u HX WA) as WAu; pose proof (WT_rst1 u HX WA WB) as WBu.
assert (Hfst : cE X set (Rh u (inst r A)) (tFst (Rh u (inst r (tPair A B a b)))) (Rh u (inst r a))) by exact (cE_rst u HX (TVE_cE Hr (tmFst _ _ _ _ eA eB ep) ea (cqFstBeta _ _ _ _ _ eA eB ea eb))).
assert (Rf : [tFst (Rh u (inst r (tPair A B a b))) ⤳* Rh u (inst r a)]) by (apply redalg_one_step; constructor).
split; [exact (TR_red U_leaf uT uT_exp _ Hcu Hfst Rf Eu Tu)|].
intros b1 k q Tb Ec Hq; destruct (sbv_V2 EA EB Ea Eb _ _ (proj1 Hr)) as (Vb&_).
pose proof (Hb _ _ _ (scd_LR EA EB Ea (proj1 Hr)) Vb) as T; pose proof (TR_rst U_leaf uT uT_rst _ u HX T) as T'.
pose (H0 := Qp hid _ _ (inst r a) (sav EA Ea (proj1 Hr)) (sav_ok EA Ea (proj1 Hr)) Hc (proj1 (proj2 (proj1 (sav_V2 EA Ea (proj1 Hr))))) X u b1 k q).
pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ (LR_wf _ _ _ _ _ _ (scd_LR EA EB Ea (proj1 Hr))) (proj1 (proj2 Vb))) as M0; pose proof (l_up (laws U_leaf _) H0 M0) as M1.
pose proof (proj1 (TR_eq U_leaf uT uT_eq _ _ H0 M1) T') as T2.
assert (Hq' : cE X set (Rh u (inst r A)) (Rh u (inst r a)) b1) by exact (cE_sym (cE_trans Hq Hfst)).
assert (Nq : cv X (Rh u (inst r a)) b1) by exact (cv_tm (cE_l Hq') (cE_r Hq') (eqN_sym (eqN_red (inhabits redIdAlg) (inhabits Rf) (cv_N (escape _ _ _ Hcu Ec))))).
assert (C : CT X set (Rh u (inst r B[a..])) (sbs u (sb (ups (sub r)) B) b1)).
{ rewrite sbs_Rh; refine (WT_CTs (l := true) WBu Hq' _ _ (fun _ => Nq)); [|exact (pw eA eB HB u k HX Tb)].
  refine (pw eA eB HB u (proj1 (bnd_nat _ _ (proj1 Hr) G hid _ _ X u (sav_ok EA Ea (proj1 Hr)))) HX _); exact Tu. }
refine (TR_red U_leaf uT uT_exp _ (q_r H0) _ (redalg_one_step _) (e_r H0 M1) (TR_conv U_leaf uT _ C T2)); [|constructor].
pose proof (cE_rst u HX (TVE_cE1 Hr (cv_cE (cqSndBeta _ _ _ _ _ eA eB ea eb)))) as K; rewrite sbs_Rh in K; refine (cE_conv K _).
exact (cT_sub (WT_ty WBu) (cE_sym Hq)).
Qed.
End Pairs.

(** ** Empty types and numbers *)
Lemma stm_emp {s P e} : [ (Γ ,, tEmpty s @ s) ⊢ P @ set ] -> (forall D (r' : env D), TVE (Γ ,, tEmpty s @ s) r' -> sty r' set P) -> [ Γ ⊢ e : tEmpty s @ s ] -> stm r s e (tEmpty s) -> stm r set (tEmptyElim s P e) P[e..].
Proof.
intros eP HP ee He; destruct HG as [hG]; pose (EP := fund_ty _ _ _ eP); pose (Ee := fund_tm _ _ _ _ ee); pose (E := empty_elim_set EP Ee); destruct (tm_ok E _ _ (proj1 Hr)) as [L (V&_)]; refine (stm_i _ _ Ho L V _); clear V.
assert (eT : [ Γ ⊢ tEmpty s @ s ]) by (pose proof (wf_T eP) as W; inversion W; assumption); pose proof (sty_sub eT (B := P) ee He eP HP) as HPe; pose proof (LR_wf _ _ _ _ _ _ L) as Hc; pose proof (HPe _ _ L) as T.
pose proof (empty_V2 _ _ _ _ Ee _ _ (proj1 Hr)) as Ve; pose proof (empty_bot _ _ _ _ (proj2 (proj2 Ve))) as BG; pose proof (sty_wt (proj1 Hr) eT (sty_empty Hr s)) as WE0; pose proof (under Hr eT (sty_empty Hr s) eP HP) as WP; cbn [inst subst_term] in WP.
refine (proj2 (TR_rr U_leaf uT uT_ne _ HG Hc T) BG _ (fun _ => _) ltac:(discriminate)); pose proof (TY_WT _ _ _ T) as WPe.
assert (Ie : inst r P[e..] = (sb (ups (sub r)) P)[(inst r e)..]) by exact (sb_one (sub r) P e); rewrite Ie in *; destruct s.
- pose proof (He _ (cE0 set G) tt (HE _ _ _ _ (proj1 Hr)) (proj1 Ve)) as Ne; refine (NE_emp Ne WP WPe _); intros n Nn; pose proof (NE_N0 BG Nn) as N0.
  assert (k : okE (Ent n (cE0 set G) tt)) by exact (conj (LR.wfE set G) (neutral _ (cE0 set G) (cE0 set G) (LR.wfE set G) BG (fun _ => N0))).
  pose proof (TVE_cons (cE0 set G) Hr (HE _ _ _ _ (proj1 Hr)) k Nn) as H; pose proof (sty_wt (proj1 H) eP (HP _ _ H)) as W.
  replace ((sb (ups (sub r)) P)[n..]) with (inst (cons (Ent n (cE0 set G) tt) r) P); [exact W|]; nr; unfold inst; rewrite substSubst_term; apply ext_term; intros [|k0]; [reflexivity|]; symmetry; exact (sb_wk1 _ _).
- exact (NE_i (wEmpP _ _ _ WP (TVE_E Hr ee) WPe) (WT_CT WPe)).
Qed.
Lemma nat_WNt {n} : [ Γ ⊢ n : tNat @ set ] -> stm r set n tNat -> WNt G (inst r n).
Proof. intros e H; exact (proj2 (H _ (cN U_leaf G) _ (HN _ _ _ (proj1 Hr)) (proj1 (nv_V2 _ _ (fund_tm _ _ _ _ e) _ _ (proj1 Hr))))). Qed.
Lemma stm_zero : stm r set tZero tNat.
Proof.
destruct HG as [hG]; refine (stm_i (cN U_leaf G) vZ Ho (HN _ _ _ (proj1 Hr)) (proj1 (V2_zero _ r)) _); split; [exact (CT_nat HG)|].
exact (nZ _ _ (cE_refl (inhabits (tmZero _ hG))) (inhabits redIdAlg)).
Qed.
Lemma stm_succ {n} : [ Γ ⊢ n : tNat @ set ] -> stm r set n tNat -> stm r set (tSucc n) tNat.
Proof.
intros e H; pose proof (nv_V2 _ _ (fund_tm _ _ _ _ e) _ _ (proj1 Hr)) as V; refine (stm_i (cN U_leaf G) _ Ho (HN _ _ _ (proj1 Hr)) (proj1 (V2_succ _ _ _ _ _ V)) _); split; [exact (CT_nat HG)|].
exact (nS _ _ _ (cE_refl (TVE_E Hr (tmSucc _ _ e))) (inhabits redIdAlg) (nat_WNt e H)).
Qed.
End Terms.

(** ** Recursion on natural numbers *)
Section Motive.
Context {Γ : context} {P : term} (eP : [ (Γ ,, tNat @ set) ⊢ P @ set ]) (HP : forall D (r' : env D), TVE (Γ ,, tNat @ set) r' -> sty r' set P).
Notation EP := (fund_ty _ _ _ eP).
Lemma TVE_num {G} {r : env G} (Hr : TVE Γ r) {b v} : nrel G v b b -> WNt G b -> TVE (Γ ,, tNat @ set) (cons (Ent b (cN U_leaf G) v) r).
Proof. intros Hb W; exact (TVE_cons (cN U_leaf G) Hr (HN _ _ _ (proj1 Hr)) (okN _ _ _ _ Hb) (conj (CT_nat (TVE_wf Hr)) W)). Qed.
Lemma inst_num {G} (r : env G) b s V (c : bcode s G V) v C : inst (cons (Ent b c v) r) C = (sb (ups (sub r)) C)[b..].
Proof. unfold inst; rewrite substSubst_term; apply ext_term; intros [|k]; [reflexivity|]; symmetry; exact (sb_wk1 _ _). Qed.
Lemma nat_ctx : [ ⊢ Γ ]. Proof. pose proof (wf_T eP) as W; inversion W; assumption. Qed.
Lemma eQ : [ (Γ ,, tNat @ set ,, P @ set) ⊢ P[tSucc (tRel 0)]⇑⟨↑⟩ @ set ]. Proof. rewrite succ_P_eq; exact (sh_T eP (sb_T eP (wf_T eP) (Sb_succ nat_ctx))). Qed.
Lemma sty_step {G} {r : env G} : TVE (Γ ,, tNat @ set ,, P @ set) r -> sty r set P[tSucc (tRel 0)]⇑⟨↑⟩.
Proof.
intros Hr; pose proof (TVE_tl Hr) as H1; pose proof (TVE_tl H1) as H2; destruct (TVE_nat0 H1) as (_&_&W&_).
pose proof (gn_ok _ _ _ (VE_tl _ _ _ _ _ (proj1 Hr))) as Hn; pose proof (succ_nrel _ _ _ _ Hn) as Hs.
assert (Ws : WNt G (tSucc (et (r 1)))) by exact (nS _ _ _ (cE_refl (cE_l (cE_succ (cE_refl (WNt_tm W))))) (inhabits redIdAlg) W).
pose proof (TVE_num H2 Hs Ws) as H; refine (sty_i _ (proj1 (proj1 Hr)) (mH3 EP _ _ (proj1 Hr)) _).
assert (e : inst r P[tSucc (tRel 0)]⇑⟨↑⟩ = inst (msgE (proj1 Hr)) P) by (rewrite succ_ty; unfold inst; rewrite substSubst_term; apply ext_term; now intros [|k]).
rewrite e; exact (sty_e EP _ (HP _ _ H)).
Qed.
Lemma sty_succ {G} {r : env G} : TVE Γ r -> sty r set (elimSuccHypTy set P).
Proof.
intros Hr; refine (sty_prod Hr (tyNat _ nat_ctx) (sty_nat Hr) (tyProd _ _ _ _ _ eP eQ) _); intros D r' Hr'; exact (sty_prod Hr' eP (HP _ _ Hr') eQ (fun D2 r2 H2 => sty_step H2)).
Qed.
End Motive.
Lemma WNt_ne {G b} : nrel G vN b b -> WNt G b -> NE G tNat b.
Proof.
intros N W; destruct (Basics.N0_red _ _ _ N) as [n n' R _ Wn _ _]; destruct W as [G t H [K]|G t m H [K] _|G t m T H K Wm HT].
- pose proof (Basics.wh_det _ _ _ R K ltac:(now constructor) ltac:(constructor)) as e; subst; inversion Wn.
- pose proof (Basics.wh_det _ _ _ R K ltac:(now constructor) ltac:(constructor)) as e; subst; inversion Wn.
- exists m, T; exact (conj H (conj K (conj Wm HT))).
Qed.
Lemma WNt_z {G b} : nrel G vZ b b -> WNt G b -> cE G set tNat b tZero /\ rd b tZero.
Proof.
intros (_&_&[R]&_) W; destruct W as [G t H K|G t m H [K] _|G t m T H [K] Wm HT]; [exact (conj H K)|discriminate (Basics.wh_det _ _ _ R K ltac:(constructor) ltac:(constructor))|].
destruct (WN_ne Wm) as [(n&[R']&[Wn]) _]; pose proof (Basics.wh_det _ (tZero) n R ltac:(etransitivity; eassumption) ltac:(constructor) ltac:(now constructor)) as e; subst; inversion Wn.
Qed.
Lemma WNt_s {G b v} : nrel G (vS v) b b -> WNt G b -> exists m, cE G set tNat b (tSucc m) /\ rd b (tSucc m) /\ WNt G m /\ nrel G v m m.
Proof.
intros (_&_&n&n'&[R]&[R']&N) W; pose proof (Basics.wh_det _ _ _ R R' ltac:(constructor) ltac:(constructor)) as e; injection e; intros <-; clear e R'; destruct W as [G t H [K]|G t m H K Wm|G t m T H [K] Wm HT].
- discriminate (Basics.wh_det _ _ _ R K ltac:(constructor) ltac:(constructor)).
- exists m; destruct K as [K]; pose proof (Basics.wh_det _ _ _ R K ltac:(constructor) ltac:(constructor)) as e; injection e; intros ->; exact (conj H (conj (inhabits K) (conj Wm N))).
- destruct (WN_ne Wm) as [(q&[R']&[Wn]) _]; pose proof (Basics.wh_det _ (tSucc n) q R ltac:(etransitivity; eassumption) ltac:(constructor) ltac:(now constructor)) as e; subst; inversion Wn.
Qed.
Section Rec.
Context {Γ : context} {P a b : term} (eP : [ (Γ ,, tNat @ set) ⊢ P @ set ]) (HP : forall D (r' : env D), TVE (Γ ,, tNat @ set) r' -> sty r' set P).
Context (ea : [ Γ ⊢ a : P[tZero..] @ set ]) (eb : [ Γ ⊢ b : elimSuccHypTy set P @ set ]).
Context {G : context} {r : env G} (Hr : TVE Γ r) (Ha : stm r set a P[tZero..]) (Hb : stm r set b (elimSuccHypTy set P)).
Notation EP := (fund_ty _ _ _ eP). Notation Ea := (fund_tm _ _ _ _ ea). Notation Eb := (fund_tm _ _ _ _ eb).
Notation P1 := (sb (ups (sub r)) P).
Notation el m := (tNatElim set P1 (inst r a) (inst r b) m).
Let HG := TVE_wf Hr.
Let WP : WT true (G ,, tNat @ set) set P1. Proof. exact (under Hr (tyNat _ (nat_ctx eP)) (sty_nat Hr) eP HP). Qed.
Lemma pwN {m v} : nrel G v m m -> WNt G m -> WT true G set P1[m..].
Proof. intros Hm W; pose proof (TVE_num Hr Hm W) as H; pose proof (sty_wt (proj1 H) eP (HP _ _ H)) as K; rewrite inst_num in K; exact K. Qed.
Lemma CT_num {m m' v v'} : nrel G v m m -> WNt G m -> nrel G v' m' m' -> WNt G m' -> cE G set tNat m m' -> eqN m m' -> CT G set P1[m..] P1[m'..].
Proof. intros H1 W1 H2 W2 E N; exact (WT_CTs WP E (pwN H1 W1) (pwN H2 W2) (fun _ => cv_tm (cE_l E) (cE_r E) N)). Qed.
Lemma zN : nrel G vZ tZero tZero. Proof. exact (proj2 (proj1 (proj2 (proj1 (V2_zero _ r))))). Qed.
Lemma zW : WNt G tZero. Proof. destruct HG as [h]; exact (nZ _ _ (cE_refl (inhabits (tmZero _ h))) (inhabits redIdAlg)). Qed.
Lemma WPz : WT true G set P1[tZero..]. Proof. exact (pwN zN zW). Qed.
Lemma instP1 C n : inst r C[n..] = (sb (ups (sub r)) C)[(inst r n)..]. Proof. exact (sb_one (sub r) C n). Qed.
Lemma instS : inst r (elimSuccHypTy set P) = elimSuccHypTy set P1. Proof. exact (sb_succ (sub r) set P). Qed.
Lemma WPs : WT true G set (elimSuccHypTy set P1). Proof. rewrite <- instS; destruct (tm_ty eb) as [e]; exact (sty_wt (proj1 Hr) e (sty_succ eP HP Hr)). Qed.
Lemma sP0 : sty r set P[tZero..].
Proof.
pose proof (tmZero _ (nat_ctx eP)) as ez; exact (sty_sub Hr (tyNat _ (nat_ctx eP)) ez (stm_zero Hr) eP HP).
Qed.
Lemma Wa : WE G P1[tZero..] (inst r a). Proof. pose proof (stm_WE Hr ea sP0 Ha) as K; rewrite instP1 in K; exact K. Qed.
Lemma Wb : WE G (elimSuccHypTy set P1) (inst r b). Proof. pose proof (stm_WE Hr eb (sty_succ eP HP Hr) Hb) as K; rewrite instS in K; exact K. Qed.
Lemma cE_el {m m'} : cE G set tNat m m' -> cT G set P1[m..] P1[m'..] -> cE G set P1[m..] (el m) (el m').
Proof. intros H C; exact (cE_nat (cT_refl (WT_ty WP)) (cT_refl (WT_ty WPz)) (cT_refl (WT_ty WPs)) (cE_refl (WE_tm Wa)) (cE_refl (WE_tm Wb)) H C). Qed.
Lemma mCn_TY {m v} Hm : WNt G m -> bTY (mCn EP (proj1 Hr) m v Hm) G hid P1[m..].
Proof.
intros W; pose proof (TVE_num (TVE_rst hid HG Hr) Hm W) as H; pose proof (sty_e EP (mbN_VE (proj1 Hr) m v Hm) (HP _ _ H)) as K.
assert (e : inst (cons (Ent m (cN U_leaf G) v) (rste hid r)) P = P1[m..]) by (rewrite inst_num; f_equal; apply ext_term; intros [|k]; [reflexivity|]; exact (f_equal (rn shift) (Rh_id _ _))).
rewrite <- e; exact K.
Qed.
Lemma rec_zero {m} Hm : WNt G m -> bTR (mCn EP (proj1 Hr) m vZ Hm) G hid P1[m..] (el m) (natv EP Ea Eb (proj1 Hr) m vZ Hm).
Proof.
intros W; destruct (WNt_z Hm W) as [Em [Rm]]; destruct (tm_ok Ea _ _ (proj1 Hr)) as [L (V&_)]; pose proof (LR_wf _ _ _ _ _ _ L) as Hc.
pose proof (stm_e Ea (proj1 Hr) Ha) as T; pose proof (cst_EQ _ _ _ _ _ _ _ (Cz_Q EP Ea _ _ (proj1 Hr) m Hm) (proj1 (proj2 V))) as [_ E].
pose proof (proj1 (TR_eq U_leaf uT uT_eq _ _ (Cz_Q EP Ea _ _ (proj1 Hr) m Hm) E) T) as T2; rewrite instP1 in T2.
assert (Nm : eqN m tZero) by (refine (eqN_exp (inhabits Rm) (inhabits redIdAlg) (eqN_dnf _ _)); constructor).
pose proof (CT_num zN zW Hm W (cE_sym Em) (eqN_sym Nm)) as C; pose proof (TVE_cE1 Hr (cv_cE (cqElimZ _ _ _ _ _ eP ea eb))) as Z; rewrite instP1 in Z.
assert (R : [el m ⤳* inst r a]) by (etransitivity; [exact (redalg_natElim Rm)|apply redalg_one_step; constructor]).
exact (TR_red U_leaf uT uT_exp _ (q_r (Cz_Q EP Ea _ _ (proj1 Hr) m Hm)) (cE_trans (cE_el Em (cT_sym (proj1 C))) (cE_conv Z (proj1 C))) R (e_r (Cz_Q EP Ea _ _ (proj1 Hr) m Hm) E) (TR_conv U_leaf uT _ C T2)).
Qed.
Lemma rec_neu {m} Hm : WNt G m -> bTR (mCn EP (proj1 Hr) m vN Hm) G hid P1[m..] (el m) (natv EP Ea Eb (proj1 Hr) m vN Hm).
Proof.
intros W; pose proof (WNt_ne Hm W) as Nm; pose proof (Basics.N0_bot _ _ _ Hm) as BG.
refine (proj2 (TR_rr U_leaf uT uT_ne _ HG (mCn_wf EP _ _ (proj1 Hr) _ _ Hm) (mCn_TY Hm W)) BG (el m) (fun _ => _) ltac:(discriminate)).
refine (NE_nat Nm WP WPz Wa WPs Wb (pwN Hm W) (fun n Nn => _)); refine (pwN (v := vN) (NE_N0 BG Nn) _).
destruct Nn as (n'&T&E&R&Wn&HT); exact (nN _ _ _ _ E R Wn HT).
Qed.
(* the successor, through the step function in the context extended with the predecessor *)
Notation sh := shift. Notation P' := (rn (up1 sh) P). Notation el' n := (tNatElim set P' (rn sh a) (rn sh b) n).
Notation ΓN := (Γ ,, tNat @ set).
Lemma Pn_id : P'[(tRel 0)..] = P.
Proof. nr; rewrite renSubst_term; etransitivity; [|apply instId'_term]; apply ext_term; now intros [|n]. Qed.
Lemma eN : [ Γ ⊢ tNat @ set ]. Proof. exact (tyNat _ (nat_ctx eP)). Qed.
Lemma eP' : [ (ΓN ,, tNat @ set) ⊢ P' @ set ].
Proof. exact (Cn_T (ext_C (tyNat _ (wf_T eP))) (Cn_up ΓN sh Γ tNat set (tyNat _ (wf_T eP)) (fun n A0 s H => tmVar _ _ _ _ (wf_T eP) (in_there _ _ _ _ _ H))) eP). Qed.
Lemma HP' : forall D (r' : env D), TVE (ΓN ,, tNat @ set) r' -> sty r' set P'.
Proof. intros D r' H; pose proof (TVE_up H) as H'; exact (sty_ren (up1 sh) (proj1 (proj1 H)) (proj1 H') eP (HP _ _ H')). Qed.
Lemma ea' : [ ΓN ⊢ rn sh a : P'[tZero..] @ set ]. Proof. pose proof (sh_E eN ea) as K; nr; rewrite rn_one in K; exact K. Qed.
Lemma eb' : [ ΓN ⊢ rn sh b : elimSuccHypTy set P' @ set ]. Proof. pose proof (sh_E eN eb) as K; rewrite rn_succ in K; exact K. Qed.
Lemma e0 : [ ΓN ⊢ tRel 0 : tNat @ set ]. Proof. exact (tmVar _ 0 _ _ (wf_T eP) (in_here Γ tNat set)). Qed.
Lemma eM : [ ΓN ⊢ el' (tRel 0) : P'[(tRel 0)..] @ set ]. Proof. exact (tmElim _ _ _ _ _ _ eP' ea' eb' e0). Qed.
Notation C := (P'[(tSucc (tRel 0))..]).
Lemma eC : [ ΓN ⊢ C @ set ]. Proof. exact (sb_T eP' (wf_T eP) (Sb_one (tmSucc _ _ e0))). Qed.
Lemma sC : forall D (r2 : env D), TVE ΓN r2 -> sty r2 set C.
Proof.
intros D r2 H; pose proof (stm_var H (in_here Γ tNat set)) as H0; exact (sty_sub H (tyNat _ (wf_T eP)) (tmSucc _ _ e0) (stm_succ H e0 H0) eP' HP').
Qed.
Lemma bC : sb (ups ((tRel 0)..)) (P'[tSucc (tRel 0)]⇑⟨↑⟩) = rn sh C.
Proof. rewrite succ_P_eq, sb_shf; f_equal; nr; rewrite substSubst_term; apply ext_term; now intros [|k]. Qed.
Section Succ.
Context {m : term} {v0 : num} (Hm : nrel G v0 m m) (Wm : WNt G m).
Notation r' := (cons (Ent m (cN U_leaf G) v0) r).
Let Hr' : TVE ΓN r'. Proof. exact (TVE_num Hr Hm Wm). Qed.
Lemma inst_el' n : inst r' (el' n) = el (inst r' n).
Proof. exact (inst_wkE set G r' sh P a b n). Qed.
Lemma inst_P' n : inst r' P'[n..] = P1[(inst r' n)..].
Proof.
unfold inst; nr; rewrite sb_one, renSubst_term; f_equal; apply ext_term; intros [|k]; reflexivity.
Qed.
Lemma NRS0 : NRS r' (tRel 0) v0. Proof. exact (proj2 (VAL_var _ r' 0 (proj1 (proj1 Hr')))). Qed.
Lemma rec_app : bTR (mCn EP (proj1 Hr) m v0 Hm) G hid P1[m..] (el m) (natv EP Ea Eb (proj1 Hr) m v0 Hm) -> stm r' set (tApp (tApp (rn sh b) (tRel 0) set) (el' (tRel 0)) set) P'[(tSucc (tRel 0))..].
Proof.
intros IH; assert (H0 : stm r' set (tRel 0) tNat) by exact (stm_var Hr' (in_here Γ tNat set)).
assert (HM : stm r' set (el' (tRel 0)) P'[(tRel 0)..]).
{ pose proof (elim_all EP Ea Eb _ _ (proj1 Hr) m v0 Hm r' sh (tRel 0) (tRel 0) (proj1 (proj1 Hr')) eq_refl NRS0 NRS0 Hm Hm) as (V&_).
  refine (stm_i (mCn EP (proj1 Hr) m v0 Hm) _ (proj1 (proj1 Hr')) (mCn_LR EP _ r' sh (tRel 0) m v0 P (mHP EP) (proj1 (proj1 Hr')) (proj1 Hr) Hm NRS0 Hm) V _).
  exact (eq_ind_r (fun A => bTR _ G hid A _ _) (eq_ind_r (fun t => bTR _ G hid _ t _) IH (inst_el' (tRel 0))) (inst_P' (tRel 0))). }
assert (HB : stm r' set (rn sh b) (elimSuccHypTy set P')) by (rewrite <- rn_succ; exact (stm_wk _ Hr (proj1 (proj1 Hr') 0) eb Hb)).
pose proof (tyNat _ (wf_T eP)) as eN'; pose proof (stm_app Hr' eN' (sty_nat Hr') (tyProd _ _ _ _ _ eP' (eQ eP')) (fun D r2 H2 => sty_prod H2 eP' (HP' _ _ H2) (eQ eP') (fun D3 r3 H3 => sty_step eP' HP' H3)) eb' HB e0 H0) as K1.
pose proof (tmApp _ _ _ _ _ _ _ eN' (tyProd _ _ _ _ _ eP' (eQ eP')) eb' e0) as ek; pose proof (sb_T eP' (wf_E e0) (Sb_one e0)) as eA.
change ((tProd P' set P'[tSucc (tRel 0)]⇑⟨↑⟩)[(tRel 0)..]) with (tProd P'[(tRel 0)..] set (sb (ups ((tRel 0)..)) (P'[tSucc (tRel 0)]⇑⟨↑⟩))) in ek, K1; rewrite bC in ek, K1.
pose proof (stm_app Hr' eA (sty_sub Hr' eN' e0 H0 eP' HP') (sh_T eA eC) (fun D r2 H2 => sty_ren sh (proj1 (proj1 H2)) (proj1 (TVE_tl H2)) eC (sC _ _ (TVE_tl H2))) ek K1 eM HM) as K2.
nr; rewrite sb_wk1 in K2; exact K2.
Qed.
Lemma rec_succ {n} (Hn : nrel G (vS v0) n n) : WNt G n -> cE G set tNat n (tSucc m) -> rd n (tSucc m) -> bTR (mCn EP (proj1 Hr) m v0 Hm) G hid P1[m..] (el m) (natv EP Ea Eb (proj1 Hr) m v0 Hm) ->
  bTR (mCn EP (proj1 Hr) n (vS v0) Hn) G hid P1[n..] (el n) (natv EP Ea Eb (proj1 Hr) n (vS v0) Hn).
Proof.
intros W En [Rn] IH; pose proof (rec_app IH) as HN2; pose proof (succ_nrel _ _ _ _ Hm) as Hsm; assert (Wsm : WNt G (tSucc m)) by exact (nS _ _ _ (cE_refl (cE_r En)) (inhabits redIdAlg) Wm).
assert (Nn : nrel G (vS v0) n (tSucc m)) by (exact (nrel_exp _ _ _ _ _ _ (nsc _ _ _ _ Hn) (nsc _ _ _ _ Hsm) Rn ltac:(reflexivity) Hsm)).
pose proof (proj1 (proj1 Hr')) as Ho'; pose proof (nv_V2 _ _ (fund_tm _ _ _ _ e0) _ _ (proj1 Hr')) as _.
assert (NS : NRS r' (tSucc (tRel 0)) (vS v0)) by (destruct (VAL_var _ r' 0 Ho') as [V1 V2]; exact (proj2 (proj1 (V2_succ _ _ _ _ _ (V2_N _ _ _ _ _ (conj V1 V2) (conj V1 V2) Hm))))).
set (c := mCn EP (proj1 Hr) n (vS v0) Hn); set (x := natv EP Ea Eb (proj1 Hr) n (vS v0) Hn).
pose proof (elim_all EP Ea Eb _ _ (proj1 Hr) n (vS v0) Hn r' sh (tSucc (tRel 0)) (tSucc (tRel 0)) Ho' eq_refl NS NS Hsm Nn) as (V&_); fold c x in V.
pose proof (mCn_LR EP _ r' sh (tSucc (tRel 0)) n (vS v0) P (mHP EP) Ho' (proj1 Hr) Hn NS Nn) as L; fold c in L.
pose (ES := cqElimS _ _ _ _ _ _ eP' ea' eb' e0); pose proof (TVE_cE1 Hr' (cv_cE ES)) as Es; destruct (tm_ok (fund_ctm _ _ _ _ _ ES) _ _ (proj1 Hr')) as [L1 V1].
pose proof (proj1 irr _ _ _ _ _ _ L1 _ _ Ho' L) as HQ; pose proof (V2_EQ _ _ _ _ _ _ _ _ _ _ Ho' V1 (conj HQ (Vd_rel _ _ _ _ _ _ _ _ _ _ Ho' HQ (proj1 V1) V))) as (_&V2&_).
pose proof (HN2 _ _ _ L V2) as T; rewrite inst_P', inst_el' in Es; rewrite inst_P' in T; cbn [inst subst_term] in Es, T.
assert (Nq : eqN (tSucc m) n) by (apply eqN_sym; exact (cv_N (nrel_esc _ _ _ _ Nn))).
pose proof (CT_num Hsm Wsm Hn W (cE_sym En) Nq) as CC; pose proof (cE_trans (cE_el En (cT_sym (proj1 CC))) (cE_conv Es (proj1 CC))) as Ee.
assert (R : [el n ⤳* inst r' (tApp (tApp (rn sh b) (tRel 0) set) (el' (tRel 0)) set)]).
{ assert (q : inst r' (tApp (tApp (rn sh b) (tRel 0) set) (el' (tRel 0)) set) = tApp (tApp (inst r b) m set) (el m) set).
  { transitivity (tApp (tApp (inst r' (rn sh b)) m set) (inst r' (el' (tRel 0))) set); [reflexivity|]; rewrite (inst_el' (tRel 0)), inst_x; reflexivity. }
  rewrite q.
  etransitivity; [exact (redalg_natElim Rn)|apply redalg_one_step; constructor]. }
exact (TR_red U_leaf uT uT_exp _ (mCn_wf EP _ _ (proj1 Hr) _ _ Hn) Ee R (proj1 (proj2 V2)) (TR_conv U_leaf uT _ CC T)).
Qed.
End Succ.
Theorem rec_all v : forall m Hm, WNt G m -> bTR (mCn EP (proj1 Hr) m v Hm) G hid P1[m..] (el m) (natv EP Ea Eb (proj1 Hr) m v Hm).
Proof.
induction v as [|v IH|]; intros m Hm W; [now apply rec_zero| |now apply rec_neu].
destruct (WNt_s Hm W) as (m0&En&Rn&W0&H0); exact (rec_succ H0 W0 Hm W En Rn (IH m0 H0 W0)).
Qed.
Theorem stm_rec {n} (en : [ Γ ⊢ n : tNat @ set ]) : stm r set n tNat -> stm r set (tNatElim set P a b n) P[n..].
Proof.
intros Hn; pose (E := elim_tm EP Ea Eb _ _ (fund_tm _ _ _ _ en)); destruct (tm_ok E _ _ (proj1 Hr)) as [L (V&_)]; refine (stm_i _ _ (proj1 (proj1 Hr)) L V _); rewrite instP1.
exact (rec_all _ _ _ (nat_WNt Hr en Hn)).
Qed.
End Rec.

(** ** Transport *)
Lemma stm_ren {Γ G} {r : env G} {s t A} : okenv r -> TVE Γ (fun n => r (S n)) -> [ Γ ⊢ t : A @ s ] -> stm (fun n => r (S n)) s t A -> stm r s (shf t) (shf A).
Proof.
intros Ho Hr e H; pose (E := fund_tm _ _ _ _ e); destruct (tm_ok E _ _ (proj1 Hr)) as [H1 H2].
refine (stm_i _ _ Ho (LR_shf _ r _ _ _ _ Ho H1) (proj1 (V2_wk _ r shift _ _ _ _ _ Ho (LR_wf _ _ _ _ _ _ H1) H2)) _); rewrite !inst_x; exact (stm_e E (proj1 Hr) H).
Qed.
Section Transport.
Context {Γ : context} {A x : term} {s : sort} {P : term} (eA : [ Γ ⊢ A @ set ]) (ex : [ Γ ⊢ x : A @ set ]) (eP : [ (Γ ,, A @ set ,, idMotTy A x @ prop) ⊢ P @ s ]).
Context (HP : forall D (r' : env D), TVE (Γ ,, A @ set ,, idMotTy A x @ prop) r' -> sty r' s P).
Notation EA := (fund_ty _ _ _ eA). Notation EX := (fund_tm _ _ _ _ ex). Notation EP := (fund_ty _ _ _ eP).
Notation VA := (fun G r H => proj1 (ty_ok EA G r H)). Notation VI := (fun G r H => proj1 (ty_ok (eI EA EX) G r H)).
Context {G : context} {r : env G} (Hr : TVE Γ r) (HA : sty r set A) (Hx : stm r set x A).
Lemma inst_two {y e : term} {s1 V1} (c1 : bcode s1 G V1) v1 {s2 V2} (c2 : bcode s2 G V2) v2 (w w' : G ⊑ G) : w = hid -> w' = hid ->
  inst (cons (Ent (inst r e) c2 v2) (rste w (cons (Ent (inst r y) c1 v1) (rste w' r)))) P = inst r P[e .: y..].
Proof. intros -> ->; unfold inst; nr; rewrite substSubst_term; apply ext_term; intros [|[|n]]; [reflexivity|exact (Rh_id _ _)|exact (eq_trans (Rh_id _ _) (Rh_id _ _))]. Qed.
Section At.
Context {y e : term} (ey : [ Γ ⊢ y : A @ set ]) (Hy : stm r set y A) (ee : [ Γ ⊢ e : tId A x y @ prop ]).
Notation EY := (fund_tm _ _ _ _ ey). Notation EE := (fund_tm _ _ _ _ ee).
Lemma TVE_two : TVE (Γ ,, A @ set ,, idMotTy A x @ prop) (Id.r2 EA EX (proj1 Hr) (ky EA (proj1 Hr) EY) (inst r e)).
Proof.
pose proof (yV2 EA (proj1 Hr) EY) as (V&_); pose proof (proj1 (TR_rc (cc (tyc EA G r (proj1 Hr))) G hid G hid _ _ _) (Hy _ _ _ (dom_LR EA _ _ (proj1 Hr)) V)) as T.
pose proof (TVE_arg Hr eA (ky EA (proj1 Hr) EY) T) as H1; refine (TVE_bnd VI (Id.E1 EA (proj1 Hr) (ky EA (proj1 Hr) EY)) H1 hid (ke EA EX (proj1 Hr) EY EE (inst r e)) (TVE_wf Hr) _).
apply TR_propI; [reflexivity|]; rewrite Rh_id; pose proof (inst_arg Hr eA (B := idMotTy A x) y (vof EA (proj1 Hr) EY)) as q; rewrite idMot_one in q.
exact (eq_ind_r (fun z => tm G prop z (inst r e)) (TVE_E Hr ee) q).
Qed.
Lemma sty_two : sty r s P[e .: y..].
Proof.
refine (sty_i _ (proj1 (proj1 Hr)) (J_LR EA EX EP (proj1 Hr) EY EE) _); pose proof (sty_e EP (Id.E2 EA EX (proj1 Hr) (ky EA (proj1 Hr) EY) (ke EA EX (proj1 Hr) EY EE (inst r e))) (HP _ _ TVE_two)) as T.
rewrite <- (inst_two (rc hid (cc (tyc EA G r (proj1 Hr)))) (vof EA (proj1 Hr) EY) (rc hid (cc (tyc (eI EA EX) G _ (Id.E1 EA (proj1 Hr) (ky EA (proj1 Hr) EY))))) tt hid hid eq_refl eq_refl); exact T.
Qed.
End At.
Lemma eMot : [ (Γ ,, A @ set) ⊢ idMotTy A x @ prop ]. Proof. pose proof (wf_T eP) as W; inversion W; assumption. Qed.
Lemma under2 : WT true (G ,, inst r A @ set ,, idMotTy (inst r A) (inst r x) @ prop) s (sb (ups (ups (sub r))) P).
Proof.
destruct (TVE_var EA Hr HA) as (D&w&v&_&->&H&K); set (r1 := bnd (tyc EA) (proj1 Hr) _ w (tRel 0) v) in *; pose proof (TVE_tl H) as Ht; pose proof (proj1 (proj1 H)) as Ho.
assert (H1 : sty (fun n => r1 (S n)) set A).
{ refine (sty_i _ (proj1 (proj1 Ht)) (LR_rst _ _ _ _ _ _ _ w (proj1 (proj1 Hr)) (VA _ _ (proj1 Hr))) _); change (fun n => r1 (S n)) with (rste w r); rewrite inst_rst.
  apply (proj2 (TY_rc (cc (tyc EA G r (proj1 Hr))) _ w _ hid _)); exact (TY_rst U_leaf uT (cc (tyc EA G r (proj1 Hr))) w (TVE_wf H) (sty_e EA (proj1 Hr) HA)). }
assert (H2 : stm (fun n => r1 (S n)) set x A).
{ destruct (tm_ok EX _ _ (proj1 Hr)) as [L (V&_)]; pose proof (LR_wf _ _ _ _ _ _ L) as Hc; refine (stm_i _ _ (proj1 (proj1 Ht)) (LR_rst _ _ _ _ _ _ _ w (proj1 (proj1 Hr)) L) (Vd_rst _ _ _ _ _ _ _ w (proj1 (proj1 Hr)) Hc V) _).
  change (fun n => r1 (S n)) with (rste w r); rewrite !inst_rst; apply (proj2 (TR_rc (pc0 (tmc EX G r (proj1 Hr))) _ w _ hid _ _ _)); exact (TR_rst U_leaf uT uT_rst (pc0 (tmc EX G r (proj1 Hr))) w (TVE_wf H) (stm_e EX (proj1 Hr) Hx)). }
pose proof (sty_id H (sh_T eA eA) (sty_ren shift Ho (proj1 Ht) eA H1) (sh_E eA ex) (stm_ren Ho Ht ex H2) (tmVar _ _ _ _ (ext_C eA) (in_here Γ A set)) (stm_var H (in_here Γ A set))) as HI.
pose proof (under H eMot HI eP HP) as W; rewrite K in W.
assert (e1 : sb (ups (sub r)) (idMotTy A x) = idMotTy (inst r A) (inst r x)) by (cbn; nr; rewrite !sb_shf; reflexivity); rewrite e1 in W.
assert (e2 : sb (ups (sub r1)) P = sb (ups (ups (sub r))) P) by (apply ext_term; intros [|n]; [reflexivity|]; exact (f_equal (rn shift) (K (tRel n)))); rewrite e2 in W; exact W.
Qed.
End Transport.
Section TransportSet.
Context {Γ : context} {A x P : term} (eA : [ Γ ⊢ A @ set ]) (ex : [ Γ ⊢ x : A @ set ]) (eP : [ (Γ ,, A @ set ,, idMotTy A x @ prop) ⊢ P @ set ]).
Context (HP : forall D (r' : env D), TVE (Γ ,, A @ set ,, idMotTy A x @ prop) r' -> sty r' set P).
Notation EA := (fund_ty _ _ _ eA). Notation EX := (fund_tm _ _ _ _ ex). Notation EP := (fund_ty _ _ _ eP).
Context {G : context} {r : env G} (Hr : TVE Γ r) (HA : sty r set A) (Hx : stm r set x A).
Context {h y e : term} (eh : [ Γ ⊢ h : P[(tRefl A x) .: x..] @ set ]) (Hh : stm r set h P[(tRefl A x) .: x..]) (ey : [ Γ ⊢ y : A @ set ]) (Hy : stm r set y A) (ee : [ Γ ⊢ e : tId A x y @ prop ]).
Notation EY := (fund_tm _ _ _ _ ey). Notation EE := (fund_tm _ _ _ _ ee). Notation EH := (fund_tm _ _ _ _ eh).
Notation P2 := (sb (ups (ups (sub r))) P).
Lemma instP2 u v : inst r P[u .: v..] = P2[(inst r u) .: (inst r v)..]. Proof. exact (sb_two (sub r) P u v). Qed.
Theorem stm_idElim : stm r set (tIdElim A x P h y e) P[e .: y..].
Proof.
pose proof (proj1 (proj1 Hr)) as Ho; pose proof (TVE_wf Hr) as HG; pose proof (J_LR EA EX EP (proj1 Hr) EY EE) as L; pose proof (J_V2 EA EX EP EY EE EH (proj1 Hr)) as (V&_).
refine (stm_i _ _ Ho L V _); clear V; pose proof (LR_wf _ _ _ _ _ _ L) as Hc; pose proof (under2 eA ex eP HP Hr HA Hx) as WP.
pose proof (stm_WE Hr ex HA Hx) as Wx; pose proof (stm_WE Hr ey HA Hy) as Wy; pose proof (sty_wt (proj1 Hr) eA HA) as WA; pose proof (tmRefl _ _ _ eA ex) as er.
destruct (tm_ty eh) as [eR]; pose proof (sty_two eA ex eP HP Hr ex Hx er) as HR; pose proof (sty_wt (proj1 Hr) eR HR) as WR; pose proof (stm_WE Hr eh HR Hh) as Wh.
pose proof (tmIdElim _ _ _ _ _ _ _ _ eA ex eP eh ey ee) as eE; destruct (tm_ty eE) as [eJ]; pose proof (sty_two eA ex eP HP Hr ey Hy ee) as HJ; pose proof (sty_wt (proj1 Hr) eJ HJ) as WJ.
rewrite instP2 in WR, Wh, WJ; pose proof (TVE_E Hr ee) as Te; pose proof (TVE_E Hr er) as Tr.
destruct (tm_CVS _ _ _ _ EX _ _ (proj1 Hr)) as [X1 _], (tm_CVS _ _ _ _ EY _ _ (proj1 Hr)) as [Y1 _]; unfold Jv; destruct (cv_dec _ _ _ _ _) as [K|K].
- pose proof (sound_tm Wx Wy (cv_N K)) as Exy; destruct (Jhr_V2 EA EX EP EY EE EH (proj1 Hr) K) as (V&_); destruct (tm_ok EH _ _ (proj1 Hr)) as [Lh (Vh&_)].
  pose proof (q_trans (vh_Q EA EX EP (proj1 Hr) EH) (J_Q EA EX EP (proj1 Hr) EY EE (cv_T EA EX (proj1 Hr) EY EE K))) as HQ.
  pose proof (proj1 (TR_eq U_leaf uT uT_eq _ _ HQ (Vd_rel _ _ _ _ _ _ _ _ _ _ Ho HQ Vh V)) (stm_e EH (proj1 Hr) Hh)) as T; rewrite instP2 in T |- *.
  assert (C : CT G set P2[(inst r (tRefl A x)) .: (inst r x)..] P2[(inst r e) .: (inst r y)..]).
  { split; [exact (cT_two (WT_ty WA) (WE_tm Wx) (cT_refl (WT_ty WP)) Exy Tr Te)|]; destruct (WT_ty WP) as [p]; exact (cv_two (ty_rsc p) (ty_rsc p) (cv_N (WT_cv WP)) K (WT_cv WR) (WT_cv WJ)). }
  destruct (idElim_red (WT_ty WA) Wx Wy (cv_N K) (WT_ty WP) (WE_tm Wh) Te) as [Er]; destruct (red_inst _ _ _ _ _ (rR r A x P h y e (conj X1 (conj Y1 K)))) as [R].
  exact (TR_red U_leaf uT uT_exp _ Hc (cv_cE Er) R (proj1 (proj2 V)) (TR_conv U_leaf uT _ C T)).
- assert (BG : bot G) by (destruct (bot_dec G) as [B|B]; [exact B|]; destruct (e_T EA EX (proj1 Hr) EY EE) as [B'|H]; [exact B'|destruct (K (escape _ _ _ (iWf EA (proj1 Hr)) H))]).
  refine (proj2 (TR_rr U_leaf uT uT_ne _ HG Hc (HJ _ _ L)) BG _ (fun _ => _) ltac:(discriminate)); rewrite instP2; refine (NE_i _ (WT_CT WJ)).
  refine (wId _ _ _ _ _ _ _ WA Wx Wy _ WP WR Wh Te WJ); intros N; apply K; exact (cv_tm (WE_tm Wx) (WE_tm Wy) N).
Qed.
End TransportSet.

(** * The theorem *)
(* the type of a term is strongly typed only up to conversion, which is enough: rules for conversions are not needed *)
Definition MT Γ s A : Prop := forall G (r : env G), TVE Γ r -> sty r s A.
Definition ME Γ s t A : Prop := exists A', cT Γ s A A' /\ MT Γ s A' /\ forall G (r : env G), TVE Γ r -> stm r s t A'.
Definition MC Γ : Prop := forall n A s, in_ctx Γ n A s -> MT Γ s A.
Lemma ME_i {Γ s t A} : [ Γ ⊢ t : A @ s ] -> MT Γ s A -> (forall G (r : env G), TVE Γ r -> stm r s t A) -> ME Γ s t A.
Proof. intros e H K; exists A; split; [exact (cT_refl (tm_ty e))|split; assumption]. Qed.
Lemma ME_p {Γ t A} : [ Γ ⊢ t : A @ prop ] -> MT Γ prop A -> ME Γ prop t A.
Proof. intros e H; exact (ME_i e H (fun G r Hr => stm_prop Hr e)). Qed.
Lemma ME_e {Γ s t A} : [ Γ ⊢ t : A @ s ] -> ME Γ s t A -> forall G (r : env G), TVE Γ r -> stm r s t A.
Proof.
intros e (A'&C&_&H) G r Hr; destruct (cT_sym C) as [((h1&h2)&h3)], C as [(_&C)]; exact (stm_conv Hr (tmConv _ _ _ _ _ e C) h1 h2 h3 (H _ _ Hr)).
Qed.
Lemma MT_shf {Γ s A s' B} : [ Γ ⊢ A @ s ] -> MT Γ s A -> MT (Γ ,, B @ s') s (rn shift A).
Proof. intros e H G r Hr; pose proof (TVE_tl Hr) as Ht; exact (sty_ren shift (proj1 (proj1 Hr)) (proj1 Ht) e (H _ _ Ht)). Qed.
Theorem typed_all : (forall Γ, [ ⊢ Γ ] -> MC Γ) * ((forall Γ s A, [ Γ ⊢ A @ s ] -> MT Γ s A) * ((forall Γ s t A, [ Γ ⊢ t : A @ s ] -> ME Γ s t A) *
  ((forall Γ s A B, [ Γ ⊢ A ≡ B @ s ] -> True) * (forall Γ s t u A, [ Γ ⊢ t ≡ u : A @ s ] -> True)))).
Proof.
apply (typing_r MC MT ME (fun _ _ _ _ => True) (fun _ _ _ _ _ => True)); try (intros; exact I).
- intros n A s H; inversion H.
- intros Γ A s hG HG hA HA n B s' Hn; inversion Hn as [|? ? ? ? ? Hm]; subst; [exact (MT_shf hA HA)|exact (MT_shf (in_ty hG Hm) (HG _ _ _ Hm))].
- intros Γ s hG _ G r Hr; exact (sty_sort Hr s).
- intros Γ hG _ G r Hr; exact (sty_nat Hr).
- intros Γ s hG _ G r Hr; exact (sty_empty Hr s).
- intros Γ A sA B sB hA HA hB HB G r Hr; exact (sty_prod Hr hA (HA _ _ Hr) hB HB).
- intros Γ A B hA HA hB HB G r Hr; exact (sty_sig Hr hA (HA _ _ Hr) hB HB).
- intros Γ A s hA HA G r Hr; exact (sty_univ Hr hA (ME_e hA HA _ _ Hr)).
- intros Γ n A s hG HG Hn; exact (ME_i (tmVar _ _ _ _ hG Hn) (HG _ _ _ Hn) (fun G r Hr => stm_var Hr Hn)).
- intros Γ hG _; exact (ME_i (tmProp _ hG) (fun G r Hr => sty_sort Hr set) (fun G r Hr => stm_Prop Hr hG)).
- intros Γ hG _; exact (ME_i (tmNat _ hG) (fun G r Hr => sty_sort Hr set) (fun G r Hr => stm_Nat Hr hG)).
- intros Γ A sA B hA HA hB HB; exact (ME_i (tmProdSet _ _ _ _ hA hB) (fun G r Hr => sty_sort Hr set) (fun G r Hr => stm_Prod Hr hA (ME_e hA HA _ _ Hr) hB (ME_e hB HB))).
- intros Γ A sA B hA HA hB HB; exact (ME_i (tmProdProp _ _ _ _ hA hB) (fun G r Hr => sty_sort Hr prop) (fun G r Hr => stm_ProdP Hr hA (HA _ _ Hr) hB (ME_e hB HB))).
- intros Γ A sA B sB t hA HA ht (B'&C&HB&Ht); exists (tProd A sA B'); pose proof (cT_prod (cT_refl (ex hA)) C) as CP; split; [exact CP|]; pose proof C as [((_&hB')&hC)].
  split; [exact (fun G r Hr => sty_prod Hr hA (HA _ _ Hr) hB' HB)|]; pose proof (tmConv _ _ _ _ _ ht hC) as ht'; intros G r Hr; destruct sB; [|exact (stm_prop Hr (tmLam _ _ _ _ _ _ hA ht'))].
  exact (stm_lam Hr hA (HA _ _ Hr) hB' HB ht' Ht).
- intros Γ f a A sA B sB hA HA hB HB hf Hf ha Ha; pose proof (tmApp _ _ _ _ _ _ _ hA hB hf ha) as e; refine (ME_i e (fun G r Hr => sty_sub Hr hA ha (ME_e ha Ha _ _ Hr) hB HB) _); intros G r Hr.
  destruct sB; [exact (stm_app Hr hA (HA _ _ Hr) hB HB hf (ME_e hf Hf _ _ Hr) ha (ME_e ha Ha _ _ Hr))|exact (stm_prop Hr e)].
- intros Γ hG _; exact (ME_i (tmZero _ hG) (fun G r Hr => sty_nat Hr) (fun G r Hr => stm_zero Hr)).
- intros Γ n hn Hn; exact (ME_i (tmSucc _ _ hn) (fun G r Hr => sty_nat Hr) (fun G r Hr => stm_succ Hr hn (ME_e hn Hn _ _ Hr))).
- intros Γ s P a b n hP HP ha Ha hb Hb hn Hn; pose proof (tmElim _ _ _ _ _ _ hP ha hb hn) as e; refine (ME_i e (fun G r Hr => sty_sub Hr (tyNat _ (wf_E hn)) hn (ME_e hn Hn _ _ Hr) hP HP) _); intros G r Hr.
  destruct s; [exact (stm_rec hP HP ha hb Hr (ME_e ha Ha _ _ Hr) (ME_e hb Hb _ _ Hr) hn (ME_e hn Hn _ _ Hr))|exact (stm_prop Hr e)].
- intros Γ s hG _; exact (ME_i (tmEmpty _ s hG) (fun G r Hr => sty_sort Hr s) (fun G r Hr => stm_Empty Hr hG s)).
- intros Γ s P e s' hP HP he He; pose proof (tmEmptyElim _ _ _ _ _ hP he) as h; refine (ME_i h (fun G r Hr => sty_sub Hr (tyEmpty _ s (wf_E he)) he (ME_e he He _ _ Hr) hP HP) _); intros G r Hr.
  destruct s'; [exact (stm_emp Hr hP HP he (ME_e he He _ _ Hr))|exact (stm_prop Hr h)].
- intros Γ A x y hA HA hx Hx hy Hy; exact (ME_i (tmId _ _ _ _ hA hx hy) (fun G r Hr => sty_sort Hr prop) (fun G r Hr => stm_Id Hr hA (HA _ _ Hr) hx (ME_e hx Hx _ _ Hr) hy (ME_e hy Hy _ _ Hr))).
- intros Γ A x hA HA hx Hx; exact (ME_p (tmRefl _ _ _ hA hx) (fun G r Hr => sty_id Hr hA (HA _ _ Hr) hx (ME_e hx Hx _ _ Hr) hx (ME_e hx Hx _ _ Hr))).
- intros Γ s A x P h y e hA HA hx Hx hP HP hh Hh hy Hy he He; pose proof (tmIdElim _ _ _ _ _ _ _ _ hA hx hP hh hy he) as E.
  refine (ME_i E (fun G r Hr => sty_two hA hx hP HP Hr hy (ME_e hy Hy _ _ Hr) he) _); intros G r Hr.
  destruct s; [exact (stm_idElim hA hx hP HP Hr (HA _ _ Hr) (ME_e hx Hx _ _ Hr) hh (ME_e hh Hh _ _ Hr) hy (ME_e hy Hy _ _ Hr) he)|exact (stm_prop Hr E)].
- intros Γ A B hA HA hB HB; exact (ME_i (tmSig _ _ _ hA hB) (fun G r Hr => sty_sort Hr set) (fun G r Hr => stm_Sig Hr hA (ME_e hA HA _ _ Hr) hB (ME_e hB HB))).
- intros Γ A B a b hA HA hB HB ha Ha hb Hb; exact (ME_i (tmPair _ _ _ _ _ hA hB ha hb) (fun G r Hr => sty_sig Hr hA (HA _ _ Hr) hB HB)
    (fun G r Hr => stm_pair Hr hA (HA _ _ Hr) hB HB ha (ME_e ha Ha _ _ Hr) hb (ME_e hb Hb _ _ Hr))).
- intros Γ A B p hA HA hB HB hp Hp; exact (ME_i (tmFst _ _ _ _ hA hB hp) HA (fun G r Hr => proj1 (stm_proj Hr hA (HA _ _ Hr) hB HB hp (ME_e hp Hp _ _ Hr)))).
- intros Γ A B p hA HA hB HB hp Hp; pose proof (tmFst _ _ _ _ hA hB hp) as hf.
  exact (ME_i (tmSnd _ _ _ _ hA hB hp) (fun G r Hr => sty_sub Hr hA hf (proj1 (stm_proj Hr hA (HA _ _ Hr) hB HB hp (ME_e hp Hp _ _ Hr))) hB HB) (fun G r Hr => proj2 (stm_proj Hr hA (HA _ _ Hr) hB HB hp (ME_e hp Hp _ _ Hr)))).
- intros Γ t A B s ht (A'&C&HA&Ht) hc _; exists A'; split; [exact (cT_trans (cT_sym (cv_cT hc)) C)|split; assumption].
Qed.

(** * The identity environment *)
Lemma typed_id Γ : [ ⊢ Γ ] -> exists (r : env Γ), TVE Γ r /\ forall n, n < length Γ -> et (r n) = tRel n.
Proof.
induction Γ as [|[A s] Γ IH]; intros H.
- exists (fun n => zE ε); split; [split; [split; [intros n; exact (zE_ok ε)|exact I]|split; [exact (ex H)|intros n A s Hn; inversion Hn]]|intros n Hn; destruct (PeanoNat.Nat.nlt_0_r _ Hn)].
- pose proof (ctx_hd H) as hA; destruct (IH (wf_T hA)) as (r&Hr&Hn); destruct (TVE_var (fund_ty _ _ _ hA) Hr (Datatypes.fst (Datatypes.snd typed_all) _ _ _ hA _ _ Hr)) as (D&w&v&_&e&H'&K).
  rewrite (inst_id _ _ r A (Datatypes.fst (Datatypes.snd typing_scoped) _ _ _ hA) Hn) in e; subst D; eexists; split; [exact H'|].
  intros [|n] Hl; [reflexivity|]; pose proof (K (tRel (S n))) as q; refine (eq_trans q _); cbn; unfold core.funcomp; cbn; change (sub r n) with (et (r n)); rewrite (Hn n) by (now apply PeanoNat.Nat.succ_lt_mono); reflexivity.
Qed.

(** * Well-typed terms are strongly typed *)
Theorem strong_ty {Γ s A} : [ Γ ⊢ A @ s ] -> WT true Γ s A.
Proof.
intros H; destruct (typed_id Γ (wf_T H)) as (r&Hr&Hn); pose proof (sty_wt (proj1 Hr) H (Datatypes.fst (Datatypes.snd typed_all) _ _ _ H _ _ Hr)) as K.
rewrite (inst_id _ _ r A (Datatypes.fst (Datatypes.snd typing_scoped) _ _ _ H) Hn) in K; exact K.
Qed.
Theorem strong_tm {Γ t A} : [ Γ ⊢ t : A @ set ] -> WE Γ A t.
Proof.
intros H; destruct (typed_id Γ (wf_E H)) as (r&Hr&Hn); destruct (tm_ty H) as [hA]; pose proof (Datatypes.fst (Datatypes.snd typed_all) _ _ _ hA _ _ Hr) as HA.
pose proof (stm_WE Hr H HA (ME_e H (Datatypes.fst (Datatypes.snd (Datatypes.snd typed_all)) _ _ _ _ H) _ _ Hr)) as K.
rewrite (inst_id _ _ r A (Datatypes.fst (Datatypes.snd typing_scoped) _ _ _ hA) Hn), (inst_id _ _ r t (Datatypes.fst (Datatypes.snd (Datatypes.snd typing_scoped)) _ _ _ _ H) Hn) in K; exact K.
Qed.

(** * Completeness: conversion is equality of normal forms *)
Theorem complete_ty Γ s A B : [ Γ ⊢ A @ s ] -> [ Γ ⊢ B @ s ] -> inhabited ([ Γ ⊢ A ≡ B @ s ]) <-> eqN A B.
Proof.
intros H K; split; [intros [E]; exact (conv_ty _ _ _ _ E)|]; intros N; destruct (sound_ty (strong_ty H) (strong_ty K) N) as [(_&E)]; exact (inhabits E).
Qed.
Theorem complete_tm Γ t u A : [ Γ ⊢ t : A @ set ] -> [ Γ ⊢ u : A @ set ] -> inhabited ([ Γ ⊢ t ≡ u : A @ set ]) <-> eqN t u.
Proof.
intros H K; split; [intros [E]; exact (conv_tm _ _ _ _ E)|]; intros N; destruct (sound_tm (strong_tm H) (strong_tm K) N) as [(_&E)]; exact (inhabits E).
Qed.
Lemma cv_Tcv {Γ s A B} : [ Γ ⊢ A ≡ B @ s ] -> Tcv Γ s A B.
Proof. intros E; destruct (cv_cT E) as [((H&K)&_)]; exact (conj (strong_ty H) (conj (strong_ty K) (conv_ty _ _ _ _ E))). Qed.
Theorem injectivity_prod {Γ s F sF B F' sF' B'} : [ Γ ⊢ tProd F sF B ≡ tProd F' sF' B' @ s ] -> sF = sF' /\ cT Γ sF F F' /\ cT (Γ ,, F @ sF) s B B'.
Proof. intros E; exact (prod_inj (cv_Tcv E)). Qed.
Theorem injectivity_sig {Γ F B F' B'} : [ Γ ⊢ tSig F B ≡ tSig F' B' @ set ] -> cT Γ set F F' /\ cT (Γ ,, F @ set) set B B'.
Proof. intros E; exact (sig_inj (cv_Tcv E)). Qed.
