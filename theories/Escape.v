(* Escape, neutrals, closure under expansion, and completeness in open worlds. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Export Values Codes.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, cv_ren, sc, bot, bot_dec).
Set Universe Polymorphism.
Set Primitive Projections.

Section Escape.
Context (L : leaf).
Notation code := (code L).
Notation X_ u H := (Eq_rst L _ _ _ _ _ _ _ _ u H).
Lemma Eq_sort {s G V} (c : code s G V) {s' G' V'} (c' : code s' G' V') D (w : D ⊑ G) (w' : D ⊑ G') : c ≈[w, w'] c' -> s = s'.
Proof. intros H; destruct c, c'; try contradiction; reflexivity. Qed.

Lemma Rh_nxt s G t : Rh (of_wk (Basics.nxt s G)) t = t⟨↑⟩.
Proof. unfold Rh; cbn; rewrite Basics.idl; apply Basics.R_nxt. Qed.
Lemma eta_app D s t t' : cv (D ,, tNat @ s) (tApp t⟨↑⟩ (tRel 0) s) (tApp t'⟨↑⟩ (tRel 0) s) -> cv D t t'.
Proof.
intros (S1&S2&[Q]); apply Basics.sc_app_l in S1, S2.
split; [exact (proj1 (rscoped_shift _ _ _) S1)|split; [exact (proj1 (rscoped_shift _ _ _) S2)|constructor; exact (eqNf_eta_tLambda _ _ _ Q)]].
Qed.
Lemma eta_pair D t t' : cv D (tFst t) (tFst t') -> cv D (tSnd t) (tSnd t') -> cv D t t'.
Proof. intros (S1&S2&[Q]) (_&_&[Q']); split; [exact S1|split; [exact S2|constructor; now apply eqNf_eta_tPair]]. Qed.
Theorem esc_neu {s G V} (c : code s G V) : forall s' G' V' (c' : code s' G' V') D (w : D ⊑ G) (w' : D ⊑ G'), c ≈[w, w'] c' ->
  (s = set -> forall t v t' v', E (rl L c _ _ c') D w w' t v t' v' -> cv D t t') /\
  (forall t t', bot D -> (s = set -> Basics.N0r D t t') -> E (rl L c _ _ c') D w w' t (dv L c D w) t' (dv L c' D w')).
Proof.
induction c as [G|G P|G|G|G l|G G0 w0 so Va a IHa K Vf f IHf|G G0 w0 Va a IHa K Vf f IHf]; intros s' G' V' c' D w w' He;
  destruct c' as [G'|G' P'|G'|G'|G' l'|G' G0' w0' so' Va' a' K' Vf' f'|G' G0' w0' Va' a' K' Vf' f']; try contradiction.
- split; [intros _ t v t' v'; apply Basics.N0_esc|intros t t' _ H; exact (H eq_refl)].
- split; [discriminate|]; destruct He as (H1&H2&_); intros t t' H _; exact (conj (p_bot _ H1 D hid H) (p_bot _ H2 D hid H)).
- split; [intros _ t v t' v' [_ H]; exact (nrel_esc _ _ _ _ H)|intros t t' _ H; exact (conj eq_refl (H eq_refl))].
- split; [intros _ t v t' v' [H _]; exact H|intros t t' _ H; split; [exact (Basics.N0_esc _ _ _ (H eq_refl))|split; [apply pbot_tv|split; [apply pbot_tv|apply eqp_refl]]]].
- split; [intros _ t v t' v'; apply L_esc|intros t t' _ H; apply L_ne, H; reflexivity].
- destruct He as (e&Ha&S&Hf); subst so'; split.
  + intros _ t g t' g' H; assert (V : so = set -> Basics.N0r (D ,, tNat @ so) (tRel 0) (tRel 0)) by (clear; intros ->; apply (Basics.N0_var _ (tNat⟨↑⟩)); constructor).
    set (u := of_wk (Basics.nxt so D)); apply (eta_app _ so).
    assert (H0 : E (rl L a _ _ a') _ (u ∘ w ∘ w0) (u ∘ w' ∘ w0') (tRel 0) (dv L a _ _) (tRel 0) (dv L a' _ _)).
    { apply (proj2 (IHa _ _ _ a' _ _ _ (X_ u Ha))); [apply Basics.bot_cons|exact V]. }
    destruct (Ks_get Ha S _ u _ _ _ _ H0 _ hid) as (k&ky&k'&k'y).
    destruct (Hf _ u _ _ _ _ H0 _ hid k ky k' k'y) as (M&_), (H _ u _ _ _ _ H0 _ hid k ky k' k'y) as (Q&_); cbv zeta in M, Q.
    apply (proj1 (IHf _ _ _ _ _ _ _ _ _ _ _ _ M) eq_refl) in Q; rewrite !Rh_id in Q; unfold u in Q; rewrite !Rh_nxt in Q; exact Q.
  + intros t t' B Ht X u b v b' v' Hb Y y k k1 k' k1'; destruct (Hf X u _ _ _ _ Hb Y y k k1 k' k1') as (K1&K2&K3&K4); cbv zeta in *.
    assert (BY : bot Y) by exact (act_ne _ _ (y ∘ u) B).
    assert (HT : Basics.N0r Y (Rh y (tApp (Rh u t) b so)) (Rh y (tApp (Rh u t') b' so))).
    { apply Basics.N0_ren, Basics.N0_app; [now apply Basics.N0_ren, Ht|]; intros e; exact (proj1 (IHa _ _ _ a' _ _ _ (X_ u Ha)) e _ _ _ _ Hb). }
    cbn [dv]; rewrite !rv_dv.
    split; [exact (proj2 (IHf _ _ _ _ _ _ _ _ _ _ _ _ K1) _ _ BY (fun _ => HT))|split; [exact (proj2 (IHf _ _ _ _ _ _ _ _ _ _ _ _ K2) _ _ BY (fun _ => HT))|split;
      [exact (proj2 (IHf _ _ _ _ _ _ _ _ _ _ _ _ K3) _ _ BY (fun _ => HT))|exact (proj2 (IHf _ _ _ _ _ _ _ _ _ _ _ _ K4) _ _ BY (fun _ => HT))]]].
- destruct He as (_&Ha&S&Hf); assert (Q := fun X (u : X ⊑ D) => X_ u Ha); split.
  + intros _ t g t' g' (A&B&B'&C).
    assert (H0 : E (rl L a _ _ a') D (w ∘ w0) (w' ∘ w0') (tFst t) (g1 g D hid) (tFst t') (g1 g' D hid)).
    { pose proof (proj2 (proj2 (proj2 (A D hid D hid)))) as M; cbv zeta in M; change (@hid D ∘ hid) with (@hid D) in M; rewrite !Rh_id in M; exact M. }
    assert (H1 : E (rl L a _ _ a') D (hid ∘ w ∘ w0) (hid ∘ w' ∘ w0') (tFst t) (g1 g D hid) (tFst (Rh (@hid D) t')) (g1 g' D hid)) by (rewrite Rh_id; exact H0).
    assert (H2 : E (rl L a _ _ a') D (hid ∘ w ∘ w0) (hid ∘ w' ∘ w0') (tFst (Rh (@hid D) t)) (g1 g D hid) (tFst t') (g1 g' D hid)) by (rewrite Rh_id; exact H0).
    destruct (Ks_get Ha S D hid _ _ _ _ H0 D hid) as (k&_&k'&_).
    assert (kh : K D (hid ∘ hid ∘ w ∘ w0) (Rh (@hid D) (tFst t)) (g1 g D (hid ∘ hid))) by (rewrite Rh_id; exact k).
    assert (kh' : K' D (hid ∘ hid ∘ w' ∘ w0') (Rh (@hid D) (tFst t')) (g1 g' D (hid ∘ hid))) by (rewrite Rh_id; exact k').
    pose proof (B D hid _ H1) as q; pose proof (B' D hid _ H2) as q'.
    assert (qh : gR g D (hid ∘ hid) (Rh (@hid D) (tFst t))) by (rewrite Rh_id; exact q). assert (qh' : gR g' D (hid ∘ hid) (Rh (@hid D) (tFst t'))) by (rewrite Rh_id; exact q').
    pose proof (proj1 (C D hid _ _ H1 H2 D hid k kh k' kh' q qh q' qh')) as M; cbv zeta in M.
    pose proof (proj1 (Hf D hid _ _ _ _ H0 D hid k (proj1 (proj2 (Ks_get Ha S D hid _ _ _ _ H0 D hid))) k' (proj2 (proj2 (proj2 (Ks_get Ha S D hid _ _ _ _ H0 D hid)))))) as F.
    apply (proj1 (IHf _ _ _ _ _ _ _ _ _ _ _ _ F) eq_refl) in M; change (@hid D ∘ hid) with (@hid D) in M; rewrite !Rh_id in M.
    exact (eta_pair _ _ _ (proj1 (IHa _ _ _ a' _ _ _ Ha) eq_refl _ _ _ _ H0) M).
  + intros t t' Bo Ht'; pose proof (Ht' eq_refl) as Ht; split; [|split; [|split]].
    * intros X u Y y; cbn [dv g1]; cbv zeta; rewrite !rv_dv; pose proof (proj2 (IHa _ _ _ a' _ _ _ (Q Y (y ∘ u))) _ _ (act_ne _ _ (y ∘ u) Bo) (fun _ => Basics.N0_fst _ _ _ (Basics.N0_ren _ _ (act (y ∘ u) Y wk_id) _ _ Ht))) as M; exact (conj M (conj M (conj M M))).
    * intros; exact I.
    * intros; exact I.
    * intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; cbn [dv g1 g2] in *; cbv zeta.
      pose proof (proj2 (IHa _ _ _ a' _ _ _ (Q X u)) _ _ (act_ne _ _ u Bo) (fun _ => Basics.N0_fst _ _ _ (Basics.N0_ren _ _ (act u X wk_id) _ _ Ht))) as M.
      pose proof (e_trans (Q X u) (q_sym (Q X u)) Hb (e_sym (Q X u) M)) as M1; pose proof (e_trans (q_l (Q X u)) (Q X u) M1 Hb') as M2.
      rewrite !rv_dv; pose proof (Hf X u _ _ _ _ M2 Y y k) as F; rewrite !rv_dv in F; destruct (F k1 k' k1') as (K1&K2&K3&K4).
      assert (HT : set = set -> Basics.N0r Y (tSnd (Rh (y ∘ u) t)) (tSnd (Rh (y ∘ u) t'))) by (intros _; apply Basics.N0_snd, Basics.N0_ren, Ht).
      pose proof (act_ne _ _ (y ∘ u) Bo) as BY.
      split; [exact (proj2 (IHf _ _ _ _ _ _ _ _ _ _ _ _ K1) _ _ BY HT)|split; [exact (proj2 (IHf _ _ _ _ _ _ _ _ _ _ _ _ K2) _ _ BY HT)|split;
        [exact (proj2 (IHf _ _ _ _ _ _ _ _ _ _ _ _ K3) _ _ BY HT)|exact (proj2 (IHf _ _ _ _ _ _ _ _ _ _ _ _ K4) _ _ BY HT)]]].
Qed.
Lemma escape {G V} (c : code set G V) {s' G' V'} (c' : code s' G' V') {D w w'} (H : c ≈[w, w'] c') {t v t' v'} : E (rl L c _ _ c') D w w' t v t' v' -> cv D t t'.
Proof. exact (proj1 (esc_neu c _ _ _ c' D w w' H) eq_refl t v t' v'). Qed.
Lemma escape' {s G V} (c : code s G V) {s' G' V'} (c' : code s' G' V') {D w w'} (H : c ≈[w, w'] c') {t v t' v'} : s = set -> E (rl L c _ _ c') D w w' t v t' v' -> cv D t t'.
Proof. intros e; exact (proj1 (esc_neu c _ _ _ c' D w w' H) e t v t' v'). Qed.
Lemma neutral {s G V} (c : code s G V) {s' G' V'} (c' : code s' G' V') {D w w'} (H : c ≈[w, w'] c') {t t'} :
  bot D -> (s = set -> Basics.N0r D t t') -> E (rl L c _ _ c') D w w' t (dv L c D w) t' (dv L c' D w').
Proof. exact (proj2 (esc_neu c _ _ _ c' D w w' H) t t'). Qed.

(** ** Expansion: relevant terms must be scoped *)
Theorem E_exp {s G V} (c : code s G V) : forall s' G' V' (c' : code s' G' V') D (w : D ⊑ G) (w' : D ⊑ G') t t1 v t' t1' v', c ≈[w, w'] c' ->
  (s = set -> sc D t /\ sc D t') -> [t ⤳* t1] -> [t' ⤳* t1'] -> E (rl L c _ _ c') D w w' t1 v t1' v' -> E (rl L c _ _ c') D w w' t v t' v'.
Proof.
induction c as [G|G P|G|G|G l|G G0 w0 so Va a IHa K Vf f IHf|G G0 w0 Va a IHa K Vf f IHf]; intros s' G' V' c' D w w' t t1 v t' t1' v' He Hs Hr Hr';
  destruct c' as [G'|G' P'|G'|G'|G' l'|G' G0' w0' so' Va' a' K' Vf' f'|G' G0' w0' Va' a' K' Vf' f']; try contradiction.
- destruct (Hs eq_refl); now apply Basics.N0_exp.
- intros H; exact H.
- destruct (Hs eq_refl); intros [e K]; split; [exact e|now apply (nrel_exp _ _ _ t1 _ t1')].
- destruct (Hs eq_refl); intros [M0 M]; split; [now apply (Basics.cv_exp _ t1 _ t1')|exact M].
- destruct (Hs eq_refl); now apply L_exp.
- destruct (Hs eq_refl) as [S1 S2]; destruct He as (e&Ha&S&Hf); subst so'; intros H X u b x b' x' Hb Y y k k1 k' k1'.
  destruct (Hf X u _ _ _ _ Hb Y y k k1 k' k1') as (K1&K2&K3&K4), (H X u _ _ _ _ Hb Y y k k1 k' k1') as (Q1&Q2&Q3&Q4); cbv zeta in *.
  pose proof (Rh_red _ _ y _ _ (redalg_app (s := so) (u := b) (Rh_red _ _ u _ _ Hr))) as R1; pose proof (Rh_red _ _ y _ _ (redalg_app (s := so) (u := b') (Rh_red _ _ u _ _ Hr'))) as R2.
  assert (SS : set = set -> sc Y (Rh y (tApp (Rh u t) b so)) /\ sc Y (Rh y (tApp (Rh u t') b' so))).
  { intros _; split; apply sc_Rh, Basics.sc_app; try (now apply sc_Rh); intros e; destruct (escape' _ _ (X_ u Ha) e Hb) as (T1&T2&_); assumption. }
  split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K1 SS R1 R2 Q1)|split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K2 SS R1 R2 Q2)|split;
    [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K3 SS R1 R2 Q3)|exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K4 SS R1 R2 Q4)]]].
- destruct (Hs eq_refl) as [S1 S2]; pose proof He as He0; destruct He as (_&Ha&S&Hf); assert (Q := fun X (u : X ⊑ D) => X_ u Ha); intros (A&B&B'&C).
  assert (R1 := fun X (u : X ⊑ D) => redalg_fst (Rh_red _ _ u _ _ Hr)); assert (R2 := fun X (u : X ⊑ D) => redalg_fst (Rh_red _ _ u _ _ Hr')).
  assert (T1 := fun X (u : X ⊑ D) => redalg_snd (Rh_red _ _ u _ _ Hr)); assert (T2 := fun X (u : X ⊑ D) => redalg_snd (Rh_red _ _ u _ _ Hr')).
  assert (SS : forall X (u : X ⊑ D), set = set -> sc X (tFst (Rh u t)) /\ sc X (tFst (Rh u t'))) by (intros X u _; split; [exact (sc_Rh _ _ u _ S1)|exact (sc_Rh _ _ u _ S2)]).
  assert (A0 : forall X (u : X ⊑ D), E (rl L a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') (tFst (Rh u t1)) (g1 v X u) (tFst (Rh u t1')) (g1 v' X u)) by (intros X u; exact (proj2 (proj2 (proj2 (A X u X hid))))).
  assert (SA : forall X (u : X ⊑ D), sc X (tFst (Rh u t1)) /\ sc X (tFst (Rh u t1'))) by (intros X u; destruct (escape _ _ (Q X u) (A0 X u)) as (T&T'&_); auto).
  assert (Z : forall X (u : X ⊑ D) b, E (rl L a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b (g1 v X u) (tFst (Rh u t')) (g1 v' X u) -> E (rl L a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b (g1 v X u) (tFst (Rh u t1')) (g1 v' X u)).
  { intros X u b Hb; pose proof (IHa _ _ _ a' _ _ _ _ _ _ _ _ _ (Q X u) (fun _ => conj (proj1 (SA X u)) (proj2 (SS X u eq_refl))) ltac:(reflexivity) (R2 X u) (A0 X u)) as M.
    exact (e_trans (q_l (Q X u)) (Q X u) (e_trans (Q X u) (q_sym (Q X u)) Hb (e_sym (Q X u) M)) (A0 X u)). }
  assert (Z' : forall X (u : X ⊑ D) b, E (rl L a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') (tFst (Rh u t)) (g1 v X u) b (g1 v' X u) -> E (rl L a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') (tFst (Rh u t1)) (g1 v X u) b (g1 v' X u)).
  { intros X u b Hb; pose proof (IHa _ _ _ a' _ _ _ _ _ _ _ _ _ (Q X u) (fun _ => conj (proj1 (SS X u eq_refl)) (proj2 (SA X u))) (R1 X u) ltac:(reflexivity) (A0 X u)) as M.
    exact (e_trans (q_l (Q X u)) (Q X u) (e_trans (Q X u) (q_sym (Q X u)) (A0 X u) (e_sym (Q X u) M)) Hb). }
  split; [|split; [|split]].
  + intros X u Y y; destruct (A X u Y y) as (A1&A2&A3&A4); pose proof (fun x x' => IHa _ _ _ a' _ _ _ _ _ x _ _ x' (Q Y (y ∘ u)) (SS Y (y ∘ u)) (R1 Y (y ∘ u)) (R2 Y (y ∘ u))) as M.
    exact (conj (M _ _ A1) (conj (M _ _ A2) (conj (M _ _ A3) (M _ _ A4)))).
  + intros X u b Hb; exact (B X u b (Z X u b Hb)).
  + intros X u b Hb; exact (B' X u b (Z' X u b Hb)).
  + intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; destruct (C X u b b' (Z X u b Hb) (Z' X u b' Hb') Y y k k1 k' k1' q q1 q' q1') as (C1&C2&C3&C4).
    pose proof (G_E4 L w0 a K f (laws L a) (fun D w b v k => laws L (f D w b v k)) D w _ _ w0' Va' a' K' Vf' f' w' He0 _ _ _ _ A X u b b' (Z X u b Hb) (Z' X u b' Hb') Y y k k1 k' k1') as (K1&K2&K3&K4); cbv zeta in *.
    assert (SY : set = set -> sc Y (tSnd (Rh (y ∘ u) t)) /\ sc Y (tSnd (Rh (y ∘ u) t'))) by exact (SS Y (y ∘ u)).
    split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K1 SY (T1 _ _) (T2 _ _) C1)|split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K2 SY (T1 _ _) (T2 _ _) C2)|split;
      [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K3 SY (T1 _ _) (T2 _ _) C3)|exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K4 SY (T1 _ _) (T2 _ _) C4)]]].
Qed.

(** ** Completeness: in open worlds, terms with the same normal form have related values *)
Theorem cpl {s G V} (c : code s G V) : forall s' G' V' (c' : code s' G' V') D (w : D ⊑ G) (w' : D ⊑ G') t v t' v', bot D -> c ≈[w, w'] c' ->
  E (rl L c _ _ c) D w w t v t v -> E (rl L c' _ _ c') D w' w' t' v' t' v' -> (s = set -> cv D t t') -> E (rl L c _ _ c') D w w' t v t' v'.
Proof.
induction c as [G|G P|G|G|G l|G G0 w0 so Va a IHa K Vf f IHf|G G0 w0 Va a IHa K Vf f IHf]; intros s' G' V' c' D w w' t v t' v' B He H H' Hc;
  pose proof (Eq_sort _ _ _ _ _ He) as es; destruct c' as [G'|G' P'|G'|G'|G' l'|G' G0' w0' so' Va' a' K' Vf' f'|G' G0' w0' Va' a' K' Vf' f']; try contradiction; clear es.
- destruct H as [n n1 _ _ H _ W _], H' as [n' n1' _ _ H' _ W' _]; exact (Basics.N0i _ _ _ n n' B (Hc eq_refl) H H' W W').
- exact (conj (proj1 H) (proj1 H')).
- destruct H as [_ H], H' as [_ H']; exact (nrel_cpl _ _ _ _ _ H H' (Hc eq_refl)).
- destruct H as (_&H&_), H' as (_&H'&_); split; [exact (Hc eq_refl)|split; [exact H|split; [exact H'|now apply eqp_bot]]].
- exact (L_cpl L _ _ _ _ _ B H H' (Hc eq_refl)).
- pose proof (q_l He) as (_&_&_&Hl); pose proof (q_r He) as (_&_&_&Hr); destruct He as (e&Ha&S&Hf); subst so'; intros X u b x b' x' Hb Y y k k1 k' k1'.
  pose proof (X_ u Ha) as Ha'; pose proof (e_l Ha' Hb) as Hbl; pose proof (e_r Ha' Hb) as Hbr; pose proof (act_ne _ _ (y ∘ u) B) as BY.
  destruct (Hf X u _ _ _ _ Hb Y y k k1 k' k1') as (K1&K2&K3&K4), (H X u _ _ _ _ Hbl Y y k k1 k k1) as (A1&_&_&A4), (H' X u _ _ _ _ Hbr Y y k' k1' k' k1') as (B1&_&_&B4).
  destruct (Hl X u _ _ _ _ Hbl Y y k k1 k k1) as (L1&_), (Hr X u _ _ _ _ Hbr Y y k' k1' k' k1') as (R1&_); cbv zeta in *.
  assert (Hc' : set = set -> cv Y (Rh y (tApp (Rh u t) b so)) (Rh y (tApp (Rh u t') b' so))).
  { intros _; apply (Basics.cv_app2 so); [now apply cv_Rh, cv_Rh, Hc|intros e; exact (cv_Rh _ _ y _ _ (escape' _ _ Ha' e Hb))|exact (escape _ _ L1 A1)|exact (escape _ _ R1 B1)]. }
  split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BY K1 A1 B1 Hc')|split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BY K2 A1 B4 Hc')|split;
    [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BY K3 A4 B1 Hc')|exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BY K4 A4 B4 Hc')]]].
- pose proof He as He0; pose proof (q_l He) as Hl0; pose proof (q_r He) as Hr0; destruct He as (_&Ha&S&_); destruct H as (A&N&_&C), H' as (A'&_&N'&C'); pose proof (Hc eq_refl) as Hc'; clear Hc.
  assert (Q := fun X (u : X ⊑ D) => X_ u Ha); assert (Ql := fun X (u : X ⊑ D) => q_l (Q X u)); assert (Qr := fun X (u : X ⊑ D) => q_r (Q X u)).
  assert (A0 : forall X (u : X ⊑ D), E (rl L a _ _ a) X (u ∘ w ∘ w0) (u ∘ w ∘ w0) (tFst (Rh u t)) (g1 v X u) (tFst (Rh u t)) (g1 v X u)) by (intros X u; exact (proj2 (proj2 (proj2 (A X u X hid))))).
  assert (A0' : forall X (u : X ⊑ D), E (rl L a' _ _ a') X (u ∘ w' ∘ w0') (u ∘ w' ∘ w0') (tFst (Rh u t')) (g1 v' X u) (tFst (Rh u t')) (g1 v' X u)) by (intros X u; exact (proj2 (proj2 (proj2 (A' X u X hid))))).
  assert (Cf : forall X (u : X ⊑ D), set = set -> cv X (tFst (Rh u t)) (tFst (Rh u t'))).
  { intros X u _; apply Basics.cv_fst2; [now apply cv_Rh|exact (escape _ _ (Ql X u) (A0 X u))|exact (escape _ _ (Qr X u) (A0' X u))]. }
  assert (A1 : G_fst L a a' (w ∘ w0) (w' ∘ w0') t (g1 v) t' (g1 v')).
  { intros X u Y y; destruct (A X u Y y) as (P1&_&_&P4), (A' X u Y y) as (P1'&_&_&P4'); cbv zeta in *; pose proof (act_ne _ _ (y ∘ u) B) as BY.
    pose proof (fun x x' H1 H2 => IHa _ _ _ a' Y _ _ _ x _ x' BY (Q Y (y ∘ u)) H1 H2 (Cf Y (y ∘ u))) as M.
    exact (conj (M _ _ P1 P1') (conj (M _ _ P1 P4') (conj (M _ _ P4 P1') (M _ _ P4 P4')))). }
  assert (AA : forall X (u : X ⊑ D), E (rl L a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') (tFst (Rh u t)) (g1 v X u) (tFst (Rh u t')) (g1 v' X u)) by (intros X u; exact (proj2 (proj2 (proj2 (A1 X u X hid))))).
  split; [exact A1|split; [|split]].
  + intros X u b Hb; exact (N X u b (e_trans (Q X u) (q_sym (Q X u)) Hb (e_sym (Q X u) (AA X u)))).
  + intros X u b Hb; exact (N' X u b (e_trans (q_sym (Q X u)) (Q X u) (e_sym (Q X u) (AA X u)) Hb)).
  + intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; pose proof (act_ne _ _ (y ∘ u) B) as BY.
    pose proof (e_trans (Q X u) (q_sym (Q X u)) Hb (e_sym (Q X u) (AA X u))) as M; pose proof (e_trans (q_sym (Q X u)) (Q X u) (e_sym (Q X u) (AA X u)) Hb') as M'.
    destruct (C X u b b M (e_sym (Ql X u) M) Y y k k1 k k1 q q1 q q1) as (C1&_&_&C4), (C' X u b' b' (e_sym (Qr X u) M') M' Y y k' k1' k' k1' q' q1' q' q1') as (C1'&_&_&C4').
    destruct (G_E4 L w0 a K f (laws L a) (fun D w b v k => laws L (f D w b v k)) D w _ _ w0' Va' a' K' Vf' f' w' He0 _ _ _ _ A1 X u b b' Hb Hb' Y y k k1 k' k1') as (K1&K2&K3&K4); cbv zeta in *.
    assert (Cs : set = set -> cv Y (tSnd (Rh (y ∘ u) t)) (tSnd (Rh (y ∘ u) t'))).
    { intros _; apply Basics.cv_snd2; [now apply cv_Rh|exact (escape _ _ (q_l K1) C1)|exact (escape _ _ (q_r K1) C1')]. }
    split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BY K1 C1 C1' Cs)|split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BY K2 C1 C4' Cs)|split;
      [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BY K3 C4 C1' Cs)|exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BY K4 C4 C4' Cs)]]].
Qed.
End Escape.
