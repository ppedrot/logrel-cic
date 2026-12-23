(* Irrelevance: the code of a type is unique up to equivalence, and so is the value of a term. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Import LR Subst.

(** * Irrelevance *)
Lemma PiP_eq G G0 (w0 : G ⊑ G0) so Va (a : bcode so G0 Va) (Ka : KT Va) (p : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), prp D)
  G0' (w0' : G ⊑ G0') Va' (a' : bcode so G0' Va') (Ka' : KT Va') (p' : forall D (w : D ⊑ G0') b (v : Va' D w) (k : Ka' D w b v), prp D) :
  Q (rc w0 a) (rc w0' a') -> Kok w0 a Ka -> Kok w0' a' Ka' ->
  (forall X (u : X ⊑ G) b v b' v', T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k', Q (cS U_leaf X (p X (u ∘ w0) b v k)) (cS U_leaf X (p' X (u ∘ w0') b' v' k'))) ->
  eqp (PiP w0 p) (PiP w0' p').
Proof.
intros Ha Hk Hk' H; pose proof (Q_e a a' Ha) as Ha'.
intros D w; split; intros HP X u b v k.
- pose proof (Q_i a a' (Eq_rst _ _ _ _ _ _ _ _ _ (u ∘ w) Ha')) as Hu; destruct (e_from Hu (proj2 (proj1 (Hk' X (u ∘ w) b v) k))) as [v1 Hv].
  pose proof (proj2 (Hk X (u ∘ w) b v1) (conj (q_l Hu) (e_l Hu Hv))) as k1; exact (proj1 (proj2 (proj2 (H X (u ∘ w) b v1 b v Hv k1 k)) X hid) (HP X u b v1 k1)).
- pose proof (Q_i a a' (Eq_rst _ _ _ _ _ _ _ _ _ (u ∘ w) Ha')) as Hu; destruct (e_to Hu (proj2 (proj1 (Hk X (u ∘ w) b v) k))) as [v1 Hv].
  pose proof (proj2 (Hk' X (u ∘ w) b v1) (conj (q_r Hu) (e_r Hu Hv))) as k1; exact (proj2 (proj2 (proj2 (H X (u ∘ w) b v b v1 Hv k k1)) X hid) (HP X u b v1 k1)).
Qed.
Theorem irr :
  (forall so G r A V (c : bcode so G V), LR so G r A V c -> forall V' (c' : bcode so G V'), okenv r -> LR so G r A V' c' -> Q c c') /\
  (forall G r t V (c : bcode set G V) v, NE G r t V c v -> forall V' (c' : bcode set G V') v', okenv r -> NE G r t V' c' v' -> EQ (inst r t) c v c' v') /\
  (forall G r t s V (c : bcode s G V) v, VAL G r t V c v -> forall s' V' (c' : bcode s' G V') v', okenv r -> Q c c' ->
     T c c (inst r t) v (inst r t) v -> T c' c' (inst r t) v' (inst r t) v' -> VAL G r t V' c' v' -> EQ (inst r t) c v c' v').
Proof.
apply LR_mut.
- intros so G r A o A' V c Hred _ _ IH V' c' Hr Hj.
  destruct (LR_inv Hj) as [(o'&A''&Hred'&_&Hj')|Hj'].
  + destruct (red_det _ _ _ _ _ Hred _ _ Hred') as [<- <-]; exact (IH _ _ (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) Hj').
  + exfalso; destruct A; try (now inversion Hred); destruct so; first [destruct Hj' as (C&HN&_); exact (NE_nored _ _ _ _ _ _ HN _ _ Hred)|destruct Hj' as (l&S&HN&_); exact (NE_nored _ _ _ _ _ _ HN _ _ Hred)].
- intros G r V c H V' c' _ Hj; destruct (LR_inv Hj) as [(o'&A''&Hred'&_)|[e Hj']]; [inversion Hred'|exact (q_trans (q_sym H) Hj')].
- intros G r V c H V' c' _ Hj; destruct (LR_inv Hj) as [(o'&A''&Hred'&_)|[e Hj']]; [inversion Hred'|exact (q_trans (q_sym H) Hj')].
- intros G r V c H V' c' _ Hj; destruct (LR_inv Hj) as [(o'&A''&Hred'&_)|[e Hj']]; [inversion Hred'|exact (q_trans (q_sym H) Hj')].
- intros s G r V c H V' c' _ Hj; destruct (LR_inv Hj) as [(o'&A''&Hred'&_)|[e Hj']]; [inversion Hred'|exact (q_trans (q_sym H) Hj')].
- intros G r F so B G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs He V' c' Hr Hj.
  destruct (LR_inv Hj) as [(o'&A''&Hred'&_)|(G0'&w0'&Va'&a'&Ka'&Vf'&f'&HF'&HB'&Hs'&He')]; [inversion Hred'|].
  pose proof (IHF _ _ Hr HF') as Ha; pose proof (Q_e a a' Ha) as Ha'.
  assert (HBB : forall X (u : X ⊑ G) b v b' v', T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k', Q (f X (u ∘ w0) b v k) (f' X (u ∘ w0') b' v' k')).
  { intros X u b v b' v' Hb k k'.
    assert (Hee : eqE (Ent b (rc (u ∘ w0) a) v) (Ent b' (rc (u ∘ w0') a') v')) by (split; [exact (Q_i a a' (Eq_rst _ _ _ _ _ _ _ _ _ u Ha'))|exact Hb]).
    refine (IHB X u b v k (eqE_l _ _ _ Hee) _ _ _ _); [apply sim_cons; [exact (eqE_l _ _ _ Hee)|now apply sim_rst]|].
    refine (LR_sim _ _ _ _ _ _ _ _ (HB' X u b' v' k' (eqE_r _ _ _ Hee))); apply sim_cons; [now apply eqE_sym|now apply sim_rst]. }
  refine (q_trans (q_sym He) (q_trans _ He')).
  apply pi_Q_intro; [exact Ha|exact (pi_K _ _ _ _ Hs)|exact (pi_K _ _ _ _ Hs')|exact (pi_fnat _ _ _ _ Hs)|exact (pi_fnat _ _ _ _ Hs')|exact HBB].
- intros G r F so B G0 w0 Va a Ka p V c HF IHF HB IHB Hs He V' c' Hr Hj.
  destruct (LR_inv Hj) as [(o'&A''&Hred'&_)|(G0'&w0'&Va'&a'&Ka'&p'&HF'&HB'&Hs'&He')]; [inversion Hred'|].
  pose proof (IHF _ _ Hr HF') as Ha; pose proof (Q_e a a' Ha) as Ha'.
  assert (HBB : forall X (u : X ⊑ G) b v b' v', T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k', Q (cS U_leaf X (p X (u ∘ w0) b v k)) (cS U_leaf X (p' X (u ∘ w0') b' v' k'))).
  { intros X u b v b' v' Hb k k'.
    assert (Hee : eqE (Ent b (rc (u ∘ w0) a) v) (Ent b' (rc (u ∘ w0') a') v')) by (split; [exact (Q_i a a' (Eq_rst _ _ _ _ _ _ _ _ _ u Ha'))|exact Hb]).
    refine (IHB X u b v k (eqE_l _ _ _ Hee) _ _ _ _); [apply sim_cons; [exact (eqE_l _ _ _ Hee)|now apply sim_rst]|].
    refine (LR_sim _ _ _ _ _ _ _ _ (HB' X u b' v' k' (eqE_r _ _ _ Hee))); apply sim_cons; [now apply eqE_sym|now apply sim_rst]. }
  refine (q_trans (q_sym He) (q_trans (c2 := cPP G w0' p') _ He')).
  apply cS_Q; [apply (wfS _ (PiP w0 p)), (q_l (c1 := cPP G w0 p) He)|apply (wfS _ (PiP w0' p')), (q_l (c1 := cPP G w0' p') He')|exact (PiP_eq _ _ w0 so _ a Ka p _ w0' _ a' Ka' p' Ha Hs Hs' HBB)].
- intros G r F B G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs He V' c' Hr Hj.
  destruct (LR_inv Hj) as [(o'&A''&Hred'&_)|(_&G0'&w0'&Va'&a'&Ka'&Vf'&f'&HF'&HB'&Hs'&He')]; [inversion Hred'|].
  pose proof (IHF _ _ Hr HF') as Ha; pose proof (Q_e a a' Ha) as Ha'.
  assert (HBB : forall X (u : X ⊑ G) b v b' v', T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k', Q (f X (u ∘ w0) b v k) (f' X (u ∘ w0') b' v' k')).
  { intros X u b v b' v' Hb k k'.
    assert (Hee : eqE (Ent b (rc (u ∘ w0) a) v) (Ent b' (rc (u ∘ w0') a') v')) by (split; [exact (Q_i a a' (Eq_rst _ _ _ _ _ _ _ _ _ u Ha'))|exact Hb]).
    refine (IHB X u b v k (eqE_l _ _ _ Hee) _ _ _ _); [apply sim_cons; [exact (eqE_l _ _ _ Hee)|now apply sim_rst]|].
    refine (LR_sim _ _ _ _ _ _ _ _ (HB' X u b' v' k' (eqE_r _ _ _ Hee))); apply sim_cons; [now apply eqE_sym|now apply sim_rst]. }
  refine (q_trans (q_sym He) (q_trans (c2 := cSg G G0' w0' a' f') _ He')).
  exact (pi_Q_intro w0 set a f w0' a' f' Ha (pi_K _ _ _ _ (sg_P Hs)) (pi_K _ _ _ _ (sg_P Hs')) (pi_fnat _ _ _ _ (sg_P Hs)) (pi_fnat _ _ _ _ (sg_P Hs')) HBB).
- intros G r A x y V a v v' V' c HA IHA _ IHx Hx _ IHy Hy He V1 c1 Hr Hj.
  destruct (LR_inv Hj) as [(o'&A''&Hred'&_)|(_&V0&a'&v1&v1'&HA'&HVx'&Hx'&HVy'&Hy'&He')]; [inversion Hred'|].
  pose proof (IHA _ _ Hr HA') as Ha.
  pose proof (IHx _ _ _ _ Hr Ha (proj1 Hx) (proj1 Hx') HVx') as [_ Ex]; pose proof (IHy _ _ _ _ Hr Ha (proj1 Hy) (proj1 Hy') HVy') as [_ Ey].
  refine (q_trans (q_sym He) (q_trans (c2 := cId a' (inst r x) v1 (inst r y) v1') _ He')).
  exact (id_Q _ _ _ _ _ _ _ _ _ _ _ _ _ (LR_wf _ _ _ _ _ _ HA) (LR_wf _ _ _ _ _ _ HA') Ha Ex Ey).
- intros G r A C V c HN IH H V' c' Hr Hj.
  destruct (LR_ne_inv _ _ _ _ _ _ _ _ _ HN Hj) as (C'&HN'&H'); destruct (IH _ _ _ Hr HN') as [_ (_&E1&E2&E3)].
  exact (q_trans (q_sym H) (q_trans (cS_Q _ _ _ E1 E2 E3) H')).
- intros G r A l S V c HN IH H V' c' Hr Hj.
  destruct (LR_ne_inv _ _ _ _ _ _ _ _ _ HN Hj) as (l'&S'&HN'&H'); destruct (IH _ _ _ Hr HN') as [_ (_&K&_)].
  refine (q_trans (q_sym H) (q_trans (c2 := El (Uc S')) _ H')); apply El_iff; exact K.
- intros G r n V c v Hv V' c' v' Hr HN; apply NE_inv in HN; exact (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ Hv) HN).
- intros G r n u so G0 w0 Va a Ka Vf f g v k V c v1 Hn IHn _ IHu Hu Hv V' c' v' Hr HN; apply NE_inv in HN.
  destruct HN as (G0'&w0'&Va'&a'&Ka'&Vf'&f'&g'&v0&k0&Hn0&Hu0&Hok0&Hv0).
  destruct (IHn _ _ _ Hr Hn0) as [K1 K2]; pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ K1) G hid) as Ha.
  destruct (IHu _ _ _ _ Hr Ha (proj1 Hu) (proj1 Hok0) Hu0) as [_ Eu].
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ Hv) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ Hv0)).
  exact (conj (app_Q _ _ _ _ _ _ _ _ _ _ _ _ K1 Eu _ _) (app_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K2 Eu _ _)).
- intros s G r P a b n V0 c0 V c v Hn HL IH Hc He V' c' v' Hr HN; apply NE_inv in HN; destruct HN as (V1&c1&_&HL1&He1); pose proof (IH _ _ Hr HL1) as Hi.
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ He) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ He1)); split; [exact Hi|].
  pose proof (Basics.N0_elim _ _ _ _ _ _ _ _ _ _ (proj2 (proj1 Hn)) (CVS_i _ _ _ Hr Hc)) as N; exact (neutral _ _ _ Hi (Basics.N0_bot _ _ _ N) (fun _ => N)).
- intros s G r P n V0 c0 V c v Hn HL IH Hc He V' c' v' Hr HN; apply NE_inv in HN; destruct HN as (V1&c1&_&HL1&He1); pose proof (IH _ _ Hr HL1) as Hi.
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ He) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ He1)); split; [exact Hi|].
  pose proof (N0_empty _ _ _ _ _ _ (proj1 Hn) (CVS_i _ _ _ Hr Hc)) as N; exact (neutral _ _ _ Hi (Basics.N0_bot _ _ _ N) (fun _ => N)).
- intros G r A x P hr y n V0 c0 V c v B (Hx&Hy&Hn) HL IH Hc He V' c' v' Hr HN; apply NE_inv in HN; destruct HN as (V1&c1&_&_&HL1&He1); pose proof (IH _ _ Hr HL1) as Hi.
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ He) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ He1)); split; [exact Hi|].
  pose proof (N0_id _ _ _ _ _ _ _ _ _ _ _ _ _ B (CVS_i _ _ _ Hr Hx) (CVS_i _ _ _ Hr Hy) Hn (CVS_i _ _ _ Hr Hx) (CVS_i _ _ _ Hr Hy) Hn (CVS_i _ _ _ Hr Hc)) as N; exact (neutral _ _ _ Hi (Basics.N0_bot _ _ _ N) (fun _ => N)).
- intros G r n G0 w0 Va a Ka Vf f g V c v Hn IHn Hv V' c' v' Hr HN; apply NE_inv in HN.
  destruct HN as (G0'&w0'&Va'&a'&Ka'&Vf'&f'&g'&Hn0&Hv0); destruct (IHn _ _ _ Hr Hn0) as [K1 K2].
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ Hv) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ Hv0)).
  exact (conj (proj2 (pi_dom _ _ _ _ _ _ _ _ (sg_P K1)) G hid) (sg_A _ _ _ _ _ _ K2)).
- intros G r n G0 w0 Va a Ka Vf f g k q V c v Hn IHn Hv V' c' v' Hr HN; apply NE_inv in HN.
  destruct HN as (G0'&w0'&Va'&a'&Ka'&Vf'&f'&g'&k0&q0&Hn0&Hv0).
  destruct (IHn _ _ _ Hr Hn0) as [K1 K2]; pose proof (sg_A _ _ _ _ _ _ K2) as HA.
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ Hv) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ Hv0)).
  exact (sg_B _ _ _ _ _ _ K1 K2 HA HA k q k0 q0).
- intros G r u P v s' V' c' v' _ HQ H1 H2 _; split; [exact HQ|]; destruct c'; try contradiction; exact (conj (proj1 H1) (proj1 H2)).
- intros G r u v s' V' c' v' _ HQ H1 H2 _; split; [exact HQ|]; destruct c'; try contradiction; exact H1.
- intros G r u v s' V' c' v' _ HQ H1 H2 _; split; [exact HQ|]; destruct c'; try contradiction; split; [exact (nrel_uniq _ _ _ _ _ _ (proj2 H1) (proj2 H2))|exact (proj2 H1)].
- intros G r u C _ IH s' V' c' v' Hr HQ H1 H2 H; split; [exact HQ|]; destruct c'; try contradiction; clear HQ.
  destruct (IH _ _ Hr (VAL_inv H)) as (K1&K2&K3); destruct H1 as (E0&E1&_), H2 as (_&E2&_); exact (conj E0 (conj E1 (conj E2 K3))).
- intros G r u l S _ IH s' V' c' v' Hr HQ H1 H2 H; split; [exact HQ|]; destruct c'; try contradiction.
  destruct H1 as (E1&_&T1&_), H2 as (_&_&T2&_); refine (conj E1 (conj _ (conj T1 T2))); apply El_iff; exact (IH _ _ Hr (VAL_inv H)).
- intros G r u G0 w0 so Va a Ka Vf f g _ IH s' V' c' g' Hr HQ H1 H2 H; split; [exact HQ|]; destruct c' as [| | | | |G G0' w0' so' Va' a' Ka' Vf' f'|]; try contradiction.
  destruct (pi_dom _ _ _ _ _ _ _ _ HQ) as [e Ha]; subst so'; pose proof (VAL_inv H) as K; cbn [VALi] in K.
  apply pi_T_intro; [exact HQ|exact H1|exact H2|]; intros X y b v b' v' Hb k k'.
  pose proof (e_l (Ha X y) Hb) as Hl; destruct (e_to (Ha X y) Hl) as [v1 Hv].
  assert (He : eqE (Ent b (rc (y ∘ w0) a) v) (Ent b (rc (y ∘ w0') a') v1)) by exact (conj (Ha X y) Hv).
  pose proof (eqE_l _ _ _ He) as Ol; pose proof (eqE_r _ _ _ He) as Or.
  pose proof (proj2 (pi_K _ _ _ _ (q_r HQ) X y _ _) Or) as k1.
  pose proof (pi_Q _ _ _ _ _ _ _ _ X y _ _ _ _ HQ Hv k k1) as Qf.
  pose proof (pi_T _ _ _ _ _ _ _ _ _ _ _ _ X y _ _ _ _ H1 (proj2 Ol) k k) as T1; pose proof (pi_T _ _ _ _ _ _ _ _ _ _ _ _ X y _ _ _ _ H2 (proj2 Or) k1 k1) as T2.
  assert (V2 : VAL X (cons (Ent b (rc (y ∘ w0) a) v) (rste y r)) (tApp (shf u) (tRel 0) so) _ (f' X (y ∘ w0') b v1 k1) (g' X y b v1 k1)).
  { refine (VAL_sim _ _ _ _ _ _ _ _ _ _ _ _ (K X y b v1 k1 Or)); [apply sim_cons; [now apply eqE_sym|now apply sim_rst]|].
    rewrite inst_eta; exact (conj (q_r Qf) T2). }
  assert (E1 : EQ (tApp (Rh y (inst r u)) b so) (f X (y ∘ w0) b v k) (g X y b v k) (f' X (y ∘ w0') b v1 k1) (g' X y b v1 k1)).
  { pose proof (IH X y b v k Ol _ _ _ (g' X y b v1 k1) (sim_cons _ _ _ _ _ Ol (sim_rst _ _ y _ _ Hr)) Qf) as L; rewrite inst_eta in L; cbn [et ev] in L; exact (L T1 T2 V2). }
  assert (Hb2 : T (rc (y ∘ w0') a') (rc (y ∘ w0') a') b v1 b' v') by exact (e_trans (q_sym (Ha X y)) (Ha X y) (e_sym (Ha X y) Hv) Hb).
  exact (e_trans Qf (pi_Q _ _ _ _ _ _ _ _ X y _ _ _ _ (q_r HQ) Hb2 k1 k') (proj2 E1) (pi_T _ _ _ _ _ _ _ _ _ _ _ _ X y _ _ _ _ H2 Hb2 k1 k')).
- intros G r u G0 w0 Va a Ka Vf f g Hs _ _ IH1 _ IH2 s' V' c' g' Hr HQ H1 H2 H; split; [exact HQ|]; destruct c' as [| | | | | |G G0' w0' Va' a' Ka' Vf' f']; try contradiction.
  destruct (VAL_inv H) as [L1 L2].
  pose proof (sg_A _ _ _ _ _ _ H1) as A1; pose proof (sg_A _ _ _ _ _ _ H2) as A2.
  pose proof (proj2 (IH1 _ _ _ _ Hr (proj2 (pi_dom _ _ _ _ _ _ _ _ (sg_P HQ)) G hid) A1 A2 L1)) as M0.
  apply sg_T_intro; [exact HQ|exact H1|exact H2|exact M0|]; intros k q k' q'.
  exact (proj2 (IH2 k q _ _ _ _ Hr (app_Q _ _ _ _ _ _ _ _ _ _ _ _ (sg_P HQ) M0 k k') (proj2 (sg_B _ _ _ _ _ _ Hs H1 A1 A1 k q k q))
    (proj2 (sg_B _ _ _ _ _ _ (q_r HQ) H2 A2 A2 k' q' k' q')) (L2 k' q'))).
Qed.
(** two related environments give equivalent codes *)
Theorem irr_sim so G (r r' : env G) A V (c : bcode so G V) V' (c' : bcode so G V') : sim r r' -> LR so G r A V c -> LR so G r' A V' c' -> Q c c'.
Proof. intros H HA HA'; exact (proj1 irr _ _ _ _ _ _ (LR_sim _ _ _ _ _ _ _ H HA) _ _ (sim_r _ _ _ H) HA'). Qed.

(** the side condition [wf] of [lrPi] is derivable *)
Theorem lrPi_free G (r : env G) F so B G0 (w0 : G ⊑ G0) Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) :
  okenv r -> Kok w0 a Ka -> LR so G r F _ (rc w0 a) ->
  (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR set D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) ->
  wf (cPi G G0 w0 so a f) /\ LR set G r (tProd F so B) _ (cPi G G0 w0 so a f).
Proof.
intros Hr Hk HF HB; pose proof (LR_wf _ _ _ _ _ _ HF) as Ha; pose proof (Q_e a a Ha) as Ha'.
assert (Hf : fnat w0 so a f).
{ intros X u b v Hb Y y k k1; pose proof (T_e a a (proj2 Hb)) as Hb1; pose proof (Q_e a a (proj1 Hb)) as Hq.
  assert (Hb2 : okE (Ent (Rh y b) (rc (y ∘ u ∘ w0) a) (rv U_leaf a X (u ∘ w0) Y y v))).
  { split; [exact (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ y Hq))|exact (T_i a a (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ Hq Hb1))]. }
  apply (Q_e (f X (u ∘ w0) b v k) (f Y (y ∘ u ∘ w0) (Rh y b) (rv U_leaf a X (u ∘ w0) Y y v) k1) (w := y) (w' := hid)).
  refine (q_trans _ (q_sym (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HB Y (y ∘ u) _ _ k1 Hb2))))).
  pose proof (sim_cons _ _ _ _ _ Hb (sim_rst _ _ u _ _ Hr)) as Ho; pose proof (sim_rst _ _ y _ _ Ho) as Hoy.
  pose proof (proj1 renaming _ _ _ _ _ _ (HB X u b v k Hb) _ y id _ _ _ Ho Hoy Hoy (Q_rst _ _ _ _ _ _ y (LR_wf _ _ _ _ _ _ (HB X u b v k Hb)))) as H1.
  rewrite rinstId'_term in H1; refine (irr_sim _ _ _ _ _ _ _ _ _ _ H1 (HB Y (y ∘ u) _ _ k1 Hb2)).
  intros [|n]; [|exact (rstE_comp _ _ _ y u _ (Hr n))]; split; [exact (Q_rcc _ _ a _ (u ∘ w0) _ y (proj1 Hb))|].
  cbn [cons rste rstE et ec ev eV].
  apply (eq_ind _ (fun z : Va Y (y ∘ u ∘ w0) => T (rc y (rc (u ∘ w0) a)) (rc (y ∘ u ∘ w0) a) (Rh y b) (res (rc (u ∘ w0) a) y v) (Rh y b) z)) with (2 := rv_rc _ _ a _ (u ∘ w0) _ hid _ y v).
  exact (proj2 (EQ_rcc _ _ a _ (u ∘ w0) _ y b v (proj1 Hb) (proj2 Hb))). }
assert (Hs : wf (cPi G G0 w0 so a f)).
{ apply pi_Q_intro; [exact Ha|exact Hk|exact Hk|exact Hf|exact Hf|]; intros X u b v b' v' Hb k k'.
  assert (Hee : eqE (Ent b (rc (u ∘ w0) a) v) (Ent b' (rc (u ∘ w0) a) v')) by (split; [exact (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ u Ha'))|exact Hb]).
  refine (irr_sim _ _ _ _ _ _ _ _ _ _ (HB X u b v k (eqE_l _ _ _ Hee)) (HB X u b' v' k' (eqE_r _ _ _ Hee))); apply sim_cons; [exact Hee|now apply sim_rst]. }
split; [exact Hs|]; apply (lrPi G r F so B G0 w0 _ a _ _ f); [exact HF|exact HB|exact Hs|]; exact Hs.
Qed.
Theorem lrPiP_free G (r : env G) F so B G0 (w0 : G ⊑ G0) Va (a : bcode so G0 Va) (Ka : KT Va) (p : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), prp D) :
  okenv r -> Kok w0 a Ka -> LR so G r F _ (rc w0 a) ->
  (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR prop D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (cS U_leaf D (p D (w ∘ w0) b v k))) ->
  wf (cPP G w0 p) /\ LR prop G r (tProd F so B) _ (cPP G w0 p).
Proof.
intros Hr Hk HF HB; assert (Hs : wf (cPP G w0 p)).
{ apply wfS, PiP_tv; intros D w b v k; apply (proj1 (wfS _ _)); exact (LR_wf _ _ _ _ _ _ (HB D w b v k (proj1 (Hk D w b v) k))). }
split; [exact Hs|exact (lrPiP G r F so B G0 w0 _ a _ p _ _ HF HB Hk Hs)].
Qed.
(** the same for pairs, whose codes are well-formed as those of products are *)
Theorem lrSig_free G (r : env G) A B G0 (w0 : G ⊑ G0) Va (a : bcode set G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) :
  okenv r -> Kok w0 a Ka -> LR set G r A _ (rc w0 a) ->
  (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR set D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) ->
  wf (cSg G G0 w0 a f) /\ LR set G r (tSig A B) _ (cSg G G0 w0 a f).
Proof.
intros Hr Hk HA HB; destruct (lrPi_free G r A set B G0 w0 Va a Ka Vf f Hr Hk HA HB) as [[_ H] _].
assert (Hs : wf (cSg G G0 w0 a f)) by exact (conj eq_refl H); split; [exact Hs|].
exact (lrSig G r A B G0 w0 _ a _ _ f _ _ HA HB Hs Hs).
Qed.


Theorem substitution_iff so G (r : env G) B u {σ} V (d : bcode σ G V) v V0 (c0 : bcode so G V0) V' (c : bcode so G V') :
  okenv r -> wf d -> VAL G r u _ d v -> STB r u d v -> LR so G (cons (Ent (inst r u) d v) r) B _ c0 ->
  (LR so G (cons (Ent (inst r u) d v) r) B _ c <-> LR so G r B[u..] _ c).
Proof.
intros Hr Hd Hu Hs H0; split; [exact (substitution _ _ _ _ _ _ _ _ _ _ Hr Hd Hu Hs)|intros H].
assert (Ho : okenv (cons (Ent (inst r u) d v) r)) by (apply sim_cons; [exact (conj Hd (proj1 Hs))|exact Hr]).
exact (LR_Q _ _ _ _ _ _ _ _ Ho H0 (proj1 irr _ _ _ _ _ _ (substitution _ _ _ _ _ _ _ _ _ _ Hr Hd Hu Hs H0) _ _ Hr H)).
Qed.

