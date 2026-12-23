(* The interpretation of accessibility: a relation between proofs, neutral or not, without values. *)
From Stdlib Require Import ConstructiveEpsilon.
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes.
Set Universe Polymorphism.
Set Primitive Projections.
Section Gt.
Context {GT : GenTyping}.

(* the weak-head normal form of a term, from its mere existence: evaluation is a function *)
Definition wn (t : term) : Prop := exists u, inhabited (whnf u) /\ inhabited ([t ⤳* u]).
Definition wh t (H : wn t) : { u : term & (whnf u * [t ⤳* u])%type }.
Proof.
assert (Hk : exists k, eval false t k <> None).
{ destruct H as (u&[Hu]&[R]); destruct (bigstep_eval _ _ _ (redalg_bigstep _ _ R Hu)) as [k e]; exists k; rewrite e; discriminate. }
apply constructive_indefinite_ground_description_nat in Hk; [|intros k; destruct (eval false t k); [left; discriminate|now right]].
destruct Hk as [k Hk]; destruct (eval false t k) as [u|] eqn:e; [|now destruct Hk]; apply eval_bigstep in e; exists u; split; [exact (bigstep_whnf _ _ e)|exact (bigstep_dredalg _ _ _ e)].
Defined.

(** * Evaluation of a proof to an introduction *)
(* the annotations are ignored, up to conversion *)
Definition toIu (p f : term) : Prop := exists A R x, inhabited ([p ⤳* tAccIntro A R x f]).
Inductive toI (G : context) (A0 R0 x0 p f : term) : Prop := mkI A R x :
  trd G (tAcc A0 R0 x0) p (tAccIntro A R x f) -> Tcv G A0 A -> tcv G (accRelTy A0) R0 R -> tcv G A0 x0 x -> Tcv G (accInvTy A0 R0 x0) (accInvTy A R x) -> ttm G (accInvTy A0 R0 x0) f -> toI G A0 R0 x0 p f.
Lemma toI_u G A0 R0 x0 p f : toI G A0 R0 x0 p f -> toIu p f.
Proof. intros [A R x H]; exists A, R, x; exact (trd_red _ _ _ _ H). Qed.
Lemma toIu_det p f f' : toIu p f -> toIu p f' -> f = f'.
Proof. intros (A&R&x&[H]) (A'&R'&x'&[H']); pose proof (Pred.wh_det _ _ _ H H' ltac:(constructor) ltac:(constructor)) as e; now injection e. Qed.
Lemma toIu_ne G T p p' f : N0r G T p p' -> toIu p f -> False.
Proof. intros H (A&R&x&[K]); destruct (N0_whd _ _ _ _ H) as (n&n'&[L]&_&[W]&_); pose proof (Pred.wh_det _ _ _ L K (whnf_whne W) ltac:(constructor)); subst; inversion W. Qed.
Lemma toI_det G A0 R0 x0 p f f' : toI G A0 R0 x0 p f -> toI G A0 R0 x0 p f' -> f = f'.
Proof. intros H H'; exact (toIu_det _ _ _ (toI_u _ _ _ _ _ _ H) (toI_u _ _ _ _ _ _ H')). Qed.
Lemma toI_ne G T p p' A0 R0 x0 f : N0r G T p p' -> toI G A0 R0 x0 p f -> False.
Proof. intros H H'; exact (toIu_ne _ _ _ _ _ H (toI_u _ _ _ _ _ _ H')). Qed.
Lemma toI_exp G A0 R0 x0 p p1 f : trd G (tAcc A0 R0 x0) p p1 -> toI G A0 R0 x0 p1 f -> toI G A0 R0 x0 p f.
Proof. intros H [A R x K]; exists A R x; auto; exact (trd_trans _ _ _ _ _ H K). Qed.
Lemma accRelTy_Rh D G (w : D ⊑ G) A : Rh w (accRelTy A) = accRelTy (Rh w A).
Proof. unfold accRelTy, Rh, Pred.R; cbn; f_equal; f_equal; exact (Pred.shf_ren _ _). Qed.
Lemma accInvTy_Rh D G (w : D ⊑ G) A R x : Rh w (accInvTy A R x) = accInvTy (Rh w A) (Rh w R) (Rh w x).
Proof. unfold accInvTy, Rh, Pred.R; cbn; repeat change (@ren1 _ _ _ Ren_term) with ren_term; now rewrite ?Pred.shf_ren. Qed.
Lemma toI_ren D G (w : D ⊑ G) A0 R0 x0 p f : toI G A0 R0 x0 p f -> toI D (Rh w A0) (Rh w R0) (Rh w x0) (Rh w p) (Rh w f).
Proof.
intros [A R x H HA HR Hx HI Hf]; exists (Rh w A) (Rh w R) (Rh w x); [exact (trd_Rh _ _ w _ _ _ H)|exact (Tcv_Rh _ _ w _ _ HA)| |exact (tcv_Rh _ _ w _ _ _ Hx)|rewrite <- !accInvTy_Rh; exact (Tcv_Rh _ _ w _ _ HI)|].
- rewrite <- accRelTy_Rh; exact (tcv_Rh _ _ w _ _ _ HR).
- rewrite <- accInvTy_Rh; exact (ttm_Rh _ _ w _ _ Hf).
Qed.
Lemma toIu_wn p f : toIu p f -> wn p.
Proof. intros (A&R&x&[H]); eexists; split; constructor; [|exact H]; constructor. Qed.
(* changing the parameters *)
Lemma toI_cv G A0 R0 x0 A1 R1 x1 p f : toI G A0 R0 x0 p f -> Tcv G A0 A1 -> tcv G (accRelTy A0) R0 R1 -> tcv G A0 x0 x1 ->
  Tcv G (accRelTy A0) (accRelTy A1) -> Tcv G (tAcc A0 R0 x0) (tAcc A1 R1 x1) -> Tcv G (accInvTy A0 R0 x0) (accInvTy A1 R1 x1) -> toI G A1 R1 x1 p f.
Proof.
intros [A R x H HA HR Hx HI Hf] KA KR Kx T1 T2 T3; exists A R x; [exact (trd_conv _ _ _ _ _ H T2)|exact (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ KA) HA)| | |exact (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ T3) HI)|exact (ttm_conv _ _ _ _ Hf T3)].
- exact (tcv_conv _ _ _ _ _ (tcv_trans _ _ _ _ _ (tcv_sym _ _ _ _ KR) HR) T1).
- exact (tcv_conv _ _ _ _ _ (tcv_trans _ _ _ _ _ (tcv_sym _ _ _ _ Kx) Hx) KA).
Qed.

(** * The code of [A -> A -> PROP], and the orders given by its values *)
Lemma rv_comp L G V (a : code L G V) D (w : D ⊑ G) X (u : X ⊑ D) Y (y : Y ⊑ X) v : rv L a X (u ∘ w) Y y (rv L a D w X u v) = rv L a D w Y (y ∘ u) v.
Proof. destruct a; try reflexivity; apply Lr_comp. Qed.
Section Rel.
Context (L : leaf).
Notation app2 f y r := (tApp (tApp f y) r).
(* the types of accessibility proofs, and of the arguments of introductions *)
Notation AccT a R w x := (tAcc (ty a _ w) (Rh w R) x).
Notation InvT a R w x := (accInvTy (ty a _ w) (Rh w R) x).
Notation RelT a w := (accRelTy (ty a _ w)).
Lemma Tcv_shf (D : con) T B B' : Tcv D T T -> Tcv D B B' -> Tcv (ct D ,, T @ set) (shf B) (shf B').
Proof. intros H K; pose proof (Tcv_Rh _ _ (nxt D _ H) _ _ K) as M; rewrite !Rh_nxt in M; exact M. Qed.
Lemma RelT_cv (D : con) A A' : Tcv D A A' -> Tcv D (accRelTy A) (accRelTy A').
Proof.
assert (K : forall B B', Tcv D B B' -> forall C, Tcv D C C -> Tcv (ct D ,, C @ set) (tProd (shf B) (tSort prop)) (tProd (shf B') (tSort prop))).
{ intros B B' H C HC; pose proof (Tcv_shf _ _ _ _ HC H) as H1; apply Tcv_prod; [exact H1|apply Tcv_sort|apply Tcv_sort].
  - exact (wfc_ext (cex D C HC) _ (Tcv_l _ _ _ H1)).
  - exact (wfc_ext (cex D C HC) _ (Tcv_r _ _ _ H1)). }
intros H; exact (Tcv_prod _ _ _ _ _ H (K _ _ H _ (Tcv_l _ _ _ H)) (K _ _ (Tcv_r _ _ _ H) _ (Tcv_r _ _ _ H))).
Qed.
Definition relB {G} (A : fam G) : bfam G.
Proof.
refine (mkB (fun D w => tProd (shf (A D w)) (tSort prop)) _); intros D w X u; destruct (fnat A D w X u) as [e]; constructor.
rewrite <- e; unfold Rb, Rh, Pred.R; cbn; f_equal; apply Pred.shf_ren.
Defined.
Definition cRi {G V} (a : code L G V) D (w : D ⊑ G) : code L D _ := cP L D (bdf (tSort prop)) G w _ a (vE a) _ (fun X (u : X ⊑ G) x (vx : V X u) _ => cT L X prop).
Definition cRel {G V} (a : code L G V) : code L G _ := cP L G (relB (ty a)) G hid _ a (vE a) _ (fun D (w : D ⊑ G) y (vy : V D w) _ => cRi a D w).
(* these equivalences are structural *)
Lemma cRi_s {G V} (a : code L G V) {G' V'} (a' : code L G' V') D1 (w1 : D1 ⊑ G) D2 (w2 : D2 ⊑ G') Y (z1 : Y ⊑ D1) (z2 : Y ⊑ D2) : Eq (rl L a _ _ a') Y (z1 ∘ w1) (z2 ∘ w2) -> Eq (srl L (cRi a D1 w1) _ _ (cRi a' D2 w2)) Y z1 z2.
Proof.
intros K0; split; [exact K0|split; [split; [exact (Ks_v _ _ _ _ _ K0)|]|intros Z zz ? ? ? ? _ Z' z' ? ? ? ?; repeat split]].
pose proof (Eq_ty _ _ _ K0) as E1.
assert (S1 : forall Y A B, Tcv (ct Y) A B -> Tcv (ct Y ,, A @ set) (tSort prop) (tSort prop)) by (intros Y0 A B K1; exact (Tcv_sort _ _ (wfc_ext _ _ (Tcv_l _ _ _ K1)))).
split; [split; [exact (Tcv_prod _ _ _ _ _ E1 (S1 _ _ _ E1) (S1 _ _ _ (Tcv_r _ _ _ E1)))|exact (Tcv_sig _ _ _ _ _ E1 (S1 _ _ _ E1) (S1 _ _ _ (Tcv_r _ _ _ E1)))]|].
split; (split; [intros Z zz|intros Z zz ? ? ?; exact (Tcv_sort _ _ (cwf Z))]).
- exact (S1 _ _ _ (Eq_ty _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ zz K0))).
- exact (S1 _ _ _ (Eq_ty _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ zz (q_sym _ _ _ K0)))).
Qed.
Lemma cRel_s {G V} (a : code L G V) {G' V'} (a' : code L G' V') D (w : D ⊑ G) (w' : D ⊑ G') : Eq (rl L a _ _ a') D w w' -> Eq (srl L (cRel a) _ _ (cRel a')) D w w'.
Proof.
intros H.
assert (P2 : forall G V (a : code L G V) G' V' (a' : code L G' V') D (w : D ⊑ G) (w' : D ⊑ G'), Eq (rl L a _ _ a') D w w' ->
  cvPS D (ty a D w) (relB (ty a) D w) (ty a' D w') (relB (ty a') D w') /\
  coB _ (relB (ty a)) hid a (vE a) (fun D (w : D ⊑ G) y (vy : V D w) _ => cRi a D w) D w).
{ intros G1 V1 a1 G2 V2 a2 D1 w1 w2 H1; pose proof (Eq_ty _ _ _ H1) as E1.
  assert (S1 : forall Y A B C, Tcv (ct Y) C C -> Tcv (ct Y) A B -> Tcv (ct Y ,, C @ set) (tProd (shf A) (tSort prop)) (tProd (shf B) (tSort prop))).
  { intros Y A B C HC K; pose proof (Tcv_shf _ _ _ _ HC K) as K1; apply Tcv_prod; [exact K1|apply Tcv_sort|apply Tcv_sort].
    - exact (wfc_ext (cex Y C HC) _ (Tcv_l _ _ _ K1)).
    - exact (wfc_ext (cex Y C HC) _ (Tcv_r _ _ _ K1)). }
  split; [split; [exact (Tcv_prod _ _ _ _ _ E1 (S1 _ _ _ _ (Tcv_l _ _ _ E1) E1) (S1 _ _ _ _ (Tcv_r _ _ _ E1) (Tcv_r _ _ _ E1)))|
    exact (Tcv_sig _ _ _ _ _ E1 (S1 _ _ _ _ (Tcv_l _ _ _ E1) E1) (S1 _ _ _ _ (Tcv_r _ _ _ E1) (Tcv_r _ _ _ E1)))]|split].
  - intros Y y; pose proof (Tcv_l _ _ _ (Eq_ty _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ y H1))) as K; exact (S1 _ _ _ _ K K).
  - intros Y y b v k; pose proof (Tcv_l _ _ _ (Eq_ty _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ y H1))) as K.
    change (Tcv Y (tProd (ty a1 Y (y ∘ w1)) (tSort prop)) (tProd ((shf (ty a1 Y (y ∘ w1)))[b..]) (tSort prop))); rewrite Pred.shf_one.
    exact (Tcv_prod _ _ _ _ _ K (Tcv_sort _ _ (wfc_ext _ _ K)) (Tcv_sort _ _ (wfc_ext _ _ K))). }
split; [exact H|split; [split; [exact (Ks_v _ _ _ _ _ H)|split; [exact (proj1 (P2 _ _ _ _ _ _ _ _ _ H))|split; [exact (proj2 (P2 _ _ _ _ _ _ _ _ _ H))|exact (proj2 (P2 _ _ _ _ _ _ _ _ _ (q_sym _ _ _ H)))]]]|]].
intros X u y vy y' vy' _ Y z k k1 k' k1'; cbv zeta.
assert (K : Eq (rl L a _ _ a') Y (z ∘ u ∘ w) (z ∘ u ∘ w')) by exact (Eq_rst _ _ _ _ _ _ _ _ _ (z ∘ u) H).
split; [|split; [|split]]; right; apply cRi_s; exact K.
Qed.
Lemma cRel_Eq {G V} (a : code L G V) {G' V'} (a' : code L G' V') D (w : D ⊑ G) (w' : D ⊑ G') : Eq (rl L a _ _ a') D w w' -> Eq (rl L (cRel a) _ _ (cRel a')) D w w'.
Proof. intros H; right; now apply cRel_s. Qed.
(* an order is a term, together with the interpretation of its instances *)
Record ordr {G V} (a : code L G V) := mkO { oT : term; oR :> forall D (w : D ⊑ G) y (vy : V D w), vK a D w y vy -> forall x (vx : V D w), vK a D w x vx -> rel D }.
Arguments mkO {G V a}. Arguments oT {G V a}. Arguments oR {G V a}.
Definition ord {G V} (a : code L G V) R (vR : (fun D (w : D ⊑ G) => forall X (u : X ⊑ D) b (v : V X (u ∘ w)), vK a X (u ∘ w) b v -> forall Y (y : Y ⊑ X) b' (v' : V Y (y ∘ (u ∘ w))), vK a Y (y ∘ (u ∘ w)) b' v' -> rel Y) G hid) : ordr a :=
  mkO R (fun D w y vy ky x vx kx => vR D w y vy ky D hid x vx kx).
(* two orders agree on related arguments *)
Notation RT R w y x := (app2 (Rh w (oT R)) y x).
Definition oeq {G V} (a : code L G V) (R : ordr a) {G' V'} (a' : code L G' V') (R' : ordr a') D (w : D ⊑ G) (w' : D ⊑ G') : Prop :=
  Eq (rl L a _ _ a') D w w' /\ tcv D (RelT a w) (Rh w (oT R)) (Rh w' (oT R')) /\
  forall X (u : X ⊑ D) y vy y' vy' x vx x' vx' ky kx ky' kx', E (rl L a _ _ a') X (u ∘ w) (u ∘ w') y vy y' vy' -> E (rl L a _ _ a') X (u ∘ w) (u ∘ w') x vx x' vx' ->
    cand (tmf (RT R (u ∘ w) y x)) (R X (u ∘ w) y vy ky x vx kx) /\ cand (tmf (RT R' (u ∘ w') y' x')) (R' X (u ∘ w') y' vy' ky' x' vx' kx') /\ eqr (R X (u ∘ w) y vy ky x vx kx) (R' X (u ∘ w') y' vy' ky' x' vx' kx') /\
    tcv X (tSort prop) (RT R (u ∘ w) y x) (RT R' (u ∘ w') y' x').
Lemma vK_hid {G V} (a : code L G V) X (w : X ⊑ G) b v : vK a X w b v -> vK a X w (Rh (@hid _ X) b) (rv L a X w X hid v).
Proof. intros K; rewrite Rh_id; destruct a; try exact K; unfold vK in *; cbn in *; rewrite Lr_id; exact K. Qed.
Lemma app2_e {G D : con} (w : D ⊑ G) X (u : X ⊑ D) R y x : Rh (@hid _ X) (tApp (Rh (@hid _ X) (Rh (@hid _ X) (tApp (Rh u (Rh w R)) y))) x) = app2 (Rh (u ∘ w) R) y x.
Proof. now rewrite !Rh_id, Rh_comp. Qed.
Lemma ord_oeq {G V} (a : code L G V) R vR {G' V'} (a' : code L G' V') R' vR' D (w : D ⊑ G) (w' : D ⊑ G') : Eq (rl L a _ _ a') D w w' ->
  E (rl L (cRel a) _ _ (cRel a')) D w w' (Rh w R) (rv L (cRel a) G hid D w vR) (Rh w' R') (rv L (cRel a') G' hid D w' vR') -> oeq a (ord a R vR) a' (ord a' R' vR') D w w'.
Proof.
intros Ha H; apply (Se L _ _ _ _ _ (cRel_s _ _ _ _ _ Ha)) in H; destruct H as [Ht H]; split; [exact Ha|split; [exact Ht|]]; intros X u y vy y' vy' x vx x' vx' ky kx ky' kx' Hy Hx.
pose proof (H X u _ _ _ _ Hy X hid ky (vK_hid _ _ _ _ _ ky) ky' (vK_hid _ _ _ _ _ ky')) as K; cbv zeta in K; destruct K as [K _]; apply (Se L (cRi a X (u ∘ w)) (cRi a' X (u ∘ w')) _ _ _ (cRi_s a a' X (u ∘ w) X (u ∘ w') X hid hid (Eq_rst _ _ _ _ _ _ _ _ _ u Ha))) in K; destruct K as [_ K].
pose proof (K X hid _ _ _ _ Hx X hid kx (vK_hid _ _ _ _ _ kx) kx' (vK_hid _ _ _ _ _ kx')) as K1; cbv zeta in K1; destruct K1 as [(T1&C1&C2&E1) _]; pose proof (app2_e w X u R y x) as e; pose proof (app2_e w' X u R' y' x') as e'.
split; [exact (eq_ind _ (fun z => cand (tmf z) _) C1 _ e)|split; [exact (eq_ind _ (fun z => cand (tmf z) _) C2 _ e')|split; [exact E1|]]].
exact (eq_ind _ (fun z => tcv X (tSort prop) z _) (eq_ind _ (fun z => tcv X (tSort prop) _ z) T1 _ e') _ e).
Qed.
Lemma oeq_rst {G V} (a : code L G V) R {G' V'} (a' : code L G' V') R' D (w : D ⊑ G) (w' : D ⊑ G') X (u : X ⊑ D) : oeq a R a' R' D w w' -> oeq a R a' R' X (u ∘ w) (u ∘ w').
Proof.
intros (H&T&K); split; [exact (Eq_rst _ _ _ _ _ _ _ _ _ u H)|split; [|intros Y y; exact (K Y (y ∘ u))]].
rewrite <- (fn (ty a) D w X u), <- accRelTy_Rh, <- !Rh_comp; exact (tcv_Rh _ _ u _ _ _ T).
Qed.
Lemma oeq_sym {G V} (a : code L G V) R {G' V'} (a' : code L G' V') R' D (w : D ⊑ G) (w' : D ⊑ G') : oeq a R a' R' D w w' -> oeq a' R' a R D w' w.
Proof.
intros (Ha&T&H); split; [exact (q_sym _ _ _ Ha)|split; [exact (tcv_sym _ _ _ _ (tcv_conv _ _ _ _ _ T (RelT_cv _ _ _ (Eq_ty _ _ _ Ha))))|]].
intros Y y b vb b' vb' z vz z' vz' kb kz kb' kz' Hb Hz; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y (q_sym _ _ _ Ha)) as Hy.
destruct (H Y y _ _ _ _ _ _ _ _ kb' kz' kb kz (e_sym _ _ _ Hy Hb) (e_sym _ _ _ Hy Hz)) as (C&C'&He&Te); exact (conj C' (conj C (conj (eqr_sym _ _ _ He) (tcv_sym _ _ _ _ Te)))).
Qed.
Lemma oeq_r {G V} (a : code L G V) R {G' V'} (a' : code L G' V') R' D (w : D ⊑ G) (w' : D ⊑ G') : oeq a R a' R' D w w' -> oeq a' R' a' R' D w' w'.
Proof.
intros HR; pose proof (oeq_sym _ _ _ _ _ _ _ HR) as (_&T'&_); destruct HR as (Ha&T&H); split; [exact (q_r _ _ _ Ha)|split; [exact (tcv_refl _ _ _ _ T')|]].
intros X u y vy y' vy' x vx x' vx' ky kx ky' kx' Hy Hx; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u Ha) as Hu.
destruct (e_from _ _ _ Hu ky) as [v0 M0], (e_from _ _ _ Hu kx) as [v1 M1]; pose proof (e_l _ _ _ Hu M0) as k0; pose proof (e_l _ _ _ Hu M1) as k1.
destruct (H X u _ _ _ _ _ _ _ _ k0 k1 ky kx M0 M1) as (_&C1&E1&T1), (H X u _ _ _ _ _ _ _ _ k0 k1 ky' kx' (e_trans _ _ _ _ Hu (q_r _ _ _ Hu) M0 Hy) (e_trans _ _ _ _ Hu (q_r _ _ _ Hu) M1 Hx)) as (_&C2&E2&T2).
exact (conj C1 (conj C2 (conj (eqr_trans _ _ _ _ (eqr_sym _ _ _ E1) E2) (tcv_trans _ _ _ _ _ (tcv_sym _ _ _ _ T1) T2)))).
Qed.
(* conversion of the types of proofs, and of the arguments of introductions *)
Lemma AccT_cv {G V} (a : code L G V) R {G' V'} (a' : code L G' V') R' D (w : D ⊑ G) (w' : D ⊑ G') x v x' v' : oeq a R a' R' D w w' -> E (rl L a _ _ a') D w w' x v x' v' ->
  Tcv D (AccT a (oT R) w x) (AccT a' (oT R') w' x').
Proof. intros (Ha&T&_) Hx; exact (Tcv_tm _ _ _ _ (tcv_acc _ _ _ _ _ _ _ (Eq_ty _ _ _ Ha) T (escape _ _ _ Ha Hx))). Qed.
Lemma InvB_cv {G V} (a : code L G V) R {G' V'} (a' : code L G' V') R' D (w : D ⊑ G) (w' : D ⊑ G') x v x' v' y vy y' vy' : oeq a R a' R' D w w' -> E (rl L a _ _ a') D w w' x v x' v' ->
  E (rl L a _ _ a') D w w' y vy y' vy' -> Tcv D (tProd (RT R w y x) (shf (AccT a (oT R) w y))) (tProd (RT R' w' y' x') (shf (AccT a' (oT R') w' y'))).
Proof.
intros HR Hx Hy; pose proof HR as (Ha&_&H); pose proof (AccT_cv _ _ _ _ _ _ _ _ _ _ _ HR Hy) as TA.
destruct (H D hid _ _ _ _ _ _ _ _ (e_l _ _ _ Ha Hy) (e_l _ _ _ Ha Hx) (e_r _ _ _ Ha Hy) (e_r _ _ _ Ha Hx) Hy Hx) as (_&_&_&T); apply Tcv_tm in T.
exact (Tcv_prod _ _ _ _ _ T (Tcv_shf _ _ _ _ (Tcv_l _ _ _ T) TA) (Tcv_shf _ _ _ _ (Tcv_r _ _ _ T) (Tcv_r _ _ _ TA))).
Qed.
Lemma InvT_cv {G V} (a : code L G V) R {G' V'} (a' : code L G' V') R' D (w : D ⊑ G) (w' : D ⊑ G') x v x' v' : oeq a R a' R' D w w' -> E (rl L a _ _ a') D w w' x v x' v' ->
  Tcv D (InvT a (oT R) w x) (InvT a' (oT R') w' x').
Proof.
assert (B : forall G V (a : code L G V) R G' V' (a' : code L G' V') R' (w : D ⊑ G) (w' : D ⊑ G') x v x' v', oeq a R a' R' D w w' -> E (rl L a _ _ a') D w w' x v x' v' -> 
  Tcv (ct D ,, ty a D w @ set) (tProd (app2 (shf (Rh w (oT R))) (tRel 0) (shf x)) (tAcc (shf (shf (ty a D w))) (shf (shf (Rh w (oT R)))) (tRel 1)))
    (tProd (app2 (shf (Rh w' (oT R'))) (tRel 0) (shf x')) (tAcc (shf (shf (ty a' D w'))) (shf (shf (Rh w' (oT R')))) (tRel 1)))).
{ clear; intros G V a R G' V' a' R' w w' x v x' v' HR Hx; pose proof (proj1 HR) as Ha; pose proof (Tcv_l _ _ _ (Eq_ty _ _ _ Ha)) as HA.
  assert (P : forall X (u : X ⊑ D), N0r X (ty a X (u ∘ w)) (tRel 0) (tRel 0) ->
    Tcv X (tProd (app2 (Rh u (Rh w (oT R))) (tRel 0) (Rh u x)) (tAcc (shf (Rh u (ty a D w))) (shf (Rh u (Rh w (oT R)))) (tRel 1)))
      (tProd (app2 (Rh u (Rh w' (oT R'))) (tRel 0) (Rh u x')) (tAcc (shf (Rh u (ty a' D w'))) (shf (Rh u (Rh w' (oT R')))) (tRel 1)))).
  { intros X u N; pose proof (oeq_rst _ _ _ _ _ _ _ _ u HR) as HRu; pose proof (InvB_cv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HRu (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ Ha Hx) (neu _ _ _ (proj1 HRu) _ _ N)) as K.
    rewrite <- (fn (ty a) D w X u), <- (fn (ty a') D w' X u), <- !Rh_comp in K; exact K. }
  pose proof (P _ (nxt D _ HA) (nxt_N0 (rstf w (ty a)) HA)) as K; rewrite !Rh_nxt in K; exact K. }
intros HR Hx; exact (Tcv_prod _ _ _ _ _ (Eq_ty _ _ _ (proj1 HR)) (B _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR Hx) (B _ _ _ _ _ _ _ _ _ _ _ _ _ _ (oeq_r _ _ _ _ _ _ _ HR) (e_r _ _ _ (proj1 HR) Hx))).
Qed.

(** * Accessibility proofs: neutral, or introductions *)
Lemma AccT_Rh {G V} (a : code L G V) R D (w : D ⊑ G) x X (u : X ⊑ D) : Rh u (AccT a R w x) = AccT a R (u ∘ w) (Rh u x).
Proof. rewrite <- (fn (ty a) D w X u), <- Rh_comp; reflexivity. Qed.
Lemma InvT_Rh {G V} (a : code L G V) R D (w : D ⊑ G) x X (u : X ⊑ D) : Rh u (InvT a R w x) = InvT a R (u ∘ w) (Rh u x).
Proof. rewrite <- (fn (ty a) D w X u), <- Rh_comp; apply accInvTy_Rh. Qed.
Inductive AccC {G V} (a : code L G V) (R : ordr a) D (w : D ⊑ G) x (v : V D w) p p' : Prop :=
| acN : N0r D (AccT a (oT R) w x) p p' -> AccC a R D w x v p p'
| acI f f' : toI D (ty a D w) (Rh w (oT R)) x p f -> toI D (ty a D w) (Rh w (oT R)) x p' f' -> tcv D (AccT a (oT R) w x) p p' -> tcv D (InvT a (oT R) w x) f f' ->
    (forall X (u : X ⊑ D) y (vy : V X (u ∘ w)) (ky : vK a X (u ∘ w) y vy) (kx : vK a X (u ∘ w) (Rh u x) (rv L a D w X u v)) y' vy' r r',
       E (rl L a _ _ a) X (u ∘ w) (u ∘ w) y vy y' vy' -> R X (u ∘ w) y vy ky _ _ kx X hid r r' ->
       AccC a R X (u ∘ w) y vy (app2 (Rh u f) y r) (app2 (Rh u f') y' r')) -> AccC a R D w x v p p'.
Lemma vK_rst {G V} (a : code L G V) D (w : D ⊑ G) X (u : X ⊑ D) x v : Eq (rl L a _ _ a) D w w -> vK a D w x v -> vK a X (u ∘ w) (Rh u x) (rv L a D w X u v).
Proof. intros H K; exact (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ H K). Qed.
(* it only depends on the type, the order and the index up to equivalence *)
Theorem AccC_eq {G V} (a : code L G V) R {G' V'} (a' : code L G' V') R' D (w : D ⊑ G) x v p p' : AccC a R D w x v p p' ->
  forall (w' : D ⊑ G') x' v', oeq a R a' R' D w w' -> E (rl L a _ _ a') D w w' x v x' v' -> AccC a' R' D w' x' v' p p'.
Proof.
induction 1 as [D w x v p p' N|D w x v p p' f f' H H' Hc Hf _ IH]; intros w' x' v' HR Hx; pose proof (AccT_cv _ _ _ _ _ _ _ _ _ _ _ HR Hx) as T1; [exact (acN _ _ _ _ _ _ _ _ (N0_conv _ _ _ _ _ N T1))|].
pose proof (InvT_cv _ _ _ _ _ _ _ _ _ _ _ HR Hx) as T2; pose proof (Eq_ty _ _ _ (proj1 HR)) as TA; pose proof (RelT_cv _ _ _ TA) as TR; pose proof (escape _ _ _ (proj1 HR) Hx) as tx; pose proof (proj1 (proj2 HR)) as tR.
apply (acI _ _ _ _ _ _ _ _ f f' (toI_cv _ _ _ _ _ _ _ _ _ H TA tR tx TR T1 T2) (toI_cv _ _ _ _ _ _ _ _ _ H' TA tR tx TR T1 T2) (tcv_conv _ _ _ _ _ Hc T1) (tcv_conv _ _ _ _ _ Hf T2)); intros X u y vy ky kx y1 vy1 r r' Hy Hr.
pose proof (oeq_rst _ _ _ _ _ _ _ _ u HR) as HRu; pose proof (proj1 HRu) as Hu; pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ (proj1 HR) Hx) as Hxu.
destruct (e_from _ _ _ Hu ky) as [v0 M0]; destruct (e_from _ _ _ Hu (e_r _ _ _ (q_r _ _ _ Hu) Hy)) as [v1 M1].
pose proof (e_trans _ _ _ _ Hu (q_sym _ _ _ Hu) (e_trans _ _ _ _ Hu (q_r _ _ _ Hu) M0 Hy) (e_sym _ _ _ Hu M1)) as Hy0.
pose proof (e_l _ _ _ Hu M0) as k0; pose proof (e_l _ _ _ Hu Hxu) as kx0.
refine (IH X u y v0 k0 kx0 y1 v1 r r' Hy0 _ _ y vy HRu M0).
exact (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 HR) X u _ _ _ _ _ _ _ _ k0 kx0 ky kx M0 Hxu))) X hid r r') Hr).
Qed.
Section Cand.
Context {G V} (a : code L G V) (R : ordr a).
Lemma AccC_mono D (w : D ⊑ G) x v p p' : oeq a R a R D w w -> vK a D w x v -> AccC a R D w x v p p' ->
  forall X (u : X ⊑ D), AccC a R X (u ∘ w) (Rh u x) (rv L a D w X u v) (Rh u p) (Rh u p').
Proof.
intros HR Hx [N|f f' H H' Hc Hf K] X u; [apply acN; rewrite <- AccT_Rh; exact (N0_Rh _ _ u _ _ _ N)|].
apply (acI _ _ _ _ _ _ _ _ (Rh u f) (Rh u f')).
{ rewrite <- (fn (ty a) D w X u), <- Rh_comp; exact (toI_ren _ _ u _ _ _ _ _ H). }
{ rewrite <- (fn (ty a) D w X u), <- Rh_comp; exact (toI_ren _ _ u _ _ _ _ _ H'). }
{ rewrite <- AccT_Rh; exact (tcv_Rh _ _ u _ _ _ Hc). }
{ rewrite <- InvT_Rh; exact (tcv_Rh _ _ u _ _ _ Hf). }
intros Y y z vz kz kx z' vz' r r' Hz Hr; rewrite !Rh_comp.
assert (A : forall x0 (v0 : V Y (y ∘ u ∘ w)), x0 = Rh (y ∘ u) x -> v0 = rv L a D w Y (y ∘ u) v -> forall kx0 : vK a Y (y ∘ u ∘ w) x0 v0, R Y (y ∘ u ∘ w) z vz kz x0 v0 kx0 Y hid r r' ->
  AccC a R Y (y ∘ u ∘ w) z vz (app2 (Rh (y ∘ u) f) z r) (app2 (Rh (y ∘ u) f') z' r')).
{ intros x0 v0 -> -> kx0 Hr0; exact (K Y (y ∘ u) z vz kz kx0 z' vz' r r' Hz Hr0). }
exact (A _ _ (Rh_comp _ _ _ _ _ _) (rv_comp _ _ _ a _ w _ u _ y v) kx Hr).
Qed.
Lemma AccC_sym D (w : D ⊑ G) x v p p' : AccC a R D w x v p p' -> oeq a R a R D w w -> AccC a R D w x v p' p.
Proof.
induction 1 as [D w x v p p' N|D w x v p p' f f' H H' Hc Hf K IH]; intros HR; [apply acN; now apply N0_sym|].
apply (acI _ _ _ _ _ _ _ _ f' f H' H (tcv_sym _ _ _ _ Hc) (tcv_sym _ _ _ _ Hf)); intros X u y vy ky kx y' vy' r r' Hy Hr.
pose proof (oeq_rst _ _ _ _ _ _ _ _ u HR) as HRu; pose proof (proj1 HRu) as Hu; pose proof (e_sym _ _ _ Hu Hy) as Hy'; pose proof (e_r _ _ _ Hu Hy) as ky'.
destruct (proj2 (proj2 HR) X u _ _ _ _ _ _ _ _ ky kx ky' kx Hy kx) as (C&C'&He&_).
exact (AccC_eq _ _ _ _ _ _ _ _ _ _ (IH X u y' vy' ky' kx y vy r' r Hy' (c_sym C' X hid _ _ (proj1 (He X hid _ _) Hr)) HRu) _ _ _ HRu Hy').
Qed.
Lemma AccC_trans D (w : D ⊑ G) x v p p' : AccC a R D w x v p p' -> forall p'', oeq a R a R D w w -> AccC a R D w x v p' p'' -> AccC a R D w x v p p''.
Proof.
induction 1 as [D w x v p p' N|D w x v p p' f f' H H' Hc Hf K IH]; intros p'' HR [N1|g g' M M' Hc' Hf' K']; [apply acN; exact (N0_trans _ _ _ _ _ N N1)|exfalso..|].
- exact (toI_ne _ _ _ _ _ _ _ _ (N0_sym _ _ _ _ N) M).
- exact (toI_ne _ _ _ _ _ _ _ _ N1 H').
- pose proof (toI_det _ _ _ _ _ _ _ H' M); subst g.
  apply (acI _ _ _ _ _ _ _ _ f g' H M' (tcv_trans _ _ _ _ _ Hc Hc') (tcv_trans _ _ _ _ _ Hf Hf')); intros X u y vy ky kx y' vy' r r' Hy Hr.
  pose proof (oeq_rst _ _ _ _ _ _ _ _ u HR) as HRu; destruct (proj2 (proj2 HR) X u _ _ _ _ _ _ _ _ ky kx ky kx ky kx) as (C&_).
  exact (IH X u y vy ky kx y vy r r ky (c_trans C X hid _ _ _ Hr (c_sym C X hid _ _ Hr)) _ HRu (K' X u y vy ky kx y' vy' r r' Hy Hr)).
Qed.
Lemma AccC_exp D (w : D ⊑ G) x v p p1 p' p1' : trd D (AccT a (oT R) w x) p p1 -> trd D (AccT a (oT R) w x) p' p1' -> AccC a R D w x v p1 p1' -> AccC a R D w x v p p'.
Proof.
intros H H' [N|f f' M M' Hc Hf K]; [apply acN; exact (N0_exp _ _ _ _ _ _ H H' N)|].
exact (acI _ _ _ _ _ _ _ _ f f' (toI_exp _ _ _ _ _ _ _ H M) (toI_exp _ _ _ _ _ _ _ H' M') (tcv_exp _ _ _ _ _ _ H H' Hc) Hf K).
Qed.
Lemma AccC_esc D (w : D ⊑ G) x v p p' : oeq a R a R D w w -> vK a D w x v -> AccC a R D w x v p p' -> tcv D (AccT a (oT R) w x) p p'.
Proof. intros HR Hx [N|f f' _ _ Hc _ _]; [exact (N0_esc _ _ _ _ _ (AccT_cv _ _ _ _ _ _ _ _ _ _ _ HR Hx) ltac:(constructor; constructor) N)|exact Hc]. Qed.
(* the relation at a given index *)
Definition AccRel x (v : V G hid) : rel G := fun D w p p' => AccC a R D w (Rh w x) (rv L a G hid D w v) p p'.
Definition accf (x : term) : fam G.
Proof. refine (mkF (fun D w => AccT a (oT R) w (Rh w x)) _); intros D w X u; constructor; rewrite AccT_Rh, Rh_comp; reflexivity. Defined.
Theorem AccRel_cand x v : oeq a R a R G hid hid -> vK a G hid x v -> cand (accf x) (AccRel x v).
Proof.
intros HR Hx; assert (HRw : forall D (w : D ⊑ G), oeq a R a R D w w) by (intros D w; exact (oeq_rst _ _ _ _ _ _ _ _ w HR)).
constructor; unfold AccRel; intros D w; pose proof (vK_rst _ _ _ _ w _ _ (proj1 HR) Hx) as Hw; change (vK a D w (Rh w x) (rv L a G hid D w v)) in Hw.
- intros p p' H; exact (AccC_sym _ _ _ _ _ _ H (HRw D w)).
- intros p p' p'' H; exact (AccC_trans _ _ _ _ _ _ H _ (HRw D w)).
- intros X u p p' H; pose proof (AccC_mono _ _ _ _ _ _ (HRw D w) Hw H X u) as K; rewrite Rh_comp in K; pose proof (rv_comp _ _ _ a _ hid _ w _ u v) as e.
  refine (eq_ind _ (fun z : V X (u ∘ w) => AccC a R X (u ∘ w) (Rh (u ∘ w) x) z (Rh u p) (Rh u p')) K _ e).
- intros p p' N; apply acN; now apply N0_ne.
- intros p p1 p' p1'; apply AccC_exp.
- intros p p'; exact (AccC_esc _ _ _ _ _ _ (HRw D w) Hw).
Qed.
End Cand.
Theorem AccRel_eq {G V} (a : code L G V) R {G' V'} (a' : code L G' V') R' x v x' v' D (w : D ⊑ G) (w' : D ⊑ G') : oeq a R a' R' D w w' ->
  E (rl L a _ _ a') D w w' (Rh w x) (rv L a G hid D w v) (Rh w' x') (rv L a' G' hid D w' v') -> eqr (rst w (AccRel a R x v)) (rst w' (AccRel a' R' x' v')).
Proof.
intros HR Hx X u p p'; unfold rst, AccRel.
pose proof (oeq_rst _ _ _ _ _ _ _ _ u HR) as HRu; pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ (proj1 HR) Hx) as Hu; rewrite !Rh_comp in Hu.
pose proof (rv_comp _ _ _ a _ hid _ w _ u v) as e; pose proof (rv_comp _ _ _ a' _ hid _ w' _ u v') as e'.
assert (Hu' : E (rl L a _ _ a') X (u ∘ w) (u ∘ w') (Rh (u ∘ w) x) (rv L a G hid X (u ∘ w) v) (Rh (u ∘ w') x') (rv L a' G' hid X (u ∘ w') v')).
{ refine (eq_ind _ (fun z : V X (u ∘ w) => E (rl L a _ _ a') X (u ∘ w) (u ∘ w') _ z _ _) _ _ e); exact (eq_ind _ (fun z : V' X (u ∘ w') => E (rl L a _ _ a') X (u ∘ w) (u ∘ w') _ _ _ z) Hu _ e'). }
split; intros K; [exact (AccC_eq _ _ _ _ _ _ _ _ _ _ K _ _ _ HRu Hu')|].
refine (AccC_eq _ _ _ _ _ _ _ _ _ _ K _ _ _ (oeq_sym _ _ _ _ _ _ _ HRu) (e_sym _ _ _ (proj1 HRu) Hu')).
Qed.

(** * The same relation, in an extended context *)
Section Wk.
Context {G V} (a : code L G V) (R : ordr a).
Definition AccW D (w : D ⊑ G) x (v : V D w) : rel D := fun X u p p' => AccC a R X (u ∘ w) (Rh u x) (rv L a D w X u v) p p'.
Definition accwf D (w : D ⊑ G) (x : term) : fam D.
Proof. refine (mkF (fun X u => AccT a (oT R) (u ∘ w) (Rh u x)) _); intros X u Y y; constructor; rewrite AccT_Rh, Rh_comp; reflexivity. Defined.
Definition invwf D (w : D ⊑ G) (x : term) : fam D.
Proof. refine (mkF (fun X u => InvT a (oT R) (u ∘ w) (Rh u x)) _); intros X u Y y; constructor; rewrite InvT_Rh, Rh_comp; reflexivity. Defined.
Lemma AccC_tr D (w : D ⊑ G) x v x' v' p p' : x = x' -> v = v' -> AccC a R D w x v p p' -> AccC a R D w x' v' p p'.
Proof. intros -> ->; exact (fun H => H). Qed.
Lemma AccW_cand D (w : D ⊑ G) x v : oeq a R a R G hid hid -> vK a D w x v -> cand (accwf D w x) (AccW D w x v).
Proof.
intros HR Hx; assert (HRw : forall X (u : X ⊑ G), oeq a R a R X u u) by (intros X u; exact (oeq_rst _ _ _ _ _ _ _ _ u HR)).
constructor; unfold AccW; intros X u; pose proof (vK_rst _ _ _ _ u _ _ (proj1 (HRw D w)) Hx) as Hu.
- intros p p' H; exact (AccC_sym _ _ _ _ _ _ _ _ H (HRw _ _)).
- intros p p' p'' H; exact (AccC_trans _ _ _ _ _ _ _ _ H _ (HRw _ _)).
- intros Y y p p' H; refine (AccC_tr _ _ _ _ _ _ _ _ (Rh_comp _ _ _ _ _ _) (rv_comp _ _ _ a _ w _ u _ y v) (AccC_mono _ _ _ _ _ _ _ _ (HRw _ _) Hu H Y y)).
- intros p p' N; apply acN; now apply N0_ne.
- intros p p1 p' p1'; apply AccC_exp.
- intros p p'; exact (AccC_esc _ _ _ _ _ _ _ _ (HRw _ _) Hu).
Qed.
(* the arguments of introductions *)
Definition InvW D (w : D ⊑ G) x (v : V D w) : rel D := fun X u f f' => tcv X (InvT a (oT R) (u ∘ w) (Rh u x)) f f' /\ forall Y (y : Y ⊑ X) z (vz : V Y (y ∘ u ∘ w)) (kz : vK a Y (y ∘ u ∘ w) z vz)
  (kx : vK a Y (y ∘ u ∘ w) (Rh (y ∘ u) x) (rv L a D w Y (y ∘ u) v)) z' vz' r r',
  E (rl L a _ _ a) Y (y ∘ u ∘ w) (y ∘ u ∘ w) z vz z' vz' -> R Y (y ∘ u ∘ w) z vz kz _ _ kx Y hid r r' -> AccC a R Y (y ∘ u ∘ w) z vz (app2 (Rh y f) z r) (app2 (Rh y f') z' r').
Lemma ordr_tr X (w : X ⊑ G) y vy ky x x' v v' (ex : x = x') (ev : v = v') (kx : vK a X w x v) (kx' : vK a X w x' v') :
  exists k, forall r r', R X w y vy ky x' v' kx' X hid r r' -> R X w y vy ky x v k X hid r r'.
Proof. subst; exists kx'; auto. Qed.
Lemma AccW_inv D (w : D ⊑ G) x v X (u : X ⊑ D) p p' f f' : AccW D w x v X u p p' -> toI X (ty a X (u ∘ w)) (Rh (u ∘ w) (oT R)) (Rh u x) p f -> toI X (ty a X (u ∘ w)) (Rh (u ∘ w) (oT R)) (Rh u x) p' f' -> InvW D w x v X u f f'.
Proof.
intros [N|g g' H H' _ Tf K] Hf Hf'; [destruct (toI_ne _ _ _ _ _ _ _ _ N Hf)|]; pose proof (toI_det _ _ _ _ _ _ _ H Hf); pose proof (toI_det _ _ _ _ _ _ _ H' Hf'); subst g g'.
split; [exact Tf|]; intros Y y z vz kz kx z' vz' r r' Hz Hr.
assert (A : forall x0 (v0 : V Y (y ∘ u ∘ w)), x0 = Rh (y ∘ u) x -> v0 = rv L a D w Y (y ∘ u) v ->
  (forall kx0 : vK a Y (y ∘ u ∘ w) x0 v0, R Y (y ∘ u ∘ w) z vz kz x0 v0 kx0 Y hid r r' -> AccC a R Y (y ∘ u ∘ w) z vz (app2 (Rh y f) z r) (app2 (Rh y f') z' r')) ->
  AccC a R Y (y ∘ u ∘ w) z vz (app2 (Rh y f) z r) (app2 (Rh y f') z' r')).
{ intros x0 v0 -> -> K0; exact (K0 kx Hr). }
exact (A _ _ (Rh_comp _ _ _ _ _ _) (rv_comp _ _ _ a _ w _ u _ y v) (fun kx0 Hr0 => K Y y z vz kz kx0 z' vz' r r' Hz Hr0)).
Qed.
Lemma AccW_in D (w : D ⊑ G) x v X (u : X ⊑ D) p p' f f' : InvW D w x v X u f f' -> toI X (ty a X (u ∘ w)) (Rh (u ∘ w) (oT R)) (Rh u x) p f -> toI X (ty a X (u ∘ w)) (Rh (u ∘ w) (oT R)) (Rh u x) p' f' -> tcv X (AccT a (oT R) (u ∘ w) (Rh u x)) p p' -> AccW D w x v X u p p'.
Proof.
intros [Tf K] Hf Hf' Hc; refine (acI _ _ _ _ _ _ _ _ f f' Hf Hf' Hc Tf _); intros Y y z vz kz kx z' vz' r r' Hz Hr.
assert (A : forall x0 (v0 : V Y (y ∘ u ∘ w)), x0 = Rh (y ∘ u) x -> v0 = rv L a D w Y (y ∘ u) v ->
  forall kx0 : vK a Y (y ∘ u ∘ w) x0 v0, R Y (y ∘ u ∘ w) z vz kz x0 v0 kx0 Y hid r r' -> AccC a R Y (y ∘ u ∘ w) z vz (app2 (Rh y f) z r) (app2 (Rh y f') z' r')).
{ intros x0 v0 -> -> kx0 Hr0; exact (K Y y z vz kz kx0 z' vz' r r' Hz Hr0). }
exact (A _ _ (Rh_comp _ _ _ _ _ _) (rv_comp _ _ _ a _ w _ u _ y v) kx Hr).
Qed.
End Wk.
Lemma AccW_eq {G V} (a : code L G V) R {G' V'} (a' : code L G' V') R' D (w : D ⊑ G) (w' : D ⊑ G') x v x' v' : oeq a R a' R' D w w' ->
  E (rl L a _ _ a') D w w' x v x' v' -> eqr (AccW a R D w x v) (AccW a' R' D w' x' v').
Proof.
intros HR Hx X u p p'; pose proof (oeq_sym _ _ _ _ _ _ _ HR) as HR'; pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ (proj1 HR) Hx) as Hu; split; intros K.
- exact (AccC_eq _ _ _ _ _ _ _ _ _ _ K _ _ _ (oeq_rst _ _ _ _ _ _ _ _ u HR) Hu).
- refine (AccC_eq _ _ _ _ _ _ _ _ _ _ K _ _ _ (oeq_rst _ _ _ _ _ _ _ _ u HR') (e_sym _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ u (proj1 HR)) Hu)).
Qed.
(* orders are natural *)
Lemma ord_nat {G V} (a : code L G V) R vR t : Eq (rl L a _ _ a) G hid hid -> E (rl L (cRel a) _ _ (cRel a)) G hid hid t vR t vR ->
  forall X (w : X ⊑ G) y vy ky x vx kx Y (z : Y ⊑ X) k1 kx1, eqr (rst z (ord a R vR X w y vy ky x vx kx)) (ord a R vR Y (z ∘ w) (Rh z y) (rv L a X w Y z vy) k1 (Rh z x) (rv L a X w Y z vx) kx1).
Proof.
intros Ha H X w y vy ky x vx kx Y z k1 kx1; apply (Se L _ _ _ _ _ (cRel_s _ _ _ _ _ Ha)) in H; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ w Ha) as Hw; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ z Hw) as Hz. destruct H as [_ H].
assert (kh : vK a X w (Rh hid x) (rv L a X w X hid vx)) by exact (vK_rst _ _ _ _ hid _ _ Hw kx).
destruct (H X w _ _ _ _ ky Y z ky k1 ky k1) as (_&K2&_&_); cbv zeta in K2; apply (Se L (cRi a X w) (cRi a Y (z ∘ w)) _ _ _ (cRi_s a a X w Y (z ∘ w) Y z hid Hz)) in K2. destruct K2 as [_ K2].
(* inside [vR X w y], from [X] to [Y] *)
destruct (H X w _ _ _ _ ky X hid ky (vK_rst _ _ _ _ hid _ _ Hw ky) ky (vK_rst _ _ _ _ hid _ _ Hw ky)) as (K0&_); cbv zeta in K0; apply (Se L (cRi a X w) (cRi a X w) _ _ _ (cRi_s a a X w X w X hid hid Hw)) in K0. destruct K0 as [_ K0].
destruct (K0 X hid _ _ _ _ kx Y z kx kx1 kx kx1) as (_&L1&_); cbv zeta in L1.
destruct (K2 Y hid _ _ _ _ kx1 Y hid kx1 (vK_rst _ _ _ _ hid _ _ Hz kx1) kx1 (vK_rst _ _ _ _ hid _ _ Hz kx1)) as (L2&_); cbv zeta in L2.
exact (eqr_trans _ _ _ _ (proj2 (proj2 (proj2 L1))) (proj2 (proj2 (proj2 L2)))).
Qed.
End Rel.
End Gt.
