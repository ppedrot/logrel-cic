(* The interpretation of accessibility: a relation between proofs, neutral or not, without values. *)
From Stdlib Require Import ConstructiveEpsilon.
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
Import Pred (cv, cv_sym, cv_trans, cv_ren).
From ImpredToy Require Import Codes.
Set Universe Polymorphism.
Set Primitive Projections.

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
(* the annotations are ignored *)
Definition toI (p f : term) : Prop := exists A R x, inhabited ([p ⤳* tAccIntro A R x f]).
Lemma toI_det p f f' : toI p f -> toI p f' -> f = f'.
Proof. intros (A&R&x&[H]) (A'&R'&x'&[H']); pose proof (Pred.wh_det _ _ _ H H' ltac:(constructor) ltac:(constructor)) as e; now injection e. Qed.
Lemma toI_ne p p' f : Pred.N0r p p' -> toI p f -> False.
Proof. intros [n n' H _ W _ _] (A&R&x&[K]); pose proof (Pred.wh_det _ _ _ H K (whnf_whne W) ltac:(constructor)); subst; inversion W. Qed.
Lemma toI_exp p p1 f : [p ⤳* p1] -> toI p1 f -> toI p f.
Proof. intros H (A&R&x&[K]); exists A, R, x; constructor; now etransitivity. Qed.
Lemma toI_ren D G (w : D ⊑ G) p f : toI p f -> toI (Rh w p) (Rh w f).
Proof. intros (A&R&x&[H]); exists (Rh w A), (Rh w R), (Rh w x); constructor; exact (Rh_red _ _ w _ (tAccIntro A R x f) H). Qed.
Lemma toI_wn p f : toI p f -> wn p.
Proof. intros (A&R&x&[H]); eexists; split; constructor; [|exact H]; constructor. Qed.

(** * The code of [A -> A -> PROP], and the orders given by its values *)
Lemma rv_comp L G V (a : code L G V) D (w : D ⊑ G) X (u : X ⊑ D) Y (y : Y ⊑ X) v : rv L a X (u ∘ w) Y y (rv L a D w X u v) = rv L a D w Y (y ∘ u) v.
Proof. destruct a; try reflexivity; apply Lr_comp. Qed.
Section Rel.
Context (L : leaf).
Definition cRi {G V} (a : code L G V) D (w : D ⊑ G) : code L D _ := cP L D G w _ a (vE a) _ (fun X (u : X ⊑ G) x (vx : V X u) _ => cT L X prop).
Definition cRel {G V} (a : code L G V) : code L G _ := cP L G G hid _ a (vE a) _ (fun D (w : D ⊑ G) y (vy : V D w) _ => cRi a D w).
(* these equivalences are structural *)
Lemma cRi_s {G V} (a : code L G V) {G' V'} (a' : code L G' V') D (w : D ⊑ G) D' (w' : D' ⊑ G') Y (z : Y ⊑ D) (z' : Y ⊑ D') : Eq (rl L a _ _ a') Y (z ∘ w) (z' ∘ w') -> Eq (srl L (cRi a D w) _ _ (cRi a' D' w')) Y z z'.
Proof. intros H; split; [exact H|split; [exact (Ks_v _ _ _ _ _ H)|]]; intros X u y vy y' vy' _ Z x k k1 k' k1'; repeat split. Qed.
Lemma cRel_s {G V} (a : code L G V) {G' V'} (a' : code L G' V') D (w : D ⊑ G) (w' : D ⊑ G') : Eq (rl L a _ _ a') D w w' -> Eq (srl L (cRel a) _ _ (cRel a')) D w w'.
Proof.
intros H; split; [exact H|split; [exact (Ks_v _ _ _ _ _ H)|]]; intros X u y vy y' vy' _ Y z k k1 k' k1'; cbv zeta.
assert (K : Eq (rl L a _ _ a') Y (z ∘ u ∘ w) (z ∘ u ∘ w')) by exact (Eq_rst _ _ _ _ _ _ _ _ _ (z ∘ u) H).
split; [|split; [|split]]; right; apply cRi_s; exact K.
Qed.
Lemma cRel_Eq {G V} (a : code L G V) {G' V'} (a' : code L G' V') D (w : D ⊑ G) (w' : D ⊑ G') : Eq (rl L a _ _ a') D w w' -> Eq (rl L (cRel a) _ _ (cRel a')) D w w'.
Proof. intros H; right; now apply cRel_s. Qed.
Definition ordr {G V} (a : code L G V) := forall D (w : D ⊑ G) y (vy : V D w), vK a D w y vy -> forall x (vx : V D w), vK a D w x vx -> rel D.
Definition ord {G V} (a : code L G V) (vR : (fun D (w : D ⊑ G) => forall X (u : X ⊑ D) b (v : V X (u ∘ w)), vK a X (u ∘ w) b v -> forall Y (y : Y ⊑ X) b' (v' : V Y (y ∘ (u ∘ w))), vK a Y (y ∘ (u ∘ w)) b' v' -> rel Y) G hid) : ordr a :=
  fun D w y vy ky x vx kx => vR D w y vy ky D hid x vx kx.
(* two orders agree on related arguments *)
Definition oeq {G V} (a : code L G V) (R : ordr a) {G' V'} (a' : code L G' V') (R' : ordr a') D (w : D ⊑ G) (w' : D ⊑ G') : Prop :=
  Eq (rl L a _ _ a') D w w' /\ forall X (u : X ⊑ D) y vy y' vy' x vx x' vx' ky kx ky' kx', E (rl L a _ _ a') X (u ∘ w) (u ∘ w') y vy y' vy' -> E (rl L a _ _ a') X (u ∘ w) (u ∘ w') x vx x' vx' ->
    cand (R X (u ∘ w) y vy ky x vx kx) /\ cand (R' X (u ∘ w') y' vy' ky' x' vx' kx') /\ eqr (R X (u ∘ w) y vy ky x vx kx) (R' X (u ∘ w') y' vy' ky' x' vx' kx').
Lemma ord_oeq {G V} (a : code L G V) vR {G' V'} (a' : code L G' V') vR' D (w : D ⊑ G) (w' : D ⊑ G') t t' : Eq (rl L a _ _ a') D w w' ->
  E (rl L (cRel a) _ _ (cRel a')) D w w' t (rv L (cRel a) G hid D w vR) t' (rv L (cRel a') G' hid D w' vR') -> oeq a (ord a vR) a' (ord a' vR') D w w'.
Proof.
intros Ha H; apply (Se L _ _ _ _ _ (cRel_s _ _ _ _ _ Ha)) in H; split; [exact Ha|]; intros X u y vy y' vy' x vx x' vx' ky kx ky' kx' Hy Hx; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u Ha) as Hu.
assert (Kh : forall G V (a : code L G V) (w : X ⊑ G) b v, vK a X w b v -> vK a X w (Rh (@hid X) b) (rv L a X w X hid v)).
{ intros G1 V1 a1 w1 b v K; rewrite Rh_id; destruct a1; try exact K; unfold vK in *; cbn in *; rewrite Lr_id; exact K. }
destruct (H X u _ _ _ _ Hy X hid ky (Kh _ _ _ _ _ _ ky) ky' (Kh _ _ _ _ _ _ ky')) as [K _]; cbv zeta in K; apply (Se L (cRi a X (u ∘ w)) (cRi a' X (u ∘ w')) _ _ _ (cRi_s a a' X (u ∘ w) X (u ∘ w') X hid hid Hu)) in K.
destruct (K X hid _ _ _ _ Hx X hid kx (Kh _ _ _ _ _ _ kx) kx' (Kh _ _ _ _ _ _ kx')) as [K1 _]; exact (proj2 K1).
Qed.
Lemma oeq_rst {G V} (a : code L G V) R {G' V'} (a' : code L G' V') R' D (w : D ⊑ G) (w' : D ⊑ G') X (u : X ⊑ D) : oeq a R a' R' D w w' -> oeq a R a' R' X (u ∘ w) (u ∘ w').
Proof. intros [H K]; split; [exact (Eq_rst _ _ _ _ _ _ _ _ _ u H)|]; intros Y y; exact (K Y (y ∘ u)). Qed.

(** * Accessibility proofs: neutral, or introductions *)
Notation app2 f y r := (tApp (tApp f y) r).
Inductive AccC {G V} (a : code L G V) (R : ordr a) D (w : D ⊑ G) x (v : V D w) p p' : Prop :=
| acN : Pred.N0r p p' -> AccC a R D w x v p p'
| acI f f' : toI p f -> toI p' f' -> cv p p' ->
    (forall X (u : X ⊑ D) y (vy : V X (u ∘ w)) (ky : vK a X (u ∘ w) y vy) (kx : vK a X (u ∘ w) (Rh u x) (rv L a D w X u v)) y' vy' r r',
       E (rl L a _ _ a) X (u ∘ w) (u ∘ w) y vy y' vy' -> R X (u ∘ w) y vy ky _ _ kx X hid r r' ->
       AccC a R X (u ∘ w) y vy (app2 (Rh u f) y r) (app2 (Rh u f') y' r')) -> AccC a R D w x v p p'.
Lemma vK_rst {G V} (a : code L G V) D (w : D ⊑ G) X (u : X ⊑ D) x v : Eq (rl L a _ _ a) D w w -> vK a D w x v -> vK a X (u ∘ w) (Rh u x) (rv L a D w X u v).
Proof. intros H K; exact (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ H K). Qed.
(* it only depends on the type, the order and the index up to equivalence *)
Theorem AccC_eq {G V} (a : code L G V) R {G' V'} (a' : code L G' V') R' D (w : D ⊑ G) x v p p' : AccC a R D w x v p p' ->
  forall (w' : D ⊑ G') x' v', oeq a R a' R' D w w' -> E (rl L a _ _ a') D w w' x v x' v' -> AccC a' R' D w' x' v' p p'.
Proof.
induction 1 as [D w x v p p' N|D w x v p p' f f' H H' Hc _ IH]; intros w' x' v' HR Hx; [now apply acN|].
apply (acI _ _ _ _ _ _ _ _ f f' H H' Hc); intros X u y vy ky kx y1 vy1 r r' Hy Hr.
pose proof (oeq_rst _ _ _ _ _ _ _ _ u HR) as HRu; pose proof (proj1 HRu) as Hu; pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ (proj1 HR) Hx) as Hxu.
destruct (e_from _ _ _ Hu ky) as [v0 M0]; destruct (e_from _ _ _ Hu (e_r _ _ _ (q_r _ _ _ Hu) Hy)) as [v1 M1].
pose proof (e_trans _ _ _ _ Hu (q_sym _ _ _ Hu) (e_trans _ _ _ _ Hu (q_r _ _ _ Hu) M0 Hy) (e_sym _ _ _ Hu M1)) as Hy0.
pose proof (e_l _ _ _ Hu M0) as k0; pose proof (e_l _ _ _ Hu Hxu) as kx0.
refine (IH X u y v0 k0 kx0 y1 v1 r r' Hy0 _ _ y vy HRu M0).
exact (proj2 (proj2 (proj2 (proj2 HR X u _ _ _ _ _ _ _ _ k0 kx0 ky kx M0 Hxu)) X hid r r') Hr).
Qed.
Section Cand.
Context {G V} (a : code L G V) (R : ordr a).
Lemma AccC_mono D (w : D ⊑ G) x v p p' : oeq a R a R D w w -> vK a D w x v -> AccC a R D w x v p p' ->
  forall X (u : X ⊑ D), AccC a R X (u ∘ w) (Rh u x) (rv L a D w X u v) (Rh u p) (Rh u p').
Proof.
intros HR Hx [N|f f' H H' Hc K] X u; [apply acN; now apply Pred.N0_ren|].
apply (acI _ _ _ _ _ _ _ _ (Rh u f) (Rh u f')); [now apply toI_ren|now apply toI_ren|now apply cv_Rh|].
intros Y y z vz kz kx z' vz' r r' Hz Hr; rewrite !Rh_comp.
assert (A : forall x0 (v0 : V Y (y ∘ u ∘ w)), x0 = Rh (y ∘ u) x -> v0 = rv L a D w Y (y ∘ u) v -> forall kx0 : vK a Y (y ∘ u ∘ w) x0 v0, R Y (y ∘ u ∘ w) z vz kz x0 v0 kx0 Y hid r r' ->
  AccC a R Y (y ∘ u ∘ w) z vz (app2 (Rh (y ∘ u) f) z r) (app2 (Rh (y ∘ u) f') z' r')).
{ intros x0 v0 -> -> kx0 Hr0; exact (K Y (y ∘ u) z vz kz kx0 z' vz' r r' Hz Hr0). }
exact (A _ _ (Rh_comp _ _ _ _ _ _) (rv_comp _ _ _ a _ w _ u _ y v) kx Hr).
Qed.
Lemma AccC_sym D (w : D ⊑ G) x v p p' : AccC a R D w x v p p' -> oeq a R a R D w w -> AccC a R D w x v p' p.
Proof.
induction 1 as [D w x v p p' N|D w x v p p' f f' H H' Hc K IH]; intros HR; [apply acN; now apply Pred.N0_sym|].
apply (acI _ _ _ _ _ _ _ _ f' f H' H (cv_sym _ _ Hc)); intros X u y vy ky kx y' vy' r r' Hy Hr.
pose proof (oeq_rst _ _ _ _ _ _ _ _ u HR) as HRu; pose proof (proj1 HRu) as Hu; pose proof (e_sym _ _ _ Hu Hy) as Hy'; pose proof (e_r _ _ _ Hu Hy) as ky'.
destruct (proj2 HR X u _ _ _ _ _ _ _ _ ky kx ky' kx Hy kx) as (C&C'&He).
exact (AccC_eq _ _ _ _ _ _ _ _ _ _ (IH X u y' vy' ky' kx y vy r' r Hy' (c_sym _ C' X hid _ _ (proj1 (He X hid _ _) Hr)) HRu) _ _ _ HRu Hy').
Qed.
Lemma AccC_trans D (w : D ⊑ G) x v p p' : AccC a R D w x v p p' -> forall p'', oeq a R a R D w w -> AccC a R D w x v p' p'' -> AccC a R D w x v p p''.
Proof.
induction 1 as [D w x v p p' N|D w x v p p' f f' H H' Hc K IH]; intros p'' HR [N1|g g' M M' Hc' K']; [apply acN; now apply (Pred.N0_trans _ p')|exfalso..|].
- exact (toI_ne _ _ _ (Pred.N0_sym _ _ N) M).
- exact (toI_ne _ _ _ N1 H').
- pose proof (toI_det _ _ _ H' M); subst g.
  apply (acI _ _ _ _ _ _ _ _ f g' H M' (cv_trans _ _ _ Hc Hc')); intros X u y vy ky kx y' vy' r r' Hy Hr.
  pose proof (oeq_rst _ _ _ _ _ _ _ _ u HR) as HRu; destruct (proj2 HR X u _ _ _ _ _ _ _ _ ky kx ky kx ky kx) as (C&_&_).
  exact (IH X u y vy ky kx y vy r r ky (c_trans _ C X hid _ _ _ Hr (c_sym _ C X hid _ _ Hr)) _ HRu (K' X u y vy ky kx y' vy' r r' Hy Hr)).
Qed.
Lemma AccC_exp D (w : D ⊑ G) x v p p1 p' p1' : [p ⤳* p1] -> [p' ⤳* p1'] -> AccC a R D w x v p1 p1' -> AccC a R D w x v p p'.
Proof.
intros H H' [N|f f' M M' Hc K]; [apply acN; now apply (Pred.N0_exp _ p1 _ p1')|].
exact (acI _ _ _ _ _ _ _ _ f f' (toI_exp _ _ _ H M) (toI_exp _ _ _ H' M') (Pred.cv_exp _ _ _ _ H H' Hc) K).
Qed.
Lemma AccC_esc D (w : D ⊑ G) x v p p' : AccC a R D w x v p p' -> cv p p'.
Proof. intros [N|f f' _ _ Hc _]; [now apply Pred.N0_esc|exact Hc]. Qed.
(* the relation at a given index *)
Definition AccRel x (v : V G hid) : rel G := fun D w p p' => AccC a R D w (Rh w x) (rv L a G hid D w v) p p'.
Theorem AccRel_cand x v : oeq a R a R G hid hid -> vK a G hid x v -> cand (AccRel x v).
Proof.
intros HR Hx; assert (HRw : forall D (w : D ⊑ G), oeq a R a R D w w) by (intros D w; exact (oeq_rst _ _ _ _ _ _ _ _ w HR)).
constructor; unfold AccRel; intros D w; pose proof (vK_rst _ _ _ _ w _ _ (proj1 HR) Hx) as Hw; change (vK a D w (Rh w x) (rv L a G hid D w v)) in Hw.
- intros p p' H; exact (AccC_sym _ _ _ _ _ _ H (HRw D w)).
- intros p p' p'' H; exact (AccC_trans _ _ _ _ _ _ H _ (HRw D w)).
- intros X u p p' H; pose proof (AccC_mono _ _ _ _ _ _ (HRw D w) Hw H X u) as K; rewrite Rh_comp in K; pose proof (rv_comp _ _ _ a _ hid _ w _ u v) as e.
  refine (eq_ind _ (fun z : V X (u ∘ w) => AccC a R X (u ∘ w) (Rh (u ∘ w) x) z (Rh u p) (Rh u p')) K _ e).
- intros p p' W W' Hc; apply acN; now apply Pred.N0_whne.
- intros p p1 p' p1'; apply AccC_exp.
- intros p p'; apply AccC_esc.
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
refine (AccC_eq _ _ _ _ _ _ _ _ _ _ K _ _ _ _ (e_sym _ _ _ (proj1 HRu) Hu')).
split; [exact (q_sym _ _ _ (proj1 HRu))|]; intros Y y b vb b' vb' z vz z' vz' kb kz kb' kz' Hb Hz; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y (q_sym _ _ _ (proj1 HRu))) as Hy.
destruct (proj2 HRu Y y _ _ _ _ _ _ _ _ kb' kz' kb kz (e_sym _ _ _ Hy Hb) (e_sym _ _ _ Hy Hz)) as (C&C'&He); exact (conj C' (conj C (eqr_sym _ _ _ He))).
Qed.

(** * The same relation, in an extended context *)
Section Wk.
Context {G V} (a : code L G V) (R : ordr a).
Definition AccW D (w : D ⊑ G) x (v : V D w) : rel D := fun X u p p' => AccC a R X (u ∘ w) (Rh u x) (rv L a D w X u v) p p'.
Lemma AccC_tr D (w : D ⊑ G) x v x' v' p p' : x = x' -> v = v' -> AccC a R D w x v p p' -> AccC a R D w x' v' p p'.
Proof. intros -> ->; exact (fun H => H). Qed.
Lemma AccW_cand D (w : D ⊑ G) x v : oeq a R a R G hid hid -> vK a D w x v -> cand (AccW D w x v).
Proof.
intros HR Hx; assert (HRw : forall X (u : X ⊑ G), oeq a R a R X u u) by (intros X u; exact (oeq_rst _ _ _ _ _ _ _ _ u HR)).
constructor; unfold AccW; intros X u; pose proof (vK_rst _ _ _ _ u _ _ (proj1 (HRw D w)) Hx) as Hu.
- intros p p' H; exact (AccC_sym _ _ _ _ _ _ _ _ H (HRw _ _)).
- intros p p' p'' H; exact (AccC_trans _ _ _ _ _ _ _ _ H _ (HRw _ _)).
- intros Y y p p' H; refine (AccC_tr _ _ _ _ _ _ _ _ (Rh_comp _ _ _ _ _ _) (rv_comp _ _ _ a _ w _ u _ y v) (AccC_mono _ _ _ _ _ _ _ _ (HRw _ _) Hu H Y y)).
- intros p p' W W' Hc; apply acN; now apply Pred.N0_whne.
- intros p p1 p' p1'; apply AccC_exp.
- intros p p'; apply AccC_esc.
Qed.
(* the arguments of introductions *)
Definition InvW D (w : D ⊑ G) x (v : V D w) : rel D := fun X u f f' => forall Y (y : Y ⊑ X) z (vz : V Y (y ∘ u ∘ w)) (kz : vK a Y (y ∘ u ∘ w) z vz)
  (kx : vK a Y (y ∘ u ∘ w) (Rh (y ∘ u) x) (rv L a D w Y (y ∘ u) v)) z' vz' r r',
  E (rl L a _ _ a) Y (y ∘ u ∘ w) (y ∘ u ∘ w) z vz z' vz' -> R Y (y ∘ u ∘ w) z vz kz _ _ kx Y hid r r' -> AccC a R Y (y ∘ u ∘ w) z vz (app2 (Rh y f) z r) (app2 (Rh y f') z' r').
Lemma ordr_tr X (w : X ⊑ G) y vy ky x x' v v' (ex : x = x') (ev : v = v') (kx : vK a X w x v) (kx' : vK a X w x' v') :
  exists k, forall r r', R X w y vy ky x' v' kx' X hid r r' -> R X w y vy ky x v k X hid r r'.
Proof. subst; exists kx'; auto. Qed.
Lemma AccW_inv D (w : D ⊑ G) x v X (u : X ⊑ D) p p' f f' : AccW D w x v X u p p' -> toI p f -> toI p' f' -> InvW D w x v X u f f'.
Proof.
intros [N|g g' H H' _ K] Hf Hf'; [destruct (toI_ne _ _ _ N Hf)|]; pose proof (toI_det _ _ _ H Hf); pose proof (toI_det _ _ _ H' Hf'); subst g g'.
intros Y y z vz kz kx z' vz' r r' Hz Hr.
assert (A : forall x0 (v0 : V Y (y ∘ u ∘ w)), x0 = Rh (y ∘ u) x -> v0 = rv L a D w Y (y ∘ u) v ->
  (forall kx0 : vK a Y (y ∘ u ∘ w) x0 v0, R Y (y ∘ u ∘ w) z vz kz x0 v0 kx0 Y hid r r' -> AccC a R Y (y ∘ u ∘ w) z vz (app2 (Rh y f) z r) (app2 (Rh y f') z' r')) ->
  AccC a R Y (y ∘ u ∘ w) z vz (app2 (Rh y f) z r) (app2 (Rh y f') z' r')).
{ intros x0 v0 -> -> K0; exact (K0 kx Hr). }
exact (A _ _ (Rh_comp _ _ _ _ _ _) (rv_comp _ _ _ a _ w _ u _ y v) (fun kx0 Hr0 => K Y y z vz kz kx0 z' vz' r r' Hz Hr0)).
Qed.
Lemma AccW_in D (w : D ⊑ G) x v X (u : X ⊑ D) p p' f f' : InvW D w x v X u f f' -> toI p f -> toI p' f' -> cv p p' -> AccW D w x v X u p p'.
Proof.
intros K Hf Hf' Hc; refine (acI _ _ _ _ _ _ _ _ f f' Hf Hf' Hc _); intros Y y z vz kz kx z' vz' r r' Hz Hr.
assert (A : forall x0 (v0 : V Y (y ∘ u ∘ w)), x0 = Rh (y ∘ u) x -> v0 = rv L a D w Y (y ∘ u) v ->
  forall kx0 : vK a Y (y ∘ u ∘ w) x0 v0, R Y (y ∘ u ∘ w) z vz kz x0 v0 kx0 Y hid r r' -> AccC a R Y (y ∘ u ∘ w) z vz (app2 (Rh y f) z r) (app2 (Rh y f') z' r')).
{ intros x0 v0 -> -> kx0 Hr0; exact (K Y y z vz kz kx0 z' vz' r r' Hz Hr0). }
exact (A _ _ (Rh_comp _ _ _ _ _ _) (rv_comp _ _ _ a _ w _ u _ y v) kx Hr).
Qed.
End Wk.
Lemma AccW_eq {G V} (a : code L G V) R {G' V'} (a' : code L G' V') R' D (w : D ⊑ G) (w' : D ⊑ G') x v x' v' : oeq a R a' R' D w w' -> oeq a' R' a R D w' w ->
  E (rl L a _ _ a') D w w' x v x' v' -> eqr (AccW a R D w x v) (AccW a' R' D w' x' v').
Proof.
intros HR HR' Hx X u p p'; pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ (proj1 HR) Hx) as Hu; split; intros K.
- exact (AccC_eq _ _ _ _ _ _ _ _ _ _ K _ _ _ (oeq_rst _ _ _ _ _ _ _ _ u HR) Hu).
- refine (AccC_eq _ _ _ _ _ _ _ _ _ _ K _ _ _ (oeq_rst _ _ _ _ _ _ _ _ u HR') (e_sym _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ u (proj1 HR)) Hu)).
Qed.
Lemma oeq_sym {G V} (a : code L G V) R {G' V'} (a' : code L G' V') R' D (w : D ⊑ G) (w' : D ⊑ G') : oeq a R a' R' D w w' -> oeq a' R' a R D w' w.
Proof.
intros [Ha H]; split; [exact (q_sym _ _ _ Ha)|]; intros Y y b vb b' vb' z vz z' vz' kb kz kb' kz' Hb Hz; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y (q_sym _ _ _ Ha)) as Hy.
destruct (H Y y _ _ _ _ _ _ _ _ kb' kz' kb kz (e_sym _ _ _ Hy Hb) (e_sym _ _ _ Hy Hz)) as (C&C'&He); exact (conj C' (conj C (eqr_sym _ _ _ He))).
Qed.
(* orders are natural *)
Lemma ord_nat {G V} (a : code L G V) vR t : Eq (rl L a _ _ a) G hid hid -> E (rl L (cRel a) _ _ (cRel a)) G hid hid t vR t vR ->
  forall X (w : X ⊑ G) y vy ky x vx kx Y (z : Y ⊑ X) k1 kx1, eqr (rst z (ord a vR X w y vy ky x vx kx)) (ord a vR Y (z ∘ w) (Rh z y) (rv L a X w Y z vy) k1 (Rh z x) (rv L a X w Y z vx) kx1).
Proof.
intros Ha H X w y vy ky x vx kx Y z k1 kx1; apply (Se L _ _ _ _ _ (cRel_s _ _ _ _ _ Ha)) in H; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ w Ha) as Hw; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ z Hw) as Hz.
assert (kh : vK a X w (Rh hid x) (rv L a X w X hid vx)) by exact (vK_rst _ _ _ _ hid _ _ Hw kx).
destruct (H X w _ _ _ _ ky Y z ky k1 ky k1) as (_&K2&_&_); cbv zeta in K2; apply (Se L (cRi a X w) (cRi a Y (z ∘ w)) _ _ _ (cRi_s a a X w Y (z ∘ w) Y z hid Hz)) in K2.
(* inside [vR X w y], from [X] to [Y] *)
destruct (H X w _ _ _ _ ky X hid ky (vK_rst _ _ _ _ hid _ _ Hw ky) ky (vK_rst _ _ _ _ hid _ _ Hw ky)) as (K0&_); cbv zeta in K0; apply (Se L (cRi a X w) (cRi a X w) _ _ _ (cRi_s a a X w X w X hid hid Hw)) in K0.
destruct (K0 X hid _ _ _ _ kx Y z kx kx1 kx kx1) as (_&L1&_); cbv zeta in L1.
destruct (K2 Y hid _ _ _ _ kx1 Y hid kx1 (vK_rst _ _ _ _ hid _ _ Hz kx1) kx1 (vK_rst _ _ _ _ hid _ _ Hz kx1)) as (L2&_); cbv zeta in L2.
exact (eqr_trans _ _ _ _ (proj2 (proj2 (proj2 L1))) (proj2 (proj2 (proj2 L2)))).
Qed.

(** * The domain of the recursion on proofs: a single constructor, without neutral terms *)
Section Dom.
Context {G V} (a : code L G V) (R : ordr a).
Inductive dom D (w : D ⊑ G) x (v : V D w) p : Prop :=
| dom_in : wn p -> (forall f, toI p f -> forall X (u : X ⊑ D) y vy (ky : vK a X (u ∘ w) y vy) (kx : vK a X (u ∘ w) (Rh u x) (rv L a D w X u v)) r, R X (u ∘ w) y vy ky _ _ kx X hid r r ->
       dom X (u ∘ w) y vy (app2 (Rh u f) y r)) -> dom D w x v p.
Lemma AccC_dom D (w : D ⊑ G) x v p p' : AccC a R D w x v p p' -> dom D w x v p.
Proof.
induction 1 as [D w x v p p' N|D w x v p p' f f' H _ _ _ IH].
- split; [destruct N as [n n' H _ W _ _]; exists n; split; constructor; [now apply whnf_whne|exact H]|intros f K; destruct (toI_ne _ _ _ N K)].
- split; [exact (toI_wn _ _ H)|]; intros g K X u y vy ky kx r Hr; pose proof (toI_det _ _ _ H K); subst g; exact (IH X u y vy ky kx y vy r r ky Hr).
Qed.
End Dom.
End Rel.
