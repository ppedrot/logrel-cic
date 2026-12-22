(* The interpretation of equality: a relation between proofs, neutral or not, without values. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
Import Pred (cv, cv_sym, cv_trans, cv_ren).
From ImpredToy Require Import Codes AccRel.
Set Universe Polymorphism.
Set Primitive Projections.

(** * Evaluation of a proof to reflexivity *)
(* the annotations are ignored *)
Definition isR (p : term) : Prop := exists A x, inhabited ([p ⤳* tRefl A x]).
Lemma isR_ne p p' : Pred.N0r p p' -> isR p -> False.
Proof. intros [n n' H _ W _ _] (A&x&[K]); pose proof (Pred.wh_det _ _ _ H K (whnf_whne W) ltac:(constructor)); subst; inversion W. Qed.
Lemma isR_exp p p1 : [p ⤳* p1] -> isR p1 -> isR p.
Proof. intros H (A&x&[K]); exists A, x; constructor; now etransitivity. Qed.
Lemma isR_ren D G (w : D ⊑ G) p : isR p -> isR (Rh w p).
Proof. intros (A&x&[H]); exists (Rh w A), (Rh w x); constructor; exact (Rh_red _ _ w _ (tRefl A x) H). Qed.
Lemma isR_refl A x : isR (tRefl A x). Proof. exists A, x; constructor; reflexivity. Qed.
Lemma isR_wn p : isR p -> wn p.
Proof. intros (A&x&[H]); eexists; split; constructor; [|exact H]; constructor. Qed.
(* two normalizing such proofs are convertible, whatever their annotations *)
Lemma refl_dred A x u : [tRefl A x ⇶* u] -> exists A' x', u = tRefl A' x'.
Proof.
intros H; remember (tRefl A x) as t eqn:e; revert A x e; induction H as [|t t1 u H _ IH]; intros A x e; subst; [now exists A, x|].
inversion H; subst; exact (IH _ _ eq_refl).
Qed.
Lemma isR_cv p p' : isR p -> isR p' -> cv p p -> cv p' p' -> cv p p'.
Proof.
intros (A&x&[R]) (A'&x'&[R']) K K'; destruct (Pred.cv_red _ _ _ _ R R K) as [[u ? [N1 D1] _ _]], (Pred.cv_red _ _ _ _ R' R' K') as [[u' ? [N2 D2] _ _]].
refine (Pred.cv_exp _ _ _ _ R R' _); constructor; exists u u'; [now split|now split|].
destruct (refl_dred _ _ _ N1) as (?&?&->), (refl_dred _ _ _ N2) as (?&?&->); apply NormalEq.eqnf_tRefl.
Qed.
(* it is decidable, for a term with a weak-head normal form *)
Lemma wn_ne p p' : Pred.N0r p p' -> wn p.
Proof. intros [n n' H _ W _ _]; exists n; split; constructor; [now constructor|exact H]. Qed.
Definition isR_dec p (H : wn p) : { isR p } + { ~ isR p }.
Proof.
destruct (wh p H) as (u&W&R).
assert (N : (forall A x, u <> tRefl A x) -> ~ isR p).
{ intros K (A&x&[R']); exact (K A x (Pred.wh_det _ _ _ R R' W ltac:(constructor))). }
destruct u; try (right; apply N; intros; discriminate); left; eexists; eexists; constructor; exact R.
Defined.

(** * Equality proofs: neutral, or reflexivity when the two sides are related *)
Section Rel.
Context (L : leaf).
Definition IdRel {G V} (a : code L G V) x v y v' : rel G := fun D w t t' => Pred.N0r t t' \/
  (cv t t' /\ isR t /\ isR t' /\ E (rl L a _ _ a) D w w (Rh w x) (rv L a G hid D w v) (Rh w y) (rv L a G hid D w v')).
Lemma E_step {G V} (a : code L G V) {G' V'} (a' : code L G' V') D (w : D ⊑ G) (w' : D ⊑ G') X (u : X ⊑ D) x v x' v' : Eq (rl L a _ _ a') D w w' ->
  E (rl L a _ _ a') D w w' (Rh w x) (rv L a G hid D w v) (Rh w' x') (rv L a' G' hid D w' v') ->
  E (rl L a _ _ a') X (u ∘ w) (u ∘ w') (Rh (u ∘ w) x) (rv L a G hid X (u ∘ w) v) (Rh (u ∘ w') x') (rv L a' G' hid X (u ∘ w') v').
Proof.
intros Ha Hx; pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ Ha Hx) as Hu; rewrite !Rh_comp in Hu.
pose proof (rv_comp _ _ _ a _ hid _ w _ u v) as e; pose proof (rv_comp _ _ _ a' _ hid _ w' _ u v') as e'.
refine (eq_ind _ (fun z : V X (u ∘ w) => E (rl L a _ _ a') X (u ∘ w) (u ∘ w') _ z _ _) _ _ e); exact (eq_ind _ (fun z : V' X (u ∘ w') => E (rl L a _ _ a') X (u ∘ w) (u ∘ w') _ _ _ z) Hu _ e').
Qed.
Lemma IdRel_cand {G V} (a : code L G V) x v y v' : Eq (rl L a _ _ a) G hid hid -> cand (IdRel a x v y v').
Proof.
intros Ha; assert (Hw : forall D (w : D ⊑ G), Eq (rl L a _ _ a) D w w) by (intros D w; exact (Eq_rst _ _ _ _ _ _ _ _ _ w Ha)).
constructor; intros D w.
- intros t t' [H|(H&K&K'&HE)]; [left; now apply Pred.N0_sym|right; split; [now apply cv_sym|auto]].
- intros t t' t'' [H|(H&K&K'&HE)] [H1|(H1&K1&K1'&_)].
  + left; exact (Pred.N0_trans _ _ _ H H1).
  + destruct (isR_ne _ _ (Pred.N0_sym _ _ H) K1).
  + destruct (isR_ne _ _ H1 K').
  + right; split; [exact (cv_trans _ _ _ H H1)|auto].
- intros X u t t' [H|(H&K&K'&HE)]; [left; exact (c_mono _ (N0_cand G) D w X u _ _ H)|right].
  split; [exact (cv_Rh _ _ u _ _ H)|split; [now apply isR_ren|split; [now apply isR_ren|exact (E_step a a D w w X u _ _ _ _ (Hw D w) HE)]]].
- intros t t' W W' H; left; now apply Pred.N0_whne.
- intros t t1 t' t1' R R' [H|(H&K&K'&HE)]; [left; exact (Pred.N0_exp _ _ _ _ R R' H)|right].
  split; [exact (Pred.cv_exp _ _ _ _ R R' H)|split; [exact (isR_exp _ _ R K)|split; [exact (isR_exp _ _ R' K')|exact HE]]].
- intros t t' [H|(H&_)]; [now apply Pred.N0_esc|exact H].
Qed.
(* it depends on the type and on the two sides only up to equivalence *)
Theorem IdRel_eq {G V} (a : code L G V) x v y v' {G' V'} (a' : code L G' V') x1 v1 y1 v1' D (w : D ⊑ G) (w' : D ⊑ G') : Eq (rl L a _ _ a') D w w' ->
  E (rl L a _ _ a') D w w' (Rh w x) (rv L a G hid D w v) (Rh w' x1) (rv L a' G' hid D w' v1) ->
  E (rl L a _ _ a') D w w' (Rh w y) (rv L a G hid D w v') (Rh w' y1) (rv L a' G' hid D w' v1') -> eqr (rst w (IdRel a x v y v')) (rst w' (IdRel a' x1 v1 y1 v1')).
Proof.
intros Ha Hx Hy X u p p'; unfold rst, IdRel; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u Ha) as Hu.
pose proof (E_step a a' D w w' X u _ _ _ _ Ha Hx) as Ex; pose proof (E_step a a' D w w' X u _ _ _ _ Ha Hy) as Ey.
split; (intros [H|(H&K&K'&HE)]; [now left|right; split; [exact H|split; [exact K|split; [exact K'|]]]]).
- exact (e_trans _ _ _ _ (q_sym _ _ _ Hu) Hu (e_sym _ _ _ Hu Ex) (e_trans _ _ _ _ (q_l _ _ _ Hu) Hu HE Ey)).
- exact (e_trans _ _ _ _ Hu (q_sym _ _ _ Hu) Ex (e_trans _ _ _ _ (q_r _ _ _ Hu) (q_sym _ _ _ Hu) HE (e_sym _ _ _ Hu Ey))).
Qed.
End Rel.
