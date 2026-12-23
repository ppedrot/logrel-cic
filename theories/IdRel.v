(* The interpretation of equality: a relation between proofs, neutral or not, without values. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel.
Set Universe Polymorphism.
Set Primitive Projections.
Section Gt.
Context {GT : GenTyping}.

(** * Evaluation of a proof to reflexivity *)
(* the annotations are ignored, up to conversion *)
Definition isRu (p : term) : Prop := exists A x, inhabited ([p ⤳* tRefl A x]).
Inductive isR (G : context) (A0 x0 y0 p : term) : Prop := mkR A x :
  trd G (tId A0 x0 y0) p (tRefl A x) -> Tcv G A0 A -> tcv G A0 x0 x -> tcv G A0 x0 y0 -> isR G A0 x0 y0 p.
Lemma isR_u G A0 x0 y0 p : isR G A0 x0 y0 p -> isRu p.
Proof. intros [A x H]; exists A, x; exact (trd_red _ _ _ _ H). Qed.
Lemma isRu_ne G T p p' : N0r G T p p' -> isRu p -> False.
Proof. intros H (A&x&[K]); destruct (N0_whd _ _ _ _ H) as (n&n'&[L]&_&[W]&_); pose proof (Pred.wh_det _ _ _ L K (whnf_whne W) ltac:(constructor)); subst; inversion W. Qed.
Lemma isR_ne G T p p' A0 x0 y0 : N0r G T p p' -> isR G A0 x0 y0 p -> False.
Proof. intros H H'; exact (isRu_ne _ _ _ _ H (isR_u _ _ _ _ _ H')). Qed.
Lemma isR_exp G A0 x0 y0 p p1 : trd G (tId A0 x0 y0) p p1 -> isR G A0 x0 y0 p1 -> isR G A0 x0 y0 p.
Proof. intros H [A x K HA Hx Hy]; exists A x; auto; exact (trd_trans _ _ _ _ _ H K). Qed.
Lemma isR_ren D G (w : D ⊑ G) A0 x0 y0 p : isR G A0 x0 y0 p -> isR D (Rh w A0) (Rh w x0) (Rh w y0) (Rh w p).
Proof.
intros [A x H HA Hx Hy]; exists (Rh w A) (Rh w x); [exact (trd_Rh _ _ w _ _ _ H)|exact (Tcv_Rh _ _ w _ _ HA)|exact (tcv_Rh _ _ w _ _ _ Hx)|exact (tcv_Rh _ _ w _ _ _ Hy)].
Qed.
Lemma isRu_wn p : isRu p -> wn p.
Proof. intros (A&x&[H]); eexists; split; constructor; [|exact H]; constructor. Qed.
Lemma isR_cvt G A0 x0 y0 A1 x1 y1 p : isR G A0 x0 y0 p -> Tcv G A0 A1 -> tcv G A0 x0 x1 -> tcv G A0 y0 y1 -> isR G A1 x1 y1 p.
Proof.
intros [A x H HA Hx Hy] KA Kx Ky; exists A x; [exact (trd_conv _ _ _ _ _ H (Tcv_tm _ _ _ _ (tcv_id _ _ _ _ _ _ _ KA Kx Ky)))|exact (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ KA) HA)| |].
- exact (tcv_conv _ _ _ _ _ (tcv_trans _ _ _ _ _ (tcv_sym _ _ _ _ Kx) Hx) KA).
- exact (tcv_conv _ _ _ _ _ (tcv_trans _ _ _ _ _ (tcv_sym _ _ _ _ Kx) (tcv_trans _ _ _ _ _ Hy Ky)) KA).
Qed.
(* two such proofs are convertible, whatever their annotations *)
Lemma isR_cv G A0 x0 y0 p p' : isR G A0 x0 y0 p -> isR G A0 x0 y0 p' -> tcv G (tId A0 x0 y0) p p'.
Proof.
intros [A x H HA Hx Hy] [A' x' H' HA' Hx' _]; pose proof (Tcv_l _ _ _ HA) as KA; pose proof (tcv_refl _ _ _ _ Hx) as Kx.
pose proof (Tcv_tm _ _ _ _ (tcv_id _ _ _ _ _ _ _ KA Kx Hy)) as T.
exact (tcv_exp _ _ _ _ _ _ H H' (tcv_conv _ _ _ _ _ (tcv_trans _ _ _ _ _ (tcv_sym _ _ _ _ (tcv_rfl _ _ _ _ _ HA Hx)) (tcv_rfl _ _ _ _ _ HA' Hx')) T)).
Qed.
(* it is decidable, for a term with a weak-head normal form *)
Lemma wn_ne G T p p' : N0r G T p p' -> wn p.
Proof. intros H; destruct (N0_whd _ _ _ _ H) as (n&n'&[L]&_&[W]&_); exists n; split; constructor; [now constructor|exact L]. Qed.
Definition isRu_dec p (H : wn p) : { isRu p } + { ~ isRu p }.
Proof.
destruct (wh p H) as (u&W&R).
assert (N : (forall A x, u <> tRefl A x) -> ~ isRu p).
{ intros K (A&x&[R']); exact (K A x (Pred.wh_det _ _ _ R R' W ltac:(constructor))). }
destruct u; try (right; apply N; intros; discriminate); left; eexists; eexists; constructor; exact R.
Defined.

(** * Equality proofs: neutral, or reflexivity when the two sides are related *)
Section Rel.
Context (L : leaf).
Notation IdT a w x y := (tId (ty a _ w) (Rh w x) (Rh w y)).
Lemma IdT_Rh {G V} (a : code L G V) D (w : D ⊑ G) x y X (u : X ⊑ D) : Rh u (IdT a w x y) = IdT a (u ∘ w) x y.
Proof. rewrite <- (fn (ty a) D w X u), <- !Rh_comp; reflexivity. Qed.
Definition idf {G V} (a : code L G V) (x y : term) : fam G.
Proof. refine (mkF (fun D w => IdT a w x y) _); intros D w X u; constructor; apply IdT_Rh. Defined.
Definition IdRel {G V} (a : code L G V) x v y v' : rel G := fun D w t t' => N0r D (IdT a w x y) t t' \/
  (tcv D (IdT a w x y) t t' /\ isR D (ty a D w) (Rh w x) (Rh w y) t /\ isR D (ty a D w) (Rh w x) (Rh w y) t' /\ E (rl L a _ _ a) D w w (Rh w x) (rv L a G hid D w v) (Rh w y) (rv L a G hid D w v')).
Lemma E_step {G V} (a : code L G V) {G' V'} (a' : code L G' V') D (w : D ⊑ G) (w' : D ⊑ G') X (u : X ⊑ D) x v x' v' : Eq (rl L a _ _ a') D w w' ->
  E (rl L a _ _ a') D w w' (Rh w x) (rv L a G hid D w v) (Rh w' x') (rv L a' G' hid D w' v') ->
  E (rl L a _ _ a') X (u ∘ w) (u ∘ w') (Rh (u ∘ w) x) (rv L a G hid X (u ∘ w) v) (Rh (u ∘ w') x') (rv L a' G' hid X (u ∘ w') v').
Proof.
intros Ha Hx; pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ Ha Hx) as Hu; rewrite !Rh_comp in Hu.
pose proof (rv_comp _ _ _ a _ hid _ w _ u v) as e; pose proof (rv_comp _ _ _ a' _ hid _ w' _ u v') as e'.
refine (eq_ind _ (fun z : V X (u ∘ w) => E (rl L a _ _ a') X (u ∘ w) (u ∘ w') _ z _ _) _ _ e); exact (eq_ind _ (fun z : V' X (u ∘ w') => E (rl L a _ _ a') X (u ∘ w) (u ∘ w') _ _ _ z) Hu _ e').
Qed.
Lemma IdRel_cand {G V} (a : code L G V) x v y v' : Eq (rl L a _ _ a) G hid hid -> vK a G hid x v -> vK a G hid y v' -> cand (idf a x y) (IdRel a x v y v').
Proof.
intros Ha Hx Hy; assert (T0 : Tcv G (IdT a (@hid _ G) x y) (IdT a (@hid _ G) x y)).
{ rewrite !Rh_id; exact (Tcv_tm _ _ _ _ (tcv_id _ _ _ _ _ _ _ (Eq_ty _ _ _ Ha) (escape _ _ _ Ha Hx) (escape _ _ _ Ha Hy))). } assert (Hw : forall D (w : D ⊑ G), Eq (rl L a _ _ a) D w w) by (intros D w; exact (Eq_rst _ _ _ _ _ _ _ _ _ w Ha)).
constructor; intros D w.
- intros t t' [H|(H&K&K'&HE)]; [left; now apply N0_sym|right; split; [now apply tcv_sym|auto]].
- intros t t' t'' [H|(H&K&K'&HE)] [H1|(H1&K1&K1'&_)].
  + left; exact (N0_trans _ _ _ _ _ H H1).
  + destruct (isR_ne _ _ _ _ _ _ _ (N0_sym _ _ _ _ H) K1).
  + destruct (isR_ne _ _ _ _ _ _ _ H1 K').
  + right; split; [exact (tcv_trans _ _ _ _ _ H H1)|auto].
- intros X u t t' [H|(H&K&K'&HE)]; [left; exact (N0_fn (idf a x y) D w X u _ _ H)|right].
  pose proof (isR_ren _ _ u _ _ _ _ K) as M; pose proof (isR_ren _ _ u _ _ _ _ K') as M'; rewrite (fn (ty a) D w X u), !Rh_comp in M, M'.
  split; [exact (tcv_fn (idf a x y) D w X u _ _ H)|split; [exact M|split; [exact M'|exact (E_step a a D w w X u _ _ _ _ (Hw D w) HE)]]].
- intros t t' H; left; now apply N0_ne.
- intros t t1 t' t1' R R' [H|(H&K&K'&HE)]; [left; exact (N0_exp _ _ _ _ _ _ R R' H)|right].
  split; [exact (tcv_exp _ _ _ _ _ _ R R' H)|split; [exact (isR_exp _ _ _ _ _ _ R K)|split; [exact (isR_exp _ _ _ _ _ _ R' K')|exact HE]]].
- intros t t' [H|(H&_)]; [refine (N0_esc _ _ _ _ _ (fam_cv _ (idf a x y) (idf a x y) T0 D w) ltac:(constructor; constructor) H)|exact H].
Qed.
(* it depends on the type and on the two sides only up to equivalence *)
Theorem IdRel_eq {G V} (a : code L G V) x v y v' {G' V'} (a' : code L G' V') x1 v1 y1 v1' D (w : D ⊑ G) (w' : D ⊑ G') : Eq (rl L a _ _ a') D w w' ->
  E (rl L a _ _ a') D w w' (Rh w x) (rv L a G hid D w v) (Rh w' x1) (rv L a' G' hid D w' v1) ->
  E (rl L a _ _ a') D w w' (Rh w y) (rv L a G hid D w v') (Rh w' y1) (rv L a' G' hid D w' v1') -> eqr (rst w (IdRel a x v y v')) (rst w' (IdRel a' x1 v1 y1 v1')).
Proof.
intros Ha Hx Hy X u p p'; unfold rst, IdRel; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u Ha) as Hu.
pose proof (E_step a a' D w w' X u _ _ _ _ Ha Hx) as Ex; pose proof (E_step a a' D w w' X u _ _ _ _ Ha Hy) as Ey.
pose proof (Eq_ty _ _ _ Hu) as TA; pose proof (escape _ _ _ Hu Ex) as tx; pose proof (escape _ _ _ Hu Ey) as ty0; pose proof (Tcv_tm _ _ _ _ (tcv_id _ _ _ _ _ _ _ TA tx ty0)) as T.
pose proof (Tcv_sym _ _ _ TA) as TA'; pose proof (tcv_conv _ _ _ _ _ (tcv_sym _ _ _ _ tx) TA) as tx'; pose proof (tcv_conv _ _ _ _ _ (tcv_sym _ _ _ _ ty0) TA) as ty0'.
split; (intros [H|(H&K&K'&HE)]; [left|right]).
- exact (N0_conv _ _ _ _ _ H T).
- split; [exact (tcv_conv _ _ _ _ _ H T)|split; [exact (isR_cvt _ _ _ _ _ _ _ _ K TA tx ty0)|split; [exact (isR_cvt _ _ _ _ _ _ _ _ K' TA tx ty0)|]]].
  exact (e_trans _ _ _ _ (q_sym _ _ _ Hu) Hu (e_sym _ _ _ Hu Ex) (e_trans _ _ _ _ (q_l _ _ _ Hu) Hu HE Ey)).
- exact (N0_conv _ _ _ _ _ H (Tcv_sym _ _ _ T)).
- split; [exact (tcv_conv _ _ _ _ _ H (Tcv_sym _ _ _ T))|split; [exact (isR_cvt _ _ _ _ _ _ _ _ K TA' tx' ty0')|split; [exact (isR_cvt _ _ _ _ _ _ _ _ K' TA' tx' ty0')|]]].
  exact (e_trans _ _ _ _ Hu (q_sym _ _ _ Hu) Ex (e_trans _ _ _ _ (q_r _ _ _ Hu) (q_sym _ _ _ Hu) HE (e_sym _ _ _ Hu Ey))).
Qed.
End Rel.
End Gt.
