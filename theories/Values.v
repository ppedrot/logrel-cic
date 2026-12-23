(* Weakenings with a definitional composition, truth values and numerals. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, cv_ren, sc, bot, bot_dec).
Set Universe Polymorphism.
Set Primitive Projections.

(** * Weakenings with a definitional composition *)
Inductive Sq (A : Prop) : SProp := sq : A -> Sq A.
Inductive sF : SProp :=.
Record hom (D G : context) := mkH {
  act : forall X, X ≤ D -> X ≤ G;
  anat : forall X Y (p : X ≤ D) (q : Y ≤ X), Sq (act Y (Basics.comp q p) = Basics.comp q (act X p)) }.
Arguments act {D G}. Arguments anat {D G}. Arguments mkH {D G}.
Infix "⊑" := hom (at level 70).
Definition hid {G} : G ⊑ G := mkH (fun X p => p) (fun X Y p q => sq _ eq_refl).
Definition hc {X D G} (u : X ⊑ D) (w : D ⊑ G) : X ⊑ G.
Proof.
refine (mkH (fun Y p => act w Y (act u Y p)) _).
intros Y Z p q; destruct (anat u Y Z p q) as [H], (anat w Y Z (act u Y p) q) as [H']; constructor; now rewrite H, H'.
Defined.
Infix "∘" := hc (at level 40, left associativity).
Check (fun Y X D G (y : Y ⊑ X) (u : X ⊑ D) (w : D ⊑ G) => eq_refl : y ∘ (u ∘ w) = (y ∘ u) ∘ w).
Check (fun D G (w : D ⊑ G) => eq_refl : hid ∘ w = w).
Check (fun D G (w : D ⊑ G) => eq_refl : w ∘ hid = w).
Definition of_wk {D G} (w : D ≤ G) : D ⊑ G := mkH (fun X p => Basics.comp p w) (fun X Y p q => sq _ (eq_sym (Basics.assoc _ _ _ _ q p w))).
Lemma wk_dec D G (u v : D ≤ G) : {u = v} + {u <> v}.
Proof.
assert (dec : forall x y : weakening, {x = y} + {x <> y}) by decide equality.
destruct (dec u v) as [e|e]; [left; now apply wk_well_wk_wk_eq|right; intros ->; now apply e].
Defined.
Definition Rh {D G} (w : D ⊑ G) (t : term) : term := Basics.R (act w D wk_id) t.
Lemma act_nat D G (w : D ⊑ G) X (p : X ≤ D) : act w X p = Basics.comp p (act w D wk_id).
Proof.
destruct (wk_dec _ _ (act w X p) (Basics.comp p (act w D wk_id))) as [e|e]; [exact e|].
assert (Q : sF); [|destruct Q].
destruct (anat w D X wk_id p) as [H]; exfalso; apply e; now rewrite Basics.idr in H.
Qed.
Lemma Rh_comp X D G (u : X ⊑ D) (w : D ⊑ G) t : Rh u (Rh w t) = Rh (u ∘ w) t.
Proof. unfold Rh; rewrite Basics.R_comp; cbn; now rewrite (act_nat _ _ w _ (act u X wk_id)). Qed.
Lemma Rh_id G t : Rh (@hid G) t = t. Proof. apply Basics.R_id. Qed.
Lemma cv_Rh D G (w : D ⊑ G) t u : cv G t u -> cv D (Rh w t) (Rh w u). Proof. apply cv_ren. Qed.
Lemma whne_Rh D G (w : D ⊑ G) t : whne t -> whne (Rh w t). Proof. apply Basics.R_whne. Qed.

(** * Truth values: the semantics of propositions *)
(* Propositions are irrelevant: there is nothing to say about proofs, but that they exist. In open worlds, that is,
   in nonempty contexts, any proposition holds. *)
Definition prp (G : context) := forall D, D ⊑ G -> Prop.
Definition rst {D G} (w : D ⊑ G) (P : prp G) : prp D := fun X u => P X (u ∘ w).
Definition eqp {G} (P Q : prp G) := forall D (w : D ⊑ G), P D w <-> Q D w.
Record tv {G} (P : prp G) : Prop := {
  p_mono : forall D (w : D ⊑ G) X (u : X ⊑ D), P D w -> P X (u ∘ w);
  p_bot : forall D (w : D ⊑ G), bot D -> P D w }.
Lemma tv_rst D G (w : D ⊑ G) P : tv P -> tv (rst w P).
Proof.
intros C; constructor; unfold rst; [intros X x Y u; exact (p_mono _ C _ (x ∘ w) _ u)|intros X x; apply (p_bot _ C)].
Qed.
Lemma eqp_sym G (P Q : prp G) : eqp P Q -> eqp Q P. Proof. intros H D w; split; apply H. Qed.
Lemma eqp_trans G (P Q S : prp G) : eqp P Q -> eqp Q S -> eqp P S.
Proof. intros H H' D w; split; intros K; [apply H', H, K|apply H, H', K]. Qed.
Lemma eqp_rst D G (w : D ⊑ G) (P Q : prp G) : eqp P Q -> eqp (rst w P) (rst w Q). Proof. intros H X u; apply H. Qed.
Lemma eqp_refl G (P : prp G) : eqp P P. Proof. intros D w; reflexivity. Qed.
Lemma act_ne D G (w : D ⊑ G) : bot G -> bot D. Proof. apply (Basics.bot_mono _ _ (act w D wk_id)). Qed.
(* the least one: absurdity *)
Definition pbot {G} : prp G := fun D _ => bot D.
Lemma pbot_tv G : tv (@pbot G). Proof. constructor; [intros D w X u; apply (act_ne _ _ u)|auto]. Qed.
(* in an open world, all of them are equivalent *)
Lemma eqp_bot G (P Q : prp G) : bot G -> tv P -> tv Q -> eqp P Q.
Proof. intros H HP HQ D w; pose proof (act_ne _ _ w H) as H'; split; intros _; now apply p_bot. Qed.

(** * Numerals carry a value, on which families of codes can be computed *)
Lemma Rh_red D G (w : D ⊑ G) t u : [t ⤳* u] -> [Rh w t ⤳* Rh w u]. Proof. apply Basics.R_red. Qed.
Lemma sc_Rh D G (w : D ⊑ G) t : sc G t -> sc D (Rh w t). Proof. apply Basics.sc_ren. Qed.
Inductive num := vZ | vS (n : num) | vN.
Fixpoint nrel G (v : num) (t t' : term) : Prop := match v with
| vZ => sc G t /\ sc G t' /\ inhabited ([t ⤳* tZero]) /\ inhabited ([t' ⤳* tZero])
| vS v => sc G t /\ sc G t' /\ exists m m', inhabited ([t ⤳* tSucc m]) /\ inhabited ([t' ⤳* tSucc m']) /\ nrel G v m m'
| vN => Basics.N0r G t t' end.
Lemma nrel_sym G v : forall t t', nrel G v t t' -> nrel G v t' t.
Proof.
induction v as [|v IH|]; cbn; intros t t'; [intros (H&H'&K&K'); auto|intros (S&S'&m&m'&H&H'&K); split; [exact S'|split; [exact S|exists m', m; auto]]|apply Basics.N0_sym].
Qed.
Lemma nrel_trans G v : forall t t' t'', nrel G v t t' -> nrel G v t' t'' -> nrel G v t t''.
Proof.
induction v as [|v IH|]; cbn; intros t t' t''; [intros (S&_&H&_) (_&S'&_&H'); auto| |apply Basics.N0_trans].
intros (S&_&m&m'&H&[H']&K) (_&S'&n&n'&[L]&L'&M); split; [exact S|split; [exact S'|exists m, n'; split; [exact H|split; [exact L'|]]]].
pose proof (Basics.wh_det _ _ _ H' L ltac:(constructor) ltac:(constructor)) as e; injection e; intros; subst; now apply (IH _ n).
Qed.
Lemma nrel_exp G v t t1 t' t1' : sc G t -> sc G t' -> [t ⤳* t1] -> [t' ⤳* t1'] -> nrel G v t1 t1' -> nrel G v t t'.
Proof.
intros S S' H H'; destruct v; cbn; [intros (_&_&[K]&[K'])|intros (_&_&m&m'&[K]&[K']&L)|now apply Basics.N0_exp].
- split; [exact S|split; [exact S'|split; constructor; now etransitivity]].
- split; [exact S|split; [exact S'|exists m, m'; split; [constructor; now etransitivity|split; [constructor; now etransitivity|exact L]]]].
Qed.
Lemma nrel_esc G v : forall t t', nrel G v t t' -> cv G t t'.
Proof.
induction v as [|v IH|]; cbn; intros t t'; [intros (S&S'&[H]&[H'])|intros (S&S'&m&m'&[H]&[H']&K); destruct (IH _ _ K) as (_&_&[L])|apply Basics.N0_esc].
- apply (Basics.cv_exp _ tZero _ tZero S S' H H'), Basics.cv_dnf; [exact I|constructor].
- split; [exact S|split; [exact S'|constructor; apply (eqNf_exp _ (tSucc m) _ (tSucc m') H H'); now apply eqNf_tSucc]].
Qed.
Lemma nrel_mono v D G (w : D ⊑ G) : forall t t', nrel G v t t' -> nrel D v (Rh w t) (Rh w t').
Proof.
induction v as [|v IH|]; cbn; intros t t'; [intros (S&S'&[H]&[H'])|intros (S&S'&m&m'&[H]&[H']&K)|apply Basics.N0_ren].
- split; [now apply sc_Rh|split; [now apply sc_Rh|split; constructor; now apply (Rh_red _ _ w _ tZero)]].
- split; [now apply sc_Rh|split; [now apply sc_Rh|exists (Rh w m), (Rh w m')]].
  split; [constructor; now apply (Rh_red _ _ w _ (tSucc m))|split; [constructor; now apply (Rh_red _ _ w _ (tSucc m'))|now apply IH]].
Qed.
(* the normal form of a numeral determines its value *)
Lemma nrel_nf G v t t' : nrel G v t t' -> exists u, inhabited (isNf t u) /\ match v with vZ => u = tZero | vS _ => exists m, u = tSucc m | vN => inhabited (dne u) end.
Proof.
intros H; pose proof (nrel_esc _ _ _ _ H) as (_&_&[[a b Ha _ _]]); destruct v; cbn in H.
- destruct H as (_&_&[H]&_); exists tZero; split; [constructor; eapply isNf_exp; [exact H|apply dnf_isNf; constructor]|reflexivity].
- destruct H as (_&_&m&m'&[H]&_&K); destruct (nrel_esc _ _ _ _ K) as (_&_&[[c d Hc _ _]]); exists (tSucc c); split; [constructor; eapply isNf_exp; [exact H|now apply isNf_tSucc]|eauto].
- destruct H as [n n' _ _ H _ W _]; exists a; split; [now constructor|constructor; apply (Basics.whne_nf n); [exact W|]]; now apply (isNf_red t).
Qed.
Lemma dne_erase t : dne t -> erase t <> tZero /\ forall m, erase t <> tSucc m.
Proof. intros H; destruct H; cbn; try (destruct s; cbn); split; discriminate. Qed.
Lemma nrel_cpl G : forall v v' t t', nrel G v t t -> nrel G v' t' t' -> cv G t t' -> v = v' /\ nrel G v t t'.
Proof.
assert (A : forall v v' t t', nrel G v t t -> nrel G v' t' t' -> cv G t t' -> match v, v' with vZ, vZ | vS _, vS _ | vN, vN => True | _, _ => False end).
{ intros v v' t t' H H' (_&_&[[a b Ha Hb e]]); destruct (nrel_nf _ _ _ _ H) as (u&[Hu]&Ku), (nrel_nf _ _ _ _ H') as (u'&[Hu']&Ku').
  pose proof (isNf_irr _ _ _ Ha Hu); pose proof (isNf_irr _ _ _ Hb Hu'); subst a b; unfold eqnf in e.
  assert (Z : forall x y, dne x -> erase x = erase y -> match y with tZero | tSucc _ => False | _ => True end).
  { intros x y K e1; destruct (dne_erase _ K) as [N1 N2]; destruct y; first [exact I|exact (N1 e1)|exact (N2 _ e1)]. }
  destruct v as [|v|], v' as [|v'|]; auto.
  - destruct Ku' as [m ->]; subst u; discriminate e.
  - destruct Ku' as [Ku']; subst u; exact (Z _ _ Ku' (eq_sym e)).
  - destruct Ku as [m ->]; subst u'; discriminate e.
  - destruct Ku as [m ->], Ku' as [Ku']; exact (Z _ _ Ku' (eq_sym e)).
  - destruct Ku as [Ku]; subst u'; exact (Z _ _ Ku e).
  - destruct Ku as [Ku], Ku' as [m ->]; exact (Z _ _ Ku e). }
induction v as [|v IH|]; intros v' t t' H H' K; pose proof (A _ _ _ _ H H' K) as M; destruct v' as [|v'|]; try destruct M; cbn in *.
- split; [reflexivity|]; destruct H as (S&_&H&_), H' as (S'&_&H'&_); auto.
- destruct H as (S&_&m&m1&[H]&[H1]&L), H' as (S'&_&m'&m1'&[H']&[H1']&L').
  pose proof (Basics.wh_det _ _ _ H H1 ltac:(constructor) ltac:(constructor)) as e; injection e; intros <-.
  pose proof (Basics.wh_det _ _ _ H' H1' ltac:(constructor) ltac:(constructor)) as e'; injection e'; intros <-.
  destruct (IH v' m m' L L') as [-> N].
  { destruct (nrel_esc _ _ _ _ L) as (T&_&[[a a1 Ha _ _]]), (nrel_esc _ _ _ _ L') as (T'&_&[[b b1 Hb _ _]]).
    destruct (Basics.cv_red _ _ _ _ H H' K) as (_&_&[[c d Hc Hd e0]]); apply Basics.cv_i; auto; exists a b; auto.
    rewrite <- (isNf_irr _ _ _ (isNf_tSucc _ _ Ha) Hc), <- (isNf_irr _ _ _ (isNf_tSucc _ _ Hb) Hd) in e0; unfold eqnf in *; cbn in e0; now injection e0. }
  split; [reflexivity|split; [exact S|split; [exact S'|exists m, m'; repeat split; auto]]].
- split; [reflexivity|]; destruct H as [n n1 B _ H _ W _], H' as [n' n1' _ _ H' _ W' _]; exact (Basics.N0i _ _ _ n n' B K H H' W W').
Qed.

