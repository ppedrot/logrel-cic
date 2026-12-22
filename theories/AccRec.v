(* Prototype: recursion on accessibility proofs, with values. *)
From Stdlib Require Import ConstructiveEpsilon.
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
Import Pred (cv, cv_sym, cv_trans, cv_ren).
From ImpredToy Require Import Codes.
Set Universe Polymorphism.
Set Primitive Projections.

(** * Elimination of accessibility into types with values *)
(* the weak-head normal form of a term, from its mere existence: evaluation is a function *)
Definition wn (t : term) : Prop := exists u, inhabited (whnf u) /\ inhabited ([t ⤳* u]).
Definition wh t (H : wn t) : { u : term & (whnf u * [t ⤳* u])%type }.
Proof.
assert (Hk : exists k, eval false t k <> None).
{ destruct H as (u&[Hu]&[R]); destruct (bigstep_eval _ _ _ (redalg_bigstep _ _ R Hu)) as [k e]; exists k; rewrite e; discriminate. }
apply constructive_indefinite_ground_description_nat in Hk; [|intros k; destruct (eval false t k); [left; discriminate|now right]].
destruct Hk as [k Hk]; destruct (eval false t k) as [u|] eqn:e; [|now destruct Hk]; apply eval_bigstep in e; exists u; split; [exact (bigstep_whnf _ _ e)|exact (bigstep_dredalg _ _ _ e)].
Defined.
(* The syntax has no [Acc] yet: a unary head symbol which the toy does not use stands for that of [Acc]. *)
Definition intro (f : term) : term := tBox f.
Definition is_intro (t : term) : {f | t = intro f} + {forall f, t <> intro f}.
Proof. destruct t; try (right; discriminate); left; eexists; reflexivity. Defined.
Lemma intro_wh f : whnf (intro f). Proof. constructor. Qed.

Section Acc.
Context (L : leaf) {G} {Va} (a : code L G Va) (KA : forall D (w : D ⊑ G), term -> Va D w -> Prop).
Notation Ea := (E (rl L a _ _ a)).
Context (HK : forall D (w : D ⊑ G) b v, KA D w b v <-> Ea D w w b v b v).
(* the order: a family of propositions, natural in its arguments *)
Context (R : forall D (w : D ⊑ G), term -> Va D w -> term -> Va D w -> rel D).
Context (HR : forall D (w : D ⊑ G) y vy y' vy' x v x' v', Ea D w w y vy y' vy' -> Ea D w w x v x' v' -> cand (R D w y vy x v) /\ eqr (R D w y vy x v) (R D w y' vy' x' v')).
Context (Ha : forall D (w : D ⊑ G), Eq (rl L a _ _ a) D w w).
Context (sA : sort).
Notation app2 f y r := (tApp (tApp f y sA) r prop).

(* the proofs of accessibility, neutral or not: a relation with two constructors *)
Inductive AccC D (w : D ⊑ G) x v x' v' p p' : Prop :=
| acN : Pred.N0r p p' -> AccC D w x v x' v' p p'
| acI f f' : inhabited ([p ⤳* intro f]) -> inhabited ([p' ⤳* intro f']) ->
    (forall X (u : X ⊑ D) y vy y' vy' r r', Ea X (u ∘ w) (u ∘ w) y vy y' vy' -> R X (u ∘ w) y vy (Rh u x) (rv L a D w X u v) X hid r r' ->
       AccC X (u ∘ w) y vy y' vy' (app2 (Rh u f) y r) (app2 (Rh u f') y' r')) -> AccC D w x v x' v' p p'.
(* the domain of the recursion: a single constructor *)
Inductive dom D (w : D ⊑ G) x v p : Prop :=
| dom_in : wn p -> (forall f, inhabited ([p ⤳* intro f]) -> forall X (u : X ⊑ D) y vy r, KA X (u ∘ w) y vy -> R X (u ∘ w) y vy (Rh u x) (rv L a D w X u v) X hid r r ->
       dom X (u ∘ w) y vy (app2 (Rh u f) y r)) -> dom D w x v p.
Lemma N0_wn t t' : Pred.N0r t t' -> wn t /\ wn t'.
Proof. intros [n n' H H' W W' _]; split; eexists; split; constructor; try eassumption; now apply whnf_whne. Qed.
Lemma ne_intro t t' f : Pred.N0r t t' -> [t ⤳* intro f] -> False.
Proof. intros [n n' H _ W _ _] K; pose proof (Pred.wh_det _ _ _ H K (whnf_whne W) (intro_wh f)); subst; inversion W. Qed.
Lemma ea_sym D (w : D ⊑ G) t v t' v' : Ea D w w t v t' v' -> Ea D w w t' v' t v.
Proof. exact (l_sym _ _ (laws L a) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Ha _ w) (Ha _ w)). Qed.
Lemma ea_l D (w : D ⊑ G) t v t' v' : Ea D w w t v t' v' -> Ea D w w t v t v.
Proof. exact (h_l L a (laws L a) (Ha _ w) (Ha _ w)). Qed.
Lemma AccC_dom D (w : D ⊑ G) x v x' v' p p' : AccC D w x v x' v' p p' -> Ea D w w x v x' v' -> dom D w x v p /\ dom D w x' v' p'.
Proof.
induction 1 as [D w x v x' v' p p' N|D w x v x' v' p p' f f' [H] [H'] _ IH]; intros Hx.
- split; (split; [now apply (N0_wn p p')|]); intros f [K]; exfalso; [exact (ne_intro _ _ _ N K)|exact (ne_intro _ _ _ (Pred.N0_sym _ _ N) K)].
- split; (split; [eexists; split; constructor; [apply intro_wh|eassumption]|]); intros g [K] X u y vy r ky Hr; apply HK in ky.
  + pose proof (Pred.wh_det _ _ _ H K (intro_wh _) (intro_wh _)) as e; injection e; intros; subst g; exact (proj1 (IH _ u _ _ _ _ _ _ ky Hr ky)).
  + pose proof (Pred.wh_det _ _ _ H' K (intro_wh _) (intro_wh _)) as e; injection e; intros; subst g.
    refine (proj2 (IH _ u _ _ _ _ _ _ ky _ ky)); refine (proj2 (proj2 (HR _ _ _ _ _ _ _ _ _ _ ky (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ (Ha _ w) Hx)) _ hid r r) Hr).
Qed.

(* the motive, and the value of the step, for which recursive calls are only available on valid arguments *)
Context {Vf : forall D (w : D ⊑ G) (b : term) (v : Va D w), KA D w b v -> forall X, X ⊑ D -> Type} (P : forall D w b v k, code L D (Vf D w b v k)).
Notation IHt D w x v := (forall X (u : X ⊑ D) y vy (ky : KA X (u ∘ w) y vy) r, R X (u ∘ w) y vy (Rh u x) (rv L a D w X u v) X hid r r -> Vf X (u ∘ w) y vy ky X hid).
Context (F : forall D (w : D ⊑ G) x v (k : KA D w x v) (f : term), IHt D w x v -> Vf D w x v k D hid).
(* the eliminator: a neutral proof gives the default value; otherwise, recursion on the domain *)
Fixpoint accV D (w : D ⊑ G) x v p (d : dom D w x v p) {struct d} : forall k, Vf D w x v k D hid := match d with
| dom_in _ _ _ _ _ n h => fun k => let (u, r) := wh p n in match is_intro u with
  | inleft (exist _ f e) => F D w x v k f (fun X x0 y vy ky r0 Hr => accV X _ y vy _ (h f (inhabits (eq_rect u (fun z => [p ⤳* z]) (Datatypes.snd r) _ e)) X x0 y vy r0 ky Hr) ky)
  | inright _ => dv L (P D w x v k) D hid end end.

(* terms: the eliminator, stuck on neutrals *)
Context (el : term -> term -> term) (el_ne : forall x x' p p', Pred.N0r p p' -> Pred.N0r (el x p) (el x' p')).
Context (HP : forall D (w : D ⊑ G) x v x' v' k k', Ea D w w x v x' v' -> Eq (rl L (P D w x v k) _ _ (P D w x' v' k')) D hid hid).
(* the step is valid: it sends related recursive calls to related values *)
Context (HF : forall D (w : D ⊑ G) x v x' v' k k' p p' f f' ih ih', Ea D w w x v x' v' -> [p ⤳* intro f] -> [p' ⤳* intro f'] ->
  (forall X (u : X ⊑ D) y vy y' vy' ky ky' r r' Hr Hr', Ea X (u ∘ w) (u ∘ w) y vy y' vy' -> R X (u ∘ w) y vy (Rh u x) (rv L a D w X u v) X hid r r' ->
     E (rl L (P X (u ∘ w) y vy ky) _ _ (P X (u ∘ w) y' vy' ky')) X hid hid (el y (app2 (Rh u f) y r)) (ih X u y vy ky r Hr) (el y' (app2 (Rh u f') y' r')) (ih' X u y' vy' ky' r' Hr')) ->
  E (rl L (P D w x v k) _ _ (P D w x' v' k')) D hid hid (el x p) (F D w x v k f ih) (el x' p') (F D w x' v' k' f' ih')).
(* the value is valid, and does not depend on the proofs that the argument is in the domain *)
Theorem accV_ok D (w : D ⊑ G) x v x' v' p p' : AccC D w x v x' v' p p' -> Ea D w w x v x' v' -> forall d d' k k',
  E (rl L (P D w x v k) _ _ (P D w x' v' k')) D hid hid (el x p) (accV D w x v p d k) (el x' p') (accV D w x' v' p' d' k').
Proof.
induction 1 as [D w x v x' v' p p' N|D w x v x' v' p p' f f' [H] [H'] _ IH]; intros Hx [n h] [n' h'] k k'; cbn [accV];
  destruct (wh p n) as [u [Hu r]], (wh p' n') as [u' [Hu' r']]; destruct (is_intro u) as [[g e]|e], (is_intro u') as [[g' e']|e'].
all: try (exfalso; subst; first [exact (ne_intro _ _ _ N r)|exact (ne_intro _ _ _ (Pred.N0_sym _ _ N) r')]).
all: try (exfalso; first [exact (e _ (Pred.wh_det _ _ _ r H Hu (intro_wh _)))|exact (e' _ (Pred.wh_det _ _ _ r' H' Hu' (intro_wh _)))]).
- apply neutral; [now apply HP|now apply el_ne].
- subst u u'; pose proof (Pred.wh_det _ _ _ H r (intro_wh _) (intro_wh _)) as e; injection e; intros; subst g.
  pose proof (Pred.wh_det _ _ _ H' r' (intro_wh _) (intro_wh _)) as e1; injection e1; intros; subst g'.
  apply HF; [exact Hx|exact H|exact H'|]; intros X u y vy y' vy' ky ky' q q' Hq Hq' Hy HRq; cbn; now apply IH.
Qed.
End Acc.
Print Assumptions AccC_dom. Print Assumptions accV_ok.
