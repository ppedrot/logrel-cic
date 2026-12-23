(* Basic definitions: composition of weakenings, convertibility of scoped normal forms, neutral terms. *)
From Stdlib Require Import List.
From LogRel Require Import Utils Syntax.All.
Set Universe Polymorphism.

(** * Weakenings *)
Definition R {D G} (w : D ≤ G) (t : term) := ren_term (wk_to_ren (wk w)) t.
Definition comp {X D G} (u : X ≤ D) (w : D ≤ G) : X ≤ G := wk_well_wk_compose u w.
Infix "@@" := comp (at level 40, left associativity).
Notation idw := (@wk_id _).
Notation shf t := (ren_term shift t).

Lemma cid_l r G D : well_weakening r G D -> wk_compose (_wk_id G) r = r.
Proof. induction 1; cbn; f_equal; try easy. Qed.
Lemma cid_r r G D : well_weakening r G D -> wk_compose r (_wk_id D) = r.
Proof. induction 1; cbn; f_equal; try easy. Qed.
Lemma cassoc r : forall s t, wk_compose r (wk_compose s t) = wk_compose (wk_compose r s) t.
Proof.
induction r as [|r IH|r IH]; intros s t; [reflexivity|cbn; f_equal; apply IH|].
destruct s as [|s|s]; [reflexivity|cbn; f_equal; apply IH|].
destruct t as [|t|t]; [reflexivity|cbn; f_equal; apply IH|cbn; f_equal; apply IH].
Qed.
Lemma idl D G (w : D ≤ G) : idw @@ w = w.
Proof. apply wk_well_wk_wk_eq; eapply cid_l, well_wk. Qed.
Lemma idr D G (w : D ≤ G) : w @@ idw = w.
Proof. apply wk_well_wk_wk_eq; eapply cid_r, well_wk. Qed.
Lemma assoc Y X D G (u : Y ≤ X) (v : X ≤ D) (w : D ≤ G) : u @@ (v @@ w) = u @@ v @@ w.
Proof. apply wk_well_wk_wk_eq, cassoc. Qed.
Lemma R_comp X D G (u : X ≤ D) (w : D ≤ G) t : R u (R w t) = R (u @@ w) t.
Proof. unfold R; rewrite renRen_term; apply extRen_term; intros n; symmetry; apply (wk_compose_compose (wk u) (wk w)). Qed.
Lemma R_id G t : R (@wk_id G) t = t.
Proof. unfold R; transitivity (ren_term id t); [apply extRen_term, wk_to_ren_id|apply rinstId'_term]. Qed.
Lemma R_red D G (w : D ≤ G) t u : [t ⤳* u] -> [R w t ⤳* R w u].
Proof. intros H; apply gcredalg_wk; [apply wk_inj|exact H]. Qed.
Lemma wh_det t u u' : [t ⤳* u] -> [t ⤳* u'] -> whnf u -> whnf u' -> u = u'.
Proof. intros H H' Hu Hu'; eapply red_whnf; [|exact Hu]; now eapply whred_red_det. Qed.
Definition nxt s G : (G ,, tNat @ s) ≤ G := @wk1 G s tNat.
Lemma R_nxt s G t : R (nxt s G) t = shf t.
Proof. unfold R; apply extRen_term; intros n; apply wk1_ren. Qed.
Lemma R_whne D G (w : D ≤ G) t : whne t -> whne (R w t). Proof. intros H; now apply whne_ren_wl. Qed.

(** * Open worlds *)
(* neutral terms, and proofs of absurdity, only exist in nonempty contexts *)
Definition bot (G : context) : Prop := G <> ε.
Lemma bot_mono D G (w : D ≤ G) : bot G -> bot D.
Proof. destruct w as [r H]; destruct H; unfold bot; congruence. Qed.
Lemma bot_cons G d : bot (cons d G). Proof. discriminate. Qed.
Lemma bot_dec G : bot G \/ ~ bot G. Proof. destruct G; [right|left]; unfold bot; congruence. Qed.

(** * Scoping: the variables which occur in relevant position are those of types *)
Definition sc (G : context) (t : term) : Prop := rscoped (ctx_sorts G) t.
Lemma sc_ren D G (w : D ≤ G) t : sc G t -> sc D (R w t).
Proof. apply (rscoped_wk t w). Qed.
Lemma sc_red G t u : [t ⤳* u] -> sc G t -> sc G u.
Proof. intros H; now apply (rscoped_red _ _ _ H). Qed.
Lemma sc_app G t b s : sc G t -> (s = set -> sc G b) -> sc G (tApp t b s).
Proof. unfold sc, rscoped; cbn; destruct s; auto. Qed.
Lemma sc_app_l G t b s : sc G (tApp t b s) -> sc G t. Proof. unfold sc, rscoped; cbn; tauto. Qed.

(** * Convertibility: equality of the deep normal forms of scoped terms, truncated *)
Definition cv G t u : Prop := sc G t /\ sc G u /\ inhabited (eqNf t u).
Lemma cv_i G t u : sc G t -> sc G u -> eqNf t u -> cv G t u. Proof. repeat split; auto. Qed.
Lemma cv_sym {G} t u : cv G t u -> cv G u t. Proof. intros (H&H'&[K]); apply cv_i; auto; now symmetry. Qed.
Lemma cv_trans {G} t u v : cv G t u -> cv G u v -> cv G t v. Proof. intros (H&_&[K]) (_&H'&[K']); apply cv_i; auto; now etransitivity. Qed.
Lemma cv_l {G} t u : cv G t u -> cv G t t. Proof. intros H; exact (cv_trans _ _ _ H (cv_sym _ _ H)). Qed.
Lemma cv_r {G} t u : cv G t u -> cv G u u. Proof. intros H; exact (cv_trans _ _ _ (cv_sym _ _ H) H). Qed.
Lemma cv_ren {D G} (w : D ≤ G) t u : cv G t u -> cv D (R w t) (R w u).
Proof. intros (H&H'&[K]); apply cv_i; [now apply sc_ren|now apply sc_ren|exact (eqNf_wk _ _ w K)]. Qed.
Lemma cv_exp {G} t t' u u' : sc G t -> sc G u -> [t ⤳* t'] -> [u ⤳* u'] -> cv G t' u' -> cv G t u.
Proof. intros ? ? ? ? (_&_&[H]); apply cv_i; auto; now eapply eqNf_exp. Qed.
Lemma cv_red {G} t t' u u' : [t ⤳* t'] -> [u ⤳* u'] -> cv G t u -> cv G t' u'.
Proof. intros ? ? (H&H'&[K]); apply cv_i; [now apply (sc_red _ t)|now apply (sc_red _ u)|now eapply eqNf_red]. Qed.
Lemma cv_app {G} s t t' u u' : whne t -> whne t' -> cv G t t' -> (s = set -> cv G u u') -> cv G (tApp t u s) (tApp t' u' s).
Proof.
intros Ht Ht' (H&H'&[K]) Hu; split; [apply sc_app; [exact H|intros e; exact (proj1 (Hu e))]|split; [apply sc_app; [exact H'|intros e; exact (proj1 (proj2 (Hu e)))]|]].
destruct s; [destruct (Hu eq_refl) as (_&_&[L]); constructor; now apply eqNf_tApp|constructor; now apply eqNf_tAppProp].
Qed.
Lemma cv_dnf {G} t : sc G t -> dnf t -> cv G t t. Proof. intros H K; apply cv_i; auto; apply isNf_eqNf, dnf_isNf, K. Qed.
(* application, for arbitrary terms: irrelevant arguments do not matter *)
Lemma cv_app2 {G} s f g a b : cv G f g -> (s = set -> cv G a b) -> cv G (tApp f a s) (tApp f a s) -> cv G (tApp g b s) (tApp g b s) -> cv G (tApp f a s) (tApp g b s).
Proof.
intros (_&_&[H]) Hab (S1&_&[K1]) (S2&_&[K2]); split; [exact S1|split; [exact S2|]]; destruct K1 as [v0 v1 N1 _ _], K2 as [w0 w1 N2 _ _].
assert (L : s = set -> eqNf a b -> eqnf v0 w0) by (intros e L; apply (eqnf_isNf_app _ s f g a b v0 w0 S1 S2 H (fun _ => L) N1 N2)).
destruct s; [destruct (Hab eq_refl) as (_&_&[M]); constructor; exists v0 w0; auto|constructor; exists v0 w0; auto].
apply (eqnf_isNf_app _ prop f g a b v0 w0 S1 S2 H ltac:(discriminate) N1 N2).
Qed.
Lemma cv_subst2 {G} s t u a b : rscoped (List.cons s (ctx_sorts G)) t -> rscoped (List.cons s (ctx_sorts G)) u -> inhabited (eqNf t u) -> (s = set -> cv G a b) ->
  cv G t[a..] t[a..] -> cv G u[b..] u[b..] -> cv G t[a..] u[b..].
Proof.
intros Ht Hu [H] Hab (S1&_&[K1]) (S2&_&[K2]); split; [exact S1|split; [exact S2|]]; destruct K1 as [v0 v1 N1 _ _], K2 as [w0 w1 N2 _ _].
assert (Ha : s = set -> sc G a) by (intros e; exact (proj1 (Hab e))); assert (Hb : s = set -> sc G b) by (intros e; exact (proj1 (proj2 (Hab e)))).
destruct s; [destruct (Hab eq_refl) as (_&_&[M]); constructor; exists v0 w0; auto; exact (eqnf_isNf_subst1 _ set t u a b v0 w0 Ht Hu Ha Hb H (fun _ => M) N1 N2)|].
constructor; exists v0 w0; auto; exact (eqnf_isNf_subst1 _ prop t u a b v0 w0 Ht Hu Ha Hb H ltac:(discriminate) N1 N2).
Qed.

Lemma cv_fst2 {G} t u : cv G t u -> cv G (tFst t) (tFst t) -> cv G (tFst u) (tFst u) -> cv G (tFst t) (tFst u).
Proof.
intros (_&_&[H]) (S1&_&[[v0 v1 N1 _ _]]) (S2&_&[[w0 w1 N2 _ _]]); split; [exact S1|split; [exact S2|constructor]].
exists v0 w0; auto; exact (eqnf_isNf_fst _ t u v0 w0 S1 S2 H N1 N2).
Qed.
Lemma cv_snd2 {G} t u : cv G t u -> cv G (tSnd t) (tSnd t) -> cv G (tSnd u) (tSnd u) -> cv G (tSnd t) (tSnd u).
Proof.
intros (_&_&[H]) (S1&_&[[v0 v1 N1 _ _]]) (S2&_&[[w0 w1 N2 _ _]]); split; [exact S1|split; [exact S2|constructor]].
exists v0 w0; auto; exact (eqnf_isNf_snd _ t u v0 w0 S1 S2 H N1 N2).
Qed.

(** ** Heads of types *)
Definition tag t := match t with tProd _ _ _ => 1 | tNat => 2 | tSort _ => 3 | tEmpty _ => 4 | tSig _ _ => 5 | tId _ _ _ => 6 | _ => 0 end.
Lemma tag_ne t : dne t -> tag (erase t) = 0. Proof. intros []; cbn; try reflexivity; destruct s; reflexivity. Qed.
Lemma tag_pos t : tag t <> 0 -> tag (erase t) = tag t. Proof. destruct t; cbn; congruence. Qed.
Lemma whne_nf t v : whne t -> isNf t v -> dne v.
Proof. intros H [Hr Hv]; exact (dne_dnf_whne _ Hv (dredalg_whne _ _ Hr H)). Qed.


Lemma isNf_dred t t' v : [t ⇶ t'] -> isNf t' v -> isNf t v.
Proof. intros H [K Hv]; split; [now econstructor|exact Hv]. Qed.
(* components of the normal forms of products and pairs *)
Lemma prod_nf A s B v : [tProd A s B ⇶* v] -> dnf v -> ∑ A0 B0, v = tProd A0 s B0 × isNf A A0 × isNf B B0.
Proof.
intros H; remember (tProd A s B) as t eqn:e; revert A B e; induction H as [t|t t' v H _ IH]; intros A B -> Hv.
- inversion Hv; subst; [|match goal with K : dne _ |- _ => inversion K end]; eexists _, _; split; [reflexivity|split; now apply dnf_isNf].
- inversion H; subst; destruct (IH _ _ eq_refl Hv) as (A0&B0&->&N1&N2); eexists _, _; (split; [reflexivity|split]); try assumption;
    (eapply isNf_dred; [|eassumption]); assumption.
Qed.
Lemma sig_nf A B v : [tSig A B ⇶* v] -> dnf v -> ∑ A0 B0, v = tSig A0 B0 × isNf A A0 × isNf B B0.
Proof.
intros H; remember (tSig A B) as t eqn:e; revert A B e; induction H as [t|t t' v H _ IH]; intros A B -> Hv.
- inversion Hv; subst; [|match goal with K : dne _ |- _ => inversion K end]; eexists _, _; split; [reflexivity|split; now apply dnf_isNf].
- inversion H; subst; destruct (IH _ _ eq_refl Hv) as (A0&B0&->&N1&N2); eexists _, _; (split; [reflexivity|split]); try assumption;
    (eapply isNf_dred; [|eassumption]); assumption.
Qed.
Lemma cv_prod_inv {G} F s B F' s' B' : cv G (tProd F s B) (tProd F' s' B') -> s = s' /\ cv G F F' /\
  rscoped (List.cons s (ctx_sorts G)) B /\ rscoped (List.cons s (ctx_sorts G)) B' /\ inhabited (eqNf B B').
Proof.
intros (S1&S2&[K]); destruct K as [v v' [H Hv] [H' Hv'] e].
destruct (prod_nf _ _ _ _ H Hv) as (A0&B0&->&K1&K2), (prod_nf _ _ _ _ H' Hv') as (A1&B1&->&K1'&K2').
unfold eqnf in e; cbn in e; injection e; intros e1 e2 e3; subst s'; split; [reflexivity|].
destruct S1 as [S1 S1'], S2 as [S2 S2']; split; [split; [exact S1|split; [exact S2|constructor; now exists A0 A1]]|split; [exact S1'|split; [exact S2'|constructor; now exists B0 B1]]].
Qed.
Lemma cv_sig_inv {G} F B F' B' : cv G (tSig F B) (tSig F' B') -> cv G F F' /\
  rscoped (List.cons set (ctx_sorts G)) B /\ rscoped (List.cons set (ctx_sorts G)) B' /\ inhabited (eqNf B B').
Proof.
intros (S1&S2&[K]); destruct K as [v v' [H Hv] [H' Hv'] e].
destruct (sig_nf _ _ _ H Hv) as (A0&B0&->&K1&K2), (sig_nf _ _ _ H' Hv') as (A1&B1&->&K1'&K2').
unfold eqnf in e; cbn in e; injection e; intros e1 e2.
destruct S1 as [S1 S1'], S2 as [S2 S2']; split; [split; [exact S1|split; [exact S2|constructor; now exists A0 A1]]|split; [exact S1'|split; [exact S2'|constructor; now exists B0 B1]]].
Qed.
(* types with different heads are not convertible *)
Lemma tag_nf t v : [t ⇶* v] -> dnf v -> tag t <> 0 -> tag (erase v) = tag t.
Proof.
intros H Hv; induction H as [t|t t' v H _ IH]; intros K; [now apply tag_pos|].
assert (e : tag t' = tag t) by (inversion H; subst; cbn in *; congruence).
rewrite <- e; apply IH; [exact Hv|congruence].
Qed.
Inductive tagw t : nat -> Prop := tgN : whne t -> tagw t 0 | tgC : tag t <> 0 -> tagw t (tag t).
Lemma cv_tag {G} t t' a a' n n' : cv G t t' -> [t ⤳* a] -> [t' ⤳* a'] -> tagw a n -> tagw a' n' -> n = n'.
Proof.
intros H R1 R2 Ha Ha'; destruct (cv_red _ _ _ _ R1 R2 H) as (_&_&[[v v' N N' e]]).
assert (A : forall b w m, isNf b w -> tagw b m -> tag (erase w) = m).
{ intros b w m Nw [Hb|Hb]; [apply tag_ne; exact (whne_nf _ _ Hb Nw)|destruct Nw; now apply tag_nf]. }
rewrite <- (A _ _ _ N Ha), <- (A _ _ _ N' Ha'); unfold eqnf in e; now rewrite e.
Qed.
Lemma cv_ren_rev {D G} (w : D ≤ G) t u : cv G t t -> cv G u u -> cv D (R w t) (R w u) -> cv G t u.
Proof.
intros (S1&_&[[t0 t1 Ht _ _]]) (S2&_&[[u0 u1 Hu _ _]]) (_&_&[K]); apply cv_i; auto; exists t0 u0; auto.
apply (eqnf_ren_rev _ _ (wk_to_ren (wk w)) (wk_inj w)); destruct K as [a b Ha Hb e].
pose proof (isNf_irr _ _ _ (isNf_wk _ _ w Ht) Ha) as e1; pose proof (isNf_irr _ _ _ (isNf_wk _ _ w Hu) Hb) as e2; subst a b; exact e.
Qed.

(** * Terms which reduce to neutral ones *)
Inductive N0r G t t' : Prop := N0i n n' : bot G -> cv G t t' -> [t ⤳* n] -> [t' ⤳* n'] -> whne n -> whne n' -> N0r G t t'.
Lemma N0_bot G t t' : N0r G t t' -> bot G. Proof. intros [? ? H]; exact H. Qed.
Lemma N0_esc G t t' : N0r G t t' -> cv G t t'. Proof. intros [? ? _ H]; exact H. Qed.
Lemma N0_ren D G (w : D ≤ G) t t' : N0r G t t' -> N0r D (R w t) (R w t').
Proof.
intros [n n' B K H H' W W']; apply (N0i _ _ _ (R w n) (R w n')); [exact (bot_mono _ _ w B)|now apply cv_ren|now apply R_red|now apply R_red|now apply R_whne|now apply R_whne].
Qed.
Lemma N0_sym G t t' : N0r G t t' -> N0r G t' t.
Proof. intros [n n' B K H H' W W']; apply (N0i _ _ _ n' n); auto; now apply cv_sym. Qed.
Lemma N0_trans G t t' t'' : N0r G t t' -> N0r G t' t'' -> N0r G t t''.
Proof. intros [n n' B K H H' W W'] [m m' _ L M M' V V']; apply (N0i _ _ _ n m'); auto; now eapply cv_trans. Qed.
Lemma N0_exp G t t1 t' t1' : sc G t -> sc G t' -> [t ⤳* t1] -> [t' ⤳* t1'] -> N0r G t1 t1' -> N0r G t t'.
Proof. intros S S' L L' [n n' B K H H' W W']; apply (N0i _ _ _ n n'); auto; [now apply (cv_exp _ t1 _ t1')|now etransitivity|now etransitivity]. Qed.
Lemma N0_whne G t t' : bot G -> whne t -> whne t' -> cv G t t' -> N0r G t t'. Proof. intros; apply (N0i _ _ _ t t'); auto; reflexivity. Qed.
Inductive N0s G t t' : Prop := N0si n n' : [t ⤳* n] -> [t' ⤳* n'] -> whne n -> whne n' -> cv G n n' -> N0s G t t'.
Lemma N0_red G t t' : N0r G t t' -> N0s G t t'.
Proof. intros [n n' B K H H' W W']; exists n n'; auto; now apply (cv_red t _ t' _). Qed.
Lemma N0_app G s t t' b b' : N0r G t t' -> (s = set -> cv G b b') -> N0r G (tApp t b s) (tApp t' b' s).
Proof.
intros H Hb; destruct (N0_red _ _ _ H) as [n n' R1 R2 W W' K]; destruct H as [_ _ B (S&S'&_) _ _ _ _].
apply (N0i _ _ _ (tApp n b s) (tApp n' b' s)); [exact B| |now apply redalg_app|now apply redalg_app|now constructor|now constructor].
apply (cv_exp _ (tApp n b s) _ (tApp n' b' s)); [apply sc_app; [exact S|intros e; exact (proj1 (Hb e))]|apply sc_app; [exact S'|intros e; exact (proj1 (proj2 (Hb e)))]|now apply redalg_app|now apply redalg_app|now apply cv_app].
Qed.
Lemma N0_fst G t t' : N0r G t t' -> N0r G (tFst t) (tFst t').
Proof.
intros H; destruct (N0_red _ _ _ H) as [n n' R1 R2 W W' (_&_&[K])]; destruct H as [_ _ B (S&S'&_) _ _ _ _].
apply (N0i _ _ _ (tFst n) (tFst n')); [exact B|apply cv_i; [exact S|exact S'|]|now apply redalg_fst|now apply redalg_fst|now constructor|now constructor].
apply (eqNf_exp _ (tFst n) _ (tFst n')); [now apply redalg_fst|now apply redalg_fst|now apply eqNf_tFst].
Qed.
Lemma N0_snd G t t' : N0r G t t' -> N0r G (tSnd t) (tSnd t').
Proof.
intros H; destruct (N0_red _ _ _ H) as [n n' R1 R2 W W' (_&_&[K])]; destruct H as [_ _ B (S&S'&_) _ _ _ _].
apply (N0i _ _ _ (tSnd n) (tSnd n')); [exact B|apply cv_i; [exact S|exact S'|]|now apply redalg_snd|now apply redalg_snd|now constructor|now constructor].
apply (eqNf_exp _ (tSnd n) _ (tSnd n')); [now apply redalg_snd|now apply redalg_snd|now apply eqNf_tSnd].
Qed.
Lemma N0_var G A n : in_ctx G n A set -> N0r G (tRel n) (tRel n).
Proof.
intros H; apply N0_whne; [destruct H; discriminate|constructor|constructor|]; apply cv_dnf; [exact (in_ctx_sorts _ _ _ _ H)|do 2 constructor].
Qed.
Lemma N0_elim G s P a b n P' a' b' n' : N0r G n n' -> cv G (tNatElim s P a b n) (tNatElim s P' a' b' n') -> N0r G (tNatElim s P a b n) (tNatElim s P' a' b' n').
Proof.
intros [m m' B _ H H' W W'] Hc; apply (N0i _ _ _ (tNatElim s P a b m) (tNatElim s P' a' b' m')); auto; [now apply redalg_natElim|now apply redalg_natElim|now constructor|now constructor].
Qed.

(** * Renamings and substitutions *)
Lemma shf_ren x t : ren_term (upRen_term_term x) (shf t) = shf (ren_term x t).
Proof. rewrite !renRen_term; now apply extRen_term. Qed.
Lemma shf_up_ren x t : ren_term (upRen_term_term (upRen_term_term x)) (ren_term (upRen_term_term shift) t) = ren_term (upRen_term_term shift) (ren_term (upRen_term_term x) t).
Proof. rewrite !renRen_term; apply extRen_term; now intros [|?]. Qed.
Lemma shf_up2_ren x t : ren_term (upRen_term_term (upRen_term_term (upRen_term_term x))) (ren_term (upRen_term_term (upRen_term_term shift)) t) =
  ren_term (upRen_term_term (upRen_term_term shift)) (ren_term (upRen_term_term (upRen_term_term x)) t).
Proof. rewrite !renRen_term; apply extRen_term; now intros [|[|n]]. Qed.
Lemma shf_sub s t : subst_term (up_term_term s) (shf t) = shf (subst_term s t).
Proof. rewrite renSubst_term, substRen_term; now apply ext_term. Qed.
Lemma shf_up_sub s t : subst_term (up_term_term (up_term_term s)) (ren_term (upRen_term_term shift) t) = ren_term (upRen_term_term shift) (subst_term (up_term_term s) t).
Proof.
rewrite renSubst_term, substRen_term; apply ext_term; intros [|n]; [reflexivity|].
change (shf (shf (s n)) = ren_term (upRen_term_term shift) (shf (s n))); now rewrite shf_ren.
Qed.
Lemma shf_up2_sub s t : subst_term (up_term_term (up_term_term (up_term_term s))) (ren_term (upRen_term_term (upRen_term_term shift)) t) =
  ren_term (upRen_term_term (upRen_term_term shift)) (subst_term (up_term_term (up_term_term s)) t).
Proof.
rewrite renSubst_term, substRen_term; apply ext_term; intros [|[|n]]; [reflexivity|reflexivity|]; unfold funcomp; cbn.
change (shf (shf (shf (s n))) = ren_term (upRen_term_term (upRen_term_term shift)) (shf (shf (s n)))); now rewrite !shf_ren.
Qed.
Lemma shf_one t b : (shf t)[b..] = t. Proof. now asimpl. Qed.
