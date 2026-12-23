(* Dependent codes for semantic types, their values, and the canonical relation between the values of two codes. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen.
Set Universe Polymorphism.
Set Primitive Projections.

(** * Well-formed contexts, and weakenings with a definitional composition *)
Inductive Sq (A : Prop) : SProp := sq : A -> Sq A.
Inductive sF : SProp :=.
Section Homs.
Context {GT : GenTyping}.
Record con := mkC { ct :> context; cwf : wfc ct }.
Record hom (D G : con) := mkH {
  act : forall X : context, X ≤ D -> X ≤ G;
  anat : forall X Y (p : X ≤ D) (q : Y ≤ X), Sq (act Y (Pred.comp q p) = Pred.comp q (act X p)) }.
End Homs.
Arguments act {GT D G}. Arguments anat {GT D G}. Arguments mkH {GT D G}. Arguments mkC {GT}.
Infix "⊑" := hom (at level 70).
Section Homs.
Context {GT : GenTyping}.
Definition hid {G} : G ⊑ G := mkH (fun X p => p) (fun X Y p q => sq _ eq_refl).
Definition hc {X D G} (u : X ⊑ D) (w : D ⊑ G) : X ⊑ G.
Proof.
refine (mkH (fun Y p => act w Y (act u Y p)) _).
intros Y Z p q; destruct (anat u Y Z p q) as [H], (anat w Y Z (act u Y p) q) as [H']; constructor; now rewrite H, H'.
Defined.
End Homs.
Infix "∘" := hc (at level 40, left associativity).
Section Homs.
Context {GT : GenTyping}.
Check (fun Y X D G (y : Y ⊑ X) (u : X ⊑ D) (w : D ⊑ G) => eq_refl : y ∘ (u ∘ w) = (y ∘ u) ∘ w).
Check (fun D G (w : D ⊑ G) => eq_refl : hid ∘ w = w).
Check (fun D G (w : D ⊑ G) => eq_refl : w ∘ hid = w).
Definition of_wk {D G : con} (w : D ≤ G) : D ⊑ G := mkH (fun X p => Pred.comp p w) (fun X Y p q => sq _ (eq_sym (Pred.assoc _ _ _ _ q p w))).
Lemma wk_dec D G (u v : D ≤ G) : {u = v} + {u <> v}.
Proof.
assert (dec : forall x y : weakening, {x = y} + {x <> y}) by decide equality.
destruct (dec u v) as [e|e]; [left; now apply wk_well_wk_wk_eq|right; intros ->; now apply e].
Defined.
Definition Rh {D G : con} (w : D ⊑ G) (t : term) : term := Pred.R (act w D wk_id) t.
Lemma act_nat (D G : con) (w : D ⊑ G) X (p : X ≤ D) : act w X p = Pred.comp p (act w D wk_id).
Proof.
destruct (wk_dec _ _ (act w X p) (Pred.comp p (act w D wk_id))) as [e|e]; [exact e|].
assert (Q : sF); [|destruct Q].
destruct (anat w D X wk_id p) as [H]; exfalso; apply e; now rewrite Pred.idr in H.
Qed.
Lemma Rh_comp X D G (u : X ⊑ D) (w : D ⊑ G) t : Rh u (Rh w t) = Rh (u ∘ w) t.
Proof. unfold Rh; rewrite Pred.R_comp; cbn; now rewrite (act_nat _ _ w _ (act u X wk_id)). Qed.
Lemma Rh_id G t : Rh (@hid _ G) t = t. Proof. apply Pred.R_id. Qed.
Lemma whne_Rh D G (w : D ⊑ G) t : whne t -> whne (Rh w t). Proof. apply Pred.R_whne. Qed.
Lemma Rh_red D G (w : D ⊑ G) t u : [t ⤳* u] -> [Rh w t ⤳* Rh w u]. Proof. apply Pred.R_red. Qed.
(* judgements are stable by weakening *)
Lemma Tcv_Rh D G (w : D ⊑ G) A B : Tcv G A B -> Tcv D (Rh w A) (Rh w B). Proof. apply Tcv_wk, cwf. Qed.
Lemma ttm_Rh D G (w : D ⊑ G) A t : ttm G A t -> ttm D (Rh w A) (Rh w t). Proof. apply ttm_wk, cwf. Qed.
Lemma tcv_Rh D G (w : D ⊑ G) A t u : tcv G A t u -> tcv D (Rh w A) (Rh w t) (Rh w u). Proof. apply tcv_wk, cwf. Qed.
Lemma ncv_Rh D G (w : D ⊑ G) A t u : ncv G A t u -> ncv D (Rh w A) (Rh w t) (Rh w u). Proof. apply ncv_wk, cwf. Qed.
Lemma trd_Rh D G (w : D ⊑ G) A t u : trd G A t u -> trd D (Rh w A) (Rh w t) (Rh w u). Proof. apply trd_wk, cwf. Qed.
Lemma N0_Rh D G (w : D ⊑ G) A t u : N0r G A t u -> N0r D (Rh w A) (Rh w t) (Rh w u). Proof. apply N0_wk, cwf. Qed.
Lemma nrel_mono v D G (w : D ⊑ G) t t' : nrel G v t t' -> nrel D v (Rh w t) (Rh w t'). Proof. apply nrel_wk, cwf. Qed.
(* extension by a variable *)
Definition cex (G : con) A (H : Tcv G A A) : con := mkC (ct G ,, A @ set) (wfc_ext G A H).
Definition nxt (G : con) A H : cex G A H ⊑ G := @of_wk (cex G A H) G (@wk1 (ct G) set A).
Lemma Rh_nxt G A H t : Rh (nxt G A H) t = shf t.
Proof. unfold Rh; cbn; rewrite Pred.idl; unfold Pred.R; apply extRen_term; intros n; apply wk1_ren. Qed.
Lemma ncv_var0 G A H : ncv (cex G A H) (shf A) (tRel 0) (tRel 0).
Proof. exact (ncv_var _ 0 (shf A) set (cwf (cex G A H)) (in_here (ct G) A set)). Qed.

(** ** The bodies of binders: renaming, and instances at an argument *)
Definition wkr {D G : con} (w : D ⊑ G) : nat -> nat := wk_to_ren (wk (act w D wk_id)).
Arguments wkr : simpl never.
Definition Rb {D G : con} (w : D ⊑ G) (B : term) : term := ren_term (upRen_term_term (wkr w)) B.
Definition sb {D G : con} (w : D ⊑ G) (b B : term) : term := subst_term (b .: (wkr w >> tRel)) B.
Lemma wkr_comp X D G (u : X ⊑ D) (w : D ⊑ G) : wkr (u ∘ w) =1 wkr w >> wkr u.
Proof. intros n; unfold wkr; cbn; rewrite (act_nat _ _ w _ (act u X wk_id)); apply (wk_compose_compose (wk (act u X wk_id)) (wk (act w D wk_id))). Qed.
Lemma wkr_id G : wkr (@hid _ G) =1 id. Proof. intros n; apply wk_to_ren_id. Qed.
Lemma Rb_comp X D G (u : X ⊑ D) (w : D ⊑ G) B : Rb u (Rb w B) = Rb (u ∘ w) B.
Proof. unfold Rb; rewrite renRen_term; apply extRen_term; intros [|n]; [reflexivity|]; cbn; unfold funcomp; now rewrite wkr_comp. Qed.
Lemma Rb_id G B : Rb (@hid _ G) B = B.
Proof. unfold Rb; transitivity (ren_term id B); [apply extRen_term; intros [|n]; [reflexivity|]; cbn; unfold funcomp; now rewrite wkr_id|apply rinstId'_term]. Qed.
Lemma sb_Rb X D G (u : X ⊑ D) (w : D ⊑ G) b B : sb u b (Rb w B) = sb (u ∘ w) b B.
Proof. unfold sb, Rb; rewrite renSubst_term; apply ext_term; intros [|n]; [reflexivity|]; cbn; unfold funcomp; now rewrite wkr_comp. Qed.
Lemma Rh_sb X D G (u : X ⊑ D) (w : D ⊑ G) b B : Rh u (sb w b B) = sb (u ∘ w) (Rh u b) B.
Proof. unfold sb, Rh, Pred.R; rewrite substRen_term; apply ext_term; intros [|n]; [reflexivity|]; cbn; unfold funcomp; cbn; now rewrite wkr_comp. Qed.
Lemma sb_id G b B : sb (@hid _ G) b B = B[b..].
Proof. unfold sb; apply ext_term; intros [|n]; [reflexivity|]; cbn; unfold funcomp; now rewrite wkr_id. Qed.
Lemma sb_eq D G (w : D ⊑ G) b B : sb w b B = (Rb w B)[b..].
Proof. rewrite <- (sb_id D), sb_Rb; reflexivity. Qed.
Lemma sb_nxt G A H B : sb (nxt G A H) (tRel 0) B = B.
Proof.
unfold sb; transitivity (subst_term tRel B); [|apply instId'_term]; apply ext_term; intros [|n]; [reflexivity|].
exact (Rh_nxt G A H (tRel n)).
Qed.
Lemma Tcv_Rb D G (w : D ⊑ G) A B B' : Tcv G A A -> Tcv (ct G ,, A @ set) B B' -> Tcv (ct D ,, Rh w A @ set) (Rb w B) (Rb w B').
Proof.
intros HA H; pose proof (Tcv_wk _ _ (wk_up set A (act w D wk_id)) _ _ (wfc_ext _ _ (Tcv_Rh _ _ w _ _ HA)) H) as K.
unfold Pred.R in K; rewrite !(extRen_term _ _ (wk_up_ren (act w D wk_id))) in K; exact K.
Qed.

(** * Presheaves of types: closed under restriction, definitionally *)
Record fam (G : con) := mkF { fm : forall D, D ⊑ G -> term; fnat : forall D (w : D ⊑ G) X (u : X ⊑ D), Sq (Rh u (fm D w) = fm X (u ∘ w)) }.
Record bfam (G : con) := mkB { bm : forall D, D ⊑ G -> term; bnat : forall D (w : D ⊑ G) X (u : X ⊑ D), Sq (Rb u (bm D w) = bm X (u ∘ w)) }.
Lemma sq_eq (t u : term) : Sq (t = u) -> t = u.
Proof. intros H; destruct (term_EqDec t u) as [e|e]; [exact e|]; assert (Q : sF); [|destruct Q]; destruct H as [H]; destruct (e H). Qed.
End Homs.
Arguments fm {GT G}. Arguments fnat {GT G}. Arguments mkF {GT G}. Arguments bm {GT G}. Arguments bnat {GT G}. Arguments mkB {GT G}.
Coercion fm : fam >-> Funclass. Coercion bm : bfam >-> Funclass.
Section Fams.
Context {GT : GenTyping}.
Lemma fn {G} (A : fam G) D (w : D ⊑ G) X (u : X ⊑ D) : Rh u (A D w) = A X (u ∘ w). Proof. apply sq_eq, fnat. Qed.
Lemma bn {G} (A : bfam G) D (w : D ⊑ G) X (u : X ⊑ D) : Rb u (A D w) = A X (u ∘ w). Proof. apply sq_eq, bnat. Qed.
Lemma fn0 {G} (A : fam G) D (w : D ⊑ G) : A D w = Rh w (A G hid). Proof. symmetry; exact (fn A _ hid _ w). Qed.
Lemma tcv_fn {G} (A : fam G) D (w : D ⊑ G) X (u : X ⊑ D) t t' : tcv D (A D w) t t' -> tcv X (A X (u ∘ w)) (Rh u t) (Rh u t').
Proof. rewrite <- fn; apply tcv_Rh. Qed.
Lemma trd_fn {G} (A : fam G) D (w : D ⊑ G) X (u : X ⊑ D) t t' : trd D (A D w) t t' -> trd X (A X (u ∘ w)) (Rh u t) (Rh u t').
Proof. rewrite <- fn; apply trd_Rh. Qed.
Lemma N0_fn {G} (A : fam G) D (w : D ⊑ G) X (u : X ⊑ D) t t' : N0r D (A D w) t t' -> N0r X (A X (u ∘ w)) (Rh u t) (Rh u t').
Proof. rewrite <- fn; apply N0_Rh. Qed.
Definition rstf {D G} (w : D ⊑ G) (A : fam G) : fam D := mkF (fun X u => A X (u ∘ w)) (fun X u Y y => fnat A X (u ∘ w) Y y).
Definition rstb {D G} (w : D ⊑ G) (A : bfam G) : bfam D := mkB (fun X u => A X (u ∘ w)) (fun X u Y y => bnat A X (u ∘ w) Y y).
Definition tmf {G : con} (t : term) : fam G := mkF (fun D w => Rh w t) (fun D w X u => sq _ (Rh_comp _ _ _ u w t)).
Definition bdf {G : con} (t : term) : bfam G := mkB (fun D w => Rb w t) (fun D w X u => sq _ (Rb_comp _ _ _ u w t)).
Definition sortf {G : con} so : fam G := mkF (fun _ _ => tSort so) (fun _ _ _ _ => sq _ eq_refl).
Definition natf {G : con} : fam G := mkF (fun _ _ => tNat) (fun _ _ _ _ => sq _ eq_refl).
Definition mpf {G : con} (tP : term -> term -> term) (H : forall D X (u : X ⊑ D) A B, Rh u (tP A B) = tP (Rh u A) (Rb u B)) (A : fam G) (B : bfam G) : fam G.
Proof. refine (mkF (fun D w => tP (A D w) (B D w)) _); intros D w X u; destruct (fnat A D w X u) as [e], (bnat B D w X u) as [e']; constructor; now rewrite H, e, e'. Defined.
Definition pif {G} := @mpf G tProd (fun _ _ _ _ _ => eq_refl).
Definition sgf {G} := @mpf G tSig (fun _ _ _ _ _ => eq_refl).
(* eliminations of a term *)
Definition appf {D} (t : fam D) {X} (u : X ⊑ D) (b : term) : fam X.
Proof. refine (mkF (fun Y y => tApp (t Y (y ∘ u)) (Rh y b)) _); intros Y y Z z; destruct (fnat t Y (y ∘ u) Z z) as [e]; constructor; exact (f_equal2 tApp e (Rh_comp _ _ _ z y b)). Defined.
Definition fstf {D} (t : fam D) : fam D.
Proof. refine (mkF (fun Y y => tFst (t Y y)) _); intros Y y Z z; destruct (fnat t Y y Z z) as [e]; constructor; exact (f_equal tFst e). Defined.
Definition sndf {D} (t : fam D) : fam D.
Proof. refine (mkF (fun Y y => tSnd (t Y y)) _); intros Y y Z z; destruct (fnat t Y y Z z) as [e]; constructor; exact (f_equal tSnd e). Defined.

(** * Candidates for a type *)
Definition rel (G : con) := forall D, D ⊑ G -> term -> term -> Prop.
Definition rst {D G} (w : D ⊑ G) (P : rel G) : rel D := fun X u => P X (u ∘ w).
Definition eqr {G} (P Q : rel G) := forall D (w : D ⊑ G) t t', P D w t t' <-> Q D w t t'.
Record cand {G} (A : fam G) (P : rel G) : Prop := {
  c_sym : forall D (w : D ⊑ G) t t', P D w t t' -> P D w t' t;
  c_trans : forall D (w : D ⊑ G) t t' t'', P D w t t' -> P D w t' t'' -> P D w t t'';
  c_mono : forall D (w : D ⊑ G) X (u : X ⊑ D) t t', P D w t t' -> P X (u ∘ w) (Rh u t) (Rh u t');
  c_ne : forall D (w : D ⊑ G) t t', ncv D (A D w) t t' -> P D w t t';
  c_exp : forall D (w : D ⊑ G) t t1 t' t1', trd D (A D w) t t1 -> trd D (A D w) t' t1' -> P D w t1 t1' -> P D w t t';
  c_esc : forall D (w : D ⊑ G) t t', P D w t t' -> tcv D (A D w) t t' }.
End Fams.
Arguments c_sym {GT G A P}. Arguments c_trans {GT G A P}. Arguments c_mono {GT G A P}. Arguments c_ne {GT G A P}. Arguments c_exp {GT G A P}. Arguments c_esc {GT G A P}.
Section Cands.
Context {GT : GenTyping}.
Lemma cand_rst D G (w : D ⊑ G) A P : cand A P -> cand (rstf w A) (rst w P).
Proof.
intros C; constructor; unfold rst; cbn.
- intros X x t t'; apply (c_sym C).
- intros X x t t' t''; apply (c_trans C).
- intros X x Y u t t' H; exact (c_mono C _ (x ∘ w) _ u _ _ H).
- intros X x t t'; apply (c_ne C).
- intros X x t t1 t' t1'; apply (c_exp C).
- intros X x t t'; apply (c_esc C).
Qed.
Lemma fam_cv G (A A' : fam G) : Tcv G (A G hid) (A' G hid) -> forall D (w : D ⊑ G), Tcv D (A D w) (A' D w).
Proof. intros H D w; rewrite (fn0 A), (fn0 A'); now apply Tcv_Rh. Qed.
Lemma cand_cv G (A A' : fam G) P : Tcv G (A G hid) (A' G hid) -> cand A P -> cand A' P.
Proof.
intros H C; pose proof (fam_cv _ _ _ H) as K; constructor.
- apply (c_sym C).
- apply (c_trans C).
- apply (c_mono C).
- intros D w t t' N; apply (c_ne C); exact (ncv_conv _ _ _ _ _ N (Tcv_sym _ _ _ (K D w))).
- intros D w t t1 t' t1' R R'; apply (c_exp C); [exact (trd_conv _ _ _ _ _ R (Tcv_sym _ _ _ (K D w)))|exact (trd_conv _ _ _ _ _ R' (Tcv_sym _ _ _ (K D w)))].
- intros D w t t' N; exact (tcv_conv _ _ _ _ _ (c_esc C _ _ _ _ N) (K D w)).
Qed.
Lemma cand_fam G (A A' : fam G) P : (forall D (w : D ⊑ G), A D w = A' D w) -> cand A P -> cand A' P.
Proof.
intros H C; constructor.
- apply (c_sym C).
- apply (c_trans C).
- apply (c_mono C).
- intros D w; rewrite <- H; apply (c_ne C).
- intros D w; rewrite <- H; apply (c_exp C).
- intros D w; rewrite <- H; apply (c_esc C).
Qed.
Lemma cand_eqr G (A : fam G) P Q : eqr P Q -> cand A P -> cand A Q.
Proof.
intros H C; constructor.
- intros D w t t' K; apply H, (c_sym C), H, K.
- intros D w t t' t'' K K'; apply H; apply H in K, K'; exact (c_trans C _ _ _ _ _ K K').
- intros D w X u t t' K; apply H, (c_mono C), H, K.
- intros D w t t' K; apply H, (c_ne C), K.
- intros D w t t1 t' t1' R R' K; apply H, (c_exp C _ _ _ _ _ _ R R'), H, K.
- intros D w t t' K; apply (c_esc C), H, K.
Qed.
Lemma eqr_refl G (P : rel G) : eqr P P. Proof. intros D w t t'; reflexivity. Qed.
Lemma eqr_sym G (P Q : rel G) : eqr P Q -> eqr Q P. Proof. intros H D w t t'; split; apply H. Qed.
Lemma eqr_trans G (P Q S : rel G) : eqr P Q -> eqr Q S -> eqr P S.
Proof. intros H H' D w t t'; split; intros K; [apply H', H, K|apply H, H', K]. Qed.
Lemma eqr_rst D G (w : D ⊑ G) (P Q : rel G) : eqr P Q -> eqr (rst w P) (rst w Q). Proof. intros H X u; apply H. Qed.
(* the relation of neutral terms is a candidate for the types without eta *)
Definition N0 {G} (A : fam G) : rel G := fun D w t t' => N0r D (A D w) t t'.
Lemma N0_cand G (A : fam G) P : pos P -> Tcv G (A G hid) P -> cand A (N0 A).
Proof.
intros HP E; constructor; unfold N0; intros D w; [apply N0_sym|apply N0_trans| |apply N0_ne|apply N0_exp|].
- intros X u t t' H; rewrite <- fn; now apply N0_Rh.
- intros t t' H; rewrite (fn0 A D w) in H |- *; refine (N0_esc _ _ (Rh w P) _ _ (Tcv_Rh _ _ w _ _ E) _ H); destruct HP as [HP]; constructor; now apply isPosType_ren.
Qed.
Lemma N0_eqr G (A A' : fam G) : Tcv G (A G hid) (A' G hid) -> eqr (N0 A) (N0 A').
Proof. intros H D w t t'; pose proof (fam_cv _ _ _ H D w) as K; split; intros N; [exact (N0_conv _ _ _ _ _ N K)|exact (N0_conv _ _ _ _ _ N (Tcv_sym _ _ _ K))]. Qed.
(* the last variable of an extended context *)
Lemma nxt_N0 {D} (A : fam D) (H : Tcv D (A D hid) (A D hid)) : N0r (cex D _ H) (A _ (nxt D _ H)) (tRel 0) (tRel 0).
Proof. refine (eq_ind _ (fun T => N0r (cex D _ H) T (tRel 0) (tRel 0)) _ _ (fn A D hid _ (nxt D _ H))); rewrite Rh_nxt; apply N0_ne, ncv_var0. Qed.
Lemma nxt_B {D : con} (A : term) (H : Tcv D A A) (B : bfam D) : (B _ (nxt D _ H))[(tRel 0)..] = B D hid.
Proof.
refine (eq_trans (f_equal (fun T => T[(tRel 0)..]) (eq_sym (bn B D hid _ (nxt D _ H)))) _).
rewrite <- sb_eq; apply sb_nxt.
Qed.
Lemma eta_nxt {D} (A : fam D) (B : bfam D) t t' (H : Tcv D (A D hid) (A D hid)) : Tcv (ct D ,, A D hid @ set) (B D hid) (B D hid) ->
  ttm D (tProd (A D hid) (B D hid)) t -> ttm D (tProd (A D hid) (B D hid)) t' ->
  (forall X (u : X ⊑ D), N0r X (A X u) (tRel 0) (tRel 0) -> tcv X ((B X u)[(tRel 0)..]) (tApp (Rh u t) (tRel 0)) (tApp (Rh u t') (tRel 0))) ->
  tcv D (tProd (A D hid) (B D hid)) t t'.
Proof.
intros HB Ht Ht' M; pose proof (M _ _ (nxt_N0 A H)) as Q; rewrite nxt_B, !Rh_nxt in Q; exact (tcv_eta _ _ _ _ _ H HB Ht Ht' Q).
Qed.
End Cands.
Section CodesG.
Context {GT : GenTyping}.
(** * Codes, over an abstract leaf (none for small codes, [U] for the large ones) *)
Record leaf := {
  lf : Type;                                             (* is there a leaf? *)
  LV : con -> Type;                                      (* its values *)
  Ld : forall D, fam D -> LV D;                          (* that of a neutral term *)
  Lr : forall D X, X ⊑ D -> LV D -> LV X;
  Lr_id : forall D v, Lr D D hid v = v;
  Lr_comp : forall D X Y (u : X ⊑ D) (y : Y ⊑ X) v, Lr X Y y (Lr D X u v) = Lr D Y (y ∘ u) v;
  LE : forall D, term -> LV D -> term -> LV D -> Prop;
  L_sym : forall D t v t' v', LE D t v t' v' -> LE D t' v' t v;
  L_trans : forall D t v t' v' t'' v'', LE D t v t' v' -> LE D t' v' t'' v'' -> LE D t v t'' v'';
  L_mono : forall D X (u : X ⊑ D) t v t' v', LE D t v t' v' -> LE X (Rh u t) (Lr D X u v) (Rh u t') (Lr D X u v');
  Lr_d : forall D X (u : X ⊑ D) τ, Lr D X u (Ld D τ) = Ld X (rstf u τ);
  L_esc : forall D t v t' v', LE D t v t' v' -> tcv D (tSort set) t t';
  L_ne : forall D (τ τ' : fam D), N0r D (tSort set) (τ D hid) (τ' D hid) -> LE D (τ D hid) (Ld D τ) (τ' D hid) (Ld D τ');
  L_mix : forall D t v t' v2, LE D t v t v2 -> LE D t v t' v -> LE D t' v t' v2;
  L_mix2 : forall D t v t' v', LE D t v t' v' -> LE D t v t' v;
  L_exp : forall (D : con) t t1 v t' t1' v', trd D (tSort set) t t1 -> trd D (tSort set) t' t1' -> LE D t1 v t1' v' -> LE D t v t' v' }.

(* Values of dependent pairs: a presheaf of first components, and a second component. The type of the latter depends on a
   term for the first projection, which a value does not determine: so it is defined on any representative of it, among
   those allowed by a predicate [gR], which is part of the value. *)
#[universes(cumulative)] Record sgv {D : con} (VA : forall X, X ⊑ D -> Type) (KA : forall X (u : X ⊑ D), term -> VA X u -> Prop)
  (VB : forall X (u : X ⊑ D) b (v : VA X u), KA X u b v -> Type) := mkG {
  g1 : forall X (u : X ⊑ D), VA X u;
  gR : forall X (u : X ⊑ D), term -> Prop;
  g2 : forall X (u : X ⊑ D) b (k : KA X u b (g1 X u)), gR X u b -> VB X u b (g1 X u) k }.
Arguments mkG {D VA KA VB}. Arguments g1 {D VA KA VB}. Arguments gR {D VA KA VB}. Arguments g2 {D VA KA VB}.

Section Codes.
Context (L : leaf).
(* Small induction-recursion: a code is indexed by its presheaf of values. The codomain of a product, and its elements,
   are only defined on valid arguments. Validity is a relation defined on codes, after them: so a product stores an
   arbitrary relation [K] on arguments, and the equivalence of codes forces it to be that of the domain. It is stored, and not
   only the predicate of validity, so that the relation on the elements of a product can be defined from one code ([Sv]). *)
#[universes(cumulative)] Inductive code : forall G, (forall D, D ⊑ G -> Type) -> Type :=
| cS G (A : fam G) (P : rel G) : code G (fun _ _ => unit)
| cN G : code G (fun _ _ => num)
| cT G (so : sort) : code G (fun D _ => rel D)
| cL G (l : lf L) : code G (fun D _ => LV L D)
| cP G (Bf : bfam G) G0 (w0 : G ⊑ G0) (Va : forall D, D ⊑ G0 -> Type) (a : code G0 Va)
    (K : forall D (w : D ⊑ G0), term -> Va D w -> term -> Va D w -> Prop)
    (Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w), K D w b v b v -> forall X, X ⊑ D -> Type) (f : forall D w b v k, code D (Vf D w b v k)) :
    code G (fun D w => forall X (u : X ⊑ D) b (v : Va X (u ∘ w ∘ w0)) (k : K X (u ∘ w ∘ w0) b v b v), Vf X (u ∘ w ∘ w0) b v k X hid)
| cG G (Bf : bfam G) G0 (w0 : G ⊑ G0) (Va : forall D, D ⊑ G0 -> Type) (a : code G0 Va)
    (K : forall D (w : D ⊑ G0), term -> Va D w -> term -> Va D w -> Prop)
    (Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w), K D w b v b v -> forall X, X ⊑ D -> Type) (f : forall D w b v k, code D (Vf D w b v k)) :
    code G (fun D w => sgv (fun X (u : X ⊑ D) => Va X (u ∘ w ∘ w0)) (fun X u b v => K X (u ∘ w ∘ w0) b v b v) (fun X u b v k => Vf X (u ∘ w ∘ w0) b v k X hid)).

(* the type of the elements: that of a product is computed from its domain and from its body *)
Fixpoint ty {G V} (c : code G V) : fam G := match c with
| cS _ A _ => A | cN _ => natf | cT _ so => sortf so | cL _ _ => sortf set
| cP _ Bf _ w0 _ a _ _ _ => pif (rstf w0 (ty a)) Bf
| cG _ Bf _ w0 _ a _ _ _ => sgf (rstf w0 (ty a)) Bf end.
(* the value of a neutral term *)
Fixpoint dv {G V} (c : code G V) : forall D (w : D ⊑ G), fam D -> V D w := match c with
| cS _ _ _ => fun _ _ _ => tt | cN _ => fun _ _ _ => vN | cT _ _ => fun D _ τ => N0 τ | cL _ _ => fun D _ τ => Ld L D τ
| cP _ _ _ w0 _ _ _ _ f => fun D w τ X u b v k => dv (f X _ b v k) X hid (appf τ u b)
| cG _ _ _ w0 _ a _ _ f => fun D w τ => mkG (fun X u => dv a X (u ∘ w ∘ w0) (fstf (rstf u τ))) (fun _ _ _ => True) (fun X u b k _ => dv (f X _ b _ k) X hid (sndf (rstf u τ))) end.
Definition rv {G V} (c : code G V) : forall D (w : D ⊑ G) X (u : X ⊑ D), V D w -> V X (u ∘ w) := match c with
| cS _ _ _ => fun _ _ _ _ v => v | cN _ => fun _ _ _ _ v => v | cT _ _ => fun _ _ _ u v => rst u v | cL _ _ => fun D _ X u v => Lr L D X u v
| cP _ _ _ _ _ _ _ _ _ => fun D w X u g Y y => g Y (y ∘ u)
| cG _ _ _ _ _ _ _ _ _ => fun D w X u g => mkG (fun Y y => g1 g Y (y ∘ u)) (fun Y y => gR g Y (y ∘ u)) (fun Y y => g2 g Y (y ∘ u)) end.

Record rels {G} (V : forall D, D ⊑ G -> Type) {G'} (V' : forall D, D ⊑ G' -> Type) := {
  Eq : forall D (w : D ⊑ G) (w' : D ⊑ G'), Prop;
  E : forall D (w : D ⊑ G) (w' : D ⊑ G'), term -> V D w -> term -> V' D w' -> Prop }.
Arguments Eq {G V G' V'}. Arguments E {G V G' V'}.
Definition no {G V G' V'} : @rels G V G' V' := {| Eq := fun _ _ _ => False; E := fun _ _ _ _ _ _ _ => False |}.
(* the relations on the arguments of two products are those induced by something *)
Definition Ks {G V G' V'} (R : @rels G V G' V') (K : forall D (w : D ⊑ G), term -> V D w -> term -> V D w -> Prop) (K' : forall D (w : D ⊑ G'), term -> V' D w -> term -> V' D w -> Prop) D w w' : Prop :=
  (forall X (u : X ⊑ D) b v b1 v1, K X (u ∘ w) b v b1 v1 <-> exists b' v', E R X (u ∘ w) (u ∘ w') b v b' v' /\ E R X (u ∘ w) (u ∘ w') b1 v1 b' v') /\
  (forall X (u : X ⊑ D) b' v' b1' v1', K' X (u ∘ w') b' v' b1' v1' <-> exists b v, E R X (u ∘ w) (u ∘ w') b v b' v' /\ E R X (u ∘ w) (u ∘ w') b v b1' v1').
(* the body gives the types of the codomain; the types of two products, and of two pairs, are convertible *)
Definition coB {G} (Bf : bfam G) {G0} (w0 : G ⊑ G0) {Va : forall D, D ⊑ G0 -> Type} (a : code G0 Va) (K : forall D (w : D ⊑ G0), term -> Va D w -> term -> Va D w -> Prop)
  {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w), K D w b v b v -> forall X, X ⊑ D -> Type} (f : forall D (w : D ⊑ G0) b (v : Va D w) k, code D (Vf D w b v k)) D (w : D ⊑ G) : Prop :=
  (forall X (u : X ⊑ D), Tcv (ct X ,, ty a X (u ∘ w ∘ w0) @ set) (Bf X (u ∘ w)) (Bf X (u ∘ w))) /\
  (forall X (u : X ⊑ D) b v k, Tcv X (ty (f X (u ∘ w ∘ w0) b v k) X hid) ((Bf X (u ∘ w))[b..])).
Definition cvPS (D : con) A B A' B' : Prop := Tcv D (tProd A B) (tProd A' B') /\ Tcv D (tSig A B) (tSig A' B').
(* propositional codes: iterated products of codes without values *)
Fixpoint pl {G V} (c : code G V) : forall D, D ⊑ G -> Prop := match c with
| cS _ _ _ => fun _ _ => True
| cP _ _ _ w0 _ _ K _ f => fun D w => forall X (u : X ⊑ D) b v k, pl (f X (u ∘ w ∘ w0) b v k) X hid
| _ => fun _ _ => False end.
(* their relation on terms; it does not depend on values, and is irrelevant for the other codes *)
Fixpoint Sv {G V} (c : code G V) : rel G := match c in code G _ return rel G with
| cS _ _ P => P
| cP _ Bf _ w0 _ a K _ f => fun D w t t' => tcv D (tProd (ty a D (w ∘ w0)) (Bf D w)) t t' /\
    forall X (u : X ⊑ D) b v b' v', K X (u ∘ w ∘ w0) b v b' v' -> forall k, Sv (f X (u ∘ w ∘ w0) b v k) X hid (tApp (Rh u t) b) (tApp (Rh u t') b')
| _ => fun _ _ _ _ => True end.
(* two propositional codes with the same relation, and convertible types *)
Definition Mq {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') : Prop :=
  pl c D w /\ pl c' D w' /\ cand (rstf w (ty c)) (rst w (Sv c)) /\ cand (rstf w' (ty c')) (rst w' (Sv c')) /\ eqr (rst w (Sv c)) (rst w' (Sv c')) /\ Tcv D (ty c D w) (ty c' D w').
(* Two codes are equivalent when they are structurally so, or when both are propositional, with the same relation on terms: [cS P]
   is then equivalent to a product of propositions with this relation, whatever its domain. Values are ignored in the second case. *)
Fixpoint rl@{a b c d e a' b' c' d' e' x y | +} {G} {V : forall D, D ⊑ G -> Type@{a}} (c : code@{a b c d e} G V) : forall G' (V' : forall D, D ⊑ G' -> Type@{a'}) (c' : code@{a' b' c' d' e'} G' V'), rels@{x y} V V' := match c in code G V return forall G' (V' : forall D, D ⊑ G' -> Type@{a'}), code@{a' b' c' d' e'} G' V' -> rels@{x y} V V' with
| cS G A P => fun G' V' c' => match c' in code G' V' return rels (fun D (_ : D ⊑ G) => unit) V' with
  | cS _ A' P' => {| Eq := fun D w w' => cand (rstf w A) (rst w P) /\ cand (rstf w' A') (rst w' P') /\ eqr (rst w P) (rst w' P') /\ Tcv D (A D w) (A' D w');
                  E := fun D w w' t _ t' _ => P D w t t' /\ P' D w' t t' |}
  | cP _ _ _ _ _ _ _ _ _ as c' => {| Eq := fun D w w' => Mq@{a b c d e a' b' c' d' e'} (cS@{a b c d e} G A P) c' D w w'; E := fun D w w' t _ t' _ => P D w t t' /\ Sv@{a' b' c' d' e'} c' D w' t t' |}
  | _ => no end
| cN G => fun G' V' c' => match c' in code G' V' return rels (fun D (_ : D ⊑ G) => num) V' with
  | cN G' => @Build_rels G (fun D _ => num) G' (fun D _ => num) (fun _ _ _ => True) (fun D _ _ t v t' v' => v = v' /\ nrel D v t t')
  | _ => no end
| cT G so => fun G' V' c' => match c' in code G' V' return rels (fun D (_ : D ⊑ G) => rel D) V' with
  | cT _ so' => {| Eq := fun _ _ _ => so = so'; E := fun D _ _ t C t' C' => tcv D (tSort so) t t' /\ cand (tmf t) C /\ cand (tmf t') C' /\ eqr C C' |}
  | _ => no end
| cL G l => fun G' V' c' => match c' in code G' V' return rels (fun D (_ : D ⊑ G) => LV L D) V' with
  | cL _ _ => {| Eq := fun _ _ _ => True; E := fun D _ _ t v t' v' => LE L D t v t' v' |}
  | _ => no end
| cP G Bf G0 w0 Va a K Vf f => fun G' V' c' =>
  match c' in code G' V' return rels (fun D (w : D ⊑ G) => forall X (u : X ⊑ D) b (v : Va X (u ∘ w ∘ w0)) (k : K X (u ∘ w ∘ w0) b v b v), Vf X (u ∘ w ∘ w0) b v k X hid) V' with
  | cP G1 Bf' G0' w0' Va' a' K' Vf' f' =>
    {| Eq := fun D w w' => Mq@{a b c d e a' b' c' d' e'} (cP@{a b c d e} G Bf G0 w0 Va a K Vf f) (cP@{a' b' c' d' e'} G1 Bf' G0' w0' Va' a' K' Vf' f') D w w' \/ (Eq (rl a _ _ a') D (w ∘ w0) (w' ∘ w0') /\ (Ks (rl a _ _ a') K K' D (w ∘ w0) (w' ∘ w0') /\ cvPS D (ty a D (w ∘ w0)) (Bf D w) (ty a' D (w' ∘ w0')) (Bf' D w') /\ coB Bf w0 a K f D w /\ coB Bf' w0' a' K' f' D w') /\
         forall X (u : X ⊑ D) b v b' v', E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b v b' v' -> forall Y (y : Y ⊑ X) k k1 k' k1',
           let c := f X (u ∘ w ∘ w0) b v k in let c1 := f Y (y ∘ u ∘ w ∘ w0) (Rh y b) (rv a _ _ _ y v) k1 in
           let c' := f' X (u ∘ w' ∘ w0') b' v' k' in let c1' := f' Y (y ∘ u ∘ w' ∘ w0') (Rh y b') (rv a' _ _ _ y v') k1' in
           Eq (rl c _ _ c') Y y y /\ Eq (rl c _ _ c1') Y y hid /\ Eq (rl c1 _ _ c') Y hid y /\ Eq (rl c1 _ _ c1') Y hid hid);
       E := fun D w w' t g t' g' => Sv@{a b c d e} (cP@{a b c d e} G Bf G0 w0 Va a K Vf f) D w t t' /\ Sv@{a' b' c' d' e'} (cP@{a' b' c' d' e'} G1 Bf' G0' w0' Va' a' K' Vf' f') D w' t t' /\
         (pl@{a b c d e} (cP@{a b c d e} G Bf G0 w0 Va a K Vf f) D w /\ pl@{a' b' c' d' e'} (cP@{a' b' c' d' e'} G1 Bf' G0' w0' Va' a' K' Vf' f') D w' \/
         forall X (u : X ⊑ D) b v b' v', E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b v b' v' -> forall Y (y : Y ⊑ X) k k1 k' k1',
           let c := f X (u ∘ w ∘ w0) b v k in let c1 := f Y (y ∘ u ∘ w ∘ w0) (Rh y b) (rv a _ _ _ y v) k1 in
           let c' := f' X (u ∘ w' ∘ w0') b' v' k' in let c1' := f' Y (y ∘ u ∘ w' ∘ w0') (Rh y b') (rv a' _ _ _ y v') k1' in
           let T := Rh y (tApp (Rh u t) b) in let T' := Rh y (tApp (Rh u t') b') in
           let h := rv c X hid Y y (g X u b v k) in let h1 := g Y (y ∘ u) (Rh y b) (rv a _ _ _ y v) k1 in
           let h' := rv c' X hid Y y (g' X u b' v' k') in let h1' := g' Y (y ∘ u) (Rh y b') (rv a' _ _ _ y v') k1' in
           E (rl c _ _ c') Y y y T h T' h' /\ E (rl c _ _ c1') Y y hid T h T' h1' /\
           E (rl c1 _ _ c') Y hid y T h1 T' h' /\ E (rl c1 _ _ c1') Y hid hid T h1 T' h1') |}
  | cS _ A' P' => {| Eq := fun D w w' => Mq@{a b c d e a' b' c' d' e'} (cP@{a b c d e} G Bf G0 w0 Va a K Vf f) (cS@{a' b' c' d' e'} _ A' P') D w w'; E := fun D w w' t _ t' _ => Sv@{a b c d e} (cP@{a b c d e} G Bf G0 w0 Va a K Vf f) D w t t' /\ P' D w' t t' |}
  | _ => no end
(* the equivalence is that of products, so that its theory applies *)
| cG G Bf G0 w0 Va a K Vf f => fun G' V' c' =>
  match c' in code G' V' return rels (fun D (w : D ⊑ G) => sgv (fun X (u : X ⊑ D) => Va X (u ∘ w ∘ w0)) (fun X u b v => K X (u ∘ w ∘ w0) b v b v) (fun X u b v k => Vf X (u ∘ w ∘ w0) b v k X hid)) V' with
  | cG _ Bf' G0' w0' Va' a' K' Vf' f' =>
    {| Eq := fun D w w' => Eq (rl a _ _ a') D (w ∘ w0) (w' ∘ w0') /\ (Ks (rl a _ _ a') K K' D (w ∘ w0) (w' ∘ w0') /\ cvPS D (ty a D (w ∘ w0)) (Bf D w) (ty a' D (w' ∘ w0')) (Bf' D w') /\ coB Bf w0 a K f D w /\ coB Bf' w0' a' K' f' D w') /\
         forall X (u : X ⊑ D) b v b' v', E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b v b' v' -> forall Y (y : Y ⊑ X) k k1 k' k1',
           let c := f X (u ∘ w ∘ w0) b v k in let c1 := f Y (y ∘ u ∘ w ∘ w0) (Rh y b) (rv a _ _ _ y v) k1 in
           let c' := f' X (u ∘ w' ∘ w0') b' v' k' in let c1' := f' Y (y ∘ u ∘ w' ∘ w0') (Rh y b') (rv a' _ _ _ y v') k1' in
           Eq (rl c _ _ c') Y y y /\ Eq (rl c _ _ c1') Y y hid /\ Eq (rl c1 _ _ c') Y hid y /\ Eq (rl c1 _ _ c1') Y hid hid;
       E := fun D w w' t g t' g' => tcv D (tSig (ty a D (w ∘ w0)) (Bf D w)) t t' /\
         (forall X (u : X ⊑ D) Y (y : Y ⊑ X), let T := tFst (Rh (y ∘ u) t) in let T' := tFst (Rh (y ∘ u) t') in
           let h := rv a X (u ∘ w ∘ w0) Y y (g1 g X u) in let h1 := g1 g Y (y ∘ u) in let h' := rv a' X (u ∘ w' ∘ w0') Y y (g1 g' X u) in let h1' := g1 g' Y (y ∘ u) in
           let R := E (rl a _ _ a') Y (y ∘ u ∘ w ∘ w0) (y ∘ u ∘ w' ∘ w0') in R T h T' h' /\ R T h T' h1' /\ R T h1 T' h' /\ R T h1 T' h1') /\
         (forall X (u : X ⊑ D) b, E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b (g1 g X u) (tFst (Rh u t')) (g1 g' X u) -> gR g X u b) /\
         (forall X (u : X ⊑ D) b', E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') (tFst (Rh u t)) (g1 g X u) b' (g1 g' X u) -> gR g' X u b') /\
         (forall X (u : X ⊑ D) b b', E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b (g1 g X u) (tFst (Rh u t')) (g1 g' X u) ->
           E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') (tFst (Rh u t)) (g1 g X u) b' (g1 g' X u) -> forall Y (y : Y ⊑ X) k k1 k' k1' q q1 q' q1',
           let c := f X (u ∘ w ∘ w0) b (g1 g X u) k in let c1 := f Y (y ∘ u ∘ w ∘ w0) (Rh y b) (g1 g Y (y ∘ u)) k1 in
           let c' := f' X (u ∘ w' ∘ w0') b' (g1 g' X u) k' in let c1' := f' Y (y ∘ u ∘ w' ∘ w0') (Rh y b') (g1 g' Y (y ∘ u)) k1' in
           let T := tSnd (Rh (y ∘ u) t) in let T' := tSnd (Rh (y ∘ u) t') in
           let h := rv c X hid Y y (g2 g X u b k q) in let h1 := g2 g Y (y ∘ u) (Rh y b) k1 q1 in
           let h' := rv c' X hid Y y (g2 g' X u b' k' q') in let h1' := g2 g' Y (y ∘ u) (Rh y b') k1' q1' in
           E (rl c _ _ c') Y y y T h T' h' /\ E (rl c _ _ c1') Y y hid T h T' h1' /\
           E (rl c1 _ _ c') Y hid y T h1 T' h' /\ E (rl c1 _ _ c1') Y hid hid T h1 T' h1') |}
  | _ => no end end.
(* the structural equivalence of products, and the corresponding relation *)
Definition srl {G V} (c : code G V) : forall G' V' (c' : code G' V'), rels V V' := match c in code G V return forall G' V', code G' V' -> rels V V' with
| cP G Bf G0 w0 Va a K Vf f => fun G' V' c' =>
  match c' in code G' V' return rels (fun D (w : D ⊑ G) => forall X (u : X ⊑ D) b (v : Va X (u ∘ w ∘ w0)) (k : K X (u ∘ w ∘ w0) b v b v), Vf X (u ∘ w ∘ w0) b v k X hid) V' with
  | cP _ Bf' G0' w0' Va' a' K' Vf' f' =>
    {| Eq := fun D w w' => Eq (rl a _ _ a') D (w ∘ w0) (w' ∘ w0') /\ (Ks (rl a _ _ a') K K' D (w ∘ w0) (w' ∘ w0') /\ cvPS D (ty a D (w ∘ w0)) (Bf D w) (ty a' D (w' ∘ w0')) (Bf' D w') /\ coB Bf w0 a K f D w /\ coB Bf' w0' a' K' f' D w') /\
         forall X (u : X ⊑ D) b v b' v', E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b v b' v' -> forall Y (y : Y ⊑ X) k k1 k' k1',
           let c := f X (u ∘ w ∘ w0) b v k in let c1 := f Y (y ∘ u ∘ w ∘ w0) (Rh y b) (rv a _ _ _ y v) k1 in
           let c' := f' X (u ∘ w' ∘ w0') b' v' k' in let c1' := f' Y (y ∘ u ∘ w' ∘ w0') (Rh y b') (rv a' _ _ _ y v') k1' in
           Eq (rl c _ _ c') Y y y /\ Eq (rl c _ _ c1') Y y hid /\ Eq (rl c1 _ _ c') Y hid y /\ Eq (rl c1 _ _ c1') Y hid hid;
       E := fun D w w' t g t' g' => tcv D (tProd (ty a D (w ∘ w0)) (Bf D w)) t t' /\
         forall X (u : X ⊑ D) b v b' v', E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b v b' v' -> forall Y (y : Y ⊑ X) k k1 k' k1',
           let c := f X (u ∘ w ∘ w0) b v k in let c1 := f Y (y ∘ u ∘ w ∘ w0) (Rh y b) (rv a _ _ _ y v) k1 in
           let c' := f' X (u ∘ w' ∘ w0') b' v' k' in let c1' := f' Y (y ∘ u ∘ w' ∘ w0') (Rh y b') (rv a' _ _ _ y v') k1' in
           let T := Rh y (tApp (Rh u t) b) in let T' := Rh y (tApp (Rh u t') b') in
           let h := rv c X hid Y y (g X u b v k) in let h1 := g Y (y ∘ u) (Rh y b) (rv a _ _ _ y v) k1 in
           let h' := rv c' X hid Y y (g' X u b' v' k') in let h1' := g' Y (y ∘ u) (Rh y b') (rv a' _ _ _ y v') k1' in
           E (rl c _ _ c') Y y y T h T' h' /\ E (rl c _ _ c1') Y y hid T h T' h1' /\
           E (rl c1 _ _ c') Y hid y T h1 T' h' /\ E (rl c1 _ _ c1') Y hid hid T h1 T' h1' |}
  | _ => no end
| _ => fun _ _ _ => no end.
Notation "c ≈[ w , w' ] c'" := (Eq (rl c _ _ c') _ w w') (at level 70).

Notation "c ≋[ w , w' ] c'" := (Eq (srl c _ _ c') _ w w') (at level 70).
Lemma cvPS_sym D A B A' B' : cvPS D A B A' B' -> cvPS D A' B' A B.
Proof. intros [H H']; split; now apply Tcv_sym. Qed.
Lemma cvPS_trans D A B A' B' A'' B'' : cvPS D A B A' B' -> cvPS D A' B' A'' B'' -> cvPS D A B A'' B''.
Proof. intros [H H'] [K K']; split; eapply Tcv_trans; eassumption. Qed.
Lemma cvPS_rst D (A A' : fam D) (B B' : bfam D) X (u : X ⊑ D) : cvPS D (A D hid) (B D hid) (A' D hid) (B' D hid) -> cvPS X (A X u) (B X u) (A' X u) (B' X u).
Proof. intros [H H']; split; [exact (fam_cv _ (pif A B) (pif A' B') H X u)|exact (fam_cv _ (sgf A B) (sgf A' B') H' X u)]. Qed.
Lemma t_sw D A B C t t' : Tcv D A B -> Tcv D A C -> tcv D B t t' -> tcv D C t t'.
Proof. intros H H' K; exact (tcv_conv _ _ _ _ _ K (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ H) H')). Qed.
Lemma t_sw2 D A B C t t' : Tcv D A B -> Tcv D A C -> tcv D C t t' -> tcv D B t t'.
Proof. intros H H' K; exact (t_sw _ _ _ _ _ _ H' H K). Qed.

(** ** Propositional codes *)
Lemma pl_rst {G V} (c : code G V) D (w : D ⊑ G) X (u : X ⊑ D) : pl c D w -> pl c X (u ∘ w).
Proof. destruct c; try exact (fun H => H); intros H Y y; exact (H Y (y ∘ u)). Qed.
Lemma Mq_rst {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') X (u : X ⊑ D) : Mq c c' D w w' -> Mq c c' X (u ∘ w) (u ∘ w').
Proof.
intros (H1&H2&H3&H4&H5&H6); split; [now apply pl_rst|split; [now apply pl_rst|split; [exact (cand_rst _ _ u _ _ H3)|split; [exact (cand_rst _ _ u _ _ H4)|split; [exact (eqr_rst _ _ u _ _ H5)|]]]]].
exact (fam_cv _ (rstf w _) (rstf w' _) H6 X u).
Qed.
Lemma M_Eq {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') : Mq c c' D w w' -> c ≈[w, w'] c'.
Proof. intros H; destruct c; try exact (False_ind _ (proj1 H)); destruct c'; try exact (False_ind _ (proj1 (proj2 H))); [exact (proj2 (proj2 H))|exact H|exact H|left; exact H]. Qed.
Lemma M_eq {G V} (c : code G V) {G1 V1} (c1 : code G1 V1) {G2 V2} (c2 : code G2 V2) D (w : D ⊑ G) (w1 : D ⊑ G1) (w2 : D ⊑ G2) : Mq c c1 D w w1 -> Mq c c2 D w w2 -> Mq c1 c2 D w1 w2.
Proof.
intros (_&A&_&B&C&T) (_&A'&_&B'&C'&T'); split; [exact A|split; [exact A'|split; [exact B|split; [exact B'|split; [exact (eqr_trans _ _ _ _ (eqr_sym _ _ _ C) C')|exact (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ T) T')]]]]].
Qed.
Lemma M_eq2 {G V} (c : code G V) {G1 V1} (c1 : code G1 V1) {G2 V2} (c2 : code G2 V2) D (w : D ⊑ G) (w1 : D ⊑ G1) (w2 : D ⊑ G2) : Mq c c1 D w w1 -> Mq c2 c1 D w2 w1 -> Mq c c2 D w w2.
Proof.
intros (A&_&B&_&C&T) (A'&_&B'&_&C'&T'); split; [exact A|split; [exact A'|split; [exact B|split; [exact B'|split; [exact (eqr_trans _ _ _ _ C (eqr_sym _ _ _ C'))|exact (Tcv_trans _ _ _ _ T (Tcv_sym _ _ _ T'))]]]]].
Qed.
(* values are irrelevant *)
Lemma pl_E {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') t v t' v' : pl c D w -> pl c' D w' -> Sv c D w t t' -> Sv c' D w' t t' -> E (rl c _ _ c') D w w' t v t' v'.
Proof. intros H H' K K'; destruct c; try exact (False_ind _ H); destruct c'; try exact (False_ind _ H'); first [exact (conj K K')|exact (conj K (conj K' (or_introl (conj H H'))))]. Qed.
Lemma E_Sl {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') t v t' v' : E (rl c _ _ c') D w w' t v t' v' -> Sv c D w t t'.
Proof. intros H; destruct c; try exact I; destruct c'; try contradiction; exact (proj1 H). Qed.
Lemma E_Sr {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') t v t' v' : E (rl c _ _ c') D w w' t v t' v' -> Sv c' D w' t t'.
Proof. intros H; destruct c'; try exact I; destruct c; try contradiction; first [exact (proj2 H)|exact (proj1 (proj2 H))]. Qed.
Lemma M_E {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') t v t' v' : Mq c c' D w w' -> E (rl c _ _ c') D w w' t v t' v' <-> Sv c D w t t'.
Proof. intros (A&A'&_&_&C&_); split; [apply E_Sl|intros K; exact (pl_E _ _ _ _ _ _ _ _ _ A A' K (proj1 (C D hid _ _) K))]. Qed.
Lemma M_E' {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') t v t' v' : Mq c c' D w w' -> E (rl c _ _ c') D w w' t v t' v' <-> Sv c' D w' t t'.
Proof. intros H; pose proof H as (_&_&_&_&C&_); rewrite (M_E _ _ _ _ _ _ _ _ _ H); exact (C D hid t t'). Qed.
(* an equivalence is either between propositional codes, or structural *)
Definition Nq {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') : Prop := match c with cS _ _ _ => False | cP _ _ _ _ _ _ _ _ _ => c ≋[w, w'] c' | _ => c ≈[w, w'] c' end.
Lemma Eq_or {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') : c ≈[w, w'] c' -> Mq c c' D w w' \/ Nq c c' D w w'.
Proof. intros H; destruct c, c'; try contradiction; try (right; exact H); try (left; exact H); [left; exact (conj I (conj I H))|exact H]. Qed.

Lemma Eq_rst {G V} (c : code G V) : forall G' V' (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') X (u : X ⊑ D), c ≈[w, w'] c' -> c ≈[u ∘ w, u ∘ w'] c'.
Proof.
induction c as [G A P|G|G so|G l|G Bf G0 w0 Va a IHa K Vf f IHf|G Bf G0 w0 Va a IHa K Vf f IHf]; intros G' V' c' D w w' X u H; destruct c' as [G' A' P'|G'|G' so'|G' l'|G' Bf' G0' w0' Va' a' K' Vf' f'|G' Bf' G0' w0' Va' a' K' Vf' f']; try exact H; try exact (Mq_rst _ _ _ _ _ _ u H).
- destruct H as (H1&H2&H3&H4); split; [exact (cand_rst _ _ u _ _ H1)|split; [exact (cand_rst _ _ u _ _ H2)|split; [exact (eqr_rst _ _ u _ _ H3)|exact (fam_cv _ (rstf w _) (rstf w' _) H4 X u)]]].
- destruct H as [H|(H2&([S1 S2]&Tc&[K1 K2]&[K1' K2'])&H3)]; [left; exact (Mq_rst _ _ _ _ _ _ u H)|right]; split; [exact (IHa _ _ _ _ _ _ _ u H2)|split; [split; [split|split; [|split]]|]].
  + intros Y y; exact (S1 Y (y ∘ u)).
  + intros Y y; exact (S2 Y (y ∘ u)).
  + exact (cvPS_rst D (rstf (w ∘ w0) (ty a)) (rstf (w' ∘ w0') (ty a')) (rstb w Bf) (rstb w' Bf') X u Tc).
  + split; [intros Y y; exact (K1 Y (y ∘ u))|intros Y y; exact (K2 Y (y ∘ u))].
  + split; [intros Y y; exact (K1' Y (y ∘ u))|intros Y y; exact (K2' Y (y ∘ u))].
  + intros Y y; exact (H3 Y (y ∘ u)).
- destruct H as (H2&([S1 S2]&Tc&[K1 K2]&[K1' K2'])&H3); split; [exact (IHa _ _ _ _ _ _ _ u H2)|split; [split; [split|split; [|split]]|]].
  + intros Y y; exact (S1 Y (y ∘ u)).
  + intros Y y; exact (S2 Y (y ∘ u)).
  + exact (cvPS_rst D (rstf (w ∘ w0) (ty a)) (rstf (w' ∘ w0') (ty a')) (rstb w Bf) (rstb w' Bf') X u Tc).
  + split; [intros Y y; exact (K1 Y (y ∘ u))|intros Y y; exact (K2 Y (y ∘ u))].
  + split; [intros Y y; exact (K1' Y (y ∘ u))|intros Y y; exact (K2' Y (y ∘ u))].
  + intros Y y; exact (H3 Y (y ∘ u)).
Qed.
Lemma cand_tmr D t P X (u : X ⊑ D) : cand (tmf t) P -> cand (tmf (Rh u t)) (rst u P).
Proof. intros H; refine (cand_fam _ _ _ _ _ (cand_rst _ _ u _ _ H)); intros Y y; cbn; now rewrite Rh_comp. Qed.
Definition Cv {G V} (c : code G V) : forall D, D ⊑ G -> Prop := match c with cS _ A P => fun D w => cand (rstf w A) (rst w P) | _ => fun _ _ => True end.
Lemma Eq_c {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') : c ≈[w, w'] c' -> Cv c D w /\ Cv c' D w'.
Proof. intros H; destruct c, c'; try contradiction; split; try exact I; first [exact (proj1 H)|exact (proj1 (proj2 H))|exact (proj1 (proj2 (proj2 H)))|exact (proj1 (proj2 (proj2 (proj2 H))))]. Qed.
Lemma Sv_rst {G V} (c : code G V) D (w : D ⊑ G) X (u : X ⊑ D) t t' : Cv c D w -> Sv c D w t t' -> Sv c X (u ∘ w) (Rh u t) (Rh u t').
Proof.
destruct c as [G A P|G|G so|G l|G Bf G0 w0 Va a K Vf f|G Bf G0 w0 Va a K Vf f]; intros C H; try exact I; [exact (c_mono C D hid X u _ _ H)|].
destruct H as [Ht H]; split; [exact (tcv_fn (pif (rstf w0 (ty a)) Bf) _ w _ u _ _ Ht)|].
intros Y y b v b' v' Hb k; rewrite !Rh_comp; exact (H Y (y ∘ u) b v b' v' Hb k).
Qed.
Lemma Sv_l {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') X (u : X ⊑ D) t t' : c ≈[w, w'] c' -> Sv c D w t t' -> Sv c X (u ∘ w) (Rh u t) (Rh u t').
Proof. intros H; exact (Sv_rst _ _ _ _ u _ _ (proj1 (Eq_c _ _ _ _ _ H))). Qed.
Lemma Sv_r {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') X (u : X ⊑ D) t t' : c ≈[w, w'] c' -> Sv c' D w' t t' -> Sv c' X (u ∘ w') (Rh u t) (Rh u t').
Proof. intros H; exact (Sv_rst _ _ _ _ u _ _ (proj2 (Eq_c _ _ _ _ _ H))). Qed.
Lemma E_rst {G V} (c : code G V) G' V' (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') X (u : X ⊑ D) t v t' v' : c ≈[w, w'] c' ->
  E (rl c _ _ c') D w w' t v t' v' -> E (rl c _ _ c') X (u ∘ w) (u ∘ w') (Rh u t) (rv c _ _ _ u v) (Rh u t') (rv c' _ _ _ u v').
Proof.
intros He H; destruct (Eq_or _ _ _ _ _ He) as [M|N].
{ apply (M_E _ _ _ _ _ _ _ _ _ (Mq_rst _ _ _ _ _ _ u M)); exact (Sv_l _ _ _ _ _ _ u _ _ He (E_Sl _ _ _ _ _ _ _ _ _ H)). }
destruct c as [G A P|G|G so|G l|G Bf G0 w0 Va a K Vf f|G Bf G0 w0 Va a K Vf f], c' as [G' A' P'|G'|G' so'|G' l'|G' Bf' G0' w0' Va' a' K' Vf' f'|G' Bf' G0' w0' Va' a' K' Vf' f']; try contradiction.
- destruct H as [H1 H2]; split; [exact H1|now apply nrel_mono].
- destruct H as (H1&H2&H3&H4); split; [exact (tcv_Rh _ _ u _ _ _ H1)|split; [exact (cand_tmr _ _ _ _ u H2)|split; [exact (cand_tmr _ _ _ _ u H3)|now apply eqr_rst]]].
- now apply L_mono.
- destruct H as (K1&K2&H); split; [exact (Sv_rst (cP G Bf G0 w0 Va a K Vf f) _ _ _ u _ _ I K1)|split; [exact (Sv_rst (cP G' Bf' G0' w0' Va' a' K' Vf' f') _ _ _ u _ _ I K2)|]].
  destruct H as [[H1 H2]|H]; [left; exact (conj (pl_rst _ _ _ _ u H1) (pl_rst _ _ _ _ u H2))|right].
  intros Y y b x b' x' Hb Z z; cbn zeta; rewrite !Rh_comp; exact (H Y (y ∘ u) b x b' x' Hb Z z).
- destruct H as [Ht (A&B&B'&C)]; split; [exact (tcv_fn (sgf (rstf w0 (ty a)) Bf) _ w _ u _ _ Ht)|split; [|split; [|split]]].
  + intros Y y Z z; cbv zeta; rewrite !Rh_comp; exact (A Y (y ∘ u) Z z).
  + intros Y y b; rewrite Rh_comp; exact (B Y (y ∘ u) b).
  + intros Y y b; rewrite Rh_comp; exact (B' Y (y ∘ u) b).
  + intros Y y b b'; rewrite !Rh_comp; intros Hb Hb' Z z; rewrite !Rh_comp; exact (C Y (y ∘ u) b b' Hb Hb' Z z).
Qed.
(* equivalent codes have convertible types, and related elements are convertible: this is escape *)
Lemma Eq_ty {G V} (c : code G V) {G' V'} (c' : code G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} : c ≈[w, w'] c' -> Tcv D (ty c D w) (ty c' D w').
Proof.
intros H; destruct (Eq_or _ _ _ _ _ H) as [M|N]; [exact (proj2 (proj2 (proj2 (proj2 (proj2 M)))))|]; clear H; destruct c, c'; try contradiction.
- exact (Tcv_tm _ _ _ _ (tcv_nat _ (cwf D))).
- cbn in N; subst; exact (Tcv_sort _ _ (cwf D)).
- exact (Tcv_sort _ _ (cwf D)).
- exact (proj1 (proj1 (proj2 (proj1 (proj2 N))))).
- exact (proj2 (proj1 (proj2 (proj1 (proj2 N))))).
Qed.
Lemma escape {G V} (c : code G V) {G' V'} (c' : code G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} {t v t' v'} : c ≈[w, w'] c' ->
  E (rl c _ _ c') D w w' t v t' v' -> tcv D (ty c D w) t t'.
Proof.
intros H K; destruct c.
- exact (c_esc (proj1 (Eq_c _ _ _ _ _ H)) D hid _ _ (E_Sl _ _ _ _ _ _ _ _ _ K)).
- destruct c'; try contradiction; exact (nrel_esc _ _ (cwf D) _ _ (proj2 K)).
- destruct c'; try contradiction; exact (proj1 K).
- destruct c'; try contradiction; exact (L_esc L _ _ _ _ _ K).
- exact (proj1 (E_Sl _ _ _ _ _ _ _ _ _ K)).
- destruct c'; try contradiction; exact (proj1 K).
Qed.
Lemma E_hid {X V V'} (c : code X V) (c' : code X V') t v t' v' : E (rl c _ _ c') X hid hid (Rh (@hid _ X) t) (rv c X hid X hid v) (Rh (@hid _ X) t') (rv c' X hid X hid v') ->
  E (rl c _ _ c') X hid hid t v t' v'.
Proof.
rewrite !Rh_id; intros H; destruct c, c'; try exact H.
cbn in H; rewrite !Lr_id in H; exact H.
Qed.

(* a value which is only defined when a proposition [F] holds can be extended, provided that the code is propositional otherwise: the
   casts use it, as the equivalence does not tell which case we are in *)
Definition or_F {F A : Prop} (n : A -> False) (H : F \/ A) : F := match H with or_introl h => h | or_intror a => False_ind _ (n a) end.
Fixpoint glue {G V} (c : code G V) (F : Prop) : forall D (w : D ⊑ G), F \/ pl c D w -> (F -> V D w) -> V D w :=
  match c in code G V return forall D (w : D ⊑ G), F \/ pl c D w -> (F -> V D w) -> V D w with
  | cS _ _ _ => fun _ _ _ _ => tt
  | cN _ => fun _ _ H x => x (or_F (fun a => a) H) | cT _ _ => fun _ _ H x => x (or_F (fun a => a) H) | cL _ _ => fun _ _ H x => x (or_F (fun a => a) H)
  | cP _ _ _ w0 _ _ _ _ f => fun D w H x X u b v k => glue (f X _ b v k) F X hid (match H with or_introl h => or_introl h | or_intror p => or_intror (p X u b v k) end) (fun h => x h X u b v k)
  | cG _ _ _ _ _ _ _ _ _ => fun _ _ H x => x (or_F (fun a => a) H) end.
Lemma Rh_app D X (u : X ⊑ D) Y (y : Y ⊑ X) t b : Rh y (tApp (Rh u t) b) = tApp (Rh (y ∘ u) t) (Rh y b).
Proof. rewrite <- Rh_comp; reflexivity. Qed.

(* being propositional, and the relation on terms, are preserved by equivalence *)
Definition Tr@{v w + | +} {G} {V : forall D, D ⊑ G -> Type@{v}} (c : code@{v v w v w} G V) : Prop :=
  forall D (w : D ⊑ G) G1 V1 (c1 : code@{v v w v w} G1 V1) w1, c ≈[w, w1] c1 -> (pl@{v v w v w} c D w <-> pl@{v v w v w} c1 D w1) /\ eqr (rst w (Sv@{v v w v w} c)) (rst w1 (Sv@{v v w v w} c1)).
Fixpoint HT@{v w + | +} {G} {V : forall D, D ⊑ G -> Type@{v}} (c : code@{v v w v w} G V) : Prop := Tr c /\ match c with
  | cP _ _ _ _ _ a K _ f => HT a /\ forall D w b v k , HT (f D w b v k)
  | cG _ _ _ _ _ a K _ f => HT a /\ forall D w b v k , HT (f D w b v k)
  | _ => True end.
Lemma HT_T@{v w + | +} {G} {V : forall D, D ⊑ G -> Type@{v}} (c : code@{v v w v w} G V) : HT c -> Tr c. Proof. destruct c; intros H; exact (proj1 H). Qed.
(* the same for the components only *)
Definition HTc {G V} (c : code G V) : Prop := match c with
  | cP _ _ _ _ _ a K _ f => HT a /\ forall D w b v k, HT (f D w b v k)
  | cG _ _ _ _ _ a K _ f => HT a /\ forall D w b v k, HT (f D w b v k)
  | _ => True end.
Lemma HT_c {G V} (c : code G V) : HT c -> HTc c. Proof. destruct c; intros H; exact (proj2 H). Qed.
Lemma T_M {G V} (c : code G V) {G1 V1} (c1 : code G1 V1) D (w : D ⊑ G) (w1 : D ⊑ G1) : Tr c -> c ≈[w, w1] c1 ->
  pl c D w /\ cand (rstf w (ty c)) (rst w (Sv c)) \/ pl c1 D w1 /\ cand (rstf w1 (ty c1)) (rst w1 (Sv c1)) -> Mq c c1 D w w1.
Proof.
intros T H; pose proof (Eq_ty _ _ H) as TT; destruct (T _ _ _ _ _ _ H) as [P Q]; intros [[A B]|[A B]].
- split; [exact A|split; [now apply P|split; [exact B|split; [exact (cand_eqr _ _ _ _ Q (cand_cv _ (rstf w _) (rstf w1 _) _ TT B))|split; [exact Q|exact TT]]]]].
- split; [now apply P|split; [exact A|split; [exact (cand_eqr _ _ _ _ (eqr_sym _ _ _ Q) (cand_cv _ (rstf w1 _) (rstf w _) _ (Tcv_sym _ _ _ TT) B))|split; [exact B|split; [exact Q|exact TT]]]]].
Qed.
Lemma M_l {G V} (c : code G V) {G1 V1} (c1 : code G1 V1) D (w : D ⊑ G) (w1 : D ⊑ G1) : Mq c c1 D w w1 -> pl c D w /\ cand (rstf w (ty c)) (rst w (Sv c)). Proof. intros (A&_&B&_); exact (conj A B). Qed.
Lemma M_r {G V} (c : code G V) {G1 V1} (c1 : code G1 V1) D (w : D ⊑ G) (w1 : D ⊑ G1) : Mq c c1 D w w1 -> pl c1 D w1 /\ cand (rstf w1 (ty c1)) (rst w1 (Sv c1)). Proof. intros (_&A&_&B&_); exact (conj A B). Qed.

(* the laws, between propositional codes *)
Section LawM.
Context {G V} (c : code G V) {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1 : D ⊑ G1} (M1 : Mq c c1 D w w1).
Lemma M_rf : Mq c c D w w. Proof. exact (M_eq2 _ _ _ _ _ _ _ M1 M1). Qed.
Lemma M_rf1 : Mq c1 c1 D w1 w1. Proof. exact (M_eq _ _ _ _ _ _ _ M1 M1). Qed.
Lemma M_val t x t' x' v v' : E (rl c _ _ c1) D w w1 t x t' x' -> E (rl c _ _ c1) D w w1 t v t' v'.
Proof. intros H; exact (proj2 (M_E _ _ _ _ _ _ _ _ _ M1) (E_Sl _ _ _ _ _ _ _ _ _ H)). Qed.
Lemma M_up t v v' : E (rl c _ _ c) D w w t v t v -> E (rl c _ _ c1) D w w1 t v t v'.
Proof. intros H; exact (proj2 (M_E _ _ _ _ _ _ _ _ _ M1) (E_Sl _ _ _ _ _ _ _ _ _ H)). Qed.
Lemma M_dn t v v' : E (rl c1 _ _ c1) D w1 w1 t v t v -> E (rl c _ _ c1) D w w1 t v' t v.
Proof. intros H; exact (proj2 (M_E' _ _ _ _ _ _ _ _ _ M1) (E_Sl _ _ _ _ _ _ _ _ _ H)). Qed.
Lemma M_mix2 t v t' v' : E (rl c _ _ c1) D w w1 t v t' v' -> E (rl c _ _ c) D w w t v t' v.
Proof. intros H; exact (proj2 (M_E _ _ _ _ _ _ _ _ _ M_rf) (E_Sl _ _ _ _ _ _ _ _ _ H)). Qed.
Lemma M_mix t v t' v' : E (rl c _ _ c) D w w t v t' v -> E (rl c _ _ c1) D w w1 t' v t' v'.
Proof.
intros H; apply E_Sl in H; pose proof (proj2 (M_l _ _ _ _ _ M1)) as C.
exact (proj2 (M_E _ _ _ _ _ _ _ _ _ M1) (c_trans C D hid _ _ _ (c_sym C D hid _ _ H) H)).
Qed.
Lemma M_sym {G2 V2} {c2 : code G2 V2} {w2} (M2 : Mq c c2 D w w2) t v t' v' : E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c1) D w2 w1 t' v' t v.
Proof.
intros H; exact (proj2 (M_E' _ _ _ _ _ _ _ _ _ (M_eq _ _ _ _ _ _ _ M2 M1)) (c_sym (proj2 (M_r _ _ _ _ _ M1)) D hid _ _ (E_Sl _ _ _ _ _ _ _ _ _ H))).
Qed.
Lemma M_trans {G2 V2} {c2 : code G2 V2} {w2 G3 V3} {c3 : code G3 V3} {w3} (M2 : Mq c c2 D w w2) (M3 : Mq c c3 D w w3) t v t' v' t'' v'' :
  E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c3) D w2 w3 t' v' t'' v'' -> E (rl c1 _ _ c3) D w1 w3 t v t'' v''.
Proof.
intros H H'; apply E_Sl in H; apply E_Sl in H'; pose proof (M_eq _ _ _ _ _ _ _ M1 M2) as (_&_&C&_&Q&_).
exact (proj2 (M_E _ _ _ _ _ _ _ _ _ (M_eq _ _ _ _ _ _ _ M1 M3)) (c_trans C D hid _ _ _ H (proj2 (Q D hid _ _) H'))).
Qed.
End LawM.

(* the laws, with the casts: as those of products rely on the laws of the domain, both are defined at the same time *)
Record Law@{v w | +} {G} {V : forall D, D ⊑ G -> Type@{v}} (c : code@{v v w v w} G V) : Type := {
  l_ht : HT c;
  l_eq2 : forall D (w : D ⊑ G) G1 V1 (c1 : code@{v v w v w} G1 V1) w1 G2 V2 (c2 : code@{v v w v w} G2 V2) w2, HT c2 -> c ≈[w, w1] c1 -> c2 ≈[w2, w1] c1 -> c ≈[w, w2] c2;
  l_eq : forall D (w : D ⊑ G) G1 V1 (c1 : code@{v v w v w} G1 V1) w1 G2 V2 (c2 : code@{v v w v w} G2 V2) w2, c ≈[w, w1] c1 -> c ≈[w, w2] c2 -> c1 ≈[w1, w2] c2;
  l_sym : forall D (w : D ⊑ G) G1 V1 (c1 : code@{v v w v w} G1 V1) w1 G2 V2 (c2 : code@{v v w v w} G2 V2) w2 t v t' v', c ≈[w, w1] c1 -> c ≈[w, w2] c2 ->
    E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c1) D w2 w1 t' v' t v;
  l_trans : forall D (w : D ⊑ G) G1 V1 (c1 : code@{v v w v w} G1 V1) w1 G2 V2 (c2 : code@{v v w v w} G2 V2) w2 G3 V3 (c3 : code@{v v w v w} G3 V3) w3 t v t' v' t'' v'',
    c ≈[w, w1] c1 -> c ≈[w, w2] c2 -> c ≈[w, w3] c3 ->
    E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c3) D w2 w3 t' v' t'' v'' -> E (rl c1 _ _ c3) D w1 w3 t v t'' v'';
  up : forall D (w : D ⊑ G) G1 V1 (c1 : code@{v v w v w} G1 V1) w1, c ≈[w, w1] c1 -> V D w -> V1 D w1;
  dn : forall D (w : D ⊑ G) G1 V1 (c1 : code@{v v w v w} G1 V1) w1, c ≈[w, w1] c1 -> V1 D w1 -> V D w;
  l_up : forall D (w : D ⊑ G) G1 V1 (c1 : code@{v v w v w} G1 V1) w1 (H : c ≈[w, w1] c1) t v,
    E (rl c _ _ c) D w w t v t v -> E (rl c _ _ c1) D w w1 t v t (up D w G1 V1 c1 w1 H v);
  l_dn : forall D (w : D ⊑ G) G1 V1 (c1 : code@{v v w v w} G1 V1) w1 (H : c ≈[w, w1] c1) t v,
    E (rl c1 _ _ c1) D w1 w1 t v t v -> E (rl c _ _ c1) D w w1 t (dn D w G1 V1 c1 w1 H v) t v;
  (* terms and values are related independently *)
  l_mix2 : forall D (w : D ⊑ G) G1 V1 (c1 : code@{v v w v w} G1 V1) w1 t v t' v', c ≈[w, w1] c1 -> E (rl c _ _ c1) D w w1 t v t' v' -> E (rl c _ _ c) D w w t v t' v;
  l_mix : forall D (w : D ⊑ G) G1 V1 (c1 : code@{v v w v w} G1 V1) w1 t v t' v', c ≈[w, w1] c1 ->
    E (rl c _ _ c1) D w w1 t v t v' -> E (rl c _ _ c) D w w t v t' v -> E (rl c _ _ c1) D w w1 t' v t' v';
  l_gl : forall D (w : D ⊑ G) G1 V1 (c1 : code@{v v w v w} G1 V1) w1 (F : Prop) H (x : F -> V1 D w1) t v t', c ≈[w, w1] c1 -> F ->
    (forall h, E (rl c _ _ c1) D w w1 t v t' (x h)) -> E (rl c _ _ c1) D w w1 t v t' (glue@{v v w v w} c1 F D w1 H x);
  l_gr : forall D (w : D ⊑ G) G1 V1 (c1 : code@{v v w v w} G1 V1) w1 (F : Prop) H (x : F -> V D w) t t' v', c ≈[w, w1] c1 -> F ->
    (forall h, E (rl c _ _ c1) D w w1 t (x h) t' v') -> E (rl c _ _ c1) D w w1 t (glue@{v v w v w} c F D w H x) t' v' }.
Arguments l_eq2 {G V c} _ {D w G1 V1 c1 w1 G2 V2 c2 w2}. Arguments l_eq {G V c} _ {D w G1 V1 c1 w1 G2 V2 c2 w2}.
Arguments l_sym {G V c} _ {D w G1 V1 c1 w1 G2 V2 c2 w2 t v t' v'}. Arguments l_trans {G V c} _ {D w G1 V1 c1 w1 G2 V2 c2 w2 G3 V3 c3 w3 t v t' v' t'' v''}.
Arguments up {G V c} _ {D w G1 V1 c1 w1}. Arguments dn {G V c} _ {D w G1 V1 c1 w1}. Arguments l_up {G V c} _ {D w G1 V1 c1 w1} H {t v}. Arguments l_dn {G V c} _ {D w G1 V1 c1 w1} H {t v}.
Arguments l_ht {G V c}. Arguments l_gl {G V c} _ {D w G1 V1 c1 w1 F H x t v t'}. Arguments l_gr {G V c} _ {D w G1 V1 c1 w1 F H x t t' v'}.
Arguments l_mix2 {G V c} _ {D w G1 V1 c1 w1 t v t' v'}. Arguments l_mix {G V c} _ {D w G1 V1 c1 w1 t v t' v'}.

Section Handle.
Context {G V} (c : code G V) (H : Law c).
Lemma h_refl {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1} : c ≈[w, w1] c1 -> c ≈[w, w] c. Proof. intros K; exact (l_eq2 H (l_ht H) K K). Qed.
Lemma h_l {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1 G2 V2} {c2 : code G2 V2} {w2 t v t' v'} : c ≈[w, w1] c1 -> c ≈[w, w2] c2 ->
  E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c1 _ _ c1) D w1 w1 t v t v.
Proof. intros H1 H2 K; exact (l_trans H H1 H2 H1 K (l_sym H H1 H2 K)). Qed.
Lemma h_r {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1 G2 V2} {c2 : code G2 V2} {w2 t v t' v'} : c ≈[w, w1] c1 -> c ≈[w, w2] c2 ->
  E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c2) D w2 w2 t' v' t' v'.
Proof. intros H1 H2 K; exact (l_trans H H2 H1 H2 (l_sym H H1 H2 K) K). Qed.
(* a value of the handle related to a given one *)
Lemma h_h {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1 G2 V2} {c2 : code G2 V2} {w2 t v t' v'} : c ≈[w, w1] c1 -> c ≈[w, w2] c2 ->
  E (rl c1 _ _ c2) D w1 w2 t v t' v' -> exists x, E (rl c _ _ c1) D w w1 t x t v /\ E (rl c _ _ c2) D w w2 t x t' v'.
Proof. intros H1 H2 K; exists (dn H H1 v); pose proof (l_dn H H1 (h_l H1 H2 K)) as M; split; [exact M|exact (l_trans H (h_refl H1) H1 H2 M K)]. Qed.
Lemma h_s {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1} : c ≈[w, w1] c1 -> c1 ≈[w1, w] c. Proof. intros K; exact (l_eq H K (h_refl K)). Qed.
Lemma h_tr {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1 G2 V2} {c2 : code G2 V2} {w2} : Law c1 -> c ≈[w, w1] c1 -> c1 ≈[w1, w2] c2 -> c ≈[w, w2] c2.
Proof. intros H1 K K'; exact (l_eq H1 (l_eq H K (h_refl K)) K'). Qed.
(* the points related to a given one *)
Definition In {D} (w : D ⊑ G) t0 x0 {G1 V1} (c1 : code G1 V1) w1 t v := c ≈[w, w1] c1 /\ E (rl c _ _ c1) D w w1 t0 x0 t v.
Section In.
Context {D} {w : D ⊑ G} {t0 : term} {x0 : V D w}.
Lemma In_E {G1 V1} {c1 : code G1 V1} {w1 G2 V2} {c2 : code G2 V2} {w2 t v t' v'} : In w t0 x0 c1 w1 t v -> In w t0 x0 c2 w2 t' v' -> E (rl c1 _ _ c2) D w1 w2 t v t' v'.
Proof. intros [H1 M1] [H2 M2]; exact (l_trans H H1 (h_refl H1) H2 (l_sym H (h_refl H1) H1 M1) M2). Qed.
Lemma In_ext {G1 V1} {c1 : code G1 V1} {w1 G2 V2} {c2 : code G2 V2} {w2 t v t' v'} : In w t0 x0 c1 w1 t v -> c ≈[w, w2] c2 -> E (rl c1 _ _ c2) D w1 w2 t v t' v' -> In w t0 x0 c2 w2 t' v'.
Proof. intros [H1 M1] H2 M; split; [exact H2|exact (l_trans H (h_refl H1) H1 H2 M1 M)]. Qed.
Lemma In_ext' {G1 V1} {c1 : code G1 V1} {w1 G2 V2} {c2 : code G2 V2} {w2 t v t' v'} : In w t0 x0 c1 w1 t v -> c ≈[w, w2] c2 -> E (rl c2 _ _ c1) D w2 w1 t' v' t v -> In w t0 x0 c2 w2 t' v'.
Proof. intros I H2 M; exact (In_ext I H2 (l_sym H H2 (proj1 I) M)). Qed.
Lemma In_x {G1 V1} {c1 : code G1 V1} {w1 G2 V2} {c2 : code G2 V2} {w2 t v t' v'} : In w t0 x0 c1 w1 t v -> In w t0 x0 c2 w2 t' v' -> In w t0 x0 c1 w1 t' v.
Proof.
intros [H1 M1] [H2 M2]; pose proof (h_refl H1) as H0; split; [exact H1|].
pose proof (l_mix2 H H1 M1) as N1; pose proof (l_mix2 H H2 M2) as N2; pose proof (l_sym H H0 H0 N1) as N1'.
exact (l_trans H H0 H0 H1 N2 (l_mix H H1 (l_trans H H0 H0 H1 N1' M1) (l_trans H H0 H0 H0 N1' N2))).
Qed.
Lemma In_rst {G1 V1} {c1 : code G1 V1} {w1 t v} X (u : X ⊑ D) : In w t0 x0 c1 w1 t v -> In (u ∘ w) (Rh u t0) (rv c _ _ _ u x0) c1 (u ∘ w1) (Rh u t) (rv c1 _ _ _ u v).
Proof. intros [H1 M1]; split; [exact (Eq_rst _ _ _ _ _ _ _ _ u H1)|exact (E_rst _ _ _ _ _ _ _ _ u _ _ _ _ H1 M1)]. Qed.
End In.
Lemma In_of {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1 G2 V2} {c2 : code G2 V2} {w2 t v t' v'} : c ≈[w, w1] c1 -> c ≈[w, w2] c2 ->
  E (rl c1 _ _ c2) D w1 w2 t v t' v' -> exists x, In w t x c1 w1 t v /\ In w t x c2 w2 t' v'.
Proof. intros H1 H2 K; destruct (h_h H1 H2 K) as (x&M1&M2); exists x; split; split; assumption. Qed.
End Handle.
Lemma E_hidv {X V V'} (c : code X V) (c' : code X V') t v t' v' : E (rl c _ _ c') X hid hid t (rv c X hid X hid v) t' (rv c' X hid X hid v') -> E (rl c _ _ c') X hid hid t v t' v'.
Proof. intros H; destruct c, c'; try exact H; cbn in H; rewrite !Lr_id in H; exact H. Qed.
Lemma E_hidw {G V G' V'} (c : code G V) (c' : code G' V') X w w' t v t' v' : E (rl c _ _ c') X w w' t (rv c X w X hid v) t' (rv c' X w' X hid v') -> E (rl c _ _ c') X w w' t v t' v'.
Proof. intros H; destruct c, c'; try exact H; cbn in H; rewrite !Lr_id in H; exact H. Qed.
Lemma FR {G X Y} (y : Y ⊑ X) (u : X ⊑ G) t : tFst (Rh (y ∘ u) t) = Rh y (tFst (Rh u t)). Proof. rewrite <- Rh_comp; reflexivity. Qed.
Lemma SR {G X Y} (y : Y ⊑ X) (u : X ⊑ G) t : tSnd (Rh (y ∘ u) t) = Rh y (tSnd (Rh u t)). Proof. rewrite <- Rh_comp; reflexivity. Qed.

Section LawP.
Context {G} (Bf : bfam G) {G0} (w0 : G ⊑ G0) {Va} (a : code G0 Va) (K : forall D (w : D ⊑ G0), term -> Va D w -> term -> Va D w -> Prop)
  {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w), K D w b v b v -> forall X, X ⊑ D -> Type} (f : forall D (w : D ⊑ G0) b (v : Va D w) k, code D (Vf D w b v k)).
Context (IHa : Law a) (IHf : forall D w b v k, Law (f D w b v k)).
Definition cPw := cP G Bf G0 w0 Va a K Vf f.
(* the relation on arguments is that of the domain, on both sides *)
Lemma Kl {G1 V1} {a1 : code G1 V1} {K1 D} {w : D ⊑ G0} {w1 : D ⊑ G1} : a ≈[w, w1] a1 -> Ks (rl a _ _ a1) K K1 D w w1 ->
  forall X (u : X ⊑ D) b v b1 v1, K X (u ∘ w) b v b1 v1 <-> E (rl a _ _ a) X (u ∘ w) (u ∘ w) b v b1 v1.
Proof.
intros Ha [S _] X u b v b1 v1; pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha) as X1; pose proof (h_refl a IHa X1) as X0; split.
- intros k; apply S in k; destruct k as (b'&v'&k&k1); exact (l_trans IHa X0 X1 X0 k (l_sym IHa X0 X1 k1)).
- intros k; apply S; pose proof (l_up IHa X1 (h_r a IHa X0 X0 k)) as N; eexists _, _; exact (conj (l_trans IHa X0 X0 X1 k N) N).
Qed.
Lemma Kr {G1 V1} {a1 : code G1 V1} {K1 D} {w : D ⊑ G0} {w1 : D ⊑ G1} : a ≈[w, w1] a1 -> Ks (rl a _ _ a1) K K1 D w w1 ->
  forall X (u : X ⊑ D) b v b1 v1, K1 X (u ∘ w1) b v b1 v1 <-> E (rl a1 _ _ a1) X (u ∘ w1) (u ∘ w1) b v b1 v1.
Proof.
intros Ha [_ S] X u b v b1 v1; pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha) as X1; pose proof (h_refl a IHa X1) as X0; split.
- intros k; apply S in k; destruct k as (b'&v'&k&k1); exact (l_trans IHa X1 X0 X1 (l_sym IHa X0 X1 k) k1).
- intros k; apply S; pose proof (l_dn IHa X1 (h_l a IHa X1 X1 k)) as N; eexists _, _; exact (conj N (l_trans IHa X0 X1 X1 N k)).
Qed.
(* conversely, for any pair of codes equivalent to the handle *)
Lemma Ks_of {G1 V1} {a1 : code G1 V1} {K1 D} {w : D ⊑ G0} {w1 : D ⊑ G1} {G2 V2} {a2 : code G2 V2} {K2} {w2 : D ⊑ G2} : a ≈[w, w1] a1 -> a ≈[w, w2] a2 ->
  (forall X (u : X ⊑ D) b v b' v', K1 X (u ∘ w1) b v b' v' <-> E (rl a1 _ _ a1) X (u ∘ w1) (u ∘ w1) b v b' v') ->
  (forall X (u : X ⊑ D) b v b' v', K2 X (u ∘ w2) b v b' v' <-> E (rl a2 _ _ a2) X (u ∘ w2) (u ∘ w2) b v b' v') -> Ks (rl a1 _ _ a2) K1 K2 D w1 w2.
Proof.
intros H1 H2 S1 S2; split; intros X u b v b1 v1; pose proof (Eq_rst _ _ _ _ _ _ _ _ u H1) as X1; pose proof (Eq_rst _ _ _ _ _ _ _ _ u H2) as X2; pose proof (h_refl a IHa X1) as X0.
- split; [intros k; apply S1 in k|intros (b'&v'&k&k1); apply S1; exact (l_trans IHa X1 X2 X1 k (l_sym IHa X1 X2 k1))].
  pose proof (l_dn IHa X1 (h_r a IHa X1 X1 k)) as M; pose proof (l_up IHa X2 (h_l a IHa X0 X1 M)) as N.
  pose proof (l_trans IHa X1 X0 X2 (l_sym IHa X0 X1 M) N) as Q; eexists _, _; exact (conj (l_trans IHa X1 X1 X2 k Q) Q).
- split; [intros k; apply S2 in k|intros (b'&v'&k&k1); apply S2; exact (l_trans IHa X2 X1 X2 (l_sym IHa X1 X2 k) k1)].
  pose proof (l_dn IHa X2 (h_l a IHa X2 X2 k)) as M; pose proof (l_up IHa X1 (h_l a IHa X0 X2 M)) as N.
  pose proof (l_trans IHa X1 X0 X2 (l_sym IHa X0 X1 N) M) as Q; eexists _, _; exact (conj Q (l_trans IHa X1 X2 X2 Q k)).
Qed.

(* validity of an argument, and of its restriction *)
Definition Kv {G V} (c : code G V) (K : forall D (w : D ⊑ G), term -> V D w -> term -> V D w -> Prop) D w := forall X (u : X ⊑ D) b v b1 v1, K X (u ∘ w) b v b1 v1 <-> E (rl c _ _ c) X (u ∘ w) (u ∘ w) b v b1 v1.
Lemma Kv2 {G1 V1} {a1 : code G1 V1} {K1 D} {w1 : D ⊑ G1} : a1 ≈[w1, w1] a1 -> Kv a1 K1 D w1 ->
  forall X (u : X ⊑ D) b v Y (y : Y ⊑ X), E (rl a1 _ _ a1) X (u ∘ w1) (u ∘ w1) b v b v -> K1 X (u ∘ w1) b v b v /\ K1 Y (y ∘ u ∘ w1) (Rh y b) (rv a1 _ _ _ y v) (Rh y b) (rv a1 _ _ _ y v).
Proof. intros H S X u b v Y y HE; split; [now apply S|]; apply (S Y (y ∘ u)); exact (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (Eq_rst _ _ _ _ _ _ _ _ u H) HE). Qed.
Notation X_ u H := (Eq_rst _ _ _ _ _ _ _ _ u H).

Lemma P_eq2 : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2, cPw ≋[w, w1] c1 -> HTc c2 -> c2 ≋[w2, w1] c1 -> cPw ≋[w, w2] c2.
Proof.
intros D w G1 V1 c1 w1 G2 V2 c2 w2 H1 HT2 H2; destruct c1 as [| | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1|]; try contradiction; destruct c2 as [| | | |G2 Bf2 G2' w02 Va2 a2 K2 Vf2 f2|]; try contradiction.
destruct H1 as (Ha1&[S1 TS1]&Hf1), H2 as (Ha2&[S2 TS2]&Hf2), HT2 as (HTa&HTf).
pose proof (l_eq2 IHa HTa Ha1 Ha2) as Ha; pose proof (Kl Ha1 S1) as L0; pose proof (Kr Ha1 S1) as L1; pose proof (h_refl a IHa Ha) as Hr.
assert (L2 : Kv a2 K2 D (w2 ∘ w02)).
{ intros X u b v b1 v1; pose proof (X_ u Ha1) as X1; pose proof (X_ u Ha) as X2; pose proof (h_refl a IHa X1) as X0; split.
  - intros k; apply (proj1 S2) in k; destruct k as (b'&v'&k&k1); exact (l_trans IHa X2 X1 X2 k (l_sym IHa X2 X1 k1)).
  - intros k; apply (proj1 S2); pose proof (l_dn IHa X2 (h_r a IHa X2 X2 k)) as M; pose proof (l_up IHa X1 (h_l a IHa X0 X2 M)) as N.
    pose proof (l_trans IHa X2 X0 X1 (l_sym IHa X0 X2 M) N) as Q; eexists _, _; split; [exact (l_trans IHa X2 X2 X1 k Q)|exact Q]. }
split; [exact Ha|split; [split; [exact (Ks_of Hr Ha L0 L2)|exact (conj (cvPS_trans _ _ _ _ _ _ _ (proj1 TS1) (cvPS_sym _ _ _ _ _ (proj1 TS2))) (conj (proj1 (proj2 TS1)) (proj1 (proj2 TS2))))]|]].
intros X u b v b2 v2 Hb Y y k ky k2 k2y; cbv zeta.
pose proof (X_ u Ha1) as Xa1; pose proof (X_ u Ha) as Xa; pose proof (h_refl a IHa Xa1) as Xr.
pose proof (l_up IHa Xa1 (h_l a IHa Xr Xa Hb)) as M1; pose proof (l_trans IHa Xa Xr Xa1 (l_sym IHa Xr Xa Hb) M1) as M2.
destruct (Kv2 (l_eq IHa Ha1 Ha1) L1 _ u _ _ _ y (h_r a IHa Xr Xa1 M1)) as [k1 k1y].
destruct (Hf1 X u _ _ _ _ M1 Y y k ky k1 k1y) as (A1&A2&A3&A4), (Hf2 X u _ _ _ _ M2 Y y k2 k2y k1 k1y) as (B1&B2&B3&B4).
split; [exact (l_eq2 (IHf _ _ _ _ _) (HTf _ _ _ _ _) A1 B1)|split; [exact (l_eq2 (IHf _ _ _ _ _) (HTf _ _ _ _ _) A1 B3)|split; [exact (l_eq2 (IHf _ _ _ _ _) (HTf _ _ _ _ _) A3 B1)|exact (l_eq2 (IHf _ _ _ _ _) (HTf _ _ _ _ _) A3 B3)]]].
Qed.
Lemma P_eq : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2, cPw ≋[w, w1] c1 -> cPw ≋[w, w2] c2 -> c1 ≋[w1, w2] c2.
Proof.
intros D w G1 V1 c1 w1 G2 V2 c2 w2 H1 H2; destruct c1 as [| | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1|]; try contradiction; destruct c2 as [| | | |G2 Bf2 G2' w02 Va2 a2 K2 Vf2 f2|]; try contradiction.
destruct H1 as (Ha1&[S1 TS1]&Hf1), H2 as (Ha2&[S2 TS2]&Hf2); split; [exact (l_eq IHa Ha1 Ha2)|split; [split; [exact (Ks_of Ha1 Ha2 (Kr Ha1 S1) (Kr Ha2 S2))|exact (conj (cvPS_trans _ _ _ _ _ _ _ (cvPS_sym _ _ _ _ _ (proj1 TS1)) (proj1 TS2)) (conj (proj2 (proj2 TS1)) (proj2 (proj2 TS2))))]|]].
intros X u b v b2 v2 Hb Y y k1 k1y k2 k2y; cbv zeta.
destruct (h_h a IHa (X_ u Ha1) (X_ u Ha2) Hb) as (x&M1&M2).
destruct (Kv2 (h_refl a IHa Ha1) (Kl Ha1 S1) _ u _ _ _ y (h_l a IHa (h_refl a IHa (X_ u Ha1)) (X_ u Ha1) M1)) as [k ky].
destruct (Hf1 X u _ _ _ _ M1 Y y k ky k1 k1y) as (A1&A2&A3&A4), (Hf2 X u _ _ _ _ M2 Y y k ky k2 k2y) as (B1&B2&B3&B4).
split; [exact (l_eq (IHf _ _ _ _ _) A1 B1)|split; [exact (l_eq (IHf _ _ _ _ _) A1 B2)|split; [exact (l_eq (IHf _ _ _ _ _) A2 B1)|exact (l_eq (IHf _ _ _ _ _) A2 B2)]]].
Qed.
Lemma P_sym : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2 t v t' v', cPw ≋[w, w1] c1 -> cPw ≋[w, w2] c2 ->
    E (srl c1 _ _ c2) D w1 w2 t v t' v' -> E (srl c2 _ _ c1) D w2 w1 t' v' t v.
Proof.
intros D w G1 V1 c1 w1 G2 V2 c2 w2 t g t' g' H1 H2 H; destruct c1 as [| | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1|]; try contradiction; destruct c2 as [| | | |G2 Bf2 G2' w02 Va2 a2 K2 Vf2 f2|]; try contradiction.
destruct H1 as (Ha1&[S1 TS1]&Hf1), H2 as (Ha2&[S2 TS2]&Hf2).
destruct H as [Ht H]; split; [exact (tcv_sym _ _ _ _ (t_sw _ _ _ _ _ _ (proj1 (proj1 TS1)) (proj1 (proj1 TS2)) Ht))|].
intros X u b2 v2 b v Hb' Y y k2 k2y k1 k1y; cbv zeta.
pose proof (X_ u Ha1) as X1; pose proof (X_ u Ha2) as X2; pose proof (l_sym IHa X2 X1 Hb') as Hb.
destruct (h_h a IHa X1 X2 Hb) as (x&M1&M2).
destruct (Kv2 (h_refl a IHa Ha1) (Kl Ha1 S1) _ u _ _ _ y (h_l a IHa (h_refl a IHa X1) X1 M1)) as [k ky].
destruct (Hf1 X u _ _ _ _ M1 Y y k ky k1 k1y) as (A1&A2&A3&A4), (Hf2 X u _ _ _ _ M2 Y y k ky k2 k2y) as (B1&B2&B3&B4), (H X u _ _ _ _ Hb Y y k1 k1y k2 k2y) as (C1&C2&C3&C4).
split; [exact (l_sym (IHf _ _ _ _ _) A1 B1 C1)|split; [exact (l_sym (IHf _ _ _ _ _) A2 B1 C3)|split; [exact (l_sym (IHf _ _ _ _ _) A1 B2 C2)|exact (l_sym (IHf _ _ _ _ _) A2 B2 C4)]]].
Qed.
Lemma P_trans : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2 G3 V3 (c3 : code G3 V3) w3 t v t' v' t'' v'',
    cPw ≋[w, w1] c1 -> cPw ≋[w, w2] c2 -> cPw ≋[w, w3] c3 ->
    E (srl c1 _ _ c2) D w1 w2 t v t' v' -> E (srl c2 _ _ c3) D w2 w3 t' v' t'' v'' -> E (srl c1 _ _ c3) D w1 w3 t v t'' v''.
Proof.
intros D w G1 V1 c1 w1 G2 V2 c2 w2 G3 V3 c3 w3 t g t' g' t'' g'' H1 H2 H3 H H'; destruct c1 as [| | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1|]; try contradiction;
  destruct c2 as [| | | |G2 Bf2 G2' w02 Va2 a2 K2 Vf2 f2|]; try contradiction; destruct c3 as [| | | |G3 Bf3 G3' w03 Va3 a3 K3 Vf3 f3|]; try contradiction.
destruct H1 as (Ha1&[S1 TS1]&Hf1), H2 as (Ha2&[S2 TS2]&Hf2), H3 as (Ha3&[S3 TS3]&Hf3).
destruct H as [Ht H], H' as [Ht' H']; split; [exact (tcv_trans _ _ _ _ _ Ht (t_sw2 _ _ _ _ _ _ (proj1 (proj1 TS1)) (proj1 (proj1 TS2)) Ht'))|].
intros X u b1 v1 b3 v3 Hb Y y k1 k1y k3 k3y; cbv zeta.
pose proof (X_ u Ha1) as X1; pose proof (X_ u Ha2) as X2; pose proof (X_ u Ha3) as X3; pose proof (h_refl a IHa X1) as Xr.
destruct (h_h a IHa X1 X3 Hb) as (x&M1&M3); pose proof (h_l a IHa Xr X1 M1) as M0; pose proof (l_up IHa X2 M0) as M2.
pose proof (l_trans IHa X1 Xr X2 (l_sym IHa Xr X1 M1) M2) as K12; pose proof (l_trans IHa X2 Xr X3 (l_sym IHa Xr X2 M2) M3) as K23.
destruct (Kv2 (h_refl a IHa Ha1) (Kl Ha1 S1) _ u _ _ _ y M0) as [k ky].
destruct (Kv2 (l_eq IHa Ha2 Ha2) (Kr Ha2 S2) _ u _ _ _ y (h_r a IHa Xr X2 M2)) as [k2 k2y].
destruct (Hf1 X u _ _ _ _ M1 Y y k ky k1 k1y) as (A1&A2&A3&A4), (Hf2 X u _ _ _ _ M2 Y y k ky k2 k2y) as (B1&B2&B3&B4), (Hf3 X u _ _ _ _ M3 Y y k ky k3 k3y) as (C1&C2&C3&C4).
destruct (H X u _ _ _ _ K12 Y y k1 k1y k2 k2y) as (P1&P2&P3&P4), (H' X u _ _ _ _ K23 Y y k2 k2y k3 k3y) as (Q1&Q2&Q3&Q4).
split; [exact (l_trans (IHf _ _ _ _ _) A1 B1 C1 P1 Q1)|split; [exact (l_trans (IHf _ _ _ _ _) A1 B1 C2 P1 Q2)|split;
  [exact (l_trans (IHf _ _ _ _ _) A2 B1 C1 P3 Q1)|exact (l_trans (IHf _ _ _ _ _) A2 B1 C2 P3 Q2)]]].
Qed.

(* casts: the argument is moved to the other domain, where it is still valid *)
Section Cast.
Context {G1} (Bf1 : bfam G1) {G1'} (w01 : G1 ⊑ G1') {Va1} (a1 : code G1' Va1) (K1 : forall D (w : D ⊑ G1'), term -> Va1 D w -> term -> Va1 D w -> Prop)
  {Vf1 : forall D (w : D ⊑ G1') (b : term) (v : Va1 D w), K1 D w b v b v -> forall X, X ⊑ D -> Type} (f1 : forall D (w : D ⊑ G1') b (v : Va1 D w) k, code D (Vf1 D w b v k)).
Context D (w : D ⊑ G) (w1 : D ⊑ G1) (H : cPw ≋[w, w1] cP G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1).
Let Ha := proj1 H.
Let KK := Kl Ha (proj1 (proj1 (proj2 H))).
Let KK1 := Kr Ha (proj1 (proj1 (proj2 H))).
Let TT := proj1 (proj1 (proj2 (proj1 (proj2 H)))).
Let Xa {X} (u : X ⊑ D) := X_ u Ha.
Lemma c_dn {X} (u : X ⊑ D) {b v1} (k1 : K1 X (u ∘ w1 ∘ w01) b v1 b v1) : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b (dn IHa (Xa u) v1) b v1.
Proof. exact (l_dn IHa (Xa u) (proj1 (KK1 _ u _ _ _ _) k1)). Qed.
Lemma c_up {X} (u : X ⊑ D) {b v} (k : K X (u ∘ w ∘ w0) b v b v) : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b v b (up IHa (Xa u) v).
Proof. exact (l_up IHa (Xa u) (proj1 (KK _ u _ _ _ _) k)). Qed.
Lemma c_k {X} (u : X ⊑ D) {b v b1 v1} : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b v b1 v1 -> K X (u ∘ w ∘ w0) b v b v.
Proof. intros M; apply (KK _ u); exact (h_l a IHa (h_refl a IHa (Xa u)) (Xa u) M). Qed.
Lemma c_k1 {X} (u : X ⊑ D) {b v b1 v1} : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b v b1 v1 -> K1 X (u ∘ w1 ∘ w01) b1 v1 b1 v1.
Proof. intros M; apply (KK1 _ u); exact (h_r a IHa (h_refl a IHa (Xa u)) (Xa u) M). Qed.
Lemma c_f {X} (u : X ⊑ D) {b v b1 v1} (M : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b v b1 v1) k k1 : f X (u ∘ w ∘ w0) b v k ≈[hid, hid] f1 X (u ∘ w1 ∘ w01) b1 v1 k1.
Proof.
refine (proj1 (proj2 (proj2 H) X u _ _ _ _ M X hid k _ k1 _)); [exact (c_k u (E_rst _ _ _ _ _ _ _ _ hid _ _ _ _ (Xa u) M))|exact (c_k1 u (E_rst _ _ _ _ _ _ _ _ hid _ _ _ _ (Xa u) M))].
Qed.
Definition P_up (g : forall X (u : X ⊑ D) b (v : Va X (u ∘ w ∘ w0)) (k : K X (u ∘ w ∘ w0) b v b v), Vf X (u ∘ w ∘ w0) b v k X hid) :
  forall X (u : X ⊑ D) b (v : Va1 X (u ∘ w1 ∘ w01)) (k : K1 X (u ∘ w1 ∘ w01) b v b v), Vf1 X (u ∘ w1 ∘ w01) b v k X hid :=
  fun X u b v1 k1 => up (IHf _ _ _ _ _) (c_f u (c_dn u k1) (c_k u (c_dn u k1)) k1) (g X u b _ (c_k u (c_dn u k1))).
Definition P_dn (g : forall X (u : X ⊑ D) b (v : Va1 X (u ∘ w1 ∘ w01)) (k : K1 X (u ∘ w1 ∘ w01) b v b v), Vf1 X (u ∘ w1 ∘ w01) b v k X hid) :
  forall X (u : X ⊑ D) b (v : Va X (u ∘ w ∘ w0)) (k : K X (u ∘ w ∘ w0) b v b v), Vf X (u ∘ w ∘ w0) b v k X hid :=
  fun X u b v k => dn (IHf _ _ _ _ _) (c_f u (c_up u k) k (c_k1 u (c_up u k))) (g X u b _ (c_k1 u (c_up u k))).
(* being propositional and the relation on terms are transferred *)
Lemma P_T : (pl cPw D w <-> pl (cP G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1) D w1) /\ eqr (rst w (Sv cPw)) (rst w1 (Sv (cP G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1))).
Proof.
split; [split|]; [| |intros Y u t t'; pose proof (fam_cv D (rstf w (pif (rstf w0 (ty a)) Bf)) (rstf w1 (pif (rstf w01 (ty a1)) Bf1)) TT Y u) as TY; split].
- intros H1 X u b v1 k1; pose (M := c_dn u k1); exact (proj1 (proj1 (HT_T _ (l_ht (IHf _ _ _ _ _)) _ _ _ _ _ _ (c_f u M (c_k u M) k1))) (H1 X u _ _ _)).
- intros H1 X u b v k; pose (M := c_up u k); exact (proj2 (proj1 (HT_T _ (l_ht (IHf _ _ _ _ _)) _ _ _ _ _ _ (c_f u M k (c_k1 u M)))) (H1 X u _ _ _)).
- intros [Ht H1]; split; [exact (tcv_conv _ _ _ _ _ Ht TY)|]; intros X y b v b' v' Hb k1; set (z := y ∘ u); apply (KK1 _ z) in Hb; pose proof (Xa z) as Q; pose proof (h_refl a IHa Q) as Q0.
  pose (M := c_dn z k1); pose proof (l_dn IHa Q (h_r a IHa Q Q Hb)) as M'.
  refine (proj1 (proj2 (HT_T _ (l_ht (IHf _ _ _ _ _)) _ _ _ _ _ _ (c_f z M (c_k z M) k1)) X hid _ _) (H1 X y _ _ _ _ _ _)).
  apply (KK _ z); exact (l_trans IHa Q0 Q Q0 M (l_trans IHa Q Q Q0 Hb (l_sym IHa Q0 Q M'))).
- intros [Ht H1]; split; [exact (tcv_conv _ _ _ _ _ Ht (Tcv_sym _ _ _ TY))|]; intros X y b v b' v' Hb k; set (z := y ∘ u); apply (KK _ z) in Hb; pose proof (Xa z) as Q; pose proof (h_refl a IHa Q) as Q0.
  pose (M := c_up z k); pose proof (l_up IHa Q (h_r a IHa Q0 Q0 Hb)) as M'.
  refine (proj2 (proj2 (HT_T _ (l_ht (IHf _ _ _ _ _)) _ _ _ _ _ _ (c_f z M k (c_k1 z M))) X hid _ _) (H1 X y _ _ _ _ _ _)).
  apply (KK1 _ z); exact (l_trans IHa Q Q0 Q (l_sym IHa Q0 Q M) (l_trans IHa Q0 Q0 Q Hb M')).
Qed.
Context (H0 : cPw ≋[w, w] cPw).
Notation P1 := (cP G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1).
Lemma c_refl {X} (u : X ⊑ D) : a ≈[u ∘ w ∘ w0, u ∘ w ∘ w0] a. Proof. exact (h_refl a IHa (Xa u)). Qed.
Lemma c_refl1 : a1 ≈[w1 ∘ w01, w1 ∘ w01] a1. Proof. exact (l_eq IHa Ha Ha). Qed.
Notation Hf := (proj2 (proj2 H)).
(* the codomain at a related argument, and at an argument related to the restriction *)
Lemma c_F1 {X} (u : X ⊑ D) {t0} {x0 : Va X (u ∘ w ∘ w0)} {b} {v : Va1 X (u ∘ w1 ∘ w01)} (I : In a (u ∘ w ∘ w0) t0 x0 a1 (u ∘ w1 ∘ w01) b v) k0 k1 Y (y : Y ⊑ X) : f X (u ∘ w ∘ w0) t0 x0 k0 ≈[y, y] f1 X (u ∘ w1 ∘ w01) b v k1.
Proof. exact (Eq_rst _ _ _ _ _ _ _ _ y (c_f u (proj2 I) k0 k1)). Qed.
Lemma c_F2 {X} (u : X ⊑ D) {t0} {x0 : Va X (u ∘ w ∘ w0)} k0 Y (y : Y ⊑ X) {b} {v : Va1 Y (y ∘ u ∘ w1 ∘ w01)} (I : In a (y ∘ u ∘ w ∘ w0) (Rh y t0) (rv a _ _ _ y x0) a1 (y ∘ u ∘ w1 ∘ w01) b v) k1 :
  f X (u ∘ w ∘ w0) t0 x0 k0 ≈[y, hid] f1 Y (y ∘ u ∘ w1 ∘ w01) b v k1.
Proof.
pose proof (proj2 (proj2 H0)) as Hf0; pose proof (proj1 (KK _ u _ _ _ _) k0) as V0.
destruct (Kv2 (h_refl a IHa Ha) KK _ u _ _ _ y V0) as [_ ky].
destruct (Hf0 X u _ _ _ _ V0 Y y k0 ky k0 ky) as (_&A&_); exact (h_tr _ (IHf _ _ _ _ _) (IHf _ _ _ _ _) A (c_f (y ∘ u) (proj2 I) ky k1)).
Qed.
Lemma P_l_up t g : E (srl cPw _ _ cPw) D w w t g t g -> E (srl cPw _ _ P1) D w w1 t g t (P_up g).
Proof.
intros [Ht Hg]; pose proof (proj2 (proj2 H0)) as Hf0; split; [exact Ht|].
intros X u b v b1 v1 Hb Y y k ky k1 k1y; cbv zeta.
pose (Mx := c_dn u k1); pose (Mx' := c_dn (y ∘ u) k1y); pose proof (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (Xa u) Hb) as HbY.
pose proof (c_refl u) as R; pose proof (c_refl (y ∘ u)) as RY.
pose proof (l_trans IHa R (Xa u) R Hb (l_sym IHa R (Xa u) Mx)) as Bx; pose proof (l_trans IHa RY (Xa (y ∘ u)) RY HbY (l_sym IHa RY (Xa (y ∘ u)) Mx')) as BY.
pose proof (h_r a IHa R R Bx) as Vx; pose proof (h_l a IHa R R Bx) as Vv; pose proof (h_r a IHa RY RY BY) as Vx'; pose proof (h_l a IHa RY RY BY) as Vv'.
destruct (Kv2 (h_refl a IHa Ha) KK _ u _ _ _ y Vx) as [_ kxy].
destruct (Kv2 (h_refl a IHa Ha) KK _ u _ _ _ hid Vx) as [_ kxh].
destruct (Kv2 (h_refl a IHa Ha) KK _ (y ∘ u) _ _ _ hid Vx') as [_ kx'h].
destruct (Kv2 (h_refl a IHa Ha) KK _ (y ∘ u) _ _ _ hid Vv') as [_ kv'h].
set (kx := c_k u Mx) in *; set (kx' := c_k (y ∘ u) Mx') in *.
destruct (Hf0 X u _ _ _ _ Bx Y y k ky kx kxy) as (F1&_&F3&_), (Hf0 X u _ _ _ _ Vv Y y k ky k ky) as (V1&V2&_&V4), (Hf0 Y (y ∘ u) _ _ _ _ BY Y hid ky kv'h kx' kx'h) as (W1&_).
destruct (Hf X u _ _ _ _ Hb Y y k ky k1 k1y) as (A1&A2&A3&A4).
(* the cast at X, restricted to Y, and the cast at Y *)
destruct (Hg X u _ _ _ _ Vx X hid kx kxh kx kxh) as (O1&_); apply E_hid in O1.
destruct (Hg Y (y ∘ u) _ _ _ _ Vx' Y hid kx' kx'h kx' kx'h) as (O2&_); apply E_hid in O2; rewrite <- !Rh_app in O2.
pose proof (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (c_f u Mx kx k1) (l_up (IHf _ _ _ _ _) (c_f u Mx kx k1) O1)) as S1.
pose proof (l_up (IHf _ _ _ _ _) (c_f (y ∘ u) Mx' kx' k1y) O2) as S2.
destruct (Hg X u _ _ _ _ Bx Y y k ky kx kxy) as (P1&_&P3&_), (Hg X u _ _ _ _ Vv Y y k ky k ky) as (_&N2&_).
destruct (Hg Y (y ∘ u) _ _ _ _ BY Y hid ky kv'h kx' kx'h) as (Q&_); apply E_hid in Q; rewrite <- !Rh_app in Q.
pose proof (l_trans (IHf _ _ _ _ _) V4 W1 A4 Q S2) as Z4.
split; [exact (l_trans (IHf _ _ _ _ _) V1 F1 A1 P1 S1)|split; [exact (l_trans (IHf _ _ _ _ _) V1 V2 A2 N2 Z4)|split; [exact (l_trans (IHf _ _ _ _ _) V4 F3 A3 P3 S1)|exact Z4]]].
Qed.
Lemma P_l_dn t g : E (srl P1 _ _ P1) D w1 w1 t g t g -> E (srl cPw _ _ P1) D w w1 t (P_dn g) t g.
Proof.
intros [Ht Hg]; pose proof (proj2 (proj2 H0)) as Hf0; split; [exact (tcv_conv _ _ _ _ _ Ht (Tcv_sym _ _ _ TT))|].
intros X u b v b1 v1 Hb Y y k ky k1 k1y; cbv zeta.
pose (Mx := c_up u k); pose (Mx' := c_up (y ∘ u) ky); pose proof (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (Xa u) Hb) as HbY.
pose proof (c_refl u) as R; pose proof (c_refl (y ∘ u)) as RY.
pose proof (l_trans IHa (Xa u) R (Xa u) (l_sym IHa R (Xa u) Mx) Hb) as Bx; pose proof (l_trans IHa (Xa (y ∘ u)) RY (Xa (y ∘ u)) (l_sym IHa RY (Xa (y ∘ u)) Mx') HbY) as BY.
pose proof (h_l a IHa (Xa u) (Xa u) Bx) as Vx; pose proof (h_r a IHa (Xa u) (Xa u) Bx) as Vv; pose proof (h_l a IHa (Xa (y ∘ u)) (Xa (y ∘ u)) BY) as Vx'; pose proof (h_r a IHa (Xa (y ∘ u)) (Xa (y ∘ u)) BY) as Vv'.
pose proof (h_l a IHa R (Xa u) Hb) as V0; pose proof (h_l a IHa RY (Xa (y ∘ u)) HbY) as V0'.
destruct (Kv2 c_refl1 KK1 _ u _ _ _ y Vx) as [_ kxy].
destruct (Kv2 c_refl1 KK1 _ u _ _ _ hid Vx) as [_ kxh].
destruct (Kv2 c_refl1 KK1 _ (y ∘ u) _ _ _ hid Vx') as [_ kx'h].
destruct (Kv2 c_refl1 KK1 _ (y ∘ u) _ _ _ hid Vv') as [_ kv'h].
set (kx := c_k1 u Mx) in *; set (kx' := c_k1 (y ∘ u) Mx') in *.
destruct (Hf0 X u _ _ _ _ V0 Y y k ky k ky) as (V1&_&_&V4).
destruct (Hf X u _ _ _ _ Hb Y y k ky k1 k1y) as (A1&A2&A3&A4), (Hf X u _ _ _ _ Mx Y y k ky kx kxy) as (F1&_).
destruct (Hg X u _ _ _ _ Vx X hid kx kxh kx kxh) as (O1&_); apply E_hid in O1.
destruct (Hg Y (y ∘ u) _ _ _ _ Vx' Y hid kx' kx'h kx' kx'h) as (O2&_); apply E_hid in O2; rewrite <- !Rh_app in O2.
pose proof (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (c_f u Mx k kx) (l_dn (IHf _ _ _ _ _) (c_f u Mx k kx) O1)) as S1.
pose proof (l_dn (IHf _ _ _ _ _) (c_f (y ∘ u) Mx' ky kx') O2) as S2.
destruct (Hg X u _ _ _ _ Bx Y y kx kxy k1 k1y) as (P1&P2&_), (Hg X u _ _ _ _ Vv Y y k1 k1y k1 k1y) as (_&_&N3&_).
destruct (Hg Y (y ∘ u) _ _ _ _ BY Y hid kx' kx'h k1y kv'h) as (Q&_); apply E_hid in Q; rewrite <- !Rh_app in Q.
pose proof (l_trans (IHf _ _ _ _ _) V4 (c_f (y ∘ u) Mx' ky kx') A4 S2 Q) as Z4.
split; [exact (l_trans (IHf _ _ _ _ _) V1 F1 A1 S1 P1)|split; [exact (l_trans (IHf _ _ _ _ _) V1 F1 A2 S1 P2)|split; [exact (l_trans (IHf _ _ _ _ _) V4 A4 A3 Z4 N3)|exact Z4]]].
Qed.
End Cast.
Lemma P_or {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1} : cPw ≈[w, w1] c1 -> Mq cPw c1 D w w1 \/ cPw ≋[w, w1] c1.
Proof. exact (Eq_or cPw c1 D w w1). Qed.
Lemma P_Eq {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1} : cPw ≋[w, w1] c1 -> cPw ≈[w, w1] c1.
Proof. destruct c1; intros H; try contradiction; right; exact H. Qed.
Lemma P_Tr : Tr cPw.
Proof.
intros D w G1 V1 c1 w1 H; destruct (P_or H) as [(A&B&_&_&C&_)|N]; [exact (conj (conj (fun _ => B) (fun _ => A)) C)|].
destruct c1 as [| | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1|]; try contradiction; exact (P_T Bf1 w01 a1 K1 f1 D w w1 N).
Qed.
Lemma P_HT : HT cPw. Proof. exact (conj P_Tr (conj (l_ht IHa) (fun D w b v k => l_ht (IHf D w b v k)))). Qed.
Lemma P_rf {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1} : cPw ≋[w, w1] c1 -> cPw ≋[w, w] cPw. Proof. intros H; exact (P_eq2 _ _ _ _ _ _ _ _ _ _ H (HT_c _ P_HT) H). Qed.
(* if one of the equivalences is between propositional codes, so are the others *)
Lemma P_two {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1 G2 V2} {c2 : code G2 V2} {w2} : cPw ≈[w, w1] c1 -> cPw ≈[w, w2] c2 ->
  (Mq cPw c1 D w w1 /\ Mq cPw c2 D w w2) \/ (cPw ≋[w, w1] c1 /\ cPw ≋[w, w2] c2).
Proof.
intros H1 H2; destruct (P_or H1) as [M1|N1]; [left; split; [exact M1|exact (T_M _ _ _ _ _ P_Tr H2 (or_introl (M_l _ _ _ _ _ M1)))]|].
destruct (P_or H2) as [M2|N2]; [left; split; [exact (T_M _ _ _ _ _ P_Tr H1 (or_introl (M_l _ _ _ _ _ M2)))|exact M2]|right; exact (conj N1 N2)].
Qed.
(* the relation, for structural equivalences *)
Lemma P_el {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1 G2 V2} {c2 : code G2 V2} {w2 t v t' v'} : cPw ≋[w, w1] c1 -> cPw ≋[w, w2] c2 ->
  E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (srl c1 _ _ c2) D w1 w2 t v t' v'.
Proof.
intros H1 H2; destruct c1 as [| | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1|]; try contradiction; destruct c2 as [| | | |G2 Bf2 G2' w02 Va2 a2 K2 Vf2 f2|]; try contradiction.
pose proof H1 as (Ha1&[S1 TS1]&Hf1); pose proof H2 as (Ha2&[S2 TS2]&Hf2); intros ([Pt1 P1]&[Pt2 P2]&[[p1 p2]|H]); [|exact (conj Pt1 H)]; split; [exact Pt1|].
assert (Pt : forall X (u : X ⊑ D) b v b' v', E (rl a1 _ _ a2) X (u ∘ w1 ∘ w01) (u ∘ w2 ∘ w02) b v b' v' -> forall k k' Y (y : Y ⊑ X),
  Sv (f1 X (u ∘ w1 ∘ w01) b v k) Y y (Rh y (tApp (Rh u t) b)) (Rh y (tApp (Rh u t') b')) /\ Sv (f2 X (u ∘ w2 ∘ w02) b' v' k') Y y (Rh y (tApp (Rh u t) b)) (Rh y (tApp (Rh u t') b'))).
{ intros X u b v1 b' v2 Hb k k' Y y; pose proof (X_ u Ha1) as X1; pose proof (X_ u Ha2) as X2; pose proof (h_refl a IHa X1) as X0.
  destruct (h_h a IHa X1 X2 Hb) as (x&M1&M2); pose proof (l_mix2 IHa X2 M2) as Mx; pose proof (l_sym IHa X0 X0 Mx) as Mx'.
  pose proof (l_trans IHa X1 X0 X1 (l_trans IHa X1 X0 X0 (l_sym IHa X0 X1 M1) Mx) (l_mix IHa X1 M1 Mx)) as r1.
  pose proof (l_mix IHa X2 (l_trans IHa X0 X0 X2 Mx' M2) Mx') as N2; pose proof (l_trans IHa X2 X0 X2 (l_sym IHa X0 X2 N2) M2) as r2.
  pose proof (proj2 (Kr Ha2 S2 _ u _ _ _ _) (h_l a IHa X2 X2 r2)) as kb; pose proof (proj2 (Kl Ha1 S1 _ u _ _ _ _) (h_l a IHa X0 X0 Mx)) as k0; pose proof (proj2 (Kl Ha1 S1 _ u _ _ _ _) (h_r a IHa X0 X0 Mx)) as k0'.
  split; [exact (Sv_r _ _ _ _ _ _ y _ _ (c_f Bf1 w01 a1 K1 f1 D w w1 H1 u M1 k0 k) (P1 X u _ _ _ _ (proj2 (Kr Ha1 S1 _ u _ _ _ _) r1) k))|].
  refine (Sv_r _ _ _ _ _ _ y _ _ (c_f Bf2 w02 a2 K2 f2 D w w2 H2 u M2 k0 k') _).
  pose proof (P2 X u _ _ _ _ (proj2 (Kr Ha2 S2 _ u _ _ _ _) r2) kb) as Z.
  apply (proj2 (HT_T _ (l_ht (IHf _ _ _ _ _)) _ _ _ _ _ _ (c_f Bf2 w02 a2 K2 f2 D w w2 H2 u M2 k0 k')) X hid), (proj2 (HT_T _ (l_ht (IHf _ _ _ _ _)) _ _ _ _ _ _ (c_f Bf2 w02 a2 K2 f2 D w w2 H2 u N2 k0 kb)) X hid), Z. }
pose proof (P_eq _ _ _ _ _ _ _ _ _ _ H1 H2) as (Ha&_&Hf).
intros X u b v1 b' v2 Hb Y y k ky k' k'y; pose proof (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (X_ u Ha) Hb) as Hb'; destruct (Hf X u _ _ _ _ Hb Y y k ky k' k'y) as (F1&F2&F3&F4).
destruct (Pt X u _ _ _ _ Hb k k' Y y) as [A1 A2], (Pt Y (y ∘ u) _ _ _ _ Hb' ky k'y Y hid) as [B1 B2]; rewrite Rh_id, Rh_id, <- !Rh_app in B1, B2; cbv zeta in *.
pose proof (pl_rst _ _ _ _ y (p1 X u b v1 k)) as L1; pose proof (pl_rst _ _ _ _ y (p2 X u b' v2 k')) as L2; pose proof (p1 Y (y ∘ u) _ _ ky) as L3; pose proof (p2 Y (y ∘ u) _ _ k'y) as L4.
split; [exact (pl_E _ _ _ _ _ _ _ _ _ L1 L2 A1 A2)|split; [exact (pl_E _ _ _ _ _ _ _ _ _ L1 L4 A1 B2)|split; [exact (pl_E _ _ _ _ _ _ _ _ _ L3 L2 B1 A2)|exact (pl_E _ _ _ _ _ _ _ _ _ L3 L4 B1 B2)]]].
Qed.
Lemma P_in {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1 G2 V2} {c2 : code G2 V2} {w2 t v t' v'} : cPw ≋[w, w1] c1 -> cPw ≋[w, w2] c2 ->
  E (srl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c1 _ _ c2) D w1 w2 t v t' v'.
Proof.
intros H1 H2; destruct c1 as [| | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1|]; try contradiction; destruct c2 as [| | | |G2 Bf2 G2' w02 Va2 a2 K2 Vf2 f2|]; try contradiction.
pose proof H1 as (Ha1&[S1 TS1]&Hf1); pose proof H2 as (Ha2&[S2 TS2]&Hf2); intros [Ht H]; pose proof (P_eq _ _ _ _ _ _ _ _ _ _ H1 H2) as (_&_&Hf).
assert (Hh : forall X (u : X ⊑ D) b v1 b' v2, E (rl a1 _ _ a2) X (u ∘ w1 ∘ w01) (u ∘ w2 ∘ w02) b v1 b' v2 -> forall k k',
  Sv (f1 X (u ∘ w1 ∘ w01) b v1 k) X hid (tApp (Rh u t) b) (tApp (Rh u t') b') /\ Sv (f2 X (u ∘ w2 ∘ w02) b' v2 k') X hid (tApp (Rh u t) b) (tApp (Rh u t') b')).
{ intros X u b v1 b' v2 Hb k k'; pose proof (X_ u Ha1) as X1; pose proof (X_ u Ha2) as X2.
  destruct (Kv2 (l_eq IHa Ha1 Ha1) (Kr Ha1 S1) _ u _ _ _ hid (h_l a IHa X1 X2 Hb)) as [_ ky], (Kv2 (l_eq IHa Ha2 Ha2) (Kr Ha2 S2) _ u _ _ _ hid (h_r a IHa X1 X2 Hb)) as [_ k'y].
  destruct (H X u _ _ _ _ Hb X hid k ky k' k'y) as (Q&_); cbv zeta in Q; rewrite !Rh_id in Q; exact (conj (E_Sl _ _ _ _ _ _ _ _ _ Q) (E_Sr _ _ _ _ _ _ _ _ _ Q)). }
split; [split; [exact Ht|]|split; [split; [exact (t_sw _ _ _ _ _ _ (proj1 (proj1 TS1)) (proj1 (proj1 TS2)) Ht)|]|right; exact H]].
- intros X u b v1 b' v2 r0 k; pose proof (proj1 (Kr Ha1 S1 _ u _ _ _ _) r0) as r; pose proof (X_ u Ha1) as X1; pose proof (X_ u Ha2) as X2; pose proof (h_refl a IHa X1) as X0.
  pose proof (l_dn IHa X1 (h_r a IHa X1 X1 r)) as M; pose proof (l_up IHa X2 (h_l a IHa X0 X1 M)) as N; pose proof (l_trans IHa X1 X0 X2 (l_sym IHa X0 X1 M) N) as Q.
  exact (proj1 (Hh X u _ _ _ _ (l_trans IHa X1 X1 X2 r Q) k (proj2 (Kr Ha2 S2 _ u _ _ _ _) (h_r a IHa X1 X2 Q)))).
- intros X u b v1 b' v2 r0 k; pose proof (proj1 (Kr Ha2 S2 _ u _ _ _ _) r0) as r; pose proof (X_ u Ha1) as X1; pose proof (X_ u Ha2) as X2; pose proof (h_refl a IHa X1) as X0.
  pose proof (l_dn IHa X2 (h_l a IHa X2 X2 r)) as M; pose proof (l_up IHa X1 (h_l a IHa X0 X2 M)) as N; pose proof (l_trans IHa X1 X0 X2 (l_sym IHa X0 X1 N) M) as Q.
  pose proof (l_trans IHa X1 X2 X2 Q r) as Q'; pose proof (l_trans IHa X0 X2 X2 M r) as M'.
  pose proof (proj2 (Kl Ha1 S1 _ u _ _ _ _) (h_l a IHa X0 X2 M)) as k0; pose proof (proj2 (Kr Ha2 S2 _ u _ _ _ _) (h_r a IHa X1 X2 Q')) as k'; pose proof (proj2 (Kr Ha1 S1 _ u _ _ _ _) (h_l a IHa X1 X2 Q)) as k1.
  pose proof (proj2 (Hh X u _ _ _ _ Q' k1 k')) as Z.
  apply (proj2 (HT_T _ (l_ht (IHf _ _ _ _ _)) _ _ _ _ _ _ (c_f Bf2 w02 a2 K2 f2 D w w2 H2 u M k0 k)) X hid), (proj2 (HT_T _ (l_ht (IHf _ _ _ _ _)) _ _ _ _ _ _ (c_f Bf2 w02 a2 K2 f2 D w w2 H2 u M' k0 k')) X hid), Z.
Qed.
Lemma P_mix2 : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 t v t' v', cPw ≋[w, w1] c1 -> E (srl cPw _ _ c1) D w w1 t v t' v' -> E (srl cPw _ _ cPw) D w w t v t' v.
Proof.
intros D w G1 V1 c1 w1 t g t' g' He H; destruct c1 as [| | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1|]; try contradiction.
pose proof (P_rf He) as H0; pose proof (P_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 He H0 H (P_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 He H)) as [Hgt Hg]; destruct H as [Ht H]; split; [exact Ht|].
pose proof He as (Ha&[S TS]&Hf).
intros X u b1 x1 b2 x2 Hb Y y k ky k2 k2y; pose proof (X_ u Ha) as Ha'; pose proof (h_refl a IHa Ha') as Hl.
pose proof (l_up IHa Ha' (h_r a IHa Hl Hl Hb)) as M0; destruct (Kv2 (l_eq IHa Ha Ha) (Kr Ha S) _ u _ _ _ y (h_r a IHa Hl Ha' M0)) as [k' k'y].
destruct (Hg X u _ _ _ _ Hb Y y k ky k2 k2y) as (A1&A2&A3&A4), (H X u _ _ _ _ M0 Y y k2 k2y k' k'y) as (B1&B2&B3&B4), (Hf X u _ _ _ _ M0 Y y k2 k2y k' k'y) as (C1&C2&C3&C4).
destruct (proj2 (proj2 H0) X u _ _ _ _ Hb Y y k ky k2 k2y) as (F1&F2&F3&F4); cbv zeta in *.
pose proof (l_mix2 (IHf _ _ _ _ _) C1 B1) as M; pose proof (l_mix2 (IHf _ _ _ _ _) C3 B3) as M'.
split; [exact (l_trans (IHf _ _ _ _ _) (h_refl _ (IHf _ _ _ _ _) F1) F1 F1 A1 M)|split; [exact (l_trans (IHf _ _ _ _ _) (h_refl _ (IHf _ _ _ _ _) F1) F2 F2 A2 M')|split;
  [exact (l_trans (IHf _ _ _ _ _) (h_refl _ (IHf _ _ _ _ _) F3) F3 F3 A3 M)|exact (l_trans (IHf _ _ _ _ _) (h_refl _ (IHf _ _ _ _ _) F4) F4 F4 A4 M')]]].
Qed.
Lemma P_mix : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 t v t' v', cPw ≋[w, w1] c1 ->
  E (srl cPw _ _ c1) D w w1 t v t v' -> E (srl cPw _ _ cPw) D w w t v t' v -> E (srl cPw _ _ c1) D w w1 t' v t' v'.
Proof.
intros D w G1 V1 c1 w1 t g t' g' He H H'; destruct c1 as [| | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1|]; try contradiction.
pose proof (P_rf He) as H0; pose proof (P_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 H0 H0 (P_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 H0 H') H') as [Hgt Hg]; destruct H as [_ H], H' as [_ H']; split; [exact Hgt|].
pose proof He as (Ha&[S TS]&Hf).
intros X u b1 x1 b2 x2 Hb Y y k ky k' k'y; pose proof (X_ u Ha) as Ha'; pose proof (h_refl a IHa Ha') as Hl.
pose proof (l_dn IHa Ha' (h_r a IHa Hl Ha' Hb)) as M0; pose proof (h_l a IHa Hl Ha' M0) as K0; destruct (Kv2 (h_refl a IHa Ha) (Kl Ha S) _ u _ _ _ y K0) as [kx kxy].
pose proof (l_trans IHa Hl Ha' Hl Hb (l_sym IHa Hl Ha' M0)) as Hb'.
destruct (Hg X u _ _ _ _ Hb' Y y k ky kx kxy) as (A1&_&A3&_), (H X u _ _ _ _ M0 Y y kx kxy k' k'y) as (B1&B2&_), (H' X u _ _ _ _ K0 Y y kx kxy kx kxy) as (D1&_), (Hf X u _ _ _ _ M0 Y y kx kxy k' k'y) as (C1&C2&_).
destruct (proj2 (proj2 H0) X u _ _ _ _ Hb' Y y k ky kx kxy) as (F1&_&F3&_); cbv zeta in *.
pose proof (l_mix (IHf _ _ _ _ _) C1 B1 D1) as M; pose proof (l_mix (IHf _ _ _ _ _) C2 B2 D1) as M'.
pose proof (h_s _ (IHf _ _ _ _ _) F1) as F1'; pose proof (h_s _ (IHf _ _ _ _ _) F3) as F3'; pose proof (h_refl _ (IHf _ _ _ _ _) C1) as C0.
split; [exact (l_trans (IHf _ _ _ _ _) F1' C0 C1 A1 M)|split; [exact (l_trans (IHf _ _ _ _ _) F1' C0 C2 A1 M')|split; [exact (l_trans (IHf _ _ _ _ _) F3' C0 C1 A3 M)|exact (l_trans (IHf _ _ _ _ _) F3' C0 C2 A3 M')]]].
Qed.
(* extended values *)
Lemma P_gl : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 (F : Prop) H (x : F -> V1 D w1) t v t', cPw ≈[w, w1] c1 -> F ->
    (forall h, E (rl cPw _ _ c1) D w w1 t v t' (x h)) -> E (rl cPw _ _ c1) D w w1 t v t' (glue c1 F D w1 H x).
Proof.
intros D w G1 V1 c1 w1 F Hx x t g t' He h0 Hg; destruct (P_or He) as [M|N]; [exact (M_val _ M _ _ _ _ _ _ (Hg h0))|].
pose proof (P_rf N) as H0; pose proof (fun h => P_el H0 N (Hg h)) as Hg'; destruct c1 as [| | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1|]; try contradiction; apply (P_in H0 N); split; [exact (proj1 (Hg' h0))|]; pose proof (fun h => proj2 (Hg' h)) as Hg''; clear Hg'; rename Hg'' into Hg'.
pose proof N as (Ha&[S TS]&Hf); pose proof H0 as (_&_&Hf0).
intros X u b v b1 v1 Hb Y y k ky k1 k1y; cbv zeta; pose proof (X_ u Ha) as X1; pose proof (h_refl a IHa X1) as X0.
pose proof (h_l a IHa X0 X1 Hb) as Vb; destruct (Kv2 (h_refl a IHa Ha) (Kl Ha S) _ u _ _ _ hid Vb) as [_ kh], (Kv2 (l_eq IHa Ha Ha) (Kr Ha S) _ u _ _ _ hid (h_r a IHa X0 X1 Hb)) as [_ k1h].
destruct (Hf X u _ _ _ _ Hb Y y k ky k1 k1y) as (F1&F2&F3&F4), (Hf0 X u _ _ _ _ Vb Y y k ky k ky) as (R1&R2&_).
assert (A1 := E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (c_f Bf1 w01 a1 K1 f1 D w w1 N u Hb k k1) (l_gl (IHf _ _ _ _ _) (H := match Hx with or_introl h => or_introl h | or_intror p => or_intror (p X u b1 v1 k1) end) (x := fun h => x h X u b1 v1 k1) (c_f Bf1 w01 a1 K1 f1 D w w1 N u Hb k k1) h0 (fun h => E_hid _ _ _ _ _ _ (proj1 (Hg' h X u _ _ _ _ Hb X hid k kh k1 k1h))))).
destruct (Hg' h0 X u _ _ _ _ Hb Y y k ky k1 k1y) as (P1&P2&P3&P4); cbv zeta in *.
split; [exact A1|split; [exact (l_gl (IHf _ _ _ _ _) F2 h0 (fun h => proj1 (proj2 (Hg' h X u _ _ _ _ Hb Y y k ky k1 k1y))))|split;
  [|exact (l_gl (IHf _ _ _ _ _) F4 h0 (fun h => proj2 (proj2 (proj2 (Hg' h X u _ _ _ _ Hb Y y k ky k1 k1y)))))]]].
exact (l_trans (IHf _ _ _ _ _) R2 F1 F1 P3 (l_trans (IHf _ _ _ _ _) F1 R1 F1 (l_sym (IHf _ _ _ _ _) R1 F1 P1) A1)).
Qed.
Lemma P_gr : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 (F : Prop) H x t t' v', cPw ≈[w, w1] c1 -> F ->
    (forall h, E (rl cPw _ _ c1) D w w1 t (x h) t' v') -> E (rl cPw _ _ c1) D w w1 t (glue cPw F D w H x) t' v'.
Proof.
intros D w G1 V1 c1 w1 F Hx x t t' g He h0 Hg; destruct (P_or He) as [M|N]; [exact (M_val _ M _ _ _ _ _ _ (Hg h0))|].
pose proof (P_rf N) as H0; pose proof (fun h => P_el H0 N (Hg h)) as Hg'; destruct c1 as [| | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1|]; try contradiction; apply (P_in H0 N); split; [exact (proj1 (Hg' h0))|]; pose proof (fun h => proj2 (Hg' h)) as Hg''; clear Hg'; rename Hg'' into Hg'.
pose proof N as (Ha&[S TS]&Hf); pose proof H0 as (_&_&Hf0).
intros X u b v b1 v1 Hb Y y k ky k1 k1y; cbv zeta; pose proof (X_ u Ha) as X1; pose proof (h_refl a IHa X1) as X0.
pose proof (h_l a IHa X0 X1 Hb) as Vb; destruct (Kv2 (h_refl a IHa Ha) (Kl Ha S) _ u _ _ _ hid Vb) as [_ kh], (Kv2 (l_eq IHa Ha Ha) (Kr Ha S) _ u _ _ _ hid (h_r a IHa X0 X1 Hb)) as [_ k1h].
destruct (Hf X u _ _ _ _ Hb Y y k ky k1 k1y) as (F1&F2&F3&F4), (Hf0 X u _ _ _ _ Vb Y y k ky k ky) as (R1&R2&_).
assert (A1 := E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (c_f Bf1 w01 a1 K1 f1 D w w1 N u Hb k k1) (l_gr (IHf _ _ _ _ _) (H := match Hx with or_introl h => or_introl h | or_intror p => or_intror (p X u b v k) end) (x := fun h => x h X u b v k) (c_f Bf1 w01 a1 K1 f1 D w w1 N u Hb k k1) h0 (fun h => E_hid _ _ _ _ _ _ (proj1 (Hg' h X u _ _ _ _ Hb X hid k kh k1 k1h))))).
destruct (Hg' h0 X u _ _ _ _ Hb Y y k ky k1 k1y) as (P1&P2&P3&P4); cbv zeta in *.
split; [exact A1|split; [|split; [exact (l_gr (IHf _ _ _ _ _) F3 h0 (fun h => proj1 (proj2 (proj2 (Hg' h X u _ _ _ _ Hb Y y k ky k1 k1y)))))|exact (l_gr (IHf _ _ _ _ _) F4 h0 (fun h => proj2 (proj2 (proj2 (Hg' h X u _ _ _ _ Hb Y y k ky k1 k1y)))))]]].
exact (l_trans (IHf _ _ _ _ _) R1 R1 F2 (l_trans (IHf _ _ _ _ _) R1 F1 R1 A1 (l_sym (IHf _ _ _ _ _) R1 F1 P1)) P2).
Qed.
Definition P_f {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1} (H : cPw ≈[w, w1] c1) : cPw ≋[w, w1] c1 \/ pl c1 D w1 := match P_or H with or_introl m => or_intror (proj1 (proj2 m)) | or_intror n => or_introl n end.
Definition P_f' {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1} (H : cPw ≈[w, w1] c1) : cPw ≋[w, w1] c1 \/ pl cPw D w := match P_or H with or_introl m => or_intror (proj1 m) | or_intror n => or_introl n end.
Definition P_law : Law cPw.
Proof.
unshelve refine {| l_ht := P_HT; l_gl := P_gl; l_gr := P_gr;
  up := fun D w G1 V1 c1 w1 H g => glue c1 (cPw ≋[w, w1] c1) D w1 (P_f H) (match c1 in code G1 V1 return forall w1, cPw ≋[w, w1] c1 -> V1 D w1 with
    | cP G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1 => fun w1 H => P_up Bf1 w01 a1 K1 f1 D w w1 H g | _ => fun _ H => False_rect _ H end w1);
  dn := fun D w G1 V1 c1 w1 H g => glue cPw (cPw ≋[w, w1] c1) D w (P_f' H) (match c1 in code G1 V1 return forall w1, V1 D w1 -> cPw ≋[w, w1] c1 -> _ with
    | cP G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1 => fun w1 g H => P_dn Bf1 w01 a1 K1 f1 D w w1 H g | _ => fun _ _ H => False_rect _ H end w1 g) |}.
- intros D w G1 V1 c1 w1 G2 V2 c2 w2 HT2 H1 H2.
  destruct (P_or H1) as [M1|N1]; [exact (M_Eq _ _ _ _ _ (M_eq2 _ _ _ _ _ _ _ M1 (T_M _ _ _ _ _ (HT_T _ HT2) H2 (or_intror (M_r _ _ _ _ _ M1)))))|].
  destruct (Eq_or _ _ _ _ _ H2) as [M2|N2]; [exact (M_Eq _ _ _ _ _ (M_eq2 _ _ _ _ _ _ _ (T_M _ _ _ _ _ P_Tr H1 (or_intror (M_r _ _ _ _ _ M2))) M2))|].
  apply P_Eq; refine (P_eq2 _ _ _ _ _ _ _ _ _ _ N1 _ _); [exact (HT_c _ HT2)|]; destruct c1; try contradiction; destruct c2; try contradiction; exact N2.
- intros D w G1 V1 c1 w1 G2 V2 c2 w2 H1 H2; destruct (P_two H1 H2) as [[M1 M2]|[N1 N2]]; [exact (M_Eq _ _ _ _ _ (M_eq _ _ _ _ _ _ _ M1 M2))|].
  pose proof (P_eq _ _ _ _ _ _ _ _ _ _ N1 N2) as Q; destruct c1; try contradiction; destruct c2; try contradiction; right; exact Q.
- intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v t' v' H1 H2 H; destruct (P_two H1 H2) as [[M1 M2]|[N1 N2]]; [exact (M_sym _ M1 M2 _ _ _ _ H)|].
  exact (P_in N2 N1 (P_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ N1 N2 (P_el N1 N2 H))).
- intros D w G1 V1 c1 w1 G2 V2 c2 w2 G3 V3 c3 w3 t v t' v' t'' v'' H1 H2 H3 H H'; destruct (P_two H1 H2) as [[M1 M2]|[N1 N2]].
  + exact (M_trans _ M1 M2 (T_M _ _ _ _ _ P_Tr H3 (or_introl (M_l _ _ _ _ _ M1))) _ _ _ _ _ _ H H').
  + destruct (P_two H1 H3) as [[M1 M3]|[_ N3]]; [exact (M_trans _ M1 (T_M _ _ _ _ _ P_Tr H2 (or_introl (M_l _ _ _ _ _ M1))) M3 _ _ _ _ _ _ H H')|].
    exact (P_in N1 N3 (P_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N1 N2 N3 (P_el N1 N2 H) (P_el N2 N3 H'))).
- intros D w G1 V1 c1 w1 H t v Hk; destruct (P_or H) as [M|N]; [exact (M_up _ M _ _ _ Hk)|]; apply (P_gl _ _ _ _ _ _ _ _ _ _ _ _ H N).
  intros h; pose proof (P_rf N) as H0; refine (P_in H0 N _); apply (P_el H0 H0) in Hk; destruct c1; try contradiction; exact (P_l_up _ _ _ _ _ _ _ _ h H0 _ _ Hk).
- intros D w G1 V1 c1 w1 H t v Hk; destruct (P_or H) as [M|N]; [exact (M_dn _ M _ _ _ Hk)|]; apply (P_gr _ _ _ _ _ _ _ _ _ _ _ _ H N).
  intros h; pose proof (P_rf N) as H0; refine (P_in H0 N _); apply (P_el N N) in Hk; destruct c1; try contradiction; exact (P_l_dn _ _ _ _ _ _ _ _ h H0 _ _ Hk).
- intros D w G1 V1 c1 w1 t v t' v' H Hk; destruct (P_or H) as [M|N]; [exact (M_mix2 _ M _ _ _ _ Hk)|]; pose proof (P_rf N) as H0.
  exact (P_in H0 H0 (P_mix2 _ _ _ _ _ _ _ _ _ _ N (P_el H0 N Hk))).
- intros D w G1 V1 c1 w1 t v t' v' H Hk Hk'; destruct (P_or H) as [M|N]; [exact (M_mix _ M _ _ _ _ Hk')|]; pose proof (P_rf N) as H0.
  exact (P_in H0 N (P_mix _ _ _ _ _ _ _ _ _ _ N (P_el H0 N Hk) (P_el H0 H0 Hk'))).
Defined.
End LawP.

(* pairs: the equivalence is that of products *)
Section LawG.
Context {G} (Bf : bfam G) {G0} (w0 : G ⊑ G0) {Va} (a : code G0 Va) (K : forall D (w : D ⊑ G0), term -> Va D w -> term -> Va D w -> Prop)
  {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w), K D w b v b v -> forall X, X ⊑ D -> Type} (f : forall D (w : D ⊑ G0) b (v : Va D w) k, code D (Vf D w b v k)).
Context (IHa : Law a) (IHf : forall D w b v k, Law (f D w b v k)).
Definition cGw := cG G Bf G0 w0 Va a K Vf f.
Notation X_ u H := (Eq_rst _ _ _ _ _ _ _ _ u H).
Notation In1 u := (In a (u ∘ _ ∘ w0)).
Lemma G_eq2 : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2, cGw ≈[w, w1] c1 -> HTc c2 -> c2 ≈[w2, w1] c1 -> cGw ≈[w, w2] c2.
Proof.
intros D w G1 V1 c1 w1 G2 V2 c2 w2 H1 HT2 H2; destruct c1 as [| | | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1]; try contradiction; destruct c2 as [| | | | |G2 Bf2 G2' w02 Va2 a2 K2 Vf2 f2]; try contradiction.
exact (P_eq2 Bf w0 a K f IHa IHf D w _ _ (cP G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1) w1 _ _ (cP G2 Bf2 G2' w02 Va2 a2 K2 Vf2 f2) w2 H1 HT2 H2).
Qed.
Lemma G_HT : HT cGw.
Proof.
split; [|exact (conj (l_ht IHa) (fun D w b v k => l_ht (IHf D w b v k)))]; intros D w G1 V1 c1 w1 H; destruct c1; try contradiction.
split; [exact (iff_refl _)|intros X u t t'; exact (iff_refl _)].
Qed.
Lemma G_rf {D} {w : D ⊑ G} {G1 V1} {c1 : code G1 V1} {w1} : cGw ≈[w, w1] c1 -> cGw ≈[w, w] cGw. Proof. intros H; exact (G_eq2 _ _ _ _ _ _ _ _ _ _ H (HT_c _ G_HT) H). Qed.
Lemma G_eq : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2, cGw ≈[w, w1] c1 -> cGw ≈[w, w2] c2 -> c1 ≈[w1, w2] c2.
Proof.
intros D w G1 V1 c1 w1 G2 V2 c2 w2 H1 H2; destruct c1 as [| | | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1]; try contradiction; destruct c2 as [| | | | |G2 Bf2 G2' w02 Va2 a2 K2 Vf2 f2]; try contradiction.
exact (P_eq Bf w0 a K f IHa IHf D w _ _ (cP G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1) w1 _ _ (cP G2 Bf2 G2' w02 Va2 a2 K2 Vf2 f2) w2 H1 H2).
Qed.
(* the facts on one code related to the handle *)
Section One.
Context {G1} (Bf1 : bfam G1) {G1'} (w01 : G1 ⊑ G1') {Va1} (a1 : code G1' Va1) (K1 : forall D (w : D ⊑ G1'), term -> Va1 D w -> term -> Va1 D w -> Prop)
  {Vf1 : forall D (w : D ⊑ G1') (b : term) (v : Va1 D w), K1 D w b v b v -> forall X, X ⊑ D -> Type} (f1 : forall D (w : D ⊑ G1') b (v : Va1 D w) k, code D (Vf1 D w b v k)).
Context D (w : D ⊑ G) (w1 : D ⊑ G1) (H : cGw ≈[w, w1] cG G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1).
Let H' : cPw Bf w0 a K f ≋[w, w1] cP G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1 := H.
Lemma o_a {X} (u : X ⊑ D) : a ≈[u ∘ w ∘ w0, u ∘ w1 ∘ w01] a1. Proof. exact (X_ u (proj1 H)). Qed.
Lemma o_r {X} (u : X ⊑ D) : a ≈[u ∘ w ∘ w0, u ∘ w ∘ w0] a. Proof. exact (h_refl a IHa (o_a u)). Qed.
Lemma o_k {X} (u : X ⊑ D) {t0} {x0 : Va X (u ∘ w ∘ w0)} {b} {v : Va1 X (u ∘ w1 ∘ w01)} : In1 u t0 x0 a1 (u ∘ w1 ∘ w01) b v -> K1 X (u ∘ w1 ∘ w01) b v b v.
Proof. intros [_ I]; exact (c_k1 Bf w0 a K f IHa Bf1 w01 a1 K1 f1 D w w1 H' u I). Qed.
Lemma o_k0 {X} (u : X ⊑ D) {t0} {x0 : Va X (u ∘ w ∘ w0)} {b} {v : Va1 X (u ∘ w1 ∘ w01)} : In1 u t0 x0 a1 (u ∘ w1 ∘ w01) b v -> K X (u ∘ w ∘ w0) t0 x0 t0 x0.
Proof. intros [_ I]; exact (c_k Bf w0 a K f IHa Bf1 w01 a1 K1 f1 D w w1 H' u I). Qed.
Lemma o_1 {X} (u : X ⊑ D) {t0} {x0 : Va X (u ∘ w ∘ w0)} {b} {v : Va1 X (u ∘ w1 ∘ w01)} (I : In1 u t0 x0 a1 (u ∘ w1 ∘ w01) b v) k0 k1 Y (y : Y ⊑ X) : f X (u ∘ w ∘ w0) t0 x0 k0 ≈[y, y] f1 X (u ∘ w1 ∘ w01) b v k1.
Proof. exact (c_F1 Bf w0 a K f IHa Bf1 w01 a1 K1 f1 D w w1 H' u I k0 k1 Y y). Qed.
Lemma o_2 {X} (u : X ⊑ D) {t0} {x0 : Va X (u ∘ w ∘ w0)} k0 Y (y : Y ⊑ X) {b} {v : Va1 Y (y ∘ u ∘ w1 ∘ w01)} (I : In a (y ∘ u ∘ w ∘ w0) (Rh y t0) (rv a _ _ _ y x0) a1 (y ∘ u ∘ w1 ∘ w01) b v) k1 :
  f X (u ∘ w ∘ w0) t0 x0 k0 ≈[y, hid] f1 Y (y ∘ u ∘ w1 ∘ w01) b v k1.
Proof. exact (c_F2 Bf w0 a K f IHa IHf Bf1 w01 a1 K1 f1 D w w1 H' (P_rf Bf w0 a K f IHa IHf H') u k0 Y y I k1). Qed.
End One.
(* the first projections, at an extension and at its restrictions, are in the same class *)
Section Two.
Context {G1} {Bf1 : bfam G1} {G1'} {w01 : G1 ⊑ G1'} {Va1} {a1 : code G1' Va1} {K1 : forall D (w : D ⊑ G1'), term -> Va1 D w -> term -> Va1 D w -> Prop}
  {Vf1 : forall D (w : D ⊑ G1') (b : term) (v : Va1 D w), K1 D w b v b v -> forall X, X ⊑ D -> Type} {f1 : forall D (w : D ⊑ G1') b (v : Va1 D w) k, code D (Vf1 D w b v k)}.
Context {G2} {Bf2 : bfam G2} {G2'} {w02 : G2 ⊑ G2'} {Va2} {a2 : code G2' Va2} {K2 : forall D (w : D ⊑ G2'), term -> Va2 D w -> term -> Va2 D w -> Prop}
  {Vf2 : forall D (w : D ⊑ G2') (b : term) (v : Va2 D w), K2 D w b v b v -> forall X, X ⊑ D -> Type} {f2 : forall D (w : D ⊑ G2') b (v : Va2 D w) k, code D (Vf2 D w b v k)}.
Notation C1 := (cG G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1). Notation C2 := (cG G2 Bf2 G2' w02 Va2 a2 K2 Vf2 f2).
Lemma G_cl {D} {w : D ⊑ G} {w1 : D ⊑ G1} {w2 : D ⊑ G2} (H1 : cGw ≈[w, w1] C1) (H2 : cGw ≈[w, w2] C2) {t g t' g'} : E (rl C1 _ _ C2) D w1 w2 t g t' g' ->
  forall X (u : X ⊑ D), exists x0, In1 u (tFst (Rh u t)) x0 a1 (u ∘ w1 ∘ w01) (tFst (Rh u t)) (g1 g X u) /\ In1 u (tFst (Rh u t)) x0 a2 (u ∘ w2 ∘ w02) (tFst (Rh u t')) (g1 g' X u) /\
  forall Y (y : Y ⊑ X), In a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (rv a _ _ _ y x0) a1 (y ∘ u ∘ w1 ∘ w01) (Rh y (tFst (Rh u t))) (g1 g Y (y ∘ u)) /\
    In a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (rv a _ _ _ y x0) a2 (y ∘ u ∘ w2 ∘ w02) (Rh y (tFst (Rh u t'))) (g1 g' Y (y ∘ u)).
Proof.
intros [_ [A _]] X u; pose proof (o_a _ _ _ _ _ _ _ _ H1 u) as Ha1; pose proof (o_a _ _ _ _ _ _ _ _ H2 u) as Ha2.
assert (M : E (rl a1 _ _ a2) X (u ∘ w1 ∘ w01) (u ∘ w2 ∘ w02) (tFst (Rh u t)) (g1 g X u) (tFst (Rh u t')) (g1 g' X u)) by exact (proj2 (proj2 (proj2 (A X u X hid)))).
destruct (In_of a IHa Ha1 Ha2 M) as (x0&I1&I2).
exists x0; split; [exact I1|split; [exact I2|]]; intros Y y.
pose proof (A X u Y y) as (A1&A2&A3&A4); cbv zeta in *; rewrite !FR in *.
pose proof (In_rst a Y y I1) as J1; pose proof (In_rst a Y y I2) as J2.
split; [exact (In_ext' a IHa J2 (X_ y Ha1) A3)|exact (In_ext a IHa J1 (X_ y Ha2) A2)].
Qed.
End Two.
Lemma G_sym : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2 t v t' v', cGw ≈[w, w1] c1 -> cGw ≈[w, w2] c2 ->
    E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c1) D w2 w1 t' v' t v.
Proof.
intros D w G1 V1 c1 w1 G2 V2 c2 w2 t g t' g' H1 H2 H; destruct c1 as [| | | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1]; try contradiction; destruct c2 as [| | | | |G2 Bf2 G2' w02 Va2 a2 K2 Vf2 f2]; try contradiction.
pose proof (G_cl H1 H2 H) as CL; destruct H as (Ht&A&B&B'&C); split; [exact (tcv_sym _ _ _ _ (t_sw _ _ _ _ _ _ (proj2 (proj1 (proj2 (proj1 (proj2 H1))))) (proj2 (proj1 (proj2 (proj1 (proj2 H2))))) Ht))|].
assert (Q1 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ _ H1 u); assert (Q2 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ _ H2 u).
split; [|split; [|split]].
- intros X u Y y; destruct (A X u Y y) as (A1&A2&A3&A4); pose proof (Q1 Y (y ∘ u)) as q1; pose proof (Q2 Y (y ∘ u)) as q2.
  split; [exact (l_sym IHa q1 q2 A1)|split; [exact (l_sym IHa q1 q2 A3)|split; [exact (l_sym IHa q1 q2 A2)|exact (l_sym IHa q1 q2 A4)]]].
- intros X u b Hb; exact (B' X u b (l_sym IHa (Q2 X u) (Q1 X u) Hb)).
- intros X u b Hb; exact (B X u b (l_sym IHa (Q2 X u) (Q1 X u) Hb)).
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; destruct (CL X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2]; pose proof (o_k0 _ _ _ _ _ _ _ _ H1 u I1) as k0.
  pose proof (In_ext' a IHa I1 (Q2 X u) Hb) as Ib; pose proof (In_ext a IHa I2 (Q1 X u) Hb') as Ib'.
  pose proof (In_x a IHa J2 (In_rst a Y y Ib)) as Jb; pose proof (In_x a IHa J1 (In_rst a Y y Ib')) as Jb'.
  destruct (C X u b' b (l_sym IHa (Q2 X u) (Q1 X u) Hb') (l_sym IHa (Q2 X u) (Q1 X u) Hb) Y y k' k1' k k1 q' q1' q q1) as (C1&C2&C3&C4); cbv zeta in *.
  pose proof (o_1 _ _ _ _ _ _ _ _ H1 u Ib' k0 k' Y y) as F1; pose proof (o_2 _ _ _ _ _ _ _ _ H1 u k0 Y y Jb' k1') as F1'.
  pose proof (o_1 _ _ _ _ _ _ _ _ H2 u Ib k0 k Y y) as F2; pose proof (o_2 _ _ _ _ _ _ _ _ H2 u k0 Y y Jb k1) as F2'.
  split; [exact (l_sym (IHf _ _ _ _ _) F1 F2 C1)|split; [exact (l_sym (IHf _ _ _ _ _) F1' F2 C3)|split; [exact (l_sym (IHf _ _ _ _ _) F1 F2' C2)|exact (l_sym (IHf _ _ _ _ _) F1' F2' C4)]]].
Qed.
Lemma G_trans : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2 G3 V3 (c3 : code G3 V3) w3 t v t' v' t'' v'',
    cGw ≈[w, w1] c1 -> cGw ≈[w, w2] c2 -> cGw ≈[w, w3] c3 ->
    E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c3) D w2 w3 t' v' t'' v'' -> E (rl c1 _ _ c3) D w1 w3 t v t'' v''.
Proof.
intros D w G1 V1 c1 w1 G2 V2 c2 w2 G3 V3 c3 w3 t g t' g' t'' g'' H1 H2 H3 H H'; destruct c1 as [| | | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1]; try contradiction;
  destruct c2 as [| | | | |G2 Bf2 G2' w02 Va2 a2 K2 Vf2 f2]; try contradiction; destruct c3 as [| | | | |G3 Bf3 G3' w03 Va3 a3 K3 Vf3 f3]; try contradiction.
pose proof (G_cl H1 H2 H) as CL; destruct H as (Ht&A&B&B'&C), H' as (Ht'&A'&N&N'&C'); split; [exact (tcv_trans _ _ _ _ _ Ht (t_sw2 _ _ _ _ _ _ (proj2 (proj1 (proj2 (proj1 (proj2 H1))))) (proj2 (proj1 (proj2 (proj1 (proj2 H2))))) Ht'))|].
assert (Q1 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ _ H1 u); assert (Q2 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ _ H2 u); assert (Q3 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ _ H3 u).
assert (A0 : forall X (u : X ⊑ D), E (rl a2 _ _ a3) X (u ∘ w2 ∘ w02) (u ∘ w3 ∘ w03) (tFst (Rh u t')) (g1 g' X u) (tFst (Rh u t'')) (g1 g'' X u)) by (intros X u; exact (proj2 (proj2 (proj2 (A' X u X hid))))).
split; [|split; [|split]].
- intros X u Y y; destruct (A X u Y y) as (A1&A2&A3&A4), (A' X u Y y) as (P1&P2&P3&P4); pose proof (Q1 Y (y ∘ u)) as q1; pose proof (Q2 Y (y ∘ u)) as q2; pose proof (Q3 Y (y ∘ u)) as q3.
  split; [exact (l_trans IHa q1 q2 q3 A1 P1)|split; [exact (l_trans IHa q1 q2 q3 A1 P2)|split; [exact (l_trans IHa q1 q2 q3 A3 P1)|exact (l_trans IHa q1 q2 q3 A3 P2)]]].
- intros X u b Hb; exact (B X u b (l_trans IHa (Q1 X u) (Q3 X u) (Q2 X u) Hb (l_sym IHa (Q2 X u) (Q3 X u) (A0 X u)))).
- intros X u b Hb; destruct (CL X u) as (x0&I1&I2&_); exact (N' X u b (l_trans IHa (Q2 X u) (Q1 X u) (Q3 X u) (In_E a IHa I2 I1) Hb)).
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; destruct (CL X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2]; pose proof (o_k0 _ _ _ _ _ _ _ _ H1 u I1) as k0.
  pose proof (In_ext a IHa I2 (Q3 X u) (A0 X u)) as I3; pose proof (A0 Y (y ∘ u)) as A0'; rewrite !FR in A0'; pose proof (In_ext a IHa J2 (Q3 Y (y ∘ u)) A0') as J3.
  pose proof (In_ext' a IHa I3 (Q1 X u) Hb) as Ib; pose proof (In_ext a IHa I1 (Q3 X u) Hb') as Ib'.
  pose proof (In_x a IHa J1 (In_rst a Y y Ib)) as Jb; pose proof (In_x a IHa J3 (In_rst a Y y Ib')) as Jb'.
  pose proof (o_k _ _ _ _ _ _ _ _ H2 u I2) as k2; pose proof (o_k _ _ _ _ _ _ _ _ H2 (y ∘ u) J2) as k2y; pose proof (B' X u _ (In_E a IHa I1 I2)) as q2.
  assert (q2y : gR g' Y (y ∘ u) (Rh y (tFst (Rh u t')))) by (apply (B' Y (y ∘ u)); rewrite FR; exact (In_E a IHa J1 J2)).
  destruct (C X u b _ (In_E a IHa Ib I2) (In_E a IHa I1 I2) Y y k k1 k2 k2y q q1 q2 q2y) as (C1&C2&C3&C4).
  destruct (C' X u _ b' (In_E a IHa I2 I3) (In_E a IHa I2 Ib') Y y k2 k2y k' k1' q2 q2y q' q1') as (O1&O2&O3&O4); cbv zeta in *.
  pose proof (o_1 _ _ _ _ _ _ _ _ H1 u Ib k0 k Y y) as F1; pose proof (o_2 _ _ _ _ _ _ _ _ H1 u k0 Y y Jb k1) as F1'.
  pose proof (o_1 _ _ _ _ _ _ _ _ H2 u I2 k0 k2 Y y) as F2; pose proof (o_1 _ _ _ _ _ _ _ _ H3 u Ib' k0 k' Y y) as F3; pose proof (o_2 _ _ _ _ _ _ _ _ H3 u k0 Y y Jb' k1') as F3'.
  split; [exact (l_trans (IHf _ _ _ _ _) F1 F2 F3 C1 O1)|split; [exact (l_trans (IHf _ _ _ _ _) F1 F2 F3' C1 O2)|split;
    [exact (l_trans (IHf _ _ _ _ _) F1' F2 F3 C3 O1)|exact (l_trans (IHf _ _ _ _ _) F1' F2 F3' C3 O2)]]].
Qed.
Lemma G_mix2 : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 t v t' v', cGw ≈[w, w1] c1 -> E (rl cGw _ _ c1) D w w1 t v t' v' -> E (rl cGw _ _ cGw) D w w t v t' v.
Proof.
intros D w G1 V1 c1 w1 t g t' g' H1 H; destruct c1 as [| | | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1]; try contradiction.
pose proof (G_rf H1) as H0; pose proof (G_cl H0 H1 H) as CL; destruct H as (Ht&A&B&B'&C); split; [exact Ht|].
assert (Q0 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ _ H0 u); assert (Q1 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ _ H1 u).
assert (R : forall X (u : X ⊑ D) b, E (rl a _ _ a) X (u ∘ w ∘ w0) (u ∘ w ∘ w0) b (g1 g X u) (tFst (Rh u t')) (g1 g X u) \/ E (rl a _ _ a) X (u ∘ w ∘ w0) (u ∘ w ∘ w0) (tFst (Rh u t)) (g1 g X u) b (g1 g X u) -> gR g X u b).
{ intros X u b Hb; destruct (CL X u) as (x0&I1&I2&_); apply B.
  assert (Ib : In1 u (tFst (Rh u t)) x0 a (u ∘ w ∘ w0) b (g1 g X u)) by (destruct Hb as [Hb|Hb]; [exact (In_ext' a IHa (In_x a IHa I1 I2) (Q0 X u) Hb)|exact (In_ext a IHa I1 (Q0 X u) Hb)]).
  exact (In_E a IHa Ib I2). }
split; [|split; [|split]].
- intros X u Y y; destruct (CL X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2]; pose proof (In_rst a Y y I1) as M1; cbv zeta; rewrite !FR.
  pose proof (In_x a IHa M1 J2) as M2; pose proof (In_x a IHa J1 J2) as M3.
  split; [exact (In_E a IHa M1 M2)|split; [exact (In_E a IHa M1 M3)|split; [exact (In_E a IHa J1 M2)|exact (In_E a IHa J1 M3)]]].
- intros X u b Hb; exact (R X u b (or_introl Hb)).
- intros X u b Hb; exact (R X u b (or_intror Hb)).
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; destruct (CL X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2]; pose proof (o_k0 _ _ _ _ _ _ _ _ H1 u I2) as k0.
  pose proof (In_ext' a IHa (In_x a IHa I1 I2) (Q0 X u) Hb) as Ib; pose proof (In_ext a IHa I1 (Q0 X u) Hb') as Ib'.
  pose proof (In_x a IHa J1 (In_rst a Y y Ib)) as Jb; pose proof (In_x a IHa J1 (In_rst a Y y Ib')) as Jb'.
  pose proof (o_k _ _ _ _ _ _ _ _ H1 u I2) as k2; pose proof (o_k _ _ _ _ _ _ _ _ H1 (y ∘ u) J2) as k2y; pose proof (B' X u _ (In_E a IHa I1 I2)) as q2.
  assert (q2y : gR g' Y (y ∘ u) (Rh y (tFst (Rh u t')))) by (apply (B' Y (y ∘ u)); rewrite FR; exact (In_E a IHa J1 J2)).
  destruct (C X u b _ (In_E a IHa Ib I2) (In_E a IHa I1 I2) Y y k k1 k2 k2y q q1 q2 q2y) as (C1&_&C3&_).
  destruct (C X u b' _ (In_E a IHa Ib' I2) (In_E a IHa I1 I2) Y y k' k1' k2 k2y q' q1' q2 q2y) as (O1&_&O3&_); cbv zeta in *.
  pose proof (o_1 _ _ _ _ _ _ _ _ H0 u Ib k0 k Y y) as F1; pose proof (o_2 _ _ _ _ _ _ _ _ H0 u k0 Y y Jb k1) as F1'.
  pose proof (o_1 _ _ _ _ _ _ _ _ H1 u I2 k0 k2 Y y) as F2; pose proof (o_1 _ _ _ _ _ _ _ _ H0 u Ib' k0 k' Y y) as F3; pose proof (o_2 _ _ _ _ _ _ _ _ H0 u k0 Y y Jb' k1') as F3'.
  destruct (In_of _ (IHf _ _ _ _ _) F1 F2 C1) as (z0&U1&U2).
  pose proof (In_ext' _ (IHf _ _ _ _ _) U2 F1' C3) as U1'; pose proof (In_x _ (IHf _ _ _ _ _) (In_ext' _ (IHf _ _ _ _ _) U2 F3 O1) U2) as U3; pose proof (In_x _ (IHf _ _ _ _ _) (In_ext' _ (IHf _ _ _ _ _) U2 F3' O3) U2) as U3'.
  split; [exact (In_E _ (IHf _ _ _ _ _) U1 U3)|split; [exact (In_E _ (IHf _ _ _ _ _) U1 U3')|split; [exact (In_E _ (IHf _ _ _ _ _) U1' U3)|exact (In_E _ (IHf _ _ _ _ _) U1' U3')]]].
Qed.
Lemma G_mix : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 t v t' v', cGw ≈[w, w1] c1 ->
  E (rl cGw _ _ c1) D w w1 t v t v' -> E (rl cGw _ _ cGw) D w w t v t' v -> E (rl cGw _ _ c1) D w w1 t' v t' v'.
Proof.
intros D w G1 V1 c1 w1 t g t' g' H1 H H'; destruct c1 as [| | | | |G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1]; try contradiction.
pose proof (G_rf H1) as H0; pose proof (G_cl H0 H1 H) as CL; destruct H as (_&A&B&B'&C), H' as (Ht'&A'&N&N'&C'); split; [exact (tcv_refl _ _ _ _ (tcv_sym _ _ _ _ Ht'))|].
assert (Q0 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ _ H0 u); assert (Q1 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ _ H1 u).
assert (A0 : forall X (u : X ⊑ D), E (rl a _ _ a) X (u ∘ w ∘ w0) (u ∘ w ∘ w0) (tFst (Rh u t)) (g1 g X u) (tFst (Rh u t')) (g1 g X u)) by (intros X u; exact (proj2 (proj2 (proj2 (A' X u X hid))))).
assert (R : forall X (u : X ⊑ D), exists x0, In1 u (tFst (Rh u t)) x0 a (u ∘ w ∘ w0) (tFst (Rh u t)) (g1 g X u) /\ In1 u (tFst (Rh u t)) x0 a1 (u ∘ w1 ∘ w01) (tFst (Rh u t)) (g1 g' X u) /\
  In1 u (tFst (Rh u t)) x0 a (u ∘ w ∘ w0) (tFst (Rh u t')) (g1 g X u) /\ In1 u (tFst (Rh u t)) x0 a1 (u ∘ w1 ∘ w01) (tFst (Rh u t')) (g1 g' X u) /\
  forall Y (y : Y ⊑ X), In a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (rv a _ _ _ y x0) a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t'))) (g1 g Y (y ∘ u)) /\
    In a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (rv a _ _ _ y x0) a1 (y ∘ u ∘ w1 ∘ w01) (Rh y (tFst (Rh u t'))) (g1 g' Y (y ∘ u))).
{ intros X u; destruct (CL X u) as (x0&I1&I2&J); exists x0; pose proof (In_ext a IHa I1 (Q0 X u) (A0 X u)) as I3; pose proof (In_x a IHa I2 I3) as I4.
  split; [exact I1|split; [exact I2|split; [exact I3|split; [exact I4|]]]]; intros Y y; destruct (J Y y) as [J1 J2]; pose proof (In_rst a Y y I3) as J3.
  split; [exact (In_x a IHa J1 J3)|exact (In_x a IHa J2 J3)]. }
split; [|split; [|split]].
- intros X u Y y; destruct (R X u) as (x0&_&_&I1&I2&J); destruct (J Y y) as [J1 J2]; pose proof (In_rst a Y y I1) as M1; pose proof (In_rst a Y y I2) as M2; cbv zeta; rewrite !FR.
  split; [exact (In_E a IHa M1 M2)|split; [exact (In_E a IHa M1 J2)|split; [exact (In_E a IHa J1 M2)|exact (In_E a IHa J1 J2)]]].
- intros X u b Hb; destruct (R X u) as (x0&I1&I2&I3&I4&_); exact (B X u b (In_E a IHa (In_ext' a IHa I4 (Q0 X u) Hb) I2)).
- intros X u b Hb; destruct (R X u) as (x0&I1&I2&I3&I4&_); exact (B' X u b (In_E a IHa I1 (In_ext a IHa I3 (Q1 X u) Hb))).
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; destruct (R X u) as (x0&I1&I2&I3&I4&J); destruct (J Y y) as [J3 J4]; pose proof (o_k0 _ _ _ _ _ _ _ _ H0 u I1) as k0.
  pose proof (In_ext' a IHa I4 (Q0 X u) Hb) as Ib; pose proof (In_ext a IHa I3 (Q1 X u) Hb') as Ib'.
  pose proof (In_x a IHa J3 (In_rst a Y y Ib)) as Jb; pose proof (In_x a IHa J4 (In_rst a Y y Ib')) as Jb'.
  pose proof (o_k _ _ _ _ _ _ _ _ H0 u I3) as k2; pose proof (o_k _ _ _ _ _ _ _ _ H0 (y ∘ u) J3) as k2y; pose proof (N' X u _ (In_E a IHa I1 I3)) as q2.
  assert (q2y : gR g Y (y ∘ u) (Rh y (tFst (Rh u t')))).
  { apply (N' Y (y ∘ u)); rewrite FR; exact (In_E a IHa (In_x a IHa J3 (In_rst a Y y I1)) J3). }
  destruct (C X u b b' (In_E a IHa Ib I2) (In_E a IHa I1 Ib') Y y k k1 k' k1' q q1 q' q1') as (C1&C2&C3&C4).
  destruct (C' X u b _ (In_E a IHa Ib I3) (In_E a IHa I1 I3) Y y k k1 k2 k2y q q1 q2 q2y) as (O1&_); cbv zeta in *.
  pose proof (o_1 _ _ _ _ _ _ _ _ H0 u Ib k0 k Y y) as F1; pose proof (o_2 _ _ _ _ _ _ _ _ H0 u k0 Y y Jb k1) as F1'.
  pose proof (o_1 _ _ _ _ _ _ _ _ H0 u I3 k0 k2 Y y) as F2; pose proof (o_1 _ _ _ _ _ _ _ _ H1 u Ib' k0 k' Y y) as F3; pose proof (o_2 _ _ _ _ _ _ _ _ H1 u k0 Y y Jb' k1') as F3'.
  destruct (In_of _ (IHf _ _ _ _ _) F1 F3 C1) as (z0&U1&U3); pose proof (In_ext _ (IHf _ _ _ _ _) U1 F2 O1) as U2.
  pose proof (In_ext _ (IHf _ _ _ _ _) U1 F3' C2) as U3'; pose proof (In_ext' _ (IHf _ _ _ _ _) U3 F1' C3) as U1'.
  pose proof (In_x _ (IHf _ _ _ _ _) U1 U2) as W1; pose proof (In_x _ (IHf _ _ _ _ _) U1' U2) as W1'; pose proof (In_x _ (IHf _ _ _ _ _) U3 U2) as W3; pose proof (In_x _ (IHf _ _ _ _ _) U3' U2) as W3'.
  split; [exact (In_E _ (IHf _ _ _ _ _) W1 W3)|split; [exact (In_E _ (IHf _ _ _ _ _) W1 W3')|split; [exact (In_E _ (IHf _ _ _ _ _) W1' W3)|exact (In_E _ (IHf _ _ _ _ _) W1' W3')]]].
Qed.
Section CastG.
Context {G1} (Bf1 : bfam G1) {G1'} (w01 : G1 ⊑ G1') {Va1} (a1 : code G1' Va1) (K1 : forall D (w : D ⊑ G1'), term -> Va1 D w -> term -> Va1 D w -> Prop)
  {Vf1 : forall D (w : D ⊑ G1') (b : term) (v : Va1 D w), K1 D w b v b v -> forall X, X ⊑ D -> Type} (f1 : forall D (w : D ⊑ G1') b (v : Va1 D w) k, code D (Vf1 D w b v k)).
Context D (w : D ⊑ G) (w1 : D ⊑ G1) (H : cGw ≈[w, w1] cG G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1).
Notation C1 := (cG G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1).
Let H' : cPw Bf w0 a K f ≋[w, w1] cP G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1 := H.
Let Xa {X} (u : X ⊑ D) := X_ u (proj1 H).
Let TT := proj2 (proj1 (proj2 (proj1 (proj2 H)))).
Lemma g_dn {X} (u : X ⊑ D) {b v1} (k1 : K1 X (u ∘ w1 ∘ w01) b v1 b v1) : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b (dn IHa (Xa u) v1) b v1.
Proof. exact (c_dn Bf w0 a K f IHa Bf1 w01 a1 K1 f1 D w w1 H' u k1). Qed.
Lemma g_up {X} (u : X ⊑ D) {b v} (k : K X (u ∘ w ∘ w0) b v b v) : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b v b (up IHa (Xa u) v).
Proof. exact (c_up Bf w0 a K f IHa Bf1 w01 a1 K1 f1 D w w1 H' u k). Qed.
Lemma g_f {X} (u : X ⊑ D) {b v b1 v1} (M : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b v b1 v1) k k1 : f X (u ∘ w ∘ w0) b v k ≈[hid, hid] f1 X (u ∘ w1 ∘ w01) b1 v1 k1.
Proof. exact (c_f Bf w0 a K f IHa Bf1 w01 a1 K1 f1 D w w1 H' u M k k1). Qed.
Notation SV := (sgv (fun X (u : X ⊑ D) => Va X (u ∘ w ∘ w0)) (fun X u b v => K X (u ∘ w ∘ w0) b v b v) (fun X u b v k => Vf X (u ∘ w ∘ w0) b v k X hid)).
Notation SV1 := (sgv (fun X (u : X ⊑ D) => Va1 X (u ∘ w1 ∘ w01)) (fun X u b v => K1 X (u ∘ w1 ∘ w01) b v b v) (fun X u b v k => Vf1 X (u ∘ w1 ∘ w01) b v k X hid)).
(* the representatives are also required to be valid at the initial value *)
Definition G_up (g : SV) : SV1 := mkG (fun X u => up IHa (Xa u) (g1 g X u)) (fun X u b => K X (u ∘ w ∘ w0) b (g1 g X u) b (g1 g X u) /\ gR g X u b)
  (fun X u b k1 q => up (IHf _ _ _ _ _) (g_f u (g_up u (proj1 q)) (proj1 q) k1) (g2 g X u b (proj1 q) (proj2 q))).
Definition G_dn (g : SV1) : SV := mkG (fun X u => dn IHa (Xa u) (g1 g X u)) (fun X u b => K1 X (u ∘ w1 ∘ w01) b (g1 g X u) b (g1 g X u) /\ gR g X u b)
  (fun X u b k q => dn (IHf _ _ _ _ _) (g_f u (g_dn u (proj1 q)) k (proj1 q)) (g2 g X u b (proj1 q) (proj2 q))).
Lemma G_l_up t g : E (rl cGw _ _ cGw) D w w t g t g -> E (rl cGw _ _ C1) D w w1 t g t (G_up g).
Proof.
intros Hg; pose proof (G_rf H) as H0; pose proof (G_cl H0 H0 Hg) as CL; destruct Hg as (Ht&A&B&B'&C); split; [exact Ht|].
assert (Q0 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ _ H0 u); assert (Q1 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ _ H u).
assert (R : forall X (u : X ⊑ D), exists x0, In1 u (tFst (Rh u t)) x0 a (u ∘ w ∘ w0) (tFst (Rh u t)) (g1 g X u) /\ In1 u (tFst (Rh u t)) x0 a1 (u ∘ w1 ∘ w01) (tFst (Rh u t)) (g1 (G_up g) X u) /\
  forall Y (y : Y ⊑ X), In a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (rv a _ _ _ y x0) a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (g1 g Y (y ∘ u)) /\
    In a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (rv a _ _ _ y x0) a1 (y ∘ u ∘ w1 ∘ w01) (Rh y (tFst (Rh u t))) (g1 (G_up g) Y (y ∘ u))).
{ intros X u; destruct (CL X u) as (x0&I1&_&J); exists x0.
  split; [exact I1|split; [exact (In_ext a IHa I1 (Q1 X u) (l_up IHa (Xa u) (In_E a IHa I1 I1)))|]]; intros Y y; destruct (J Y y) as [J1 _].
  split; [exact J1|exact (In_ext a IHa J1 (Q1 Y (y ∘ u)) (l_up IHa (Xa (y ∘ u)) (In_E a IHa J1 J1)))]. }
split; [|split; [|split]].
- intros X u Y y; destruct (R X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2]; pose proof (In_rst a Y y I1) as M1; pose proof (In_rst a Y y I2) as M2; cbv zeta; rewrite !FR.
  split; [exact (In_E a IHa M1 M2)|split; [exact (In_E a IHa M1 J2)|split; [exact (In_E a IHa J1 M2)|exact (In_E a IHa J1 J2)]]].
- intros X u b Hb; destruct (R X u) as (x0&I1&I2&_); exact (B X u b (In_E a IHa (In_ext' a IHa I2 (Q0 X u) Hb) I1)).
- intros X u b Hb; destruct (R X u) as (x0&I1&I2&_); pose proof (In_x a IHa I1 (In_ext a IHa I1 (Q1 X u) Hb)) as Ib; split; [exact (o_k _ _ _ _ _ _ _ _ H0 u Ib)|exact (B' X u b (In_E a IHa I1 Ib))].
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; pose (kb := proj1 q'); pose (qb := proj2 q'); pose (kby := proj1 q1'); pose (qby := proj2 q1'); destruct (R X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2]; pose proof (o_k0 _ _ _ _ _ _ _ _ H0 u I1) as k0.
  pose proof (In_ext' a IHa I2 (Q0 X u) Hb) as Ib; pose proof (In_ext a IHa I1 (Q1 X u) Hb') as Ib'; pose proof (In_x a IHa I1 Ib') as Ic.
  pose proof (In_x a IHa J1 (In_rst a Y y Ib)) as Jb; pose proof (In_x a IHa J2 (In_rst a Y y Ib')) as Jb'; pose proof (In_x a IHa J1 (In_rst a Y y Ib')) as Jc.
  destruct (C X u b b' (In_E a IHa Ib I1) (In_E a IHa I1 Ic) Y y k k1 kb kby q q1 qb qby) as (C1&C2&C3&C4).
  assert (D1 : E (rl (f X (u ∘ w ∘ w0) b' (g1 g X u) kb) _ _ (f X (u ∘ w ∘ w0) b' (g1 g X u) kb)) X hid hid (tSnd (Rh u t)) (g2 g X u b' kb qb) (tSnd (Rh u t)) (g2 g X u b' kb qb)).
  { assert (kh : K X (hid ∘ u ∘ w ∘ w0) (Rh (@hid _ X) b') (g1 g X (hid ∘ u)) (Rh (@hid _ X) b') (g1 g X (hid ∘ u))) by (rewrite Rh_id; exact kb). assert (qh : gR g X (hid ∘ u) (Rh (@hid _ X) b')) by (rewrite Rh_id; exact qb).
    exact (E_hidv _ _ _ _ _ _ (proj1 (C X u b' b' (In_E a IHa Ic I1) (In_E a IHa I1 Ic) X hid kb kh kb kh qb qh qb qh))). }
  assert (D2 : E (rl (f Y (y ∘ u ∘ w ∘ w0) (Rh y b') (g1 g Y (y ∘ u)) kby) _ _ (f Y (y ∘ u ∘ w ∘ w0) (Rh y b') (g1 g Y (y ∘ u)) kby)) Y hid hid (tSnd (Rh (y ∘ u) t)) (g2 g Y (y ∘ u) (Rh y b') kby qby) (tSnd (Rh (y ∘ u) t)) (g2 g Y (y ∘ u) (Rh y b') kby qby)).
  { exact (proj2 (proj2 (proj2 (C X u b' b' (In_E a IHa Ic I1) (In_E a IHa I1 Ic) Y y kb kby kb kby qb qby qb qby)))). }
  pose proof (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (g_f u (g_up u kb) kb k') (l_up (IHf _ _ _ _ _) (g_f u (g_up u kb) kb k') D1)) as S1; rewrite <- SR in S1.
  pose proof (l_up (IHf _ _ _ _ _) (g_f (y ∘ u) (g_up (y ∘ u) kby) kby k1') D2) as S2; cbv zeta in *.
  pose proof (o_1 _ _ _ _ _ _ _ _ H0 u Ib k0 k Y y) as F1; pose proof (o_2 _ _ _ _ _ _ _ _ H0 u k0 Y y Jb k1) as F1'.
  pose proof (o_1 _ _ _ _ _ _ _ _ H0 u Ic k0 kb Y y) as F2; pose proof (o_2 _ _ _ _ _ _ _ _ H0 u k0 Y y Jc kby) as F2'.
  pose proof (o_1 _ _ _ _ _ _ _ _ H u Ib' k0 k' Y y) as F3; pose proof (o_2 _ _ _ _ _ _ _ _ H u k0 Y y Jb' k1') as F3'.
  split; [exact (l_trans (IHf _ _ _ _ _) F1 F2 F3 C1 S1)|split; [exact (l_trans (IHf _ _ _ _ _) F1 F2' F3' C2 S2)|split;
    [exact (l_trans (IHf _ _ _ _ _) F1' F2 F3 C3 S1)|exact (l_trans (IHf _ _ _ _ _) F1' F2' F3' C4 S2)]]].
Qed.
Lemma G_l_dn t g : E (rl C1 _ _ C1) D w1 w1 t g t g -> E (rl cGw _ _ C1) D w w1 t (G_dn g) t g.
Proof.
intros Hg; pose proof (G_rf H) as H0; pose proof (G_cl H H Hg) as CL; destruct Hg as (Ht&A&B&B'&C); split; [exact (tcv_conv _ _ _ _ _ Ht (Tcv_sym _ _ _ TT))|].
assert (Q0 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ _ H0 u); assert (Q1 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ _ H u).
assert (R : forall X (u : X ⊑ D), exists x0, In1 u (tFst (Rh u t)) x0 a (u ∘ w ∘ w0) (tFst (Rh u t)) (g1 (G_dn g) X u) /\ In1 u (tFst (Rh u t)) x0 a1 (u ∘ w1 ∘ w01) (tFst (Rh u t)) (g1 g X u) /\
  forall Y (y : Y ⊑ X), In a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (rv a _ _ _ y x0) a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (g1 (G_dn g) Y (y ∘ u)) /\
    In a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (rv a _ _ _ y x0) a1 (y ∘ u ∘ w1 ∘ w01) (Rh y (tFst (Rh u t))) (g1 g Y (y ∘ u))).
{ intros X u; destruct (CL X u) as (x0&I1&_&J); exists x0.
  split; [exact (In_ext' a IHa I1 (Q0 X u) (l_dn IHa (Xa u) (In_E a IHa I1 I1)))|split; [exact I1|]]; intros Y y; destruct (J Y y) as [J1 _].
  split; [exact (In_ext' a IHa J1 (Q0 Y (y ∘ u)) (l_dn IHa (Xa (y ∘ u)) (In_E a IHa J1 J1)))|exact J1]. }
split; [|split; [|split]].
- intros X u Y y; destruct (R X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2]; pose proof (In_rst a Y y I1) as M1; pose proof (In_rst a Y y I2) as M2; cbv zeta; rewrite !FR.
  split; [exact (In_E a IHa M1 M2)|split; [exact (In_E a IHa M1 J2)|split; [exact (In_E a IHa J1 M2)|exact (In_E a IHa J1 J2)]]].
- intros X u b Hb; destruct (R X u) as (x0&I1&I2&_); pose proof (In_x a IHa I2 (In_ext' a IHa I2 (Q0 X u) Hb)) as Ib; split; [exact (o_k _ _ _ _ _ _ _ _ H u Ib)|exact (B X u b (In_E a IHa Ib I2))].
- intros X u b Hb; destruct (R X u) as (x0&I1&I2&_); exact (B' X u b (In_E a IHa I2 (In_ext a IHa I1 (Q1 X u) Hb))).
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; pose (kb := proj1 q); pose (qb := proj2 q); pose (kby := proj1 q1); pose (qby := proj2 q1); destruct (R X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2]; pose proof (o_k0 _ _ _ _ _ _ _ _ H u I2) as k0.
  pose proof (In_ext' a IHa I2 (Q0 X u) Hb) as Ib; pose proof (In_ext a IHa I1 (Q1 X u) Hb') as Ib'; pose proof (In_x a IHa I2 Ib) as Ic.
  pose proof (In_x a IHa J1 (In_rst a Y y Ib)) as Jb; pose proof (In_x a IHa J2 (In_rst a Y y Ib')) as Jb'; pose proof (In_x a IHa J2 (In_rst a Y y Ib)) as Jc.
  destruct (C X u b b' (In_E a IHa Ic I2) (In_E a IHa I2 Ib') Y y kb kby k' k1' qb qby q' q1') as (C1&C2&C3&C4).
  assert (D1 : E (rl (f1 X (u ∘ w1 ∘ w01) b (g1 g X u) kb) _ _ (f1 X (u ∘ w1 ∘ w01) b (g1 g X u) kb)) X hid hid (tSnd (Rh u t)) (g2 g X u b kb qb) (tSnd (Rh u t)) (g2 g X u b kb qb)).
  { assert (kh : K1 X (hid ∘ u ∘ w1 ∘ w01) (Rh (@hid _ X) b) (g1 g X (hid ∘ u)) (Rh (@hid _ X) b) (g1 g X (hid ∘ u))) by (rewrite Rh_id; exact kb). assert (qh : gR g X (hid ∘ u) (Rh (@hid _ X) b)) by (rewrite Rh_id; exact qb).
    exact (E_hidv _ _ _ _ _ _ (proj1 (C X u b b (In_E a IHa Ic I2) (In_E a IHa I2 Ic) X hid kb kh kb kh qb qh qb qh))). }
  assert (D2 : E (rl (f1 Y (y ∘ u ∘ w1 ∘ w01) (Rh y b) (g1 g Y (y ∘ u)) kby) _ _ (f1 Y (y ∘ u ∘ w1 ∘ w01) (Rh y b) (g1 g Y (y ∘ u)) kby)) Y hid hid (tSnd (Rh (y ∘ u) t)) (g2 g Y (y ∘ u) (Rh y b) kby qby) (tSnd (Rh (y ∘ u) t)) (g2 g Y (y ∘ u) (Rh y b) kby qby)).
  { exact (proj2 (proj2 (proj2 (C X u b b (In_E a IHa Ic I2) (In_E a IHa I2 Ic) Y y kb kby kb kby qb qby qb qby)))). }
  pose proof (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (g_f u (g_dn u kb) k kb) (l_dn (IHf _ _ _ _ _) (g_f u (g_dn u kb) k kb) D1)) as S1; rewrite <- SR in S1.
  pose proof (l_dn (IHf _ _ _ _ _) (g_f (y ∘ u) (g_dn (y ∘ u) kby) k1 kby) D2) as S2; cbv zeta in *.
  pose proof (o_1 _ _ _ _ _ _ _ _ H0 u Ib k0 k Y y) as F1; pose proof (o_2 _ _ _ _ _ _ _ _ H0 u k0 Y y Jb k1) as F1'.
  pose proof (o_1 _ _ _ _ _ _ _ _ H u Ic k0 kb Y y) as F2; pose proof (o_2 _ _ _ _ _ _ _ _ H u k0 Y y Jc kby) as F2'.
  pose proof (o_1 _ _ _ _ _ _ _ _ H u Ib' k0 k' Y y) as F3; pose proof (o_2 _ _ _ _ _ _ _ _ H u k0 Y y Jb' k1') as F3'.
  split; [exact (l_trans (IHf _ _ _ _ _) F1 F2 F3 S1 C1)|split; [exact (l_trans (IHf _ _ _ _ _) F1 F2 F3' S1 C2)|split;
    [exact (l_trans (IHf _ _ _ _ _) F1' F2' F3 S2 C3)|exact (l_trans (IHf _ _ _ _ _) F1' F2' F3' S2 C4)]]].
Qed.
End CastG.
(* the equivalences behind the second components *)
Lemma G_E4 D (w : D ⊑ G) G1 Bf1 G1' (w01 : G1 ⊑ G1') Va1 a1 K1 Vf1 f1 w1 (H1 : cGw ≈[w, w1] cG G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1) t g t' g' :
  E (rl cGw _ _ (cG G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1)) D w w1 t g t' g' -> forall X (u : X ⊑ D) b b', E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b (g1 g X u) (tFst (Rh u t')) (g1 g' X u) ->
  E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) (tFst (Rh u t)) (g1 g X u) b' (g1 g' X u) -> forall Y (y : Y ⊑ X) k k1 k' k1',
  let c := f X (u ∘ w ∘ w0) b (g1 g X u) k in let c1 := f Y (y ∘ u ∘ w ∘ w0) (Rh y b) (g1 g Y (y ∘ u)) k1 in
  let c' := f1 X (u ∘ w1 ∘ w01) b' (g1 g' X u) k' in let c1' := f1 Y (y ∘ u ∘ w1 ∘ w01) (Rh y b') (g1 g' Y (y ∘ u)) k1' in
  Eq (rl c _ _ c') Y y y /\ Eq (rl c _ _ c1') Y y hid /\ Eq (rl c1 _ _ c') Y hid y /\ Eq (rl c1 _ _ c1') Y hid hid.
Proof.
intros H X u b b' Hb Hb' Y y k k1 k' k1'; pose proof (G_rf H1) as H0; destruct (G_cl H0 H1 H X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2].
pose proof (o_k0 _ _ _ _ _ _ _ _ H0 u I1) as k0.
pose proof (In_ext' a IHa I2 (o_a _ _ _ _ _ _ _ _ H0 u) Hb) as Ib; pose proof (In_ext a IHa I1 (o_a _ _ _ _ _ _ _ _ H1 u) Hb') as Ib'.
pose proof (In_x a IHa J1 (In_rst a Y y Ib)) as Jb; pose proof (In_x a IHa J2 (In_rst a Y y Ib')) as Jb'.
pose proof (o_1 _ _ _ _ _ _ _ _ H0 u Ib k0 k Y y) as F1; pose proof (o_2 _ _ _ _ _ _ _ _ H0 u k0 Y y Jb k1) as F1'.
pose proof (o_1 _ _ _ _ _ _ _ _ H1 u Ib' k0 k' Y y) as F3; pose proof (o_2 _ _ _ _ _ _ _ _ H1 u k0 Y y Jb' k1') as F3'.
exact (conj (l_eq (IHf _ _ _ _ _) F1 F3) (conj (l_eq (IHf _ _ _ _ _) F1 F3') (conj (l_eq (IHf _ _ _ _ _) F1' F3) (l_eq (IHf _ _ _ _ _) F1' F3')))).
Qed.
Definition G_law : Law cGw.
Proof.
unshelve refine {| l_ht := G_HT; l_eq2 := fun D w G1 V1 c1 w1 G2 V2 c2 w2 HT2 H1 H2 => G_eq2 D w G1 V1 c1 w1 G2 V2 c2 w2 H1 (HT_c _ HT2) H2; l_eq := G_eq; l_sym := G_sym; l_trans := G_trans; l_mix2 := G_mix2; l_mix := G_mix;
  up := fun D w G1 V1 c1 => match c1 in code G1 V1 return forall w1, cGw ≈[w, w1] c1 -> _ -> V1 D w1 with
    | cG G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1 => fun w1 H => G_up Bf1 w01 a1 K1 f1 D w w1 H | _ => fun _ H => False_rect _ H end;
  dn := fun D w G1 V1 c1 => match c1 in code G1 V1 return forall w1, cGw ≈[w, w1] c1 -> V1 D w1 -> _ with
    | cG G1 Bf1 G1' w01 Va1 a1 K1 Vf1 f1 => fun w1 H => G_dn Bf1 w01 a1 K1 f1 D w w1 H | _ => fun _ H => False_rect _ H end |}.
- intros D w G1 V1 c1 w1 H t v; destruct c1; try contradiction; apply G_l_up.
- intros D w G1 V1 c1 w1 H t v; destruct c1; try contradiction; apply G_l_dn.
- intros D w G1 V1 c1 w1 F Hx x t v t' H _ Hg; destruct c1; try contradiction; exact (Hg _).
- intros D w G1 V1 c1 w1 F Hx x t t' v' H _ Hg; exact (Hg _).
Defined.
End LawG.

Local Ltac inv c := destruct c; try contradiction.
Definition laws_gen {G V} (c : code G V) : Law c.
Proof.
induction c as [G A P|G|G so|G l|G Bf G0 w0 Va a IHa K Vf f IHf|G Bf G0 w0 Va a IHa K Vf f IHf]; [| | | |exact (P_law Bf w0 a K f IHa IHf)|exact (G_law Bf w0 a K f IHa IHf)].
- assert (T : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1, cS G A P ≈[w, w1] c1 -> Mq (cS G A P) c1 D w w1).
  { intros D w G1 V1 c1 w1 H; destruct (Eq_or _ _ _ _ _ H) as [M|[]]; exact M. }
  assert (T0 : Tr (cS G A P)) by (intros D w G1 V1 c1 w1 H; destruct (T _ _ _ _ _ _ H) as (A'&B&_&_&C&_); exact (conj (conj (fun _ => B) (fun _ => A')) C)).
  assert (T1 : HT (cS G A P)) by exact (conj T0 I); unshelve refine {| l_ht := T1; up := fun D w G1 V1 c1 w1 H _ => dv c1 D w1 (tmf tNat); dn := fun _ _ _ _ _ _ _ _ => tt |}.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 HT2 H H'; pose proof (T _ _ _ _ _ _ H) as M; exact (M_Eq _ _ _ _ _ (M_eq2 _ _ _ _ _ _ _ M (T_M _ _ _ _ _ (HT_T _ HT2) H' (or_intror (M_r _ _ _ _ _ M))))).
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 H H'; exact (M_Eq _ _ _ _ _ (M_eq _ _ _ _ _ _ _ (T _ _ _ _ _ _ H) (T _ _ _ _ _ _ H'))).
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v t' v' H H'; exact (M_sym _ (T _ _ _ _ _ _ H) (T _ _ _ _ _ _ H') _ _ _ _).
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 G3 V3 c3 w3 t v t' v' t'' v'' H H' H''; exact (M_trans _ (T _ _ _ _ _ _ H) (T _ _ _ _ _ _ H') (T _ _ _ _ _ _ H'') _ _ _ _ _ _).
  + intros D w G1 V1 c1 w1 H t v; exact (M_up _ (T _ _ _ _ _ _ H) _ _ _).
  + intros D w G1 V1 c1 w1 H t v; exact (M_dn _ (T _ _ _ _ _ _ H) _ _ _).
  + intros D w G1 V1 c1 w1 t v t' v' H; exact (M_mix2 _ (T _ _ _ _ _ _ H) _ _ _ _).
  + intros D w G1 V1 c1 w1 t v t' v' H _; exact (M_mix _ (T _ _ _ _ _ _ H) _ _ _ _).
  + intros D w G1 V1 c1 w1 F Hx x t v t' H h Hg; exact (M_val _ (T _ _ _ _ _ _ H) _ _ _ _ _ _ (Hg h)).
  + intros D w G1 V1 c1 w1 F Hx x t t' v' H h Hg; exact (M_val _ (T _ _ _ _ _ _ H) _ _ _ _ _ _ (Hg h)).
- unshelve refine {| l_ht := _; up := fun D w G1 V1 c1 => match c1 in code G1 V1 return forall w1, cN G ≈[w, w1] c1 -> num -> V1 D w1 with cN _ => fun _ _ v => v | _ => fun _ H => False_rect _ H end;
    dn := fun D w G1 V1 c1 => match c1 in code G1 V1 return forall w1, cN G ≈[w, w1] c1 -> V1 D w1 -> num with cN _ => fun _ _ v => v | _ => fun _ H => False_rect _ H end |}.
  + split; [intros D w G1 V1 c1 w1 H; inv c1; exact (conj (iff_refl _) (fun _ _ _ _ => iff_refl _))|exact I].
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 _ H H'; inv c1; inv c2; exact I.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 H H'; inv c1; inv c2; exact I.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v t' v' H H'; inv c1; inv c2; intros [e K]; cbn in *; subst; split; [reflexivity|exact (nrel_sym _ _ _ _ K)].
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 G3 V3 c3 w3 t v t' v' t'' v'' H H' H''; inv c1; inv c2; inv c3; intros [e K] [e' K']; cbn in *; subst; split; [reflexivity|exact (nrel_trans _ _ _ _ _ K K')].
  + intros D w G1 V1 c1 w1 H t v; inv c1; intros K; exact K.
  + intros D w G1 V1 c1 w1 H t v; inv c1; intros K; exact K.
  + intros D w G1 V1 c1 w1 t v t' v' H; inv c1; intros [_ K]; exact (conj eq_refl K).
  + intros D w G1 V1 c1 w1 t v t' v' H; inv c1; intros [e _] [_ K]; exact (conj e (nrel_trans _ _ _ _ _ (nrel_sym _ _ _ _ K) K)).
  + intros D w G1 V1 c1 w1 F Hx x t v t' H _ Hg; inv c1; exact (Hg _).
  + intros D w G1 V1 c1 w1 F Hx x t t' v' H _ Hg; exact (Hg _).
- unshelve refine {| l_ht := _; up := fun D w G1 V1 c1 => match c1 in code G1 V1 return forall w1, cT G so ≈[w, w1] c1 -> rel D -> V1 D w1 with cT _ _ => fun _ _ v => v | _ => fun _ H => False_rect _ H end;
    dn := fun D w G1 V1 c1 => match c1 in code G1 V1 return forall w1, cT G so ≈[w, w1] c1 -> V1 D w1 -> rel D with cT _ _ => fun _ _ v => v | _ => fun _ H => False_rect _ H end |}.
  + split; [intros D w G1 V1 c1 w1 H; inv c1; exact (conj (iff_refl _) (fun _ _ _ _ => iff_refl _))|exact I].
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 _ H H'; inv c1; inv c2; cbn in *; congruence.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 H H'; inv c1; inv c2; cbn in *; congruence.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v t' v' H H'; inv c1; inv c2; cbn in H, H'; subst; intros (H1&H2&H3&H4).
    split; [exact (tcv_sym _ _ _ _ H1)|split; [exact H3|split; [exact H2|now apply eqr_sym]]].
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 G3 V3 c3 w3 t v t' v' t'' v'' H H' H''; inv c1; inv c2; inv c3; cbn in H, H', H''; subst; intros (H1&H2&H3&H4) (K1&K2&K3&K4).
    split; [exact (tcv_trans _ _ _ _ _ H1 K1)|split; [exact H2|split; [exact K3|exact (eqr_trans _ _ _ _ H4 K4)]]].
  + intros D w G1 V1 c1 w1 H t v; inv c1; cbn in H; subst; intros K; exact K.
  + intros D w G1 V1 c1 w1 H t v; inv c1; cbn in H; subst; intros K; exact K.
  + intros D w G1 V1 c1 w1 t v t' v' H; inv c1; intros (H1&H2&_&_); pose proof (Tcv_tm _ _ _ _ H1) as E1.
    split; [exact H1|split; [exact H2|split; [exact (cand_cv _ (tmf t) (tmf t') _ (Tcv_Rh _ _ hid _ _ E1) H2)|apply eqr_refl]]].
  + intros D w G1 V1 c1 w1 t v t' v' H; inv c1; intros (_&M1&M) (K&_); pose proof (Tcv_tm _ _ _ _ K) as E1.
    split; [exact (tcv_refl _ _ _ _ (tcv_sym _ _ _ _ K))|split; [exact (cand_cv _ (tmf t) (tmf t') _ (Tcv_Rh _ _ hid _ _ E1) M1)|]].
    split; [exact (cand_cv _ (tmf t) (tmf t') _ (Tcv_Rh _ _ hid _ _ E1) (proj1 M))|exact (proj2 M)].
  + intros D w G1 V1 c1 w1 F Hx x t v t' H _ Hg; inv c1; exact (Hg _).
  + intros D w G1 V1 c1 w1 F Hx x t t' v' H _ Hg; exact (Hg _).
- unshelve refine {| l_ht := _; up := fun D w G1 V1 c1 => match c1 in code G1 V1 return forall w1, cL G l ≈[w, w1] c1 -> LV L D -> V1 D w1 with cL _ _ => fun _ _ v => v | _ => fun _ H => False_rect _ H end;
    dn := fun D w G1 V1 c1 => match c1 in code G1 V1 return forall w1, cL G l ≈[w, w1] c1 -> V1 D w1 -> LV L D with cL _ _ => fun _ _ v => v | _ => fun _ H => False_rect _ H end |}.
  + split; [intros D w G1 V1 c1 w1 H; inv c1; exact (conj (iff_refl _) (fun _ _ _ _ => iff_refl _))|exact I].
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 _ H H'; inv c1; inv c2; exact I.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 H H'; inv c1; inv c2; exact I.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v t' v' H H'; inv c1; inv c2; apply L_sym.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 G3 V3 c3 w3 t v t' v' t'' v'' H H' H''; inv c1; inv c2; inv c3; apply L_trans.
  + intros D w G1 V1 c1 w1 H t v; inv c1; intros K; exact K.
  + intros D w G1 V1 c1 w1 H t v; inv c1; intros K; exact K.
  + intros D w G1 V1 c1 w1 t v t' v' H; inv c1; exact (L_mix2 L _ _ _ _ _).
  + intros D w G1 V1 c1 w1 t v t' v' H; inv c1; exact (L_mix L _ _ _ _ _).
  + intros D w G1 V1 c1 w1 F Hx x t v t' H _ Hg; inv c1; exact (Hg _).
  + intros D w G1 V1 c1 w1 F Hx x t t' v' H _ Hg; exact (Hg _).
Defined.
Definition laws {G V} (c : code G V) : Law c := laws_gen c.

(** ** Symmetry and transitivity without a handle *)
Lemma q_sym {G V} (c : code G V) {G' V'} (c' : code G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} : c ≈[w, w'] c' -> c' ≈[w', w] c.
Proof. intros H; exact (l_eq (laws c) H (h_refl _ (laws c) H)). Qed.
Lemma q_l {G V} (c : code G V) {G' V'} (c' : code G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} : Eq (rl c _ _ c') D w w' -> Eq (rl c _ _ c) D w w.
Proof. intros H; exact (h_refl _ (laws c) H). Qed.
Lemma q_r {G V} (c : code G V) {G' V'} (c' : code G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} : Eq (rl c _ _ c') D w w' -> Eq (rl c' _ _ c') D w' w'.
Proof. intros H; exact (l_eq (laws c) H H). Qed.
Lemma q_trans {G1 V1} (c1 : code G1 V1) {G2 V2} (c2 : code G2 V2) {G3 V3} (c3 : code G3 V3) {D} {w1 : D ⊑ G1} {w2 : D ⊑ G2} {w3 : D ⊑ G3} :
  Eq (rl c1 _ _ c2) D w1 w2 -> Eq (rl c2 _ _ c3) D w2 w3 -> Eq (rl c1 _ _ c3) D w1 w3.
Proof. intros H H'; exact (l_eq (laws c2) (q_sym _ _ H) H'). Qed.
Lemma e_sym {G V} (c : code G V) {G' V'} (c' : code G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} {t v t' v'} : Eq (rl c _ _ c') D w w' ->
  E (rl c _ _ c') D w w' t v t' v' -> E (rl c' _ _ c) D w' w t' v' t v.
Proof. intros H; exact (l_sym (laws c) (q_l _ _ H) H). Qed.
Lemma e_trans {G1 V1} (c1 : code G1 V1) {G2 V2} (c2 : code G2 V2) {G3 V3} (c3 : code G3 V3) {D} {w1 : D ⊑ G1} {w2 : D ⊑ G2} {w3 : D ⊑ G3} {t v t' v' t'' v''} :
  Eq (rl c1 _ _ c2) D w1 w2 -> Eq (rl c2 _ _ c3) D w2 w3 ->
  E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c3) D w2 w3 t' v' t'' v'' -> E (rl c1 _ _ c3) D w1 w3 t v t'' v''.
Proof. intros H H'; exact (l_trans (laws c2) (q_sym _ _ H) (q_l _ _ H') H'). Qed.
Lemma e_l {G V} (c : code G V) {G' V'} (c' : code G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} {t v t' v'} : Eq (rl c _ _ c') D w w' ->
  E (rl c _ _ c') D w w' t v t' v' -> E (rl c _ _ c) D w w t v t v.
Proof. intros H K; exact (e_trans _ _ _ H (q_sym _ _ H) K (e_sym _ _ H K)). Qed.
Lemma e_r {G V} (c : code G V) {G' V'} (c' : code G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} {t v t' v'} : Eq (rl c _ _ c') D w w' ->
  E (rl c _ _ c') D w w' t v t' v' -> E (rl c' _ _ c') D w' w' t' v' t' v'.
Proof. intros H K; exact (e_trans _ _ _ (q_sym _ _ H) H (e_sym _ _ H K) K). Qed.
(* values can be moved along an equivalence *)
Lemma e_to {G V} (c : code G V) {G' V'} (c' : code G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} {t v} : Eq (rl c _ _ c') D w w' ->
  E (rl c _ _ c) D w w t v t v -> exists v', E (rl c _ _ c') D w w' t v t v'.
Proof. intros H K; eexists; exact (l_up (laws c) H K). Qed.
Lemma e_from {G V} (c : code G V) {G' V'} (c' : code G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} {t v'} : Eq (rl c _ _ c') D w w' ->
  E (rl c' _ _ c') D w' w' t v' t v' -> exists v, E (rl c _ _ c') D w w' t v t v'.
Proof. intros H K; eexists; exact (l_dn (laws c) H K). Qed.

(** ** Neutrals, and closure under expansion *)
Lemma rv_dv {G V} (c : code G V) D (w : D ⊑ G) X (u : X ⊑ D) τ : rv c D w X u (dv c D w τ) = dv c X (u ∘ w) (rstf u τ).
Proof. destruct c; try reflexivity; apply Lr_d. Qed.
(* related arguments are valid, and so are their restrictions *)
Lemma Ks_get {G V} {a : code G V} {G' V'} {a' : code G' V'} {K K' D} {w : D ⊑ G} {w' : D ⊑ G'} : a ≈[w, w'] a' -> Ks (rl a _ _ a') K K' D w w' ->
  forall X (u : X ⊑ D) b v b' v', E (rl a _ _ a') X (u ∘ w) (u ∘ w') b v b' v' -> forall Y (y : Y ⊑ X),
  K X (u ∘ w) b v b v /\ K Y (y ∘ u ∘ w) (Rh y b) (rv a _ _ _ y v) (Rh y b) (rv a _ _ _ y v) /\ K' X (u ∘ w') b' v' b' v' /\ K' Y (y ∘ u ∘ w') (Rh y b') (rv a' _ _ _ y v') (Rh y b') (rv a' _ _ _ y v').
Proof.
intros Ha [S1 S2] X u b v b' v' H Y y; pose proof (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (Eq_rst _ _ _ _ _ _ _ _ u Ha) H) as H'.
split; [apply S1; eexists _, _; exact (conj H H)|split; [apply (S1 Y (y ∘ u)); eexists _, _; exact (conj H' H')|split; [apply S2; eexists _, _; exact (conj H H)|apply (S2 Y (y ∘ u)); eexists _, _; exact (conj H' H')]]].
Qed.
(* the domain and the body of a product; as the equivalence of pairs is that of products, this also applies to them *)
Section Cod.
Context {G Bf G0 w0 Va a K Vf f} {G' Bf' G0' w0' Va' a' K' Vf' f'} {D} {w : D ⊑ G} {w' : D ⊑ G'}
  (H : cP G Bf G0 w0 Va a K Vf f ≋[w, w'] cP G' Bf' G0' w0' Va' a' K' Vf' f').
Lemma cod_a X (u : X ⊑ D) : a ≈[u ∘ w ∘ w0, u ∘ w' ∘ w0'] a'. Proof. exact (Eq_rst _ _ _ _ _ _ _ _ u (proj1 H)). Qed.
Lemma cod_A X (u : X ⊑ D) : Tcv X (ty a X (u ∘ w ∘ w0)) (ty a X (u ∘ w ∘ w0)). Proof. exact (Tcv_l _ _ _ (Eq_ty _ _ (cod_a X u))). Qed.
Lemma cod_B X (u : X ⊑ D) : Tcv (ct X ,, ty a X (u ∘ w ∘ w0) @ set) (Bf X (u ∘ w)) (Bf X (u ∘ w)).
Proof. exact (proj1 (proj1 (proj2 (proj2 (proj1 (proj2 H))))) X u). Qed.
Lemma cod_f X (u : X ⊑ D) b v k : Tcv X (ty (f X (u ∘ w ∘ w0) b v k) X hid) ((Bf X (u ∘ w))[b..]).
Proof. exact (proj2 (proj1 (proj2 (proj2 (proj1 (proj2 H))))) X u b v k). Qed.
Lemma cod_f' X (u : X ⊑ D) b v k : Tcv X (ty (f' X (u ∘ w' ∘ w0') b v k) X hid) ((Bf' X (u ∘ w'))[b..]).
Proof. exact (proj2 (proj2 (proj2 (proj2 (proj1 (proj2 H))))) X u b v k). Qed.
(* related arguments give convertible instances of the body *)
Lemma cod_cv2 X (u : X ⊑ D) b v b' v' : E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b v b' v' -> Tcv X ((Bf X (u ∘ w))[b..]) ((Bf' X (u ∘ w'))[b'..]).
Proof.
intros Hb; destruct (Ks_get (proj1 H) (proj1 (proj1 (proj2 H))) X u _ _ _ _ Hb X hid) as (k&k1&k'&k1').
pose proof (Eq_ty _ _ (proj1 (proj2 (proj2 H) X u _ _ _ _ Hb X hid k k1 k' k1'))) as M.
exact (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ (cod_f X u b v k)) (Tcv_trans _ _ _ _ M (cod_f' X u b' v' k'))).
Qed.
Lemma cod_cv X (u : X ⊑ D) b v b' v' : E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b v b' v' -> Tcv X ((Bf X (u ∘ w))[b..]) ((Bf X (u ∘ w))[b'..]).
Proof.
intros Hb; destruct (e_from _ _ (cod_a X u) (e_r _ _ (cod_a X u) Hb)) as [v0 M].
exact (Tcv_trans _ _ _ _ (cod_cv2 X u _ _ _ _ Hb) (Tcv_sym _ _ _ (cod_cv2 X u _ _ _ _ M))).
Qed.
End Cod.
Lemma N0_app D A B t t' b b' : Tcv D A A -> Tcv (D ,, A @ set) B B -> N0r D (tProd A B) t t' -> tcv D A b b' -> Tcv D (B[b..]) (B[b'..]) -> N0r D (B[b..]) (tApp t b) (tApp t' b').
Proof.
intros HA HB [n n' H H' N] Hb HE; exists (tApp n b) (tApp n' b'); [exact (trd_app _ _ _ _ _ _ HA HB H (tcv_l _ _ _ _ Hb))| |exact (ncv_app _ _ _ _ _ _ _ HA HB N Hb HE)].
exact (trd_conv _ _ _ _ _ (trd_app _ _ _ _ _ _ HA HB H' (tcv_r _ _ _ _ Hb)) (Tcv_sym _ _ _ HE)).
Qed.
Lemma N0_fst D A B t t' : Tcv D A A -> Tcv (D ,, A @ set) B B -> N0r D (tSig A B) t t' -> N0r D A (tFst t) (tFst t').
Proof. intros HA HB [n n' H H' N]; exists (tFst n) (tFst n'); [exact (trd_fst _ _ _ _ _ HA HB H)|exact (trd_fst _ _ _ _ _ HA HB H')|exact (ncv_fst _ _ _ _ _ HA HB N)]. Qed.
Lemma appf_e {D} (σ : fam D) {X} (u : X ⊑ D) b Y (y : Y ⊑ X) : tApp (σ Y (y ∘ u)) (Rh y b) = Rh y (tApp (Rh u (σ D hid)) b).
Proof. rewrite Rh_app, fn; reflexivity. Qed.
(* the relation of products, for structural equivalences *)
Lemma Se {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') {t v t' v'} : c ≋[w, w'] c' -> E (rl c _ _ c') D w w' t v t' v' <-> E (srl c _ _ c') D w w' t v t' v'.
Proof.
destruct c as [| | | |G Bf G0 w0 Va a K Vf f|]; intros N; try contradiction.
pose proof (P_rf Bf w0 a K f (laws a) (fun D w b v k => laws (f D w b v k)) N) as H0.
split; [exact (P_el Bf w0 a K f (laws a) (fun D w b v k => laws (f D w b v k)) H0 N)|exact (P_in Bf w0 a K f (laws a) (fun D w b v k => laws (f D w b v k)) H0 N)].
Qed.
Lemma Se_l {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') : c ≋[w, w'] c' -> c ≋[w, w] c.
Proof. destruct c as [| | | |G Bf G0 w0 Va a K Vf f|]; intros N; try contradiction; exact (P_rf Bf w0 a K f (laws a) (fun D w b v k => laws (f D w b v k)) N). Qed.
Lemma M_neu {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') t v t' v' : Mq c c' D w w' -> N0r D (ty c D w) t t' -> E (rl c _ _ c') D w w' t v t' v'.
Proof.
intros M [n n' H H' N]; pose proof (proj2 (M_l _ _ _ _ _ M)) as C; exact (proj2 (M_E _ _ _ _ _ _ _ _ _ M) (c_exp C D hid _ _ _ _ H H' (c_ne C D hid _ _ N))).
Qed.
Lemma M_exp {G V} (c : code G V) {G' V'} (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') t t1 v t' t1' v' : Mq c c' D w w' ->
  trd D (ty c D w) t t1 -> trd D (ty c D w) t' t1' -> E (rl c _ _ c') D w w' t1 v t1' v' -> E (rl c _ _ c') D w w' t v t' v'.
Proof. intros M R R' H; exact (proj2 (M_E _ _ _ _ _ _ _ _ _ M) (c_exp (proj2 (M_l _ _ _ _ _ M)) D hid _ _ _ _ R R' (E_Sl _ _ _ _ _ _ _ _ _ H))). Qed.
Theorem neutral {G V} (c : code G V) : forall G' V' (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G'), c ≈[w, w'] c' ->
  forall (τ τ' : fam D) t t', τ D hid = t -> τ' D hid = t' -> N0r D (ty c D w) t t' -> E (rl c _ _ c') D w w' t (dv c D w τ) t' (dv c' D w' τ').
Proof.
induction c as [G A P|G|G so|G l|G Bf G0 w0 Va a IHa K Vf f IHf|G Bf G0 w0 Va a IHa K Vf f IHf]; intros G' V' c' D w w' He τ τ' t t' <- <- Ht; (destruct (Eq_or _ _ _ _ _ He) as [MM|NN]; [exact (M_neu _ _ _ _ _ _ _ _ _ MM Ht)|]); destruct c' as [G' A' P'|G'|G' so'|G' l'|G' Bf' G0' w0' Va' a' K' Vf' f'|G' Bf' G0' w0' Va' a' K' Vf' f']; try contradiction.
- exact (conj eq_refl Ht).
- cbn in He; subst so'; assert (T : tcv D (tSort so) (τ D hid) (τ' D hid)) by (refine (N0_esc _ _ (tSort so) _ _ (Tcv_sort _ _ (cwf D)) _ Ht); constructor; constructor).
  assert (C : forall σ σ' : fam D, N0r D (tSort so) (σ D hid) (σ' D hid) -> cand (tmf (σ D hid)) (N0 σ)).
  { intros σ σ' N; destruct (N0_pos _ _ _ _ N) as (P&HP&EP); refine (cand_fam _ σ _ _ _ (N0_cand _ σ P HP EP)); intros X u; apply fn0. }
  split; [exact T|split; [exact (C _ _ Ht)|split; [exact (C _ _ (N0_sym _ _ _ _ Ht))|exact (N0_eqr _ _ _ (Tcv_tm _ _ _ _ T))]]].
- exact (L_ne L _ _ _ Ht).
- clear He; pose proof NN as He; clear NN; pose proof He as (Ha&[S _]&Hf); apply (Se _ _ _ _ _ He).
  assert (HE : forall X (u : X ⊑ D) b v b' v', E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b v b' v' -> forall Y (y : Y ⊑ X) k k1 k' k1',
    let c := f X (u ∘ w ∘ w0) b v k in let c1 := f Y (y ∘ u ∘ w ∘ w0) (Rh y b) (rv a _ _ _ y v) k1 in
    let c' := f' X (u ∘ w' ∘ w0') b' v' k' in let c1' := f' Y (y ∘ u ∘ w' ∘ w0') (Rh y b') (rv a' _ _ _ y v') k1' in
    let T := Rh y (tApp (Rh u (τ D hid)) b) in let T' := Rh y (tApp (Rh u (τ' D hid)) b') in
    let h := dv c Y y (rstf y (appf τ u b)) in let h1 := dv c1 Y hid (appf τ (y ∘ u) (Rh y b)) in
    let h' := dv c' Y y (rstf y (appf τ' u b')) in let h1' := dv c1' Y hid (appf τ' (y ∘ u) (Rh y b')) in
    E (rl c _ _ c') Y y y T h T' h' /\ E (rl c _ _ c1') Y y hid T h T' h1' /\ E (rl c1 _ _ c') Y hid y T h1 T' h' /\ E (rl c1 _ _ c1') Y hid hid T h1 T' h1').
  { intros X u b v b' v' Hb Y y k k1 k' k1'; destruct (Hf X u _ _ _ _ Hb Y y k k1 k' k1') as (F1&F2&F3&F4); cbv zeta in *.
    assert (HT : N0r X ((Bf X (u ∘ w))[b..]) (tApp (Rh u (τ D hid)) b) (tApp (Rh u (τ' D hid)) b')).
    { apply (N0_app _ (ty a X (u ∘ w ∘ w0))); [exact (cod_A He X u)|exact (cod_B He X u)|exact (N0_fn (pif (rstf w0 (ty a)) Bf) _ w _ u _ _ Ht)|exact (escape _ _ (cod_a He X u) Hb)|exact (cod_cv He X u _ _ _ _ Hb)]. }
    pose proof (N0_fn _ _ hid _ y _ _ (N0_conv _ _ _ _ _ HT (Tcv_sym _ _ _ (cod_f He X u b v k)))) as N.
    pose proof (N0_conv _ _ _ _ _ N (Tcv_trans _ _ _ _ (Eq_ty _ _ F1) (Tcv_sym _ _ _ (Eq_ty _ _ F3)))) as N1.
    assert (e : forall σ : fam D, forall b, rstf y (appf σ u b) Y hid = Rh y (tApp (Rh u (σ D hid)) b)) by (intros σ b0; exact (appf_e σ u b0 Y y)).
    assert (e1 : forall σ : fam D, forall b, appf σ (y ∘ u) (Rh y b) Y hid = Rh y (tApp (Rh u (σ D hid)) b)) by (intros σ b0; rewrite <- appf_e; change (tApp (σ Y (y ∘ u)) (Rh (@hid _ Y) (Rh y b0)) = tApp (σ Y (y ∘ u)) (Rh y b0)); now rewrite Rh_id).
    split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ F1 _ _ _ _ (e _ _) (e _ _) N)|split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ F2 _ _ _ _ (e _ _) (e1 _ _) N)|split;
      [exact (IHf _ _ _ _ _ _ _ _ _ _ _ F3 _ _ _ _ (e1 _ _) (e _ _) N1)|exact (IHf _ _ _ _ _ _ _ _ _ _ _ F4 _ _ _ _ (e1 _ _) (e1 _ _) N1)]]]. }
  split.
  + refine (eta_nxt (rstf (w ∘ w0) (ty a)) (rstb w Bf) _ _ (cod_A He D hid) (cod_B He D hid) (N0_l _ _ _ _ Ht) (N0_l _ _ _ _ (N0_sym _ _ _ _ Ht)) _); intros X u N.
    pose proof (IHa _ _ a' _ _ _ (cod_a He X u) (tmf (tRel 0)) (tmf (tRel 0)) _ _ (Rh_id _ _) (Rh_id _ _) N) as H0; destruct (Ks_get Ha S _ u _ _ _ _ H0 _ hid) as (k&ky&k'&k'y).
    pose proof (HE X u _ _ _ _ H0 X hid k ky k' k'y) as M; pose proof (Hf X u _ _ _ _ H0 X hid k ky k' k'y) as F; cbv zeta in M, F; destruct M as (M&_), F as (F&_).
    pose proof (tcv_conv _ _ _ _ _ (escape _ _ F M) (cod_f He X u _ _ k)) as M'; cbv zeta in M'; rewrite !Rh_id in M'; exact M'.
  + intros X u b v b' v' Hb Y y k k1 k' k1'; cbn [dv]; cbv zeta; rewrite !rv_dv; exact (HE X u b v b' v' Hb Y y k k1 k' k1').
- pose proof He as (Ha&[S _]&Hf); pose proof (He : cP G Bf G0 w0 Va a K Vf f ≋[w, w'] cP G' Bf' G0' w0' Va' a' K' Vf' f') as Hp; assert (Q := cod_a Hp).
  assert (Hu : forall X (u : X ⊑ D), N0r X (tSig (ty a X (u ∘ w ∘ w0)) (Bf X (u ∘ w))) (Rh u (τ D hid)) (Rh u (τ' D hid))) by (intros X u; exact (N0_fn (sgf (rstf w0 (ty a)) Bf) _ w _ u _ _ Ht)).
  assert (M1 : forall X (u : X ⊑ D), N0r X (ty a X (u ∘ w ∘ w0)) (tFst (Rh u (τ D hid))) (tFst (Rh u (τ' D hid)))) by (intros X u; exact (N0_fst _ _ _ _ _ (cod_A Hp X u) (cod_B Hp X u) (Hu X u))).
  assert (HF : forall X (u : X ⊑ D), E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') (tFst (Rh u (τ D hid))) (dv a X (u ∘ w ∘ w0) (fstf (rstf u τ))) (tFst (Rh u (τ' D hid))) (dv a' X (u ∘ w' ∘ w0') (fstf (rstf u τ')))).
  { intros X u; refine (IHa _ _ a' _ _ _ (Q X u) _ _ _ _ _ _ (M1 X u)); [exact (f_equal tFst (eq_sym (fn τ _ hid _ u)))|exact (f_equal tFst (eq_sym (fn τ' _ hid _ u)))]. }
  assert (M2 : forall X (u : X ⊑ D), N0r X ((Bf X (u ∘ w))[(tFst (Rh u (τ D hid)))..]) (tSnd (Rh u (τ D hid))) (tSnd (Rh u (τ' D hid)))).
  { intros X u; pose proof (cod_A Hp X u) as HA; pose proof (cod_B Hp X u) as HB; destruct (Hu X u) as [n n' R R' N].
    assert (R1 : forall t n t' n', trd X (tSig (ty a X (u ∘ w ∘ w0)) (Bf X (u ∘ w))) t n -> trd X (tSig (ty a X (u ∘ w ∘ w0)) (Bf X (u ∘ w))) t' n' -> ncv X (tSig (ty a X (u ∘ w ∘ w0)) (Bf X (u ∘ w))) n n' ->
      Tcv X ((Bf X (u ∘ w))[(tFst t)..]) ((Bf X (u ∘ w))[(tFst n')..])).
    { intros t0 n0 t0' n0' R0 R0' N'; pose proof (N0_fst _ _ _ _ _ HA HB (N0i _ _ _ _ _ _ R0 (trd_refl _ _ _ (ncv_r _ _ _ _ N')) N')) as K0.
      refine (cod_cv Hp X u _ (dv a X _ (tmf (tFst t0))) _ (dv a' X _ (tmf (tFst n0'))) (IHa _ _ a' _ _ _ (Q X u) (tmf (tFst t0)) (tmf (tFst n0')) _ _ (Rh_id _ _) (Rh_id _ _) K0)). }
    pose proof (R1 _ _ _ _ R R' N) as E1; pose proof (R1 _ _ _ _ R' R (ncv_sym _ _ _ _ N)) as E2; pose proof (cod_cv Hp X u _ _ _ _ (HF X u)) as E3.
    pose proof (Tcv_trans _ _ _ _ E3 E2) as E4; pose proof (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ E3) E1) as E5.
    exists (tSnd n) (tSnd n'); [exact (trd_snd _ _ _ _ _ HA HB R E4)|exact (trd_conv _ _ _ _ _ (trd_snd _ _ _ _ _ HA HB R' E5) (Tcv_sym _ _ _ E3))|].
    exact (ncv_conv _ _ _ _ _ (ncv_snd _ _ _ _ _ HA HB N (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ E4) E1)) (Tcv_sym _ _ _ E4)). }
  assert (HS : forall X (u : X ⊑ D) b v b' v', E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b v b' v' -> Tcv X ((Bf X (u ∘ w))[b..]) ((Bf X (u ∘ w))[(tFst (Rh u (τ D hid)))..]) -> forall Y (y : Y ⊑ X) k k1 k' k1',
    let c := f X (u ∘ w ∘ w0) b v k in let c1 := f Y (y ∘ u ∘ w ∘ w0) (Rh y b) (rv a _ _ _ y v) k1 in
    let c' := f' X (u ∘ w' ∘ w0') b' v' k' in let c1' := f' Y (y ∘ u ∘ w' ∘ w0') (Rh y b') (rv a' _ _ _ y v') k1' in
    let T := tSnd (Rh (y ∘ u) (τ D hid)) in let T' := tSnd (Rh (y ∘ u) (τ' D hid)) in
    let h := dv c Y y (rstf y (sndf (rstf u τ))) in let h1 := dv c1 Y hid (sndf (rstf (y ∘ u) τ)) in
    let h' := dv c' Y y (rstf y (sndf (rstf u τ'))) in let h1' := dv c1' Y hid (sndf (rstf (y ∘ u) τ')) in
    E (rl c _ _ c') Y y y T h T' h' /\ E (rl c _ _ c1') Y y hid T h T' h1' /\ E (rl c1 _ _ c') Y hid y T h1 T' h' /\ E (rl c1 _ _ c1') Y hid hid T h1 T' h1').
  { intros X u b v b' v' Hb Hc Y y k k1 k' k1'; destruct (Hf X u _ _ _ _ Hb Y y k k1 k' k1') as (F1&F2&F3&F4); cbv zeta in *.
    pose proof (N0_fn _ _ hid _ y _ _ (N0_conv _ _ _ _ _ (M2 X u) (Tcv_sym _ _ _ (Tcv_trans _ _ _ _ (cod_f Hp X u b v k) Hc)))) as N; rewrite <- !SR in N.
    pose proof (N0_conv _ _ _ _ _ N (Tcv_trans _ _ _ _ (Eq_ty _ _ F1) (Tcv_sym _ _ _ (Eq_ty _ _ F3)))) as N1.
    assert (e : forall σ : fam D, rstf y (sndf (rstf u σ)) Y hid = tSnd (Rh (y ∘ u) (σ D hid))) by (intros σ; exact (f_equal tSnd (eq_sym (fn σ _ hid _ (y ∘ u))))).
    split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ F1 _ _ _ _ (e _) (e _) N)|split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ F2 _ _ _ _ (e _) (e _) N)|split;
      [exact (IHf _ _ _ _ _ _ _ _ _ _ _ F3 _ _ _ _ (e _) (e _) N1)|exact (IHf _ _ _ _ _ _ _ _ _ _ _ F4 _ _ _ _ (e _) (e _) N1)]]]. }
  split; [|split; [|split; [|split]]].
  + pose proof (cod_A Hp D hid) as HA; pose proof (HF D hid) as H0; rewrite !Rh_id in H0.
    assert (Hc : Tcv D ((Bf D (hid ∘ w))[(tFst (τ D hid))..]) ((Bf D (hid ∘ w))[(tFst (Rh (@hid _ D) (τ D hid)))..])) by (rewrite Rh_id; exact (Tcv_l _ _ _ (cod_cv Hp D hid _ _ _ _ H0))).
    destruct (Ks_get Ha S D hid _ _ _ _ H0 D hid) as (k&k1&k'&k1').
    pose proof (HS D hid _ _ _ _ H0 Hc D hid k k1 k' k1') as M; pose proof (Hf D hid _ _ _ _ H0 D hid k k1 k' k1') as F; cbv zeta in M, F; destruct M as (M&_), F as (F&_).
    pose proof (tcv_conv _ _ _ _ _ (escape _ _ F M) (cod_f Hp D hid _ _ k)) as M'; cbv zeta in M'; change (@hid _ D ∘ hid) with (@hid _ D) in M'; rewrite !Rh_id in M'.
    exact (tcv_etaS _ _ _ _ _ HA (cod_B Hp D hid) (N0_l _ _ _ _ Ht) (N0_l _ _ _ _ (N0_sym _ _ _ _ Ht)) (escape _ _ (Q D hid) H0) M').
  + intros X u Y y; cbn [dv g1]; cbv zeta; rewrite !rv_dv; pose proof (HF Y (y ∘ u)) as M; exact (conj M (conj M (conj M M))).
  + intros; exact I.
  + intros; exact I.
  + intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; cbn [dv g1 g2] in Hb, Hb', k, k1, k', k1' |- *; cbv zeta.
    pose proof (HF X u) as M; pose proof (Q X u) as Hq.
    pose proof (e_trans _ _ _ Hq (q_sym _ _ Hq) Hb (e_sym _ _ Hq M)) as L1; pose proof (e_trans _ _ _ (q_l _ _ Hq) Hq L1 Hb') as L2.
    assert (Hc : Tcv X ((Bf X (u ∘ w))[b..]) ((Bf X (u ∘ w))[(tFst (Rh u (τ D hid)))..])) by exact (Tcv_trans _ _ _ _ (cod_cv Hp X u _ _ _ _ Hb) (Tcv_sym _ _ _ (cod_cv Hp X u _ _ _ _ M))).
    rewrite !rv_dv; pose proof (HS X u _ _ _ _ L2 Hc Y y k) as F; rewrite !rv_dv in F; exact (F k1 k' k1').
Qed.
(* the case of a term *)
Lemma neu {G V} (c : code G V) {G' V'} (c' : code G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} : c ≈[w, w'] c' -> forall t t', N0r D (ty c D w) t t' ->
  E (rl c _ _ c') D w w' t (dv c D w (tmf t)) t' (dv c' D w' (tmf t')).
Proof. intros H t t' N; exact (neutral _ _ _ c' _ _ _ H (tmf t) (tmf t') _ _ (Rh_id _ _) (Rh_id _ _) N). Qed.
Theorem E_exp {G V} (c : code G V) : forall G' V' (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') t t1 v t' t1' v', c ≈[w, w'] c' ->
  trd D (ty c D w) t t1 -> trd D (ty c D w) t' t1' -> E (rl c _ _ c') D w w' t1 v t1' v' -> E (rl c _ _ c') D w w' t v t' v'.
Proof.
induction c as [G A P|G|G so|G l|G Bf G0 w0 Va a IHa K Vf f IHf|G Bf G0 w0 Va a IHa K Vf f IHf]; intros G' V' c' D w w' t t1 v t' t1' v' He Hr Hr'; (destruct (Eq_or _ _ _ _ _ He) as [MM|NN]; [exact (M_exp _ _ _ _ _ _ _ _ _ _ _ MM Hr Hr')|]); destruct c' as [G' A' P'|G'|G' so'|G' l'|G' Bf' G0' w0' Va' a' K' Vf' f'|G' Bf' G0' w0' Va' a' K' Vf' f']; try contradiction.
- intros [e H]; split; [exact e|exact (nrel_exp _ _ _ _ _ _ Hr Hr' H)].
- intros (H&H1&H2&M); pose proof (Tcv_sym _ _ _ (Tcv_tm _ _ _ _ (trd_cv _ _ _ _ Hr (tcv_refl _ _ _ _ H)))) as E1; pose proof (Tcv_sym _ _ _ (Tcv_tm _ _ _ _ (trd_cv _ _ _ _ Hr' (tcv_refl _ _ _ _ (tcv_sym _ _ _ _ H))))) as E2.
  split; [exact (tcv_exp _ _ _ _ _ _ Hr Hr' H)|split; [exact (cand_cv _ (tmf t1) (tmf t) _ (Tcv_Rh _ _ hid _ _ E1) H1)|split; [exact (cand_cv _ (tmf t1') (tmf t') _ (Tcv_Rh _ _ hid _ _ E2) H2)|exact M]]].
- exact (L_exp L _ _ _ _ _ _ _ Hr Hr').
- clear He; pose proof NN as He; clear NN; pose proof He as (Ha&S&Hf); intros K0; apply (Se _ _ _ _ _ He) in K0; destruct K0 as [Ht H]; apply (Se _ _ _ _ _ He); split; [exact (tcv_exp _ _ _ _ _ _ Hr Hr' Ht)|].
  intros X u b x b' x' Hb Y y k k1 k' k1'.
  pose proof (Hf X u _ _ _ _ Hb Y y k k1 k' k1') as F; pose proof (H X u _ _ _ _ Hb Y y k k1 k' k1') as Q; cbv zeta in *; destruct F as (K1&K2&K3&K4), Q as (Q1&Q2&Q3&Q4).
  pose proof (escape _ _ (cod_a He X u) Hb) as Lb; pose proof (Tcv_sym _ _ _ (cod_f He X u b x k)) as T1; pose proof (Tcv_sym _ _ _ (cod_cv He X u _ _ _ _ Hb)) as T2.
  pose proof (trd_fn _ _ hid _ y _ _ (trd_conv _ _ _ _ _ (trd_app _ _ _ _ _ _ (cod_A He X u) (cod_B He X u) (trd_fn (pif (rstf w0 (ty a)) Bf) _ w _ u _ _ Hr) (tcv_l _ _ _ _ Lb)) T1)) as R1.
  pose proof (trd_fn _ _ hid _ y _ _ (trd_conv _ _ _ _ _ (trd_app _ _ _ _ _ _ (cod_A He X u) (cod_B He X u) (trd_fn (pif (rstf w0 (ty a)) Bf) _ w _ u _ _ Hr') (tcv_r _ _ _ _ Lb)) (Tcv_trans _ _ _ _ T2 T1))) as R2.
  pose proof (Tcv_trans _ _ _ _ (Eq_ty _ _ K1) (Tcv_sym _ _ _ (Eq_ty _ _ K3))) as T3; pose proof (trd_conv _ _ _ _ _ R1 T3) as R1'; pose proof (trd_conv _ _ _ _ _ R2 T3) as R2'.
  split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K1 R1 R2 Q1)|split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K2 R1 R2 Q2)|split;
    [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K3 R1' R2' Q3)|exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K4 R1' R2' Q4)]]].
- pose proof He as He0; destruct He as (Ha&S&Hf); pose proof (He0 : cP G Bf G0 w0 Va a K Vf f ≋[w, w'] cP G' Bf' G0' w0' Va' a' K' Vf' f') as Hp; assert (Q := cod_a Hp); intros [Ht (A&B&B'&C)].
  assert (P1 := fun X (u : X ⊑ D) => trd_fn (sgf (rstf w0 (ty a)) Bf) _ w _ u _ _ Hr); assert (P2 := fun X (u : X ⊑ D) => trd_fn (sgf (rstf w0 (ty a)) Bf) _ w _ u _ _ Hr').
  assert (R1 := fun X (u : X ⊑ D) => trd_fst _ _ _ _ _ (cod_A Hp X u) (cod_B Hp X u) (P1 X u)); assert (R2 := fun X (u : X ⊑ D) => trd_fst _ _ _ _ _ (cod_A Hp X u) (cod_B Hp X u) (P2 X u)).
  assert (A0 : forall X (u : X ⊑ D), E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') (tFst (Rh u t1)) (g1 v X u) (tFst (Rh u t1')) (g1 v' X u)) by (intros X u; exact (proj2 (proj2 (proj2 (A X u X hid))))).
  assert (M1 : forall X (u : X ⊑ D), E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') (tFst (Rh u t)) (g1 v X u) (tFst (Rh u t1')) (g1 v' X u)).
  { intros X u; exact (IHa _ _ a' _ _ _ _ _ _ _ _ _ (Q X u) (R1 X u) (trd_refl _ _ _ (trd_r _ _ _ _ (R2 X u))) (A0 X u)). }
  assert (M2 : forall X (u : X ⊑ D), E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') (tFst (Rh u t1)) (g1 v X u) (tFst (Rh u t')) (g1 v' X u)).
  { intros X u; exact (IHa _ _ a' _ _ _ _ _ _ _ _ _ (Q X u) (trd_refl _ _ _ (trd_r _ _ _ _ (R1 X u))) (R2 X u) (A0 X u)). }
  assert (Z : forall X (u : X ⊑ D) b, E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b (g1 v X u) (tFst (Rh u t')) (g1 v' X u) -> E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b (g1 v X u) (tFst (Rh u t1')) (g1 v' X u)).
  { intros X u b Hb; exact (e_trans _ _ _ (q_l _ _ (Q X u)) (Q X u) (e_trans _ _ _ (Q X u) (q_sym _ _ (Q X u)) Hb (e_sym _ _ (Q X u) (M2 X u))) (A0 X u)). }
  assert (Z' : forall X (u : X ⊑ D) b, E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') (tFst (Rh u t)) (g1 v X u) b (g1 v' X u) -> E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') (tFst (Rh u t1)) (g1 v X u) b (g1 v' X u)).
  { intros X u b Hb; exact (e_trans _ _ _ (q_l _ _ (Q X u)) (Q X u) (e_trans _ _ _ (Q X u) (q_sym _ _ (Q X u)) (A0 X u) (e_sym _ _ (Q X u) (M1 X u))) Hb). }
  assert (C1 : forall X (u : X ⊑ D), Tcv X ((Bf X (u ∘ w))[(tFst (Rh u t))..]) ((Bf X (u ∘ w))[(tFst (Rh u t1))..])) by (intros X u; exact (Tcv_trans _ _ _ _ (cod_cv Hp X u _ _ _ _ (M1 X u)) (Tcv_sym _ _ _ (cod_cv Hp X u _ _ _ _ (A0 X u))))).
  assert (C2 : forall X (u : X ⊑ D), Tcv X ((Bf X (u ∘ w))[(tFst (Rh u t'))..]) ((Bf X (u ∘ w))[(tFst (Rh u t1'))..])) by (intros X u; exact (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ (cod_cv Hp X u _ _ _ _ (M2 X u))) (cod_cv Hp X u _ _ _ _ (A0 X u)))).
  split; [exact (tcv_exp _ _ _ _ _ _ Hr Hr' Ht)|split; [|split; [|split]]].
  + intros X u Y y; pose proof (A X u Y y) as A1; cbv zeta in *; destruct A1 as (A1&A2&A3&A4); pose proof (fun x x' => IHa _ _ a' _ _ _ _ _ x _ _ x' (Q Y (y ∘ u)) (R1 Y (y ∘ u)) (R2 Y (y ∘ u))) as M.
    exact (conj (M _ _ A1) (conj (M _ _ A2) (conj (M _ _ A3) (M _ _ A4)))).
  + intros X u b Hb; exact (B X u b (Z X u b Hb)).
  + intros X u b Hb; exact (B' X u b (Z' X u b Hb)).
  + intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; pose proof (C X u b b' (Z X u b Hb) (Z' X u b' Hb') Y y k k1 k' k1' q q1 q' q1') as N.
    pose proof (G_E4 Bf w0 a K f (laws a) (fun D w b v k => laws (f D w b v k)) D w _ _ _ w0' Va' a' K' Vf' f' w' He0 _ _ _ _ (conj Ht (conj A (conj B (conj B' C)))) X u b b' (Z X u b Hb) (Z' X u b' Hb') Y y k k1 k' k1') as F; cbv zeta in *.
    destruct N as (N1&N2&N3&N4), F as (K1&K2&K3&K4).
    pose proof (cod_cv Hp X u _ _ _ _ (Z X u b Hb)) as E1; pose proof (cod_f Hp X u b _ k) as E2; pose proof (cod_cv Hp X u _ _ _ _ (A0 X u)) as E3.
    pose proof (Tcv_sym _ _ _ (Tcv_trans _ _ _ _ E2 E1)) as L1; pose proof (Tcv_trans _ _ _ _ (C2 X u) L1) as L2; pose proof (Tcv_trans _ _ _ _ (Tcv_trans _ _ _ _ (C1 X u) E3) L1) as L3.
    pose proof (trd_fn _ _ hid _ y _ _ (trd_conv _ _ _ _ _ (trd_snd _ _ _ _ _ (cod_A Hp X u) (cod_B Hp X u) (P1 X u) (C1 X u)) L3)) as T1.
    pose proof (trd_fn _ _ hid _ y _ _ (trd_conv _ _ _ _ _ (trd_snd _ _ _ _ _ (cod_A Hp X u) (cod_B Hp X u) (P2 X u) (C2 X u)) L2)) as T2; rewrite <- !SR in T1, T2.
    pose proof (Tcv_trans _ _ _ _ (Eq_ty _ _ K1) (Tcv_sym _ _ _ (Eq_ty _ _ K3))) as T3; pose proof (trd_conv _ _ _ _ _ T1 T3) as T1'; pose proof (trd_conv _ _ _ _ _ T2 T3) as T2'.
    split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K1 T1 T2 N1)|split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K2 T1 T2 N2)|split;
      [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K3 T1' T2' N3)|exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K4 T1' T2' N4)]]].
Qed.
(** ** Terms and values are related independently *)
Theorem mix2 {G V} (c : code G V) G' V' (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') t v t' v' : c ≈[w, w'] c' ->
  E (rl c _ _ c') D w w' t v t' v' -> E (rl c _ _ c) D w w t v t' v.
Proof. exact (l_mix2 (laws c)). Qed.
Theorem mix {G V} (c : code G V) G' V' (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') t v t' v' : c ≈[w, w'] c' ->
  E (rl c _ _ c') D w w' t v t v' -> E (rl c _ _ c) D w w t v t' v -> E (rl c _ _ c') D w w' t' v t' v'.
Proof. exact (l_mix (laws c)). Qed.
(* the relation of a propositional code does not depend on the values *)
Theorem E_pl {G V} (c : code G V) G' V' (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') t t' v v' v1 v1' : c ≈[w, w'] c' -> pl c D w ->
  E (rl c _ _ c') D w w' t v t' v' -> E (rl c _ _ c') D w w' t v1 t' v1'.
Proof.
intros He Hp H; pose proof (proj1 (proj1 (HT_T _ (l_ht (laws c)) _ _ _ _ _ _ He)) Hp) as Hp'; exact (pl_E _ _ _ _ _ _ _ _ _ Hp Hp' (E_Sl _ _ _ _ _ _ _ _ _ H) (E_Sr _ _ _ _ _ _ _ _ _ H)).
Qed.

(** ** A propositional code is equivalent to its relation *)
Lemma pl_cand {G V} (c : code G V) D (w : D ⊑ G) : c ≈[w, w] c -> pl c D w -> cand (rstf w (ty c)) (rst w (Sv c)).
Proof.
intros H P; assert (Q : forall X (u : X ⊑ D), c ≈[u ∘ w, u ∘ w] c) by (intros X u; exact (Eq_rst _ _ _ _ _ _ _ _ u H)).
pose (d := fun X (u : X ⊑ D) => dv c X (u ∘ w) (tmf tNat)).
assert (B : forall X (u : X ⊑ D) t t', Sv c X (u ∘ w) t t' <-> E (rl c _ _ c) X (u ∘ w) (u ∘ w) t (d X u) t' (d X u)).
{ intros X u t t'; pose proof (pl_rst _ _ _ _ u P) as P'; split; [intros K; exact (pl_E _ _ _ _ _ _ _ _ _ P' P' K K)|apply E_Sl]. }
constructor; intros X u; unfold rst; cbn [fm rstf].
- intros t t' K; apply B; apply B in K; exact (e_sym _ _ (Q X u) K).
- intros t t' t'' K K'; apply B; apply B in K; apply B in K'; exact (e_trans _ _ _ (Q X u) (Q X u) K K').
- intros Y y t t' K; exact (Sv_l _ _ _ _ _ _ y _ _ (Q X u) K).
- intros t t' N; exact (E_Sl _ _ _ _ _ _ _ _ _ (neu _ _ (Q X u) t t' (N0_ne _ _ _ _ N))).
- intros t t1 t' t1' R R' K; apply B; apply B in K; exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ (Q X u) R R' K).
- intros t t' K; apply B in K; exact (escape _ _ (Q X u) K).
Qed.
Theorem pl_cS {G V} (c : code G V) D (w : D ⊑ G) : c ≈[w, w] c -> pl c D w -> c ≈[w, w] cS G (ty c) (Sv c).
Proof.
intros H P; pose proof (pl_cand _ _ _ H P) as C; apply M_Eq.
split; [exact P|split; [exact I|split; [exact C|split; [exact C|split; [intros X u t t'; exact (iff_refl _)|exact (Eq_ty _ _ H)]]]]].
Qed.
End Codes.
End CodesG.
Arguments Eq {GT G V G' V'}. Arguments E {GT G V G' V'}. Arguments rl {GT} L {G V}. Arguments laws {GT} L {G V}. Arguments ty {GT L G V}. Arguments dv {GT} L {G V}. Arguments rv {GT} L {G V}. Arguments pl {GT L G V}. Arguments Sv {GT L G V}. Arguments Mq {GT L G V} c {G' V'}. Arguments srl {GT} L {G V}. Arguments h_refl {GT L G V c} _ {D w G1 V1 c1 w1}.
Arguments mkG {GT D VA KA VB}. Arguments g1 {GT D VA KA VB}. Arguments gR {GT D VA KA VB}. Arguments g2 {GT D VA KA VB}.
Arguments cS {GT}. Arguments cN {GT}. Arguments cT {GT}. Arguments cL {GT}. Arguments cP {GT}. Arguments cG {GT}.
Arguments mix {GT L G V} c {G' V'} c' {D w w' t v t' v'}. Arguments mix2 {GT L G V} c {G' V'} c' {D w w' t v t' v'}. Arguments E_pl {GT L G V} c {G' V'} c' {D w w' t t' v v'}.
Arguments l_eq {GT L G V c} _ {D w G1 V1 c1 w1 G2 V2 c2 w2}. Arguments l_eq2 {GT L G V c} _ {D w G1 V1 c1 w1 G2 V2 c2 w2} _ _ _.

(** * Two levels *)
(* the leaves are monomorphic: comparing two instances of them would compare the proofs of all the laws *)
Monomorphic Definition no_leaf {GT : GenTyping} : leaf.
Proof.
unshelve refine {| lf := Empty_set; LV := fun _ => unit; Ld := fun _ _ => tt; Lr := fun _ _ _ v => v; LE := fun D t _ t' _ => tcv D (tSort set) t t' |}; try reflexivity.
- intros D t _ t' _; apply tcv_sym.
- intros D t _ t' _ t'' _; apply tcv_trans.
- intros D X u t _ t' _; exact (tcv_Rh _ _ u (tSort set) t t').
- auto.
- intros D τ τ' N; refine (N0_esc _ _ (tSort set) _ _ (Tcv_sort _ _ (cwf D)) _ N); constructor; constructor.
- intros D t v t' v2 _ H; exact (tcv_refl _ _ _ _ (tcv_sym _ _ _ _ H)).
- auto.
- intros D t t1 _ t' t1' _; apply tcv_exp.
Defined.
Notation scode := (code no_leaf).
Section Lv.
Context {GT : GenTyping}.
(* restriction of a small code *)
Definition rc {L D G} (u : D ⊑ G) {V} (c : code L G V) : code L D (fun X y => V X (y ∘ u)) := match c in code _ G V return forall u : D ⊑ G, code L D (fun X y => V X (y ∘ u)) with
| cS _ _ A P => fun u => cS L D (rstf u A) (rst u P) | cN _ _ => fun _ => cN L D | cT _ _ so => fun _ => cT L D so | cL _ _ l => fun _ => cL L D l
| cP _ _ Bf G0 w0 Va a K Vf f => fun u => cP L D (rstb u Bf) G0 (u ∘ w0) Va a K Vf f
| cG _ _ Bf G0 w0 Va a K Vf f => fun u => cG L D (rstb u Bf) G0 (u ∘ w0) Va a K Vf f end u.
Lemma ty_rc L D G (u : D ⊑ G) V (c : code L G V) X (y : X ⊑ D) : ty (rc u c) X y = ty c X (y ∘ u).
Proof. destruct c; reflexivity. Qed.
Lemma Eq_rc L G V (c : code L G V) G' V' (c' : code L G' V') D (w : D ⊑ G) X (y : X ⊑ D) X' (z : X ⊑ X') (z' : X' ⊑ G') : 
  Eq (rl L c _ _ c') X (y ∘ w) (z ∘ z') -> Eq (rl L (rc w c) _ _ (rc z' c')) X y z.
Proof. destruct c, c'; intros H; exact H. Qed.
Lemma Eq_rcr L G V (c : code L G V) G' V' (c' : code L G' V') X (y : X ⊑ G) X' (z : X ⊑ X') (z' : X' ⊑ G') : 
  Eq (rl L c _ _ c') X y (z ∘ z') -> Eq (rl L c _ _ (rc z' c')) X y z.
Proof. destruct c, c'; intros H; exact H. Qed.
Lemma Eq_rcl L G V (c : code L G V) G' V' (c' : code L G' V') D (w : D ⊑ G) X (y : X ⊑ D) (z : X ⊑ G') : 
  Eq (rl L c _ _ c') X (y ∘ w) z -> Eq (rl L (rc w c) _ _ c') X y z.
Proof. destruct c, c'; intros H; exact H. Qed.
Lemma Eq_sym L G V (c : code L G V) G' V' (c' : code L G' V') D w w' : Eq (rl L c _ _ c') D w w' -> Eq (rl L c' _ _ c) D w' w.
Proof. intros H; exact (l_eq (laws L c) H (h_refl (laws L c) H)). Qed.

(* the values of U: small codes *)
Record Uval (D : con) := mkU { Uv : forall X, X ⊑ D -> Type; Uc : scode D Uv }.
End Lv.
Arguments mkU {GT D Uv}. Arguments Uv {GT D}. Arguments Uc {GT D}.
(* an element of U is convertible to the type of its code *)
Monomorphic Definition U_leaf {GT : GenTyping} : leaf.
Proof.
unshelve refine {| lf := unit; LV := Uval; Ld := fun D τ => mkU (cS no_leaf D τ (N0 τ));
  Lr := fun D X u v => mkU (rc u (Uc v));
  LE := fun D t S t' S' => tcv D (tSort set) t t' /\ Eq (rl no_leaf (Uc S) _ _ (Uc S')) D hid hid /\ Tcv D t (ty (Uc S) D hid) /\ Tcv D t' (ty (Uc S') D hid) |}.
- intros D [V c]; destruct c; reflexivity.
- intros D X Y u y [V c]; destruct c; reflexivity.
- intros D t S t' S' (H&K&T&T'); split; [now apply tcv_sym|split; [now apply Eq_sym|split; [exact T'|exact T]]].
- intros D t S t' S' t'' S'' (H&K&T&T') (H1&K1&T1&T1'); split; [exact (tcv_trans _ _ _ _ _ H H1)|split; [|split; [exact T|exact T1']]].
  exact (l_eq (laws _ (Uc S')) (Eq_sym _ _ _ _ _ _ _ _ _ _ K) K1).
- intros D X u t [V c] t' [V' c'] (H&K&T&T'); split; [exact (tcv_Rh _ _ u _ _ _ H)|]; cbn in *.
  split; [apply (Eq_rc _ _ _ _ _ _ _ _ u _ hid _ hid u); exact (Eq_rst _ _ _ _ _ _ _ _ _ u K)|].
  split; rewrite ty_rc; [rewrite <- (fn (ty c) D hid X u : _ = ty c X (hid ∘ u))|rewrite <- (fn (ty c') D hid X u : _ = ty c' X (hid ∘ u))]; now apply Tcv_Rh.
- reflexivity.
- intros D t S t' S' H; exact (proj1 H).
- intros D τ τ' H; assert (P : forall σ σ' : fam D, N0r D (tSort set) (σ D hid) (σ' D hid) -> cand σ (N0 σ) /\ Tcv D (σ D hid) (σ D hid)).
  { intros σ σ' N; destruct (N0_pos _ _ _ _ N) as (P&HP&EP); split; [exact (N0_cand _ σ P HP EP)|exact (Tcv_l _ _ _ EP)]. }
  assert (T : tcv D (tSort set) (τ D hid) (τ' D hid)) by (refine (N0_esc _ _ (tSort set) _ _ (Tcv_sort _ _ (cwf D)) _ H); constructor; constructor).
  destruct (P _ _ H) as [C1 T1], (P _ _ (N0_sym _ _ _ _ H)) as [C2 T2]; pose proof (Tcv_tm _ _ _ _ T) as T0.
  split; [exact T|split; [split; [exact (cand_rst _ _ hid _ _ C1)|split; [exact (cand_rst _ _ hid _ _ C2)|split; [exact (N0_eqr _ _ _ T0)|exact T0]]]|split; [exact T1|exact T2]]].
- intros D t S t' S2 (_&K&T&T2) (H&_&_&T'); split; [exact (tcv_refl _ _ _ _ (tcv_sym _ _ _ _ H))|split; [exact K|split; [exact T'|exact (Tcv_trans _ _ _ _ T' (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ T) T2))]]].
- intros D t S t' S' (H&K&T&T'); split; [exact H|split; [exact (h_refl (laws _ (Uc S)) K)|split; [exact T|exact (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ (Tcv_tm _ _ _ _ H)) T)]]].
- intros D t t1 S t' t1' S' Hr Hr' (H&K&T&T'); split; [exact (tcv_exp _ _ _ _ _ _ Hr Hr' H)|split; [exact K|]].
  split; [exact (Tcv_trans _ _ _ _ (Tcv_tm _ _ _ _ (trd_cv _ _ _ _ Hr (tcv_refl _ _ _ _ H))) T)|exact (Tcv_trans _ _ _ _ (Tcv_tm _ _ _ _ (trd_cv _ _ _ _ Hr' (tcv_refl _ _ _ _ (tcv_sym _ _ _ _ H)))) T')].
Defined.
Notation bcode := (code U_leaf).
Section El.
Context {GT : GenTyping}.

(* decoding: a small code is a code, with the same values *)
Fixpoint El {G V} (c : scode G V) : bcode G V := match c with
| cS _ G A P => cS _ G A P | cN _ G => cN _ G | cT _ G so => cT _ G so | cL _ G l => match l with end
| cP _ G Bf G0 w0 Va a K Vf f => cP _ G Bf G0 w0 Va (El a) K Vf (fun D w b v k => El (f D w b v k))
| cG _ G Bf G0 w0 Va a K Vf f => cG _ G Bf G0 w0 Va (El a) K Vf (fun D w b v k => El (f D w b v k)) end.
Lemma rv_El G V (c : scode G V) D w X u v : rv U_leaf (El c) D w X u v = rv no_leaf c D w X u v.
Proof. destruct c as [| | |? []| |]; reflexivity. Qed.
Lemma rv_El_eq G V (c : scode G V) : rv U_leaf (El c) = rv no_leaf c.
Proof. destruct c as [| | |? []| |]; reflexivity. Qed.
Lemma ty_El G V (c : scode G V) : ty (El c) = ty c.
Proof. induction c as [| | |? []|G Bf G0 w0 Va a IHa|G Bf G0 w0 Va a IHa]; try reflexivity; cbn [El ty]; now rewrite IHa. Qed.
Lemma pl_El G V (c : scode G V) : forall D w, pl (El c) D w <-> pl c D w.
Proof.
induction c as [G A P|G|G so|G []|G Bf G0 w0 Va a IHa K Vf f IHf|G Bf G0 w0 Va a IHa K Vf f IHf]; intros D w; try exact (iff_refl _).
split; intros H X u b v k; apply IHf; exact (H X u b v k).
Qed.
Lemma Sv_El G V (c : scode G V) : forall D w t t', Sv (El c) D w t t' <-> Sv c D w t t'.
Proof.
induction c as [G A P|G|G so|G []|G Bf G0 w0 Va a IHa K Vf f IHf|G Bf G0 w0 Va a IHa K Vf f IHf]; intros D w t t'; try exact (iff_refl _).
cbn [El Sv]; rewrite ty_El; split; intros [Ht H]; (split; [exact Ht|]); intros X u b v b' v' Hb k; apply IHf; exact (H X u b v b' v' Hb k).
Qed.
Lemma Mq_El G V (c : scode G V) G' V' (c' : scode G' V') D w w' : Mq (El c) (El c') D w w' <-> Mq c c' D w w'.
Proof.
unfold Mq; rewrite !ty_El.
assert (Q : eqr (rst w (Sv (El c))) (rst w (Sv c))) by (intros X u t t'; apply Sv_El).
assert (Q' : eqr (rst w' (Sv (El c'))) (rst w' (Sv c'))) by (intros X u t t'; apply Sv_El).
split; intros (H1&H2&H3&H4&H5&H6); (split; [now apply pl_El|split; [now apply pl_El|]]).
- split; [exact (cand_eqr _ _ _ _ Q H3)|split; [exact (cand_eqr _ _ _ _ Q' H4)|split; [exact (eqr_trans _ _ _ _ (eqr_sym _ _ _ Q) (eqr_trans _ _ _ _ H5 Q'))|exact H6]]].
- split; [exact (cand_eqr _ _ _ _ (eqr_sym _ _ _ Q) H3)|split; [exact (cand_eqr _ _ _ _ (eqr_sym _ _ _ Q') H4)|split; [exact (eqr_trans _ _ _ _ Q (eqr_trans _ _ _ _ H5 (eqr_sym _ _ _ Q')))|exact H6]]].
Qed.
Theorem El_iff G V (c : scode G V) : forall G' V' (c' : scode G' V') D w w',
  (Eq (rl _ (El c) _ _ (El c')) D w w' <-> Eq (rl _ c _ _ c') D w w') /\
  (forall t v t' v', E (rl _ (El c) _ _ (El c')) D w w' t v t' v' <-> E (rl _ c _ _ c') D w w' t v t' v').
Proof.
induction c as [G A P|G|G so|G []|G Bf G0 w0 Va a IHa K Vf f IHf|G Bf G0 w0 Va a IHa K Vf f IHf]; intros G' V' c' D w w'; destruct c' as [G' A' P'|G'|G' so'|G' []|G' Bf' G0' w0' Va' a' K' Vf' f'|G' Bf' G0' w0' Va' a' K' Vf' f']; try (split; intros; reflexivity);
  try (match goal with
    | |- (Eq (rl _ (El (cS _ ?A ?T ?P)) _ _ (El (cP _ ?B ?Bf ?C ?w0 ?V ?a ?K ?Vf ?f))) _ _ _ <-> _) /\ _ => pose proof (Mq_El _ _ (cS no_leaf A T P) _ _ (cP no_leaf B Bf C w0 V a K Vf f) D w w') as Z; pose proof (Sv_El _ _ (cP no_leaf B Bf C w0 V a K Vf f) D w') as Z'
    | |- (Eq (rl _ (El (cP _ ?B ?Bf ?C ?w0 ?V ?a ?K ?Vf ?f)) _ _ (El (cS _ ?A ?T ?P))) _ _ _ <-> _) /\ _ => pose proof (Mq_El _ _ (cP no_leaf B Bf C w0 V a K Vf f) _ _ (cS no_leaf A T P) D w w') as Z; pose proof (Sv_El _ _ (cP no_leaf B Bf C w0 V a K Vf f) D w) as Z' end;
    split; [exact Z|intros t v t' v'; specialize (Z' t t'); split; intros [Z1 Z2]; (split; [first [exact Z1|apply Z'; exact Z1]|first [exact Z2|apply Z'; exact Z2]])]);
  assert (HE : forall X (u : X ⊑ G0) (u' : X ⊑ G0') b v b' v', E (rl _ (El a) _ _ (El a')) X u u' b v b' v' <-> E (rl _ a _ _ a') X u u' b v b' v') by (intros; apply (IHa _ _ a' X));
  assert (HS : Ks (rl _ (El a) _ _ (El a')) K K' D (w ∘ w0) (w' ∘ w0') <-> Ks (rl _ a _ _ a') K K' D (w ∘ w0) (w' ∘ w0'))
  by (split; intros [S1 S2]; (split; intros X u b v b1 v1; [rewrite S1|rewrite S2]; split; intros (b'&v'&M&M1); eexists _, _; (split; apply HE; [exact M|exact M1])));
  assert (HB : forall G Bf G0 (w0 : G ⊑ G0) Va (a : scode G0 Va) K Vf (f : forall D w b v (k : K D w b v b v), scode D (Vf D w b v k)) (w : D ⊑ G),
    coB _ Bf w0 (El a) K (fun D w b v k => El (f D w b v k)) D w <-> coB _ Bf w0 a K f D w)
  by (intros; unfold coB; rewrite ty_El; split; intros [L1 L2]; (split; [exact L1|]); intros X u b v k; specialize (L2 X u b v k); rewrite ty_El in *; exact L2);
  (split; [|intros t g t' g']); cbn [El rl Eq E]; rewrite (rv_El_eq _ _ a), (rv_El_eq _ _ a'), ?(ty_El _ _ a), ?(ty_El _ _ a').
- split; (intros [H|(Ha&S&H)]; [left; apply (Mq_El _ _ (cP no_leaf G Bf G0 w0 Va a K Vf f) _ _ (cP no_leaf G' Bf' G0' w0' Va' a' K' Vf' f')); exact H|right]); (split; [now apply IHa|split; [split; [apply HS, (proj1 S)|split; [exact (proj1 (proj2 S))|split; apply HB, (proj2 (proj2 S))]]|]]); intros X u b v b' v' Hb Y y k k1 k' k1'; apply HE in Hb;
    destruct (H X u b v b' v' Hb Y y k k1 k' k1') as (H1&H2&H3&H4); cbv zeta; (split; [now apply IHf|split; [now apply IHf|split; [now apply IHf|now apply IHf]]]).
- pose proof (Sv_El _ _ (cP no_leaf G Bf G0 w0 Va a K Vf f) D w t t') as Z1; pose proof (Sv_El _ _ (cP no_leaf G' Bf' G0' w0' Va' a' K' Vf' f') D w' t t') as Z2.
  pose proof (pl_El _ _ (cP no_leaf G Bf G0 w0 Va a K Vf f) D w) as Z3; pose proof (pl_El _ _ (cP no_leaf G' Bf' G0' w0' Va' a' K' Vf' f') D w') as Z4.
  split; (intros (K1&K2&[[K3 K4]|H]); (split; [apply Z1; exact K1|split; [apply Z2; exact K2|]]); [left; split; [apply Z3; exact K3|apply Z4; exact K4]|right]); intros X u b v b' v' Hb Y y k k1 k' k1'; apply HE in Hb;
    destruct (H X u b v b' v' Hb Y y k k1 k' k1') as (H1&H2&H3&H4); cbv zeta in *; rewrite ?rv_El in *; (split; [now apply IHf|split; [now apply IHf|split; [now apply IHf|now apply IHf]]]).
- split; intros (Ha&S&H); (split; [now apply IHa|split; [split; [apply HS, (proj1 S)|split; [exact (proj1 (proj2 S))|split; apply HB, (proj2 (proj2 S))]]|]]); intros X u b v b' v' Hb Y y k k1 k' k1'; apply HE in Hb;
    destruct (H X u b v b' v' Hb Y y k k1 k' k1') as (H1&H2&H3&H4); cbv zeta; (split; [now apply IHf|split; [now apply IHf|split; [now apply IHf|now apply IHf]]]).
- split; intros [Ht (A&B&B'&C)]; (split; [exact Ht|split; [|split; [|split]]]);
    [intros X u Y y; destruct (A X u Y y) as (A1&A2&A3&A4); cbv zeta; split; [now apply HE|split; [now apply HE|split; now apply HE]]
    |intros X u b Hb; apply B, HE, Hb|intros X u b Hb; apply B', HE, Hb
    |intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; apply HE in Hb, Hb'; destruct (C X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1') as (H1&H2&H3&H4); cbv zeta in *; rewrite ?rv_El in *;
      (split; [now apply IHf|split; [now apply IHf|split; [now apply IHf|now apply IHf]]])
    |intros X u Y y; destruct (A X u Y y) as (A1&A2&A3&A4); cbv zeta; split; [now apply HE|split; [now apply HE|split; now apply HE]]
    |intros X u b Hb; apply B, HE, Hb|intros X u b Hb; apply B', HE, Hb
    |intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; apply HE in Hb, Hb'; destruct (C X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1') as (H1&H2&H3&H4); cbv zeta in *; rewrite ?rv_El in *;
      (split; [now apply IHf|split; [now apply IHf|split; [now apply IHf|now apply IHf]]])].
Qed.

End El.
(** * PROP : U, and types whose codomain has no fixed kind *)
Notation ok L c := (Eq (rl L c _ _ c) _ hid hid).
Section Ex.
Context {GT : GenTyping}.
(* PROP is an element of U *)
Lemma PROP_U (G : con) : LE U_leaf G (tSort prop) (mkU (cT no_leaf G prop)) (tSort prop) (mkU (cT no_leaf G prop)).
Proof. pose proof (Tcv_sort _ prop (cwf G)) as T; split; [exact (tcv_prop _ (cwf G))|split; [reflexivity|exact (conj T T)]]. Qed.
(* the relation on the arguments of a product, and their validity *)
Definition vE {L G V} (a : code L G V) D (w : D ⊑ G) b v b' v' : Prop := E (rl L a _ _ a) D w w b v b' v'.
Definition vK {L G V} (a : code L G V) D (w : D ⊑ G) b v : Prop := vE a D w b v b v.
Lemma Ks_v {L G V} (a : code L G V) {G' V'} (a' : code L G' V') D (w : D ⊑ G) (w' : D ⊑ G') : Eq (rl L a _ _ a') D w w' -> Ks (rl L a _ _ a') (vE a) (vE a') D w w'.
Proof. intros H; exact (Ks_of L a (laws L a) (q_l L _ _ H) H (fun X u b v b' v' => iff_refl _) (fun X u b v b' v' => iff_refl _)). Qed.
(* Pi (X : U), X: the value of an element at X := PROP is a candidate *)
Lemma var0_U (D : con) : Tcv (ct D ,, tSort set @ set) (tRel 0) (tRel 0).
Proof. pose proof (Tcv_sort _ set (cwf D)) as H; apply (Tcv_tm _ _ _ set), ncv_tcv; [constructor; constructor|exact (ncv_var0 _ _ H)]. Qed.
Definition PiUX G : bcode G _ := cP U_leaf G (bdf (tRel 0)) G hid _ (cL U_leaf G tt) (vE (cL U_leaf G tt)) (fun D w b (S : Uval D) _ X u => Uv S X u) (fun D w b (S : Uval D) _ => El (Uc S)).
Lemma PiUX_S G : Eq (srl U_leaf (PiUX G) _ _ (PiUX G)) G hid hid.
Proof.
assert (T := fun D : con => conj (Tcv_prod _ _ _ _ _ (Tcv_sort _ set (cwf D)) (var0_U D) (var0_U D)) (Tcv_sig _ _ _ _ _ (Tcv_sort _ set (cwf D)) (var0_U D) (var0_U D))).
assert (B : coB _ (bdf (tRel 0)) hid (cL U_leaf G tt) (vE (cL U_leaf G tt)) (fun D w b (S : Uval D) _ => El (Uc S)) G hid).
{ split; [intros X u; exact (var0_U X)|]; intros X u b v (_&_&K&_); rewrite ty_El; exact (Tcv_sym _ _ _ K). }
split; [exact I|split; [split; [apply Ks_v; exact I|exact (conj (T G) (conj B B))]|]]; intros X u b [V c] b' [V' c'] (_&K&_) Y y _ _ _ _; cbn in K; cbv zeta; cbn [rv U_leaf Lr Uc].
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y K) as K'.
split; [exact (proj2 (proj1 (El_iff _ _ _ _ _ _ _ _ _)) K')|split; [apply El_iff, (Eq_rcr _ _ _ _ _ _ _ _ y _ hid y); exact K'|split; [apply El_iff, (Eq_rcl _ _ _ _ _ _ _ _ y _ hid y); exact K'|apply El_iff, (Eq_rc _ _ _ _ _ _ _ _ y _ hid _ hid y); exact K']]].
Qed.
Lemma PiUX_ok G : ok U_leaf (PiUX G). Proof. right; exact (PiUX_S G). Qed.
Check (fun G (g : (fun D (w : D ⊑ G) => forall X (u : X ⊑ D) (b : term) (S : Uval X), vE (cL U_leaf G tt) X (u ∘ w) b S b S -> Uv S X hid) G hid) =>
  g G hid (tSort prop) (mkU (cT no_leaf G prop)) (PROP_U G) : rel G).
(* impredicativity: Pi (X : PROP), X is a small type without values, i.e. a proposition *)
Definition PiPX G : scode G _ := cP no_leaf G (bdf (tRel 0)) G hid _ (cT no_leaf G prop) (vE (cT no_leaf G prop)) _ (fun D w b (C : rel D) _ => cS no_leaf D (tmf b) C).
Lemma PiPX_pl G : pl (PiPX G) G hid. Proof. intros X u b v k; exact I. Qed.
(* reducible elements are typed, at large codes whose codomain has no fixed kind *)
Lemma PiUX_esc G t g : E (rl U_leaf (PiUX G) _ _ (PiUX G)) G hid hid t g t g -> tcv G (tProd (tSort set) (tRel 0)) t t.
Proof. exact (escape U_leaf (PiUX G) (PiUX G) (PiUX_ok G)). Qed.
(** ** Cumulativity: the two codes of a product of propositions *)
(* the code of a product whose codomain is a family of propositions, seen in U, is equivalent to the collapsed one, seen in PROP *)
Theorem cum_pi {L G} (Bf : bfam G) {G0} (w0 : G ⊑ G0) {Va} (a : code L G0 Va) K Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : K D w b v b v), code L D (Vf D w b v k)) :
  ok L (cP L G Bf G0 w0 Va a K Vf f) -> (forall D (w : D ⊑ G) b v k, pl (f D (w ∘ w0) b v k) D hid) ->
  Eq (rl L (cP L G Bf G0 w0 Va a K Vf f) _ _ (cS L G (ty (cP L G Bf G0 w0 Va a K Vf f)) (Sv (cP L G Bf G0 w0 Va a K Vf f)))) G hid hid.
Proof. intros H P; exact (pl_cS L _ _ _ H (fun X u b v k => P X u b v k)). Qed.
(* the domains of two products of propositions are unrelated, as soon as their relations agree and as the types are convertible *)
Lemma cum_dom {L G V} (c : code L G V) {V'} (c' : code L G V') : ok L c -> ok L c' -> pl c G hid -> pl c' G hid -> eqr (rst hid (Sv c)) (rst hid (Sv c')) -> Tcv G (ty c G hid) (ty c' G hid) ->
  Eq (rl L c _ _ c') G hid hid.
Proof. intros H H' P P' Q T; exact (M_Eq L _ _ _ _ _ (conj P (conj P' (conj (pl_cand L _ _ _ H P) (conj (pl_cand L _ _ _ H' P') (conj Q T)))))). Qed.
End Ex.
Print Assumptions neutral. Print Assumptions E_exp. Print Assumptions PiUX_ok.
Print Assumptions laws. Print Assumptions El_iff. Print Assumptions PROP_U. Print Assumptions PiUX_esc.
Print Assumptions pl_cS. Print Assumptions cum_pi. Print Assumptions cum_dom.
