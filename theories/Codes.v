(* Dependent codes for semantic types, their values, and the canonical relation between the values of two codes. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
Import Pred (cv, cv_sym, cv_trans, cv_ren).
Set Universe Polymorphism.
Set Primitive Projections.

(** * Weakenings with a definitional composition *)
Inductive Sq (A : Prop) : SProp := sq : A -> Sq A.
Inductive sF : SProp :=.
Record hom (D G : context) := mkH {
  act : forall X, X ≤ D -> X ≤ G;
  anat : forall X Y (p : X ≤ D) (q : Y ≤ X), Sq (act Y (Pred.comp q p) = Pred.comp q (act X p)) }.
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
Definition of_wk {D G} (w : D ≤ G) : D ⊑ G := mkH (fun X p => Pred.comp p w) (fun X Y p q => sq _ (eq_sym (Pred.assoc _ _ _ _ q p w))).
Lemma wk_dec D G (u v : D ≤ G) : {u = v} + {u <> v}.
Proof.
assert (dec : forall x y : weakening, {x = y} + {x <> y}) by decide equality.
destruct (dec u v) as [e|e]; [left; now apply wk_well_wk_wk_eq|right; intros ->; now apply e].
Defined.
Definition Rh {D G} (w : D ⊑ G) (t : term) : term := Pred.R (act w D wk_id) t.
Lemma act_nat D G (w : D ⊑ G) X (p : X ≤ D) : act w X p = Pred.comp p (act w D wk_id).
Proof.
destruct (wk_dec _ _ (act w X p) (Pred.comp p (act w D wk_id))) as [e|e]; [exact e|].
assert (Q : sF); [|destruct Q].
destruct (anat w D X wk_id p) as [H]; exfalso; apply e; now rewrite Pred.idr in H.
Qed.
Lemma Rh_comp X D G (u : X ⊑ D) (w : D ⊑ G) t : Rh u (Rh w t) = Rh (u ∘ w) t.
Proof. unfold Rh; rewrite Pred.R_comp; cbn; now rewrite (act_nat _ _ w _ (act u X wk_id)). Qed.
Lemma Rh_id G t : Rh (@hid G) t = t. Proof. apply Pred.R_id. Qed.
Lemma cv_Rh D G (w : D ⊑ G) t u : cv t u -> cv (Rh w t) (Rh w u). Proof. apply cv_ren. Qed.
Lemma whne_Rh D G (w : D ⊑ G) t : whne t -> whne (Rh w t). Proof. apply Pred.R_whne. Qed.

(** * Candidates *)
Definition rel (G : context) := forall D, D ⊑ G -> term -> term -> Prop.
Definition rst {D G} (w : D ⊑ G) (P : rel G) : rel D := fun X u => P X (u ∘ w).
Definition eqr {G} (P Q : rel G) := forall D (w : D ⊑ G) t t', P D w t t' <-> Q D w t t'.
Record cand {G} (P : rel G) : Prop := {
  c_sym : forall D (w : D ⊑ G) t t', P D w t t' -> P D w t' t;
  c_trans : forall D (w : D ⊑ G) t t' t'', P D w t t' -> P D w t' t'' -> P D w t t'';
  c_mono : forall D (w : D ⊑ G) X (u : X ⊑ D) t t', P D w t t' -> P X (u ∘ w) (Rh u t) (Rh u t');
  c_ne : forall D (w : D ⊑ G) t t', whne t -> whne t' -> cv t t' -> P D w t t';
  c_exp : forall D (w : D ⊑ G) t t1 t' t1', [t ⤳* t1] -> [t' ⤳* t1'] -> P D w t1 t1' -> P D w t t';
  c_esc : forall D (w : D ⊑ G) t t', P D w t t' -> cv t t' }.
Lemma cand_rst D G (w : D ⊑ G) P : cand P -> cand (rst w P).
Proof.
intros C; constructor; unfold rst.
- intros X x t t'; apply (c_sym _ C).
- intros X x t t' t''; apply (c_trans _ C).
- intros X x Y u t t' H; exact (c_mono _ C _ (x ∘ w) _ u _ _ H).
- intros X x t t'; apply (c_ne _ C).
- intros X x t t1 t' t1'; apply (c_exp _ C).
- intros X x t t'; apply (c_esc _ C).
Qed.
Lemma eqr_sym G (P Q : rel G) : eqr P Q -> eqr Q P. Proof. intros H D w t t'; split; apply H. Qed.
Lemma eqr_trans G (P Q S : rel G) : eqr P Q -> eqr Q S -> eqr P S.
Proof. intros H H' D w t t'; split; intros K; [apply H', H, K|apply H, H', K]. Qed.
Lemma eqr_rst D G (w : D ⊑ G) (P Q : rel G) : eqr P Q -> eqr (rst w P) (rst w Q). Proof. intros H X u; apply H. Qed.
Definition N0 {G} : rel G := fun _ _ t t' => Pred.N0r t t'.

Lemma N0_cand G : cand (@N0 G).
Proof.
constructor; unfold N0; intros D w; [apply Pred.N0_sym|apply Pred.N0_trans|intros X u t t'; apply Pred.N0_ren|apply Pred.N0_whne|apply Pred.N0_exp|apply Pred.N0_esc].
Qed.
(** * Numerals carry a value, on which families of codes can be computed *)
Inductive num := vZ | vS (n : num) | vN.
Fixpoint nrel (v : num) (t t' : term) : Prop := match v with
| vZ => inhabited ([t ⤳* tZero]) /\ inhabited ([t' ⤳* tZero])
| vS v => exists m m', inhabited ([t ⤳* tSucc m]) /\ inhabited ([t' ⤳* tSucc m']) /\ nrel v m m'
| vN => Pred.N0r t t' end.
Lemma nrel_sym v : forall t t', nrel v t t' -> nrel v t' t.
Proof.
induction v as [|v IH|]; cbn; intros t t'; [intros [H H']; now split|intros (m&m'&H&H'&K); exists m', m; auto|apply Pred.N0_sym].
Qed.
Lemma nrel_trans v : forall t t' t'', nrel v t t' -> nrel v t' t'' -> nrel v t t''.
Proof.
induction v as [|v IH|]; cbn; intros t t' t''; [intros [H _] [_ H']; now split| |apply Pred.N0_trans].
intros (m&m'&H&[H']&K) (n&n'&[L]&L'&M); exists m, n'; split; [exact H|split; [exact L'|]].
pose proof (Pred.wh_det _ _ _ H' L ltac:(constructor) ltac:(constructor)) as e; injection e; intros; subst; now apply (IH _ n).
Qed.
Lemma nrel_exp v t t1 t' t1' : [t ⤳* t1] -> [t' ⤳* t1'] -> nrel v t1 t1' -> nrel v t t'.
Proof.
intros H H'; destruct v; cbn; [intros [[K] [K']]|intros (m&m'&[K]&[K']&L); exists m, m'|now apply Pred.N0_exp].
- split; constructor; now etransitivity.
- split; [constructor; now etransitivity|split; [constructor; now etransitivity|exact L]].
Qed.
Lemma nrel_esc v : forall t t', nrel v t t' -> cv t t'.
Proof.
intros t t' H; apply Pred.natr_esc; revert t t' H; induction v as [|v IH|]; cbn; intros t t';
  [intros [[H] [H']]; now apply Pred.nZ|intros (m&m'&[H]&[H']&K); eapply Pred.nS; eauto|apply Pred.nNe].
Qed.
Lemma Rh_red D G (w : D ⊑ G) t u : [t ⤳* u] -> [Rh w t ⤳* Rh w u]. Proof. apply Pred.R_red. Qed.
Lemma nrel_mono v D G (w : D ⊑ G) : forall t t', nrel v t t' -> nrel v (Rh w t) (Rh w t').
Proof.
induction v as [|v IH|]; cbn; intros t t'; [|intros (m&m'&[H]&[H']&K); exists (Rh w m), (Rh w m')|apply Pred.N0_ren].
- intros [[H] [H']]; split; constructor; now apply (Rh_red _ _ w _ tZero).
- split; [constructor; now apply (Rh_red _ _ w _ (tSucc m))|split; [constructor; now apply (Rh_red _ _ w _ (tSucc m'))|now apply IH]].
Qed.

(** * Codes, over an abstract leaf (none for small codes, [U] for the large ones) *)
Record leaf := {
  lf : Type;                                             (* is there a leaf? *)
  LV : context -> Type;                                  (* its values *)
  Ld : forall D, LV D;
  Lr : forall D X, X ⊑ D -> LV D -> LV X;
  Lr_id : forall D v, Lr D D hid v = v;
  Lr_comp : forall D X Y (u : X ⊑ D) (y : Y ⊑ X) v, Lr X Y y (Lr D X u v) = Lr D Y (y ∘ u) v;
  LE : forall D, term -> LV D -> term -> LV D -> Prop;
  L_sym : forall D t v t' v', LE D t v t' v' -> LE D t' v' t v;
  L_trans : forall D t v t' v' t'' v'', LE D t v t' v' -> LE D t' v' t'' v'' -> LE D t v t'' v'';
  L_mono : forall D X (u : X ⊑ D) t v t' v', LE D t v t' v' -> LE X (Rh u t) (Lr D X u v) (Rh u t') (Lr D X u v');
  Lr_d : forall D X (u : X ⊑ D), Lr D X u (Ld D) = Ld X;
  L_esc : forall D t v t' v', LE D t v t' v' -> cv t t';
  L_ne : forall D t t', Pred.N0r t t' -> LE D t (Ld D) t' (Ld D);
  L_mix : forall D t v t' v2, LE D t v t v2 -> LE D t v t' v -> LE D t' v t' v2;
  L_mix2 : forall D t v t' v', LE D t v t' v' -> LE D t v t' v;
  L_exp : forall D t t1 v t' t1' v', [t ⤳* t1] -> [t' ⤳* t1'] -> LE D t1 v t1' v' -> LE D t v t' v' }.

Section Codes.
Context (L : leaf).
(* small induction-recursion: a code is indexed by its presheaf of values *)
#[universes(cumulative)] Inductive code : forall G, (forall D, D ⊑ G -> Type) -> Type :=
| cS G (P : rel G) : code G (fun _ _ => unit)
| cN G : code G (fun _ _ => num)
| cT G (so : sort) : code G (fun D _ => rel D)
| cL G (l : lf L) : code G (fun D _ => LV L D)
| cP G G0 (w0 : G ⊑ G0) (so : sort) (Va : forall D, D ⊑ G0 -> Type) (a : code G0 Va)
    (Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) X, X ⊑ D -> Type) (f : forall D w b v, code D (Vf D w b v)) :
    code G (fun D w => forall X (u : X ⊑ D) b (v : Va X (u ∘ w ∘ w0)), Vf X (u ∘ w ∘ w0) b v X hid).

Fixpoint dv {G V} (c : code G V) : forall D (w : D ⊑ G), V D w := match c with
| cS _ _ => fun _ _ => tt | cN _ => fun _ _ => vN | cT _ _ => fun D _ => @N0 D | cL _ _ => fun D _ => Ld L D
| cP _ _ w0 _ _ _ _ f => fun D w X u b v => dv (f X _ b v) X hid end.
Definition rv {G V} (c : code G V) : forall D (w : D ⊑ G) X (u : X ⊑ D), V D w -> V X (u ∘ w) := match c with
| cS _ _ => fun _ _ _ _ v => v | cN _ => fun _ _ _ _ v => v | cT _ _ => fun _ _ _ u v => rst u v | cL _ _ => fun D _ X u v => Lr L D X u v
| cP _ _ _ _ _ _ _ _ => fun D w X u g Y y => g Y (y ∘ u) end.

(** ** Casts, in both directions, by recursion on the first code *)
Record casts {G} (V : forall D, D ⊑ G -> Type) {G'} (V' : forall D, D ⊑ G' -> Type) := {
  cl : forall D (w : D ⊑ G) (w' : D ⊑ G'), V D w -> V' D w';
  cr : forall D (w : D ⊑ G) (w' : D ⊑ G'), V' D w' -> V D w }.
Arguments cl {G V G' V'}. Arguments cr {G V G' V'}.
Fixpoint cast {G V} (c : code G V) : forall G' V' (c' : code G' V'), casts V V' := match c in code G V return forall G' V', code G' V' -> casts V V' with
| cS G P => fun G' V' c' => {| cl := fun D w w' _ => dv c' D w'; cr := fun _ _ _ _ => tt |}
| cN G => fun G' V' c' => match c' in code G' V' return casts (fun D (_ : D ⊑ G) => num) V' with
  | cN G' => @Build_casts G (fun D _ => num) G' (fun D _ => num) (fun _ _ _ v => v) (fun _ _ _ v => v)
  | c' => {| cl := fun D w w' _ => dv c' D w'; cr := fun D _ _ _ => vN |} end
| cT G so => fun G' V' c' => match c' in code G' V' return casts (fun D (_ : D ⊑ G) => rel D) V' with
  | cT G' _ => @Build_casts G (fun D _ => rel D) G' (fun D _ => rel D) (fun _ _ _ v => v) (fun _ _ _ v => v)
  | c' => {| cl := fun D w w' _ => dv c' D w'; cr := fun D _ _ _ => @N0 D |} end
| cL G l => fun G' V' c' => match c' in code G' V' return casts (fun D (_ : D ⊑ G) => LV L D) V' with
  | cL G' _ => @Build_casts G (fun D _ => LV L D) G' (fun D _ => LV L D) (fun _ _ _ v => v) (fun _ _ _ v => v)
  | c' => {| cl := fun D w w' _ => dv c' D w'; cr := fun D _ _ _ => Ld L D |} end
| cP G G0 w0 so Va a Vf f => fun G' V' c' => match c' in code G' V' return casts (fun D (w : D ⊑ G) => forall X (u : X ⊑ D) b (v : Va X (u ∘ w ∘ w0)), Vf X (u ∘ w ∘ w0) b v X hid) V' with
  | cP _ G0' w0' so' Va' a' Vf' f' =>
    {| cl := fun D w w' g X u b v' => let v := cr (cast a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') v' in
         cl (cast (f X _ b v) _ _ (f' X _ b v')) X hid hid (g X u b v);
       cr := fun D w w' g X u b v => let v' := cl (cast a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') v in
         cr (cast (f X _ b v) _ _ (f' X _ b v')) X hid hid (g X u b v') |}
  | c' => {| cl := fun D w w' _ => dv c' D w'; cr := fun D w w' _ => fun X u b v => dv (f X _ b v) X hid |} end end.

(** ** Equivalence of codes, and the relation between (term, value) pairs of two codes *)
Record rels {G} (V : forall D, D ⊑ G -> Type) {G'} (V' : forall D, D ⊑ G' -> Type) := {
  Eq : forall D (w : D ⊑ G) (w' : D ⊑ G'), Prop;
  E : forall D (w : D ⊑ G) (w' : D ⊑ G'), term -> V D w -> term -> V' D w' -> Prop }.
Arguments Eq {G V G' V'}. Arguments E {G V G' V'}.
Definition no {G V G' V'} : @rels G V G' V' := {| Eq := fun _ _ _ => False; E := fun _ _ _ _ _ _ _ => False |}.
Fixpoint rl {G V} (c : code G V) : forall G' V' (c' : code G' V'), rels V V' := match c in code G V return forall G' V', code G' V' -> rels V V' with
| cS G P => fun G' V' c' => match c' in code G' V' return rels (fun D (_ : D ⊑ G) => unit) V' with
  | cS _ P' => {| Eq := fun D w w' => cand (rst w P) /\ cand (rst w' P') /\ eqr (rst w P) (rst w' P');
                  E := fun D w w' t _ t' _ => P D w t t' /\ P' D w' t t' |}
  | _ => no end
| cN G => fun G' V' c' => match c' in code G' V' return rels (fun D (_ : D ⊑ G) => num) V' with
  | cN G' => @Build_rels G (fun D _ => num) G' (fun D _ => num) (fun _ _ _ => True) (fun D _ _ t v t' v' => v = v' /\ nrel v t t')
  | _ => no end
| cT G so => fun G' V' c' => match c' in code G' V' return rels (fun D (_ : D ⊑ G) => rel D) V' with
  | cT _ so' => {| Eq := fun _ _ _ => so = so'; E := fun D _ _ t C t' C' => cv t t' /\ cand C /\ cand C' /\ eqr C C' |}
  | _ => no end
| cL G l => fun G' V' c' => match c' in code G' V' return rels (fun D (_ : D ⊑ G) => LV L D) V' with
  | cL _ _ => {| Eq := fun _ _ _ => True; E := fun D _ _ t v t' v' => LE L D t v t' v' |}
  | _ => no end
| cP G G0 w0 so Va a Vf f => fun G' V' c' => match c' in code G' V' return rels (fun D (w : D ⊑ G) => forall X (u : X ⊑ D) b (v : Va X (u ∘ w ∘ w0)), Vf X (u ∘ w ∘ w0) b v X hid) V' with
  | cP _ G0' w0' so' Va' a' Vf' f' =>
    {| Eq := fun D w w' => so = so' /\ Eq (rl a _ _ a') D (w ∘ w0) (w' ∘ w0') /\
         forall X (u : X ⊑ D) b v b' v', E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b v b' v' -> forall Y (y : Y ⊑ X),
           let c := f X (u ∘ w ∘ w0) b v in let c1 := f Y (y ∘ u ∘ w ∘ w0) (Rh y b) (rv a _ _ _ y v) in
           let c' := f' X (u ∘ w' ∘ w0') b' v' in let c1' := f' Y (y ∘ u ∘ w' ∘ w0') (Rh y b') (rv a' _ _ _ y v') in
           Eq (rl c _ _ c') Y y y /\ Eq (rl c _ _ c1') Y y hid /\ Eq (rl c1 _ _ c') Y hid y /\ Eq (rl c1 _ _ c1') Y hid hid;
       E := fun D w w' t g t' g' =>
         forall X (u : X ⊑ D) b v b' v', E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b v b' v' -> forall Y (y : Y ⊑ X),
           let c := f X (u ∘ w ∘ w0) b v in let c1 := f Y (y ∘ u ∘ w ∘ w0) (Rh y b) (rv a _ _ _ y v) in
           let c' := f' X (u ∘ w' ∘ w0') b' v' in let c1' := f' Y (y ∘ u ∘ w' ∘ w0') (Rh y b') (rv a' _ _ _ y v') in
           let T := Rh y (tApp (Rh u t) b so) in let T' := Rh y (tApp (Rh u t') b' so') in
           let h := rv c X hid Y y (g X u b v) in let h1 := g Y (y ∘ u) (Rh y b) (rv a _ _ _ y v) in
           let h' := rv c' X hid Y y (g' X u b' v') in let h1' := g' Y (y ∘ u) (Rh y b') (rv a' _ _ _ y v') in
           E (rl c _ _ c') Y y y T h T' h' /\ E (rl c _ _ c1') Y y hid T h T' h1' /\
           E (rl c1 _ _ c') Y hid y T h1 T' h' /\ E (rl c1 _ _ c1') Y hid hid T h1 T' h1' |}
  | _ => no end end.
Notation "c ≈[ w , w' ] c'" := (Eq (rl c _ _ c') _ w w') (at level 70).

(** ** Laws *)
Lemma Eq_rst {G V} (c : code G V) : forall G' V' (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') X (u : X ⊑ D), c ≈[w, w'] c' -> c ≈[u ∘ w, u ∘ w'] c'.
Proof.
induction c as [G P|G|G so|G l|G G0 w0 so Va a IHa Vf f IHf]; intros G' V' c' D w w' X u H; destruct c'; try exact H.
- destruct H as (H1&H2&H3); split; [exact (cand_rst _ _ u _ H1)|split; [exact (cand_rst _ _ u _ H2)|exact (eqr_rst _ _ u _ _ H3)]].
- destruct H as (H1&H2&H3); split; [exact H1|split; [exact (IHa _ _ _ _ _ _ _ u H2)|]].
  intros Y y; exact (H3 Y (y ∘ u)).
Qed.
Lemma E_rst {G V} (c : code G V) G' V' (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') X (u : X ⊑ D) t v t' v' : c ≈[w, w'] c' ->
  E (rl c _ _ c') D w w' t v t' v' -> E (rl c _ _ c') X (u ∘ w) (u ∘ w') (Rh u t) (rv c _ _ _ u v) (Rh u t') (rv c' _ _ _ u v').
Proof.
intros He H; destruct c as [G P|G|G so|G l|G G0 w0 so Va a Vf f], c' as [G' P'|G'|G' so'|G' l'|G' G0' w0' so' Va' a' Vf' f']; try contradiction.
- destruct He as (H1&H2&H3), H as [K K']; split; [exact (c_mono _ H1 D hid X u _ _ K)|exact (c_mono _ H2 D hid X u _ _ K')].
- destruct H as [H1 H2]; split; [exact H1|now apply nrel_mono].
- destruct H as (H1&H2&H3&H4); split; [now apply cv_Rh|split; [now apply cand_rst|split; [now apply cand_rst|now apply eqr_rst]]].
- now apply L_mono.
- intros Y y b x b' x' Hb Z z; cbn zeta; rewrite !Rh_comp; exact (H Y (y ∘ u) b x b' x' Hb Z z).
Qed.

Lemma E_hid {X V V'} (c : code X V) (c' : code X V') t v t' v' : E (rl c _ _ c') X hid hid (Rh (@hid X) t) (rv c X hid X hid v) (Rh (@hid X) t') (rv c' X hid X hid v') ->
  E (rl c _ _ c') X hid hid t v t' v'.
Proof.
rewrite !Rh_id; intros H; destruct c, c'; try exact H.
cbn in H; rewrite !Lr_id in H; exact H.
Qed.
Lemma Rh_app D X (u : X ⊑ D) Y (y : Y ⊑ X) t b so : Rh y (tApp (Rh u t) b so) = tApp (Rh (y ∘ u) t) (Rh y b) so.
Proof. rewrite <- Rh_comp; reflexivity. Qed.

(* all the codes at hand are equivalent to [c], on which the induction runs *)
Record Law {G V} (c : code G V) : Prop := {
  l_eq2 : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2, c ≈[w, w1] c1 -> c2 ≈[w2, w1] c1 -> c ≈[w, w2] c2;
  l_eq : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2, c ≈[w, w1] c1 -> c ≈[w, w2] c2 -> c1 ≈[w1, w2] c2;
  l_sym : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2 t v t' v', c ≈[w, w1] c1 -> c ≈[w, w2] c2 ->
    E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c1) D w2 w1 t' v' t v;
  l_trans : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2 G3 V3 (c3 : code G3 V3) w3 t v t' v' t'' v'',
    c ≈[w, w1] c1 -> c ≈[w, w2] c2 -> c ≈[w, w3] c3 ->
    E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c3) D w2 w3 t' v' t'' v'' -> E (rl c1 _ _ c3) D w1 w3 t v t'' v'';
  l_cl : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2 t v, c ≈[w, w1] c1 -> c ≈[w, w2] c2 ->
    E (rl c1 _ _ c1) D w1 w1 t v t v -> E (rl c1 _ _ c2) D w1 w2 t v t (cl (cast c1 _ _ c2) D w1 w2 v);
  l_cr : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2 t v, c ≈[w, w1] c1 -> c ≈[w, w2] c2 ->
    E (rl c2 _ _ c2) D w2 w2 t v t v -> E (rl c1 _ _ c2) D w1 w2 t (cr (cast c1 _ _ c2) D w1 w2 v) t v }.
Arguments l_eq2 {G V c} _ {D w G1 V1 c1 w1 G2 V2 c2 w2}. Arguments l_eq {G V c} _ {D w G1 V1 c1 w1 G2 V2 c2 w2}.
Arguments l_sym {G V c} _ {D w G1 V1 c1 w1 G2 V2 c2 w2 t v t' v'}. Arguments l_trans {G V c} _ {D w G1 V1 c1 w1 G2 V2 c2 w2 G3 V3 c3 w3 t v t' v' t'' v''}.
Arguments l_cl {G V c} _ {D w G1 V1 c1 w1 G2 V2 c2 w2 t v}. Arguments l_cr {G V c} _ {D w G1 V1 c1 w1 G2 V2 c2 w2 t v}.

Section LawP.
Context {G G0} (w0 : G ⊑ G0) (so : sort) {Va} (a : code G0 Va) {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) X, X ⊑ D -> Type} (f : forall D (w : D ⊑ G0) b (v : Va D w), code D (Vf D w b v)).
Context (IHa : Law a) (IHf : forall D w b v, Law (f D w b v)).
Lemma a_refl D (w : D ⊑ G0) G1 V1 (a1 : code G1 V1) w1 : a ≈[w, w1] a1 -> a ≈[w, w] a.
Proof. intros H; exact (l_eq2 IHa H H). Qed.
(* left and right reflexivity *)
Lemma a_l D (w : D ⊑ G0) G1 V1 (a1 : code G1 V1) w1 G2 V2 (a2 : code G2 V2) w2 t v t' v' : a ≈[w, w1] a1 -> a ≈[w, w2] a2 ->
  E (rl a1 _ _ a2) D w1 w2 t v t' v' -> E (rl a1 _ _ a1) D w1 w1 t v t v.
Proof. intros H1 H2 H; exact (l_trans IHa H1 H2 H1 H (l_sym IHa H1 H2 H)). Qed.
Lemma a_r D (w : D ⊑ G0) G1 V1 (a1 : code G1 V1) w1 G2 V2 (a2 : code G2 V2) w2 t v t' v' : a ≈[w, w1] a1 -> a ≈[w, w2] a2 ->
  E (rl a1 _ _ a2) D w1 w2 t v t' v' -> E (rl a2 _ _ a2) D w2 w2 t' v' t' v'.
Proof. intros H1 H2 H; exact (l_trans IHa H2 H1 H2 (l_sym IHa H1 H2 H) H). Qed.
(* a value of the handle related to a given one *)
Lemma a_h D (w : D ⊑ G0) G1 V1 (a1 : code G1 V1) w1 G2 V2 (a2 : code G2 V2) w2 t v t' v' : a ≈[w, w1] a1 -> a ≈[w, w2] a2 ->
  E (rl a1 _ _ a2) D w1 w2 t v t' v' -> exists x, E (rl a _ _ a1) D w w1 t x t v /\ E (rl a _ _ a2) D w w2 t x t' v'.
Proof.
intros H1 H2 H; pose proof (a_refl _ _ _ _ _ _ H1) as H0; pose proof (l_cr IHa H0 H1 (a_l _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H)) as K.
eexists; split; [exact K|exact (l_trans IHa H0 H1 H2 K H)].
Qed.
Definition cPw := cP G G0 w0 so Va a Vf f.

Lemma P_eq2 : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2, cPw ≈[w, w1] c1 -> c2 ≈[w2, w1] c1 -> cPw ≈[w, w2] c2.
Proof.
intros D w G1 V1 c1 w1 G2 V2 c2 w2 H1 H2; destruct c1 as [| | | |G1 G1' w01 so1 Va1 a1 Vf1 f1]; try contradiction; destruct c2 as [| | | |G2 G2' w02 so2 Va2 a2 Vf2 f2]; try contradiction.
destruct H1 as (e1&Ha1&Hf1), H2 as (e2&Ha2&Hf2); subst so1 so2.
pose proof (l_eq2 IHa Ha1 Ha2) as Ha; split; [reflexivity|split; [exact Ha|]].
intros X u b v b2 v2 Hb Y y; cbv zeta.
pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha1) as Xa1; pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha) as Xa; pose proof (a_refl _ _ _ _ _ _ Xa1) as Xr.
pose proof (l_cl IHa Xr Xa1 (a_l _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xr Xa Hb)) as K1.
pose proof (l_trans IHa Xa Xr Xa1 (l_sym IHa Xr Xa Hb) K1) as K2.
destruct (Hf1 X u _ _ _ _ K1 Y y) as (A1&A2&A3&A4), (Hf2 X u _ _ _ _ K2 Y y) as (B1&B2&B3&B4).
split; [exact (l_eq2 (IHf _ _ _ _) A1 B1)|split; [exact (l_eq2 (IHf _ _ _ _) A1 B3)|split; [exact (l_eq2 (IHf _ _ _ _) A3 B1)|exact (l_eq2 (IHf _ _ _ _) A3 B3)]]].
Qed.
Lemma P_eq : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2, cPw ≈[w, w1] c1 -> cPw ≈[w, w2] c2 -> c1 ≈[w1, w2] c2.
Proof.
intros D w G1 V1 c1 w1 G2 V2 c2 w2 H1 H2; destruct c1 as [| | | |G1 G1' w01 so1 Va1 a1 Vf1 f1]; try contradiction; destruct c2 as [| | | |G2 G2' w02 so2 Va2 a2 Vf2 f2]; try contradiction.
destruct H1 as (e1&Ha1&Hf1), H2 as (e2&Ha2&Hf2); subst so1 so2; split; [reflexivity|split; [exact (l_eq IHa Ha1 Ha2)|]].
intros X u b v b2 v2 Hb Y y; cbv zeta.
destruct (a_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Eq_rst _ _ _ _ _ _ _ _ u Ha1) (Eq_rst _ _ _ _ _ _ _ _ u Ha2) Hb) as (x&K1&K2).
destruct (Hf1 X u _ _ _ _ K1 Y y) as (A1&A2&A3&A4), (Hf2 X u _ _ _ _ K2 Y y) as (B1&B2&B3&B4).
split; [exact (l_eq (IHf _ _ _ _) A1 B1)|split; [exact (l_eq (IHf _ _ _ _) A1 B2)|split; [exact (l_eq (IHf _ _ _ _) A2 B1)|exact (l_eq (IHf _ _ _ _) A2 B2)]]].
Qed.
Lemma P_sym : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2 t v t' v', cPw ≈[w, w1] c1 -> cPw ≈[w, w2] c2 ->
    E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c1) D w2 w1 t' v' t v.
Proof.
intros D w G1 V1 c1 w1 G2 V2 c2 w2 t g t' g' H1 H2 H; destruct c1 as [| | | |G1 G1' w01 so1 Va1 a1 Vf1 f1]; try contradiction; destruct c2 as [| | | |G2 G2' w02 so2 Va2 a2 Vf2 f2]; try contradiction.
destruct H1 as (e1&Ha1&Hf1), H2 as (e2&Ha2&Hf2); subst so1 so2.
intros X u b2 v2 b v Hb' Y y; cbv zeta.
pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha1) as X1; pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha2) as X2.
pose proof (l_sym IHa X2 X1 Hb') as Hb.
destruct (a_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ X1 X2 Hb) as (x&K1&K2).
destruct (Hf1 X u _ _ _ _ K1 Y y) as (A1&A2&A3&A4), (Hf2 X u _ _ _ _ K2 Y y) as (B1&B2&B3&B4), (H X u _ _ _ _ Hb Y y) as (C1&C2&C3&C4).
split; [exact (l_sym (IHf _ _ _ _) A1 B1 C1)|split; [exact (l_sym (IHf _ _ _ _) A2 B1 C3)|split; [exact (l_sym (IHf _ _ _ _) A1 B2 C2)|exact (l_sym (IHf _ _ _ _) A2 B2 C4)]]].
Qed.
Lemma P_trans : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2 G3 V3 (c3 : code G3 V3) w3 t v t' v' t'' v'',
    cPw ≈[w, w1] c1 -> cPw ≈[w, w2] c2 -> cPw ≈[w, w3] c3 ->
    E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c3) D w2 w3 t' v' t'' v'' -> E (rl c1 _ _ c3) D w1 w3 t v t'' v''.
Proof.
intros D w G1 V1 c1 w1 G2 V2 c2 w2 G3 V3 c3 w3 t g t' g' t'' g'' H1 H2 H3 H H'; destruct c1 as [| | | |G1 G1' w01 so1 Va1 a1 Vf1 f1]; try contradiction;
  destruct c2 as [| | | |G2 G2' w02 so2 Va2 a2 Vf2 f2]; try contradiction; destruct c3 as [| | | |G3 G3' w03 so3 Va3 a3 Vf3 f3]; try contradiction.
destruct H1 as (e1&Ha1&Hf1), H2 as (e2&Ha2&Hf2), H3 as (e3&Ha3&Hf3); subst so1 so2 so3.
intros X u b1 v1 b3 v3 Hb Y y; cbv zeta.
pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha1) as X1; pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha2) as X2; pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha3) as X3.
destruct (a_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ X1 X3 Hb) as (x&K1&K3).
pose proof (a_refl _ _ _ _ _ _ X1) as Xr.
pose proof (l_cl IHa Xr X2 (a_l _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xr X1 K1)) as K2.
pose proof (l_trans IHa X1 Xr X2 (l_sym IHa Xr X1 K1) K2) as K12; pose proof (l_trans IHa X2 Xr X3 (l_sym IHa Xr X2 K2) K3) as K23.
destruct (Hf1 X u _ _ _ _ K1 Y y) as (A1&A2&A3&A4), (Hf2 X u _ _ _ _ K2 Y y) as (B1&B2&B3&B4), (Hf3 X u _ _ _ _ K3 Y y) as (C1&C2&C3&C4).
destruct (H X u _ _ _ _ K12 Y y) as (P1&P2&P3&P4), (H' X u _ _ _ _ K23 Y y) as (Q1&Q2&Q3&Q4).
split; [exact (l_trans (IHf _ _ _ _) A1 B1 C1 P1 Q1)|split; [exact (l_trans (IHf _ _ _ _) A1 B1 C2 P1 Q2)|split;
  [exact (l_trans (IHf _ _ _ _) A2 B1 C1 P3 Q1)|exact (l_trans (IHf _ _ _ _) A2 B1 C2 P3 Q2)]]].
Qed.
Lemma P_cl : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2 t v, cPw ≈[w, w1] c1 -> cPw ≈[w, w2] c2 ->
    E (rl c1 _ _ c1) D w1 w1 t v t v -> E (rl c1 _ _ c2) D w1 w2 t v t (cl (cast c1 _ _ c2) D w1 w2 v).
Proof.
intros D w G1 V1 c1 w1 G2 V2 c2 w2 t g H1 H2 H; destruct c1 as [| | | |G1 G1' w01 so1 Va1 a1 Vf1 f1]; try contradiction; destruct c2 as [| | | |G2 G2' w02 so2 Va2 a2 Vf2 f2]; try contradiction.
destruct H1 as (e1&Ha1&Hf1), H2 as (e2&Ha2&Hf2); subst so1 so2.
intros X u b1 v1 b2 v2 Hb Y y; cbv zeta.
pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha1) as X1; pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha2) as X2; pose proof (a_refl _ _ _ _ _ _ X1) as X0.
pose proof (Eq_rst _ _ _ _ _ _ _ _ y X1) as Y1; pose proof (Eq_rst _ _ _ _ _ _ _ _ y X2) as Y2; pose proof (Eq_rst _ _ _ _ _ _ _ _ y X0) as Y0.
pose proof (l_cr IHa X1 X2 (a_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ X1 X2 Hb)) as K.
set (v1' := cr (cast a1 _ _ a2) X (u ∘ w1 ∘ w01) (u ∘ w2 ∘ w02) v2) in K.
pose proof (l_trans IHa X1 X2 X1 Hb (l_sym IHa X1 X2 K)) as M.
pose proof (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (l_eq IHa X1 X2) Hb) as HbY.
pose proof (l_cr IHa Y1 Y2 (a_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y1 Y2 HbY)) as K'.
set (v1'' := cr (cast a1 _ _ a2) Y (y ∘ (u ∘ w1 ∘ w01)) (y ∘ (u ∘ w2 ∘ w02)) (rv a2 X (u ∘ w2 ∘ w02) Y y v2)) in K'.
pose proof (l_trans IHa Y1 Y2 Y1 HbY (l_sym IHa Y1 Y2 K')) as M'.
destruct (a_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ X1 X2 Hb) as (x&I1&I2).
pose proof (l_trans IHa X0 X1 X1 I1 M) as I3.
pose proof (l_trans IHa Y0 Y1 Y1 (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ X1 I1) M') as I4.
destruct (Hf1 X u _ _ _ _ I1 Y y) as (_&_&A3&A4), (Hf2 X u _ _ _ _ I2 Y y) as (_&_&B3&B4), (Hf1 X u _ _ _ _ I3 Y y) as (_&_&C3&_), (Hf1 Y (y ∘ u) _ _ _ _ I4 Y hid) as (D1&_).
destruct (Hf1 X u _ _ _ _ I3 X hid) as (F1&_), (Hf2 X u _ _ _ _ I2 X hid) as (F2&_).
(* the cast at X, restricted to Y *)
pose proof (a_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ X1 X1 M) as M2.
destruct (H X u _ _ _ _ M2 X hid) as (O1&_); apply E_hid in O1.
pose proof (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (l_eq (IHf _ _ _ _) F1 F2) (l_cl (IHf _ _ _ _) F1 F2 O1)) as S1.
(* the cast at Y *)
pose proof (a_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y1 Y1 M') as M2'.
destruct (H Y (y ∘ u) _ _ _ _ M2' Y hid) as (O2&_); apply E_hid in O2; rewrite <- !Rh_app in O2.
pose proof (l_cl (IHf _ _ _ _) D1 B4 O2) as S2.
destruct (H Y (y ∘ u) _ _ _ _ M' Y hid) as (Q&_); apply E_hid in Q; rewrite <- !Rh_app in Q.
destruct (H X u _ _ _ _ M Y y) as (P1&_&P3&_).
destruct (H X u _ _ _ _ (a_l _ _ _ _ _ _ _ _ _ _ _ _ _ _ X1 X2 Hb) Y y) as (_&N2&_&_).
split; [exact (l_trans (IHf _ _ _ _) A3 C3 B3 P1 S1)|split; [|split; [exact (l_trans (IHf _ _ _ _) A4 C3 B3 P3 S1)|exact (l_trans (IHf _ _ _ _) A4 D1 B4 Q S2)]]].
exact (l_trans (IHf _ _ _ _) A3 A4 B4 N2 (l_trans (IHf _ _ _ _) A4 D1 B4 Q S2)).
Qed.
Lemma P_cr : forall D (w : D ⊑ G) G1 V1 (c1 : code G1 V1) w1 G2 V2 (c2 : code G2 V2) w2 t v, cPw ≈[w, w1] c1 -> cPw ≈[w, w2] c2 ->
    E (rl c2 _ _ c2) D w2 w2 t v t v -> E (rl c1 _ _ c2) D w1 w2 t (cr (cast c1 _ _ c2) D w1 w2 v) t v.
Proof.
intros D w G1 V1 c1 w1 G2 V2 c2 w2 t g H1 H2 H; destruct c1 as [| | | |G1 G1' w01 so1 Va1 a1 Vf1 f1]; try contradiction; destruct c2 as [| | | |G2 G2' w02 so2 Va2 a2 Vf2 f2]; try contradiction.
destruct H1 as (e1&Ha1&Hf1), H2 as (e2&Ha2&Hf2); subst so1 so2.
intros X u b1 v1 b2 v2 Hb Y y; cbv zeta.
pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha1) as X1; pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha2) as X2; pose proof (a_refl _ _ _ _ _ _ X1) as X0.
pose proof (Eq_rst _ _ _ _ _ _ _ _ y X1) as Y1; pose proof (Eq_rst _ _ _ _ _ _ _ _ y X2) as Y2; pose proof (Eq_rst _ _ _ _ _ _ _ _ y X0) as Y0.
pose proof (l_cl IHa X1 X2 (a_l _ _ _ _ _ _ _ _ _ _ _ _ _ _ X1 X2 Hb)) as K.
set (v2' := cl (cast a1 _ _ a2) X (u ∘ w1 ∘ w01) (u ∘ w2 ∘ w02) v1) in K.
pose proof (l_trans IHa X2 X1 X2 (l_sym IHa X1 X2 K) Hb) as M.
pose proof (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (l_eq IHa X1 X2) Hb) as HbY.
pose proof (l_cl IHa Y1 Y2 (a_l _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y1 Y2 HbY)) as K'.
set (v2'' := cl (cast a1 _ _ a2) Y (y ∘ (u ∘ w1 ∘ w01)) (y ∘ (u ∘ w2 ∘ w02)) (rv a1 X (u ∘ w1 ∘ w01) Y y v1)) in K'.
pose proof (l_trans IHa Y2 Y1 Y2 (l_sym IHa Y1 Y2 K') HbY) as M'.
destruct (a_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ X1 X2 Hb) as (x&I1&I2).
pose proof (l_trans IHa X0 X1 X2 I1 K) as I3.
pose proof (l_trans IHa Y0 Y1 Y2 (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ X1 I1) K') as I4.
destruct (Hf1 X u _ _ _ _ I1 Y y) as (_&_&A3&A4), (Hf2 X u _ _ _ _ I2 Y y) as (_&_&B3&B4), (Hf2 X u _ _ _ _ I3 Y y) as (_&_&C3&_), (Hf2 Y (y ∘ u) _ _ _ _ I4 Y hid) as (D1&_).
destruct (Hf2 X u _ _ _ _ I3 X hid) as (F2&_), (Hf1 X u _ _ _ _ I1 X hid) as (F1&_).
pose proof (a_l _ _ _ _ _ _ _ _ _ _ _ _ _ _ X2 X2 M) as M2.
destruct (H X u _ _ _ _ M2 X hid) as (O1&_); apply E_hid in O1.
pose proof (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (l_eq (IHf _ _ _ _) F1 F2) (l_cr (IHf _ _ _ _) F1 F2 O1)) as S1.
pose proof (a_l _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y2 Y2 M') as M2'.
destruct (H Y (y ∘ u) _ _ _ _ M2' Y hid) as (O2&_); apply E_hid in O2; rewrite <- !Rh_app in O2.
pose proof (l_cr (IHf _ _ _ _) A4 D1 O2) as S2.
destruct (H Y (y ∘ u) _ _ _ _ M' Y hid) as (Q&_); apply E_hid in Q; rewrite <- !Rh_app in Q.
destruct (H X u _ _ _ _ M Y y) as (P1&P2&_&_).
destruct (H X u _ _ _ _ (a_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ X1 X2 Hb) Y y) as (_&_&N3&_).
split; [exact (l_trans (IHf _ _ _ _) A3 C3 B3 S1 P1)|split; [exact (l_trans (IHf _ _ _ _) A3 C3 B4 S1 P2)|split; [|exact (l_trans (IHf _ _ _ _) A4 D1 B4 S2 Q)]]].
exact (l_trans (IHf _ _ _ _) A4 B4 B3 (l_trans (IHf _ _ _ _) A4 D1 B4 S2 Q) N3).
Qed.
End LawP.

Theorem laws {G V} (c : code G V) : Law c.
Proof.
Local Ltac inv c := destruct c; try contradiction.
induction c as [G P|G|G so|G l|G G0 w0 so Va a IHa Vf f IHf].
- assert (T : forall D (w : D ⊑ G) G1 (P1 : rel G1) w1 G2 (P2 : rel G2) w2, cS G P ≈[w, w1] cS G1 P1 -> cS G P ≈[w, w2] cS G2 P2 ->
    cand (rst w1 P1) /\ cand (rst w2 P2) /\ eqr (rst w1 P1) (rst w2 P2)).
  { intros D w G1 P1 w1 G2 P2 w2 (H1&H2&H3) (K1&K2&K3); split; [exact H2|split; [exact K2|exact (eqr_trans _ _ _ _ (eqr_sym _ _ _ H3) K3)]]. }
  constructor.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 H H'; inv c1; inv c2; destruct H as (H1&H2&H3), H' as (K1&K2&K3).
    split; [exact H1|split; [exact K1|exact (eqr_trans _ _ _ _ H3 (eqr_sym _ _ _ K3))]].
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 H H'; inv c1; inv c2; exact (T _ _ _ _ _ _ _ _ H H').
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v t' v' H H'; inv c1; inv c2; destruct (T _ _ _ _ _ _ _ _ H H') as (C1&C2&_); intros [K K'].
    split; [exact (c_sym _ C2 D hid _ _ K')|exact (c_sym _ C1 D hid _ _ K)].
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 G3 V3 c3 w3 t v t' v' t'' v'' H H' H''; inv c1; inv c2; inv c3; intros [K K'] [M M'].
    destruct (T _ _ _ _ _ _ _ _ H H') as (C1&_&Q12), (T _ _ _ _ _ _ _ _ H' H'') as (_&C3&Q23).
    split; [exact (c_trans _ C1 D hid _ _ _ K (proj2 (Q12 D hid _ _) M))|exact (c_trans _ C3 D hid _ _ _ (proj1 (Q23 D hid _ _) K') M')].
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v H H'; inv c1; inv c2; destruct (T _ _ _ _ _ _ _ _ H H') as (_&_&Q); intros [K _].
    split; [exact K|exact (proj1 (Q D hid _ _) K)].
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v H H'; inv c1; inv c2; destruct (T _ _ _ _ _ _ _ _ H H') as (_&_&Q); intros [K _].
    split; [exact (proj2 (Q D hid _ _) K)|exact K].
- constructor.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 H H'; inv c1; inv c2; exact I.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 H H'; inv c1; inv c2; exact I.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v t' v' H H'; inv c1; inv c2; intros [e K]; cbn in *; subst; split; [reflexivity|now apply nrel_sym].
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 G3 V3 c3 w3 t v t' v' t'' v'' H H' H''; inv c1; inv c2; inv c3; intros [e K] [e' K']; cbn in *; subst; split; [reflexivity|now apply (nrel_trans _ _ t')].
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v H H'; inv c1; inv c2; intros K; exact K.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v H H'; inv c1; inv c2; intros K; exact K.
- constructor.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 H H'; inv c1; inv c2; cbn in *; congruence.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 H H'; inv c1; inv c2; cbn in *; congruence.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v t' v' H H'; inv c1; inv c2; intros (H1&H2&H3&H4).
    split; [now apply cv_sym|split; [exact H3|split; [exact H2|now apply eqr_sym]]].
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 G3 V3 c3 w3 t v t' v' t'' v'' H H' H''; inv c1; inv c2; inv c3; intros (H1&H2&H3&H4) (K1&K2&K3&K4).
    split; [exact (cv_trans _ _ _ H1 K1)|split; [exact H2|split; [exact K3|exact (eqr_trans _ _ _ _ H4 K4)]]].
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v H H'; inv c1; inv c2; intros K; exact K.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v H H'; inv c1; inv c2; intros K; exact K.
- constructor.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 H H'; inv c1; inv c2; exact I.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 H H'; inv c1; inv c2; exact I.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v t' v' H H'; inv c1; inv c2; apply L_sym.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 G3 V3 c3 w3 t v t' v' t'' v'' H H' H''; inv c1; inv c2; inv c3; apply L_trans.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v H H'; inv c1; inv c2; intros K; exact K.
  + intros D w G1 V1 c1 w1 G2 V2 c2 w2 t v H H'; inv c1; inv c2; intros K; exact K.
- constructor; [exact (P_eq2 w0 so a f IHa IHf)|exact (P_eq w0 so a f IHa IHf)|exact (P_sym w0 so a f IHa IHf)|exact (P_trans w0 so a f IHa IHf)|exact (P_cl w0 so a f IHa IHf)|exact (P_cr w0 so a f IHa IHf)].
Qed.

(** ** Escape, neutrals, and closure under expansion *)
Lemma rv_dv {G V} (c : code G V) D (w : D ⊑ G) X (u : X ⊑ D) : rv c D w X u (dv c D w) = dv c X (u ∘ w).
Proof. destruct c; try reflexivity; apply Lr_d. Qed.
Lemma Rh_nxt G t : Rh (of_wk (Pred.nxt G)) t = t⟨↑⟩.
Proof. unfold Rh; cbn; rewrite Pred.idl; apply Pred.R_nxt. Qed.
Theorem esc_neu {G V} (c : code G V) : forall G' V' (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G'), c ≈[w, w'] c' ->
  (forall t v t' v', E (rl c _ _ c') D w w' t v t' v' -> cv t t') /\
  (forall t t', Pred.N0r t t' -> E (rl c _ _ c') D w w' t (dv c D w) t' (dv c' D w')).
Proof.
induction c as [G P|G|G so|G l|G G0 w0 so Va a IHa Vf f IHf]; intros G' V' c' D w w' He; destruct c' as [G' P'|G'|G' so'|G' l'|G' G0' w0' so' Va' a' Vf' f']; try contradiction.
- destruct He as (H1&H2&_); split; [intros t v t' v' [H _]; exact (c_esc _ H1 D hid _ _ H)|].
  intros t t' [n n' H H' K K' N]; split; [exact (c_exp _ H1 D hid _ _ _ _ H H' (c_ne _ H1 D hid _ _ K K' N))|exact (c_exp _ H2 D hid _ _ _ _ H H' (c_ne _ H2 D hid _ _ K K' N))].
- split; [intros t v t' v' [_ H]; exact (nrel_esc _ _ _ H)|intros t t' H; exact (conj eq_refl H)].
- split; [intros t v t' v' [H _]; exact H|intros t t' H; split; [now apply Pred.N0_esc|split; [apply N0_cand|split; [apply N0_cand|split; auto]]]].
- split; [intros t v t' v'; apply L_esc|intros t t'; apply L_ne].
- destruct He as (e&Ha&Hf); subst so'; split.
  + intros t g t' g' H; set (u := of_wk (Pred.nxt D)).
    pose proof (proj2 (IHa _ _ a' _ _ _ (Eq_rst _ _ _ _ _ _ _ _ u Ha)) _ _ (Pred.N0_var 0)) as H0.
    destruct (Hf _ u _ _ _ _ H0 _ hid) as (K&_), (H _ u _ _ _ _ H0 _ hid) as (Q&_); cbv zeta in K, Q.
    apply (IHf _ _ _ _ _ _ _ _ _ _ K) in Q; rewrite !Rh_id in Q; unfold u in Q; rewrite !Rh_nxt in Q.
    destruct Q as [Q]; constructor; exact (eqNf_eta_tLambda _ _ _ Q).
  + intros t t' Ht X u b v b' v' Hb Y y; destruct (Hf X u _ _ _ _ Hb Y y) as (K1&K2&K3&K4); cbv zeta in *.
    assert (HT : Pred.N0r (Rh y (tApp (Rh u t) b so)) (Rh y (tApp (Rh u t') b' so))).
    { apply Pred.N0_ren, Pred.N0_app; [now apply Pred.N0_ren|]; exact (proj1 (IHa _ _ a' _ _ _ (Eq_rst _ _ _ _ _ _ _ _ u Ha)) _ _ _ _ Hb). }
    cbn [dv]; rewrite !rv_dv.
    split; [exact (proj2 (IHf _ _ _ _ _ _ _ _ _ _ K1) _ _ HT)|split; [exact (proj2 (IHf _ _ _ _ _ _ _ _ _ _ K2) _ _ HT)|split;
      [exact (proj2 (IHf _ _ _ _ _ _ _ _ _ _ K3) _ _ HT)|exact (proj2 (IHf _ _ _ _ _ _ _ _ _ _ K4) _ _ HT)]]].
Qed.
Definition escape {G V} (c : code G V) {G' V'} (c' : code G' V') {D w w'} (H : c ≈[w, w'] c') {t v t' v'} := proj1 (esc_neu c _ _ c' D w w' H) t v t' v'.
Definition neutral {G V} (c : code G V) {G' V'} (c' : code G' V') {D w w'} (H : c ≈[w, w'] c') {t t'} := proj2 (esc_neu c _ _ c' D w w' H) t t'.
Theorem E_exp {G V} (c : code G V) : forall G' V' (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') t t1 v t' t1' v', c ≈[w, w'] c' ->
  [t ⤳* t1] -> [t' ⤳* t1'] -> E (rl c _ _ c') D w w' t1 v t1' v' -> E (rl c _ _ c') D w w' t v t' v'.
Proof.
induction c as [G P|G|G so|G l|G G0 w0 so Va a IHa Vf f IHf]; intros G' V' c' D w w' t t1 v t' t1' v' He Hr Hr'; destruct c' as [G' P'|G'|G' so'|G' l'|G' G0' w0' so' Va' a' Vf' f']; try contradiction.
- destruct He as (H1&H2&_); intros [H H']; split; [exact (c_exp _ H1 D hid _ _ _ _ Hr Hr' H)|exact (c_exp _ H2 D hid _ _ _ _ Hr Hr' H')].
- intros [e H]; split; [exact e|exact (nrel_exp _ _ _ _ _ Hr Hr' H)].
- intros [H K]; split; [exact (Pred.cv_exp _ _ _ _ Hr Hr' H)|exact K].
- exact (L_exp L _ _ _ _ _ _ _ Hr Hr').
- destruct He as (e&Ha&Hf); intros H X u b x b' x' Hb Y y.
  destruct (Hf X u _ _ _ _ Hb Y y) as (K1&K2&K3&K4), (H X u _ _ _ _ Hb Y y) as (Q1&Q2&Q3&Q4); cbv zeta in *.
  pose proof (Rh_red _ _ y _ _ (redalg_app (s := so) (u := b) (Rh_red _ _ u _ _ Hr))) as R1; pose proof (Rh_red _ _ y _ _ (redalg_app (s := so') (u := b') (Rh_red _ _ u _ _ Hr'))) as R2.
  split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K1 R1 R2 Q1)|split; [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K2 R1 R2 Q2)|split;
    [exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K3 R1 R2 Q3)|exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K4 R1 R2 Q4)]]].
Qed.

(** ** Symmetry and transitivity without a handle *)
Lemma q_sym {G V} (c : code G V) {G' V'} (c' : code G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} : c ≈[w, w'] c' -> c' ≈[w', w] c.
Proof. intros H; exact (l_eq (laws c) H (l_eq2 (laws c) H H)). Qed.
Lemma q_l {G V} (c : code G V) {G' V'} (c' : code G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} : Eq (rl c _ _ c') D w w' -> Eq (rl c _ _ c) D w w.
Proof. intros H; exact (l_eq2 (laws c) H H). Qed.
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
Proof. intros H K; eexists; exact (l_cl (laws c) (q_l _ _ H) H K). Qed.
Lemma e_from {G V} (c : code G V) {G' V'} (c' : code G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} {t v'} : Eq (rl c _ _ c') D w w' ->
  E (rl c' _ _ c') D w' w' t v' t v' -> exists v, E (rl c _ _ c') D w w' t v t v'.
Proof. intros H K; eexists; exact (l_cr (laws c) (q_l _ _ H) H K). Qed.

(** ** Terms and values are related independently *)
Theorem mix2 {G V} (c : code G V) : forall G' V' (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') t v t' v', c ≈[w, w'] c' ->
  E (rl c _ _ c') D w w' t v t' v' -> E (rl c _ _ c) D w w t v t' v.
Proof.
induction c as [G P|G|G so|G l|G G0 w0 so Va a IHa Vf f IHf]; intros G' V' c' D w w' t g t' g' He H; destruct c' as [G' P'|G'|G' so'|G' l'|G' G0' w0' so' Va' a' Vf' f']; try contradiction.
- destruct H as [H _]; exact (conj H H).
- destruct H as [_ H]; exact (conj eq_refl H).
- destruct H as (H1&H2&_&_); split; [exact H1|split; [exact H2|split; [exact H2|split; auto]]].
- exact (L_mix2 L _ _ _ _ _ H).
- pose proof (e_l _ _ He H) as Hg; pose proof He as (e&Ha&Hf); subst so'.
  intros X u b1 x1 b2 x2 Hb Y y; pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha) as Ha'.
  destruct (e_to a a' Ha' (e_r _ _ (q_l _ _ Ha') Hb)) as [x2' K].
  destruct (Hg X u _ _ _ _ Hb Y y) as (A1&A2&A3&A4), (H X u _ _ _ _ K Y y) as (B1&B2&B3&B4), (Hf X u _ _ _ _ K Y y) as (C1&C2&C3&C4).
  destruct (proj2 (proj2 (q_l _ _ He)) X u _ _ _ _ Hb Y y) as (F1&F2&F3&F4); cbv zeta in *.
  pose proof (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ C1 B1) as M; pose proof (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ C3 B3) as M'.
  split; [exact (e_trans _ _ _ F1 (q_l _ _ C1) A1 M)|split; [exact (e_trans _ _ _ F2 (q_l _ _ C3) A2 M')|split;
    [exact (e_trans _ _ _ F3 (q_l _ _ C1) A3 M)|exact (e_trans _ _ _ F4 (q_l _ _ C3) A4 M')]]].
Qed.
Theorem mix {G V} (c : code G V) : forall G' V' (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') t v t' v', c ≈[w, w'] c' ->
  E (rl c _ _ c') D w w' t v t v' -> E (rl c _ _ c) D w w t v t' v -> E (rl c _ _ c') D w w' t' v t' v'.
Proof.
induction c as [G P|G|G so|G l|G G0 w0 so Va a IHa Vf f IHf]; intros G' V' c' D w w' t g t' g' He H H'; destruct c' as [G' P'|G'|G' so'|G' l'|G' G0' w0' so' Va' a' Vf' f']; try contradiction.
- pose proof (e_r _ _ (q_l _ _ He) H') as [K _]; split; [exact K|exact (proj1 (proj2 (proj2 He) D hid _ _) K)].
- destruct H as [e _], (e_r _ _ (q_l _ _ He) H') as [_ K]; exact (conj e K).
- destruct H as (_&H), (e_r _ _ (q_l _ _ He) H') as [K _]; exact (conj K H).
- exact (L_mix L _ _ _ _ _ H H').
- pose proof (e_r _ _ (q_l _ _ He) H') as Hg; pose proof He as (e&Ha&Hf); subst so'.
  intros X u b1 x1 b2 x2 Hb Y y; pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha) as Ha'; pose proof (q_l _ _ Ha') as Hl.
  destruct (e_from a a' Ha' (e_r _ _ Ha' Hb)) as [x K].
  pose proof (e_trans _ _ _ Ha' (q_sym _ _ Ha') Hb (e_sym _ _ Ha' K)) as Hb'; pose proof (e_l _ _ Ha' K) as K0.
  destruct (Hg X u _ _ _ _ Hb' Y y) as (A1&_&A3&_), (H X u _ _ _ _ K Y y) as (B1&B2&_), (H' X u _ _ _ _ K0 Y y) as (D1&_), (Hf X u _ _ _ _ K Y y) as (C1&C2&_).
  destruct (proj2 (proj2 (q_l _ _ He)) X u _ _ _ _ Hb' Y y) as (F1&_&F3&_); cbv zeta in *.
  pose proof (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ C1 B1 D1) as M; pose proof (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ C2 B2 D1) as M'.
  split; [exact (e_trans _ _ _ F1 C1 A1 M)|split; [exact (e_trans _ _ _ F1 C2 A1 M')|split; [exact (e_trans _ _ _ F3 C1 A3 M)|exact (e_trans _ _ _ F3 C2 A3 M')]]].
Qed.
(* default values of equivalent codes correspond *)
Theorem E_dv {G V} (c : code G V) : forall G' V' (c' : code G' V') D (w : D ⊑ G) (w' : D ⊑ G') t t', c ≈[w, w'] c' ->
  E (rl c _ _ c) D w w t (dv c D w) t' (dv c D w) -> E (rl c _ _ c') D w w' t (dv c D w) t' (dv c' D w').
Proof.
induction c as [G P|G|G so|G l|G G0 w0 so Va a IHa Vf f IHf]; intros G' V' c' D w w' t t' He H; destruct c' as [G' P'|G'|G' so'|G' l'|G' G0' w0' so' Va' a' Vf' f']; try contradiction; try exact H.
- destruct H as [K _]; split; [exact K|exact (proj1 (proj2 (proj2 He) D hid _ _) K)].
- pose proof He as (e&Ha&Hf); subst so'.
  intros X u b1 x1 b2 x2 Hb Y y; pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha) as Ha'.
  destruct (e_from a a' Ha' (e_r _ _ Ha' Hb)) as [x K].
  pose proof (e_trans _ _ _ Ha' (q_sym _ _ Ha') Hb (e_sym _ _ Ha' K)) as Hb'; pose proof (e_l _ _ Ha' K) as K0.
  destruct (H X u _ _ _ _ Hb' Y y) as (A1&_&A3&_), (H X u _ _ _ _ K0 Y y) as (D1&_), (Hf X u _ _ _ _ K Y y) as (C1&C2&_).
  destruct (proj2 (proj2 (q_l _ _ He)) X u _ _ _ _ Hb' Y y) as (F1&_&F3&_).
  cbn [dv] in *; cbv zeta in *; rewrite !rv_dv in *.
  pose proof (e_r _ _ F1 A1) as Q.
  pose proof (IHf _ _ _ _ _ _ _ _ _ _ _ _ C1 Q) as M; pose proof (IHf _ _ _ _ _ _ _ _ _ _ _ _ C2 Q) as M'.
  split; [exact (e_trans _ _ _ F1 C1 A1 M)|split; [exact (e_trans _ _ _ F1 C2 A1 M')|split; [exact (e_trans _ _ _ F3 C1 A3 M)|exact (e_trans _ _ _ F3 C2 A3 M')]]].
Qed.
End Codes.
Arguments Eq {G V G' V'}. Arguments E {G V G' V'}.
Arguments mix {L G V} c {G' V'} c' {D w w' t v t' v'}. Arguments mix2 {L G V} c {G' V'} c' {D w w' t v t' v'}. Arguments E_dv {L G V} c {G' V'} c' {D w w' t t'}.
Arguments l_eq {L G V c} _ {D w G1 V1 c1 w1 G2 V2 c2 w2}. Arguments l_eq2 {L G V c} _ {D w G1 V1 c1 w1 G2 V2 c2 w2}.

(** * Two levels *)
Definition no_leaf : leaf.
Proof.
refine {| lf := Empty_set; LV := fun _ => unit; Ld := fun _ => tt; Lr := fun _ _ _ v => v; LE := fun _ t _ t' _ => cv t t' |}; try reflexivity.
- intros D t _ t' _; apply cv_sym.
- intros D t _ t' _ t'' _; apply cv_trans.
- intros D X u t _ t' _; apply cv_Rh.
- auto.
- intros D; apply Pred.N0_esc.
- intros D t [] t' [] _ H; exact (cv_trans _ _ _ (cv_sym _ _ H) H).
- auto.
- intros D t t1 _ t' t1' _; apply Pred.cv_exp.
Defined.
Notation scode := (code no_leaf).
(* restriction of a small code *)
Definition rc {L D G} (u : D ⊑ G) {V} (c : code L G V) : code L D (fun X y => V X (y ∘ u)) := match c in code _ G V return forall u : D ⊑ G, code L D (fun X y => V X (y ∘ u)) with
| cS _ _ P => fun u => cS L D (rst u P) | cN _ _ => fun _ => cN L D | cT _ _ so => fun _ => cT L D so | cL _ _ l => fun _ => cL L D l
| cP _ _ G0 w0 so Va a Vf f => fun u => cP L D G0 (u ∘ w0) so Va a Vf f end u.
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
Proof. intros H; exact (l_eq (laws L c) H (l_eq2 (laws L c) H H)). Qed.

(* the values of U: small codes *)
Record Uval (D : context) := mkU { Uv : forall X, X ⊑ D -> Type; Uc : scode D Uv }.
Arguments mkU {D Uv}. Arguments Uv {D}. Arguments Uc {D}.
Definition U_leaf : leaf.
Proof.
refine {| lf := unit; LV := Uval; Ld := fun D => mkU (cS no_leaf D N0);
  Lr := fun D X u v => mkU (rc u (Uc v));
  LE := fun D t S t' S' => cv t t' /\ Eq (rl no_leaf (Uc S) _ _ (Uc S')) D hid hid |}.
- intros D [V c]; destruct c; reflexivity.
- intros D X Y u y [V c]; destruct c; reflexivity.
- intros D t S t' S' [H K]; split; [now apply cv_sym|now apply Eq_sym].
- intros D t S t' S' t'' S'' [H K] [H' K']; split; [exact (cv_trans _ _ _ H H')|].
  exact (l_eq (laws _ (Uc S')) (Eq_sym _ _ _ _ _ _ _ _ _ _ K) K').
- intros D X u t [V c] t' [V' c'] [H K]; split; [now apply cv_Rh|]; cbn in *.
  apply (Eq_rc _ _ _ _ _ _ _ _ u _ hid _ hid u); exact (Eq_rst _ _ _ _ _ _ _ _ _ u K).
- reflexivity.
- intros D t S t' S' H; exact (proj1 H).
- intros D t t' H; split; [now apply Pred.N0_esc|split; [apply N0_cand|split; [apply N0_cand|split; auto]]].
- intros D t S t' S2 [_ K] [H _]; exact (conj (cv_trans _ _ _ (cv_sym _ _ H) H) K).
- intros D t S t' S' [H K]; exact (conj H (l_eq2 (laws _ (Uc S)) K K)).
- intros D t t1 S t' t1' S' Hr Hr' [H K]; split; [exact (Pred.cv_exp _ _ _ _ Hr Hr' H)|exact K].
Defined.
Notation bcode := (code U_leaf).

(* decoding: a small code is a code, with the same values *)
Fixpoint El {G V} (c : scode G V) : bcode G V := match c with
| cS _ G P => cS _ G P | cN _ G => cN _ G | cT _ G so => cT _ G so | cL _ G l => match l with end
| cP _ G G0 w0 so Va a Vf f => cP _ G G0 w0 so Va (El a) Vf (fun D w b v => El (f D w b v)) end.
Lemma rv_El G V (c : scode G V) D w X u v : rv U_leaf (El c) D w X u v = rv no_leaf c D w X u v.
Proof. destruct c as [| | |? []|]; reflexivity. Qed.
Theorem El_iff G V (c : scode G V) : forall G' V' (c' : scode G' V') D w w',
  (Eq (rl _ (El c) _ _ (El c')) D w w' <-> Eq (rl _ c _ _ c') D w w') /\
  (forall t v t' v', E (rl _ (El c) _ _ (El c')) D w w' t v t' v' <-> E (rl _ c _ _ c') D w w' t v t' v').
Proof.
induction c as [G P|G|G so|G []|G G0 w0 so Va a IHa Vf f IHf]; intros G' V' c' D w w'; destruct c' as [G' P'|G'|G' so'|G' []|G' G0' w0' so' Va' a' Vf' f']; try (split; intros; reflexivity).
split; [|intros t g t' g']; cbn [El rl Eq E].
- split; intros (e&Ha&H); (split; [exact e|split; [now apply IHa|]]); intros X u b v b' v' Hb Y y; apply (IHa _ _ a' X) in Hb; destruct (H X u b v b' v' Hb Y y) as (H1&H2&H3&H4);
    rewrite ?rv_El in *; cbv zeta; (split; [now apply IHf|split; [now apply IHf|split; [now apply IHf|now apply IHf]]]).
- split; intros H X u b v b' v' Hb Y y; apply (IHa _ _ a' X) in Hb; destruct (H X u b v b' v' Hb Y y) as (H1&H2&H3&H4);
    rewrite ?rv_El in *; cbv zeta; (split; [now apply IHf|split; [now apply IHf|split; [now apply IHf|now apply IHf]]]).
Qed.

(** * PROP : U, and types whose codomain has no fixed kind *)
Notation ok L c := (Eq (rl L c _ _ c) _ hid hid).
(* PROP is an element of U *)
Lemma PROP_U G : LE U_leaf G (tSort prop) (mkU (cT no_leaf G prop)) (tSort prop) (mkU (cT no_leaf G prop)).
Proof. split; [apply Pred.cv_dnf; constructor|reflexivity]. Qed.
(* Pi (X : U), X: the value of an element at X := PROP is a candidate *)
Definition PiUX G : bcode G _ := cP U_leaf G G hid set _ (cL U_leaf G tt) (fun D w b (S : Uval D) X u => Uv S X u) (fun D w b (S : Uval D) => El (Uc S)).
Lemma PiUX_ok G : ok U_leaf (PiUX G).
Proof.
split; [reflexivity|split; [exact I|]]; intros X u b [V c] b' [V' c'] [_ K] Y y; cbn in K; cbv zeta; cbn [rv U_leaf Lr Uc].
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y K) as K'.
split; [exact (proj2 (proj1 (El_iff _ _ _ _ _ _ _ _ _)) K')|split; [apply El_iff, (Eq_rcr _ _ _ _ _ _ _ _ y _ hid y); exact K'|split; [apply El_iff, (Eq_rcl _ _ _ _ _ _ _ _ y _ hid y); exact K'|apply El_iff, (Eq_rc _ _ _ _ _ _ _ _ y _ hid _ hid y); exact K']]].
Qed.
Check (fun G (g : (fun D (w : D ⊑ G) => forall X (u : X ⊑ D) (b : term) (S : Uval X), Uv S X hid) G hid) =>
  g G hid (tSort prop) (mkU (cT no_leaf G prop)) : rel G).
(* Pi (n : N), T n, where T 0 = PROP and T (S _) = N: small, hence in U *)
Definition Tn D (v : num) : Uval D := match v with
| vZ => mkU (cT no_leaf D prop) | vS _ => mkU (cN no_leaf D) | vN => mkU (cS no_leaf D N0) end.
Definition PiNT G : scode G _ := cP no_leaf G G hid set _ (cN no_leaf G) _ (fun D w b v => Uc (Tn D v)).
Lemma PiNT_ok G : ok no_leaf (PiNT G).
Proof.
split; [reflexivity|split; [exact I|]]; intros X u b v b' v' [e _] Y y; cbn in e; subst v'.
assert (T : cand (@N0 Y) /\ cand (@N0 Y) /\ eqr (@N0 Y) N0) by (split; [apply N0_cand|split; [apply N0_cand|split; auto]]).
destruct v; cbv zeta; [repeat split|repeat split|exact (conj T (conj T (conj T T)))].
Qed.
(* impredicativity: Pi (X : PROP), X is a small type without values, i.e. a proposition *)
Definition PiPX G : scode G _ := cP no_leaf G G hid set _ (cT no_leaf G prop) _ (fun D w b (C : rel D) => cS no_leaf D C).
Lemma PiPX_ok G : ok no_leaf (PiPX G).
Proof.
split; [reflexivity|split; [reflexivity|]]; intros X u b C b' C' (_&H&H'&He) Y y; cbv zeta.
pose proof (cand_rst _ _ y _ H) as K; pose proof (cand_rst _ _ y _ H') as K'; pose proof (eqr_rst _ _ y _ _ He) as Ke.
split; [exact (conj K (conj K' Ke))|split; [exact (conj K (conj K' Ke))|split; exact (conj K (conj K' Ke))]].
Qed.
(* an element of U -> U that is not neutral: the identity *)
Definition UU G : bcode G _ := cP U_leaf G G hid set _ (cL U_leaf G tt) _ (fun D _ _ _ => cL U_leaf D tt).
Lemma UU_ok G : ok U_leaf (UU G). Proof. split; [reflexivity|split; [exact I|intros; repeat split]]. Qed.
Lemma idU G : E (rl U_leaf (UU G) _ _ (UU G)) G hid hid (tLambda U set (tRel 0)) (fun X u b S => S) (tLambda U set (tRel 0)) (fun X u b S => S).
Proof.
intros X u b S b' S' Hb Y y.
assert (Hr : forall c, [Rh y (tApp (Rh u (tLambda U set (tRel 0))) c set) ⤳* Rh y c]) by (intros c; apply Rh_red, redalg_one_step; exact BRed).
pose proof (L_exp U_leaf Y _ _ _ _ _ _ (Hr b) (Hr b') (L_mono U_leaf _ _ y _ _ _ _ Hb)) as K.
split; [exact K|split; [exact K|split; exact K]].
Qed.
(* reducible elements normalize, at large codes whose codomain has no fixed kind *)
Lemma PiUX_esc G t g : E (rl U_leaf (PiUX G) _ _ (PiUX G)) G hid hid t g t g -> cv t t.
Proof. exact (escape U_leaf (PiUX G) (PiUX G) (PiUX_ok G)). Qed.
(* a variable of type Pi (X : U), X, applied to PROP, is a proposition: that of neutrals *)
Lemma PiUX_var G n : E (rl U_leaf (PiUX G) _ _ (PiUX G)) G hid hid (tRel n) (dv U_leaf (PiUX G) G hid) (tRel n) (dv U_leaf (PiUX G) G hid).
Proof. exact (neutral U_leaf (PiUX G) (PiUX G) (PiUX_ok G) (Pred.N0_var n)). Qed.
Check (fun G => eq_refl : dv U_leaf (PiUX G) G hid G hid (tSort prop) (mkU (cT no_leaf G prop)) = @N0 G).
Print Assumptions esc_neu. Print Assumptions E_exp. Print Assumptions idU. Print Assumptions PiUX_var.
Print Assumptions laws. Print Assumptions El_iff. Print Assumptions PROP_U. Print Assumptions PiUX_ok. Print Assumptions PiNT_ok. Print Assumptions PiPX_ok.
