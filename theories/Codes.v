(* Dependent codes for semantic types, indexed by their sort, their values, and the canonical relation between the values of two codes. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Export Values.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, cv_ren, sc, bot, bot_dec).
Set Universe Polymorphism.
Set Primitive Projections.

(** * The neutral types: elements are neutral *)
Definition Et D t t' : Prop := Basics.N0r D t t'.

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
  L_esc : forall D t v t' v', LE D t v t' v' -> cv D t t';
  L_ne : forall D t t', Basics.N0r D t t' -> LE D t (Ld D) t' (Ld D);
  L_mix : forall D t v t' v2, LE D t v t v2 -> LE D t v t' v -> LE D t' v t' v2;
  L_mix2 : forall D t v t' v', LE D t v t' v' -> LE D t v t' v;
  L_exp : forall D t t1 v t' t1' v', sc D t -> sc D t' -> [t ⤳* t1] -> [t' ⤳* t1'] -> LE D t1 v t1' v' -> LE D t v t' v';
  (* completeness: in open worlds, terms with the same normal form have related values *)
  L_cpl : forall D t v t' v', bot D -> LE D t v t v -> LE D t' v' t' v' -> cv D t t' -> LE D t v t' v' }.

(* Values of dependent pairs: a presheaf of first components, and a second component. The type of the latter depends on a
   term for the first projection, which a value does not determine: so it is defined on any representative of it, among
   those allowed by a predicate [gR], which is part of the value. *)
#[universes(cumulative)] Record sgv {D : context} (VA : forall X, X ⊑ D -> Type) (KA : forall X (u : X ⊑ D), term -> VA X u -> Prop)
  (VB : forall X (u : X ⊑ D) b (v : VA X u), KA X u b v -> Type) := mkG {
  g1 : forall X (u : X ⊑ D), VA X u;
  gR : forall X (u : X ⊑ D), term -> Prop;
  g2 : forall X (u : X ⊑ D) b (k : KA X u b (g1 X u)), gR X u b -> VB X u b (g1 X u) k }.
Arguments mkG {D VA KA VB}. Arguments g1 {D VA KA VB}. Arguments gR {D VA KA VB}. Arguments g2 {D VA KA VB}.

Section Codes.
Context (L : leaf).
(* Small induction-recursion: a code is indexed by its presheaf of values, and by its sort: those of propositions are truth values. The codomain of a product, and its elements,
   are only defined on valid arguments. Validity is a relation defined on codes, after them: so a product stores an
   arbitrary predicate [K] on arguments, and the equivalence of codes forces it to be validity. *)
#[universes(cumulative)] Inductive code : sort -> forall G, (forall D, D ⊑ G -> Type) -> Type :=
| cE G : code set G (fun _ _ => unit)
| cS G (P : prp G) : code prop G (fun _ _ => unit)
| cN G : code set G (fun _ _ => num)
| cT G : code set G (fun D _ => prp D)
| cL G (l : lf L) : code set G (fun D _ => LV L D)
| cP G G0 (w0 : G ⊑ G0) (so : sort) (Va : forall D, D ⊑ G0 -> Type) (a : code so G0 Va)
    (K : forall D (w : D ⊑ G0), term -> Va D w -> Prop)
    (Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w), K D w b v -> forall X, X ⊑ D -> Type) (f : forall D w b v k, code set D (Vf D w b v k)) :
    code set G (fun D w => forall X (u : X ⊑ D) b (v : Va X (u ∘ w ∘ w0)) (k : K X (u ∘ w ∘ w0) b v), Vf X (u ∘ w ∘ w0) b v k X hid)
| cG G G0 (w0 : G ⊑ G0) (Va : forall D, D ⊑ G0 -> Type) (a : code set G0 Va)
    (K : forall D (w : D ⊑ G0), term -> Va D w -> Prop)
    (Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w), K D w b v -> forall X, X ⊑ D -> Type) (f : forall D w b v k, code set D (Vf D w b v k)) :
    code set G (fun D w => sgv (fun X (u : X ⊑ D) => Va X (u ∘ w ∘ w0)) (fun X u b v => K X (u ∘ w ∘ w0) b v) (fun X u b v k => Vf X (u ∘ w ∘ w0) b v k X hid)).

Fixpoint dv {s G V} (c : code s G V) : forall D (w : D ⊑ G), V D w := match c with
| cE _ => fun _ _ => tt | cS _ _ => fun _ _ => tt | cN _ => fun _ _ => vN | cT _ => fun D _ => @pbot D | cL _ _ => fun D _ => Ld L D
| cP _ _ w0 _ _ _ _ _ f => fun D w X u b v k => dv (f X _ b v k) X hid
| cG _ _ w0 _ a _ _ f => fun D w => mkG (fun X u => dv a X (u ∘ w ∘ w0)) (fun _ _ _ => True) (fun X u b k _ => dv (f X _ b _ k) X hid) end.
Definition rv {s G V} (c : code s G V) : forall D (w : D ⊑ G) X (u : X ⊑ D), V D w -> V X (u ∘ w) := match c with
| cE _ => fun _ _ _ _ v => v | cS _ _ => fun _ _ _ _ v => v | cN _ => fun _ _ _ _ v => v | cT _ => fun _ _ _ u v => rst u v | cL _ _ => fun D _ X u v => Lr L D X u v
| cP _ _ _ _ _ _ _ _ _ => fun D w X u g Y y => g Y (y ∘ u)
| cG _ _ _ _ _ _ _ _ => fun D w X u g => mkG (fun Y y => g1 g Y (y ∘ u)) (fun Y y => gR g Y (y ∘ u)) (fun Y y => g2 g Y (y ∘ u)) end.

Record rels {G} (V : forall D, D ⊑ G -> Type) {G'} (V' : forall D, D ⊑ G' -> Type) := {
  Eq : forall D (w : D ⊑ G) (w' : D ⊑ G'), Prop;
  E : forall D (w : D ⊑ G) (w' : D ⊑ G'), term -> V D w -> term -> V' D w' -> Prop }.
Arguments Eq {G V G' V'}. Arguments E {G V G' V'}.
Definition no {G V G' V'} : @rels G V G' V' := {| Eq := fun _ _ _ => False; E := fun _ _ _ _ _ _ _ => False |}.
(* the domains of two products are the arguments related to something *)
Definition Ks {G V G' V'} (R : @rels G V G' V') (K : forall D (w : D ⊑ G), term -> V D w -> Prop) (K' : forall D (w : D ⊑ G'), term -> V' D w -> Prop) D w w' : Prop :=
  (forall X (u : X ⊑ D) b v, K X (u ∘ w) b v <-> exists b' v', E R X (u ∘ w) (u ∘ w') b v b' v') /\
  (forall X (u : X ⊑ D) b' v', K' X (u ∘ w') b' v' <-> exists b v, E R X (u ∘ w) (u ∘ w') b v b' v').
Fixpoint rl {s G V} (c : code s G V) : forall {s'} G' V' (c' : code s' G' V'), rels V V' := match c in code _ G V return forall s' G' V', code s' G' V' -> rels V V' with
| cE G => fun s' G' V' c' => match c' in code _ G' V' return rels (fun D (_ : D ⊑ G) => unit) V' with
  | cE _ => {| Eq := fun _ _ _ => True; E := fun D _ _ t _ t' _ => Et D t t' |}
  | _ => no end
| cS G P => fun s' G' V' c' => match c' in code _ G' V' return rels (fun D (_ : D ⊑ G) => unit) V' with
  | cS _ P' => {| Eq := fun D w w' => tv (rst w P) /\ tv (rst w' P') /\ eqp (rst w P) (rst w' P'); E := fun D w w' _ _ _ _ => P D w /\ P' D w' |}
  | _ => no end
| cN G => fun s' G' V' c' => match c' in code _ G' V' return rels (fun D (_ : D ⊑ G) => num) V' with
  | cN G' => @Build_rels G (fun D _ => num) G' (fun D _ => num) (fun _ _ _ => True) (fun D _ _ t v t' v' => v = v' /\ nrel D v t t')
  | _ => no end
| cT G => fun s' G' V' c' => match c' in code _ G' V' return rels (fun D (_ : D ⊑ G) => prp D) V' with
  | cT _ => {| Eq := fun _ _ _ => True; E := fun D _ _ t C t' C' => cv D t t' /\ tv C /\ tv C' /\ eqp C C' |}
  | _ => no end
| cL G l => fun s' G' V' c' => match c' in code _ G' V' return rels (fun D (_ : D ⊑ G) => LV L D) V' with
  | cL _ _ => {| Eq := fun _ _ _ => True; E := fun D _ _ t v t' v' => LE L D t v t' v' |}
  | _ => no end
| cP G G0 w0 so Va a K Vf f => fun s' G' V' c' =>
  match c' in code _ G' V' return rels (fun D (w : D ⊑ G) => forall X (u : X ⊑ D) b (v : Va X (u ∘ w ∘ w0)) (k : K X (u ∘ w ∘ w0) b v), Vf X (u ∘ w ∘ w0) b v k X hid) V' with
  | cP _ G0' w0' so' Va' a' K' Vf' f' =>
    {| Eq := fun D w w' => so = so' /\ Eq (rl a _ _ a') D (w ∘ w0) (w' ∘ w0') /\ Ks (rl a _ _ a') K K' D (w ∘ w0) (w' ∘ w0') /\
         forall X (u : X ⊑ D) b v b' v', E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b v b' v' -> forall Y (y : Y ⊑ X) k k1 k' k1',
           let c := f X (u ∘ w ∘ w0) b v k in let c1 := f Y (y ∘ u ∘ w ∘ w0) (Rh y b) (rv a _ _ _ y v) k1 in
           let c' := f' X (u ∘ w' ∘ w0') b' v' k' in let c1' := f' Y (y ∘ u ∘ w' ∘ w0') (Rh y b') (rv a' _ _ _ y v') k1' in
           Eq (rl c _ _ c') Y y y /\ Eq (rl c _ _ c1') Y y hid /\ Eq (rl c1 _ _ c') Y hid y /\ Eq (rl c1 _ _ c1') Y hid hid;
       E := fun D w w' t g t' g' =>
         forall X (u : X ⊑ D) b v b' v', E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b v b' v' -> forall Y (y : Y ⊑ X) k k1 k' k1',
           let c := f X (u ∘ w ∘ w0) b v k in let c1 := f Y (y ∘ u ∘ w ∘ w0) (Rh y b) (rv a _ _ _ y v) k1 in
           let c' := f' X (u ∘ w' ∘ w0') b' v' k' in let c1' := f' Y (y ∘ u ∘ w' ∘ w0') (Rh y b') (rv a' _ _ _ y v') k1' in
           let T := Rh y (tApp (Rh u t) b so) in let T' := Rh y (tApp (Rh u t') b' so') in
           let h := rv c X hid Y y (g X u b v k) in let h1 := g Y (y ∘ u) (Rh y b) (rv a _ _ _ y v) k1 in
           let h' := rv c' X hid Y y (g' X u b' v' k') in let h1' := g' Y (y ∘ u) (Rh y b') (rv a' _ _ _ y v') k1' in
           E (rl c _ _ c') Y y y T h T' h' /\ E (rl c _ _ c1') Y y hid T h T' h1' /\
           E (rl c1 _ _ c') Y hid y T h1 T' h' /\ E (rl c1 _ _ c1') Y hid hid T h1 T' h1' |}
  | _ => no end
(* the equivalence is that of products, so that its theory applies *)
| cG G G0 w0 Va a K Vf f => fun s' G' V' c' =>
  match c' in code _ G' V' return rels (fun D (w : D ⊑ G) => sgv (fun X (u : X ⊑ D) => Va X (u ∘ w ∘ w0)) (fun X u b v => K X (u ∘ w ∘ w0) b v) (fun X u b v k => Vf X (u ∘ w ∘ w0) b v k X hid)) V' with
  | cG _ G0' w0' Va' a' K' Vf' f' =>
    {| Eq := fun D w w' => set = set /\ Eq (rl a _ _ a') D (w ∘ w0) (w' ∘ w0') /\ Ks (rl a _ _ a') K K' D (w ∘ w0) (w' ∘ w0') /\
         forall X (u : X ⊑ D) b v b' v', E (rl a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b v b' v' -> forall Y (y : Y ⊑ X) k k1 k' k1',
           let c := f X (u ∘ w ∘ w0) b v k in let c1 := f Y (y ∘ u ∘ w ∘ w0) (Rh y b) (rv a _ _ _ y v) k1 in
           let c' := f' X (u ∘ w' ∘ w0') b' v' k' in let c1' := f' Y (y ∘ u ∘ w' ∘ w0') (Rh y b') (rv a' _ _ _ y v') k1' in
           Eq (rl c _ _ c') Y y y /\ Eq (rl c _ _ c1') Y y hid /\ Eq (rl c1 _ _ c') Y hid y /\ Eq (rl c1 _ _ c1') Y hid hid;
       E := fun D w w' t g t' g' =>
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
Notation "c ≈[ w , w' ] c'" := (Eq (rl c _ _ c') _ w w') (at level 70).

Lemma Eq_rst {s G V} (c : code s G V) : forall {s'} G' V' (c' : code s' G' V') D (w : D ⊑ G) (w' : D ⊑ G') X (u : X ⊑ D), c ≈[w, w'] c' -> c ≈[u ∘ w, u ∘ w'] c'.
Proof.
induction c as [G|G P|G|G|G l|G G0 w0 so Va a IHa K Vf f IHf|G G0 w0 Va a IHa K Vf f IHf]; intros s' G' V' c' D w w' X u H; destruct c'; try exact H.
- destruct H as (H1&H2&H3); split; [exact (tv_rst _ _ u _ H1)|split; [exact (tv_rst _ _ u _ H2)|exact (eqp_rst _ _ u _ _ H3)]].
- destruct H as (H1&H2&[S1 S2]&H3); split; [exact H1|split; [exact (IHa _ _ _ _ _ _ _ _ u H2)|split; [split|]]].
  + intros Y y; exact (S1 Y (y ∘ u)).
  + intros Y y; exact (S2 Y (y ∘ u)).
  + intros Y y; exact (H3 Y (y ∘ u)).
- destruct H as (H1&H2&[S1 S2]&H3); split; [exact H1|split; [exact (IHa _ _ _ _ _ _ _ _ u H2)|split; [split|]]].
  + intros Y y; exact (S1 Y (y ∘ u)).
  + intros Y y; exact (S2 Y (y ∘ u)).
  + intros Y y; exact (H3 Y (y ∘ u)).
Qed.
Lemma E_rst {s G V} (c : code s G V) {s'} G' V' (c' : code s' G' V') D (w : D ⊑ G) (w' : D ⊑ G') X (u : X ⊑ D) t v t' v' : c ≈[w, w'] c' ->
  E (rl c _ _ c') D w w' t v t' v' -> E (rl c _ _ c') X (u ∘ w) (u ∘ w') (Rh u t) (rv c _ _ _ u v) (Rh u t') (rv c' _ _ _ u v').
Proof.
intros He H; destruct c as [G|G P|G|G|G l|G G0 w0 so Va a K Vf f|G G0 w0 Va a K Vf f], c' as [G'|G' P'|G'|G'|G' l'|G' G0' w0' so' Va' a' K' Vf' f'|G' G0' w0' Va' a' K' Vf' f']; try contradiction.
- exact (Basics.N0_ren _ _ _ _ _ H).
- destruct He as (H1&H2&H3), H as [K K']; split; [exact (p_mono _ H1 D hid X u K)|exact (p_mono _ H2 D hid X u K')].
- destruct H as [H1 H2]; split; [exact H1|now apply nrel_mono].
- destruct H as (H1&H2&H3&H4); split; [now apply cv_Rh|split; [now apply tv_rst|split; [now apply tv_rst|now apply eqp_rst]]].
- now apply L_mono.
- intros Y y b x b' x' Hb Z z; cbn zeta; rewrite !Rh_comp; exact (H Y (y ∘ u) b x b' x' Hb Z z).
- destruct H as (A&B&B'&C); split; [|split; [|split]].
  + intros Y y Z z; cbv zeta; rewrite !Rh_comp; exact (A Y (y ∘ u) Z z).
  + intros Y y b; rewrite Rh_comp; exact (B Y (y ∘ u) b).
  + intros Y y b; rewrite Rh_comp; exact (B' Y (y ∘ u) b).
  + intros Y y b b'; rewrite !Rh_comp; intros Hb Hb' Z z; rewrite !Rh_comp; exact (C Y (y ∘ u) b b' Hb Hb' Z z).
Qed.
Lemma E_hid {s s' X V V'} (c : code s X V) (c' : code s' X V') t v t' v' : E (rl c _ _ c') X hid hid (Rh (@hid X) t) (rv c X hid X hid v) (Rh (@hid X) t') (rv c' X hid X hid v') ->
  E (rl c _ _ c') X hid hid t v t' v'.
Proof.
rewrite !Rh_id; intros H; destruct c, c'; try exact H.
cbn in H; rewrite !Lr_id in H; exact H.
Qed.

Lemma Rh_app D X (u : X ⊑ D) Y (y : Y ⊑ X) t b so : Rh y (tApp (Rh u t) b so) = tApp (Rh (y ∘ u) t) (Rh y b) so.
Proof. rewrite <- Rh_comp; reflexivity. Qed.

(* the laws, with the casts: as those of products rely on the laws of the domain, both are defined at the same time *)
Record Law@{v w | +} {s G} {V : forall D, D ⊑ G -> Type@{v}} (c : code@{v v w v w} s G V) : Type := {
  l_eq2 : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code@{v v w v w} s1 G1 V1) w1 {s2} G2 V2 (c2 : code@{v v w v w} s2 G2 V2) w2, c ≈[w, w1] c1 -> c2 ≈[w2, w1] c1 -> c ≈[w, w2] c2;
  l_eq : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code@{v v w v w} s1 G1 V1) w1 {s2} G2 V2 (c2 : code@{v v w v w} s2 G2 V2) w2, c ≈[w, w1] c1 -> c ≈[w, w2] c2 -> c1 ≈[w1, w2] c2;
  l_sym : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code@{v v w v w} s1 G1 V1) w1 {s2} G2 V2 (c2 : code@{v v w v w} s2 G2 V2) w2 t v t' v', c ≈[w, w1] c1 -> c ≈[w, w2] c2 ->
    E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c1) D w2 w1 t' v' t v;
  l_trans : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code@{v v w v w} s1 G1 V1) w1 {s2} G2 V2 (c2 : code@{v v w v w} s2 G2 V2) w2 {s3} G3 V3 (c3 : code@{v v w v w} s3 G3 V3) w3 t v t' v' t'' v'',
    c ≈[w, w1] c1 -> c ≈[w, w2] c2 -> c ≈[w, w3] c3 ->
    E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c3) D w2 w3 t' v' t'' v'' -> E (rl c1 _ _ c3) D w1 w3 t v t'' v'';
  up : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code@{v v w v w} s1 G1 V1) w1, c ≈[w, w1] c1 -> V D w -> V1 D w1;
  dn : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code@{v v w v w} s1 G1 V1) w1, c ≈[w, w1] c1 -> V1 D w1 -> V D w;
  l_up : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code@{v v w v w} s1 G1 V1) w1 (H : c ≈[w, w1] c1) t v,
    E (rl c _ _ c) D w w t v t v -> E (rl c _ _ c1) D w w1 t v t (up D w G1 V1 c1 w1 H v);
  l_dn : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code@{v v w v w} s1 G1 V1) w1 (H : c ≈[w, w1] c1) t v,
    E (rl c1 _ _ c1) D w1 w1 t v t v -> E (rl c _ _ c1) D w w1 t (dn D w G1 V1 c1 w1 H v) t v;
  (* terms and values are related independently *)
  l_mix2 : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code@{v v w v w} s1 G1 V1) w1 t v t' v', c ≈[w, w1] c1 -> E (rl c _ _ c1) D w w1 t v t' v' -> E (rl c _ _ c) D w w t v t' v;
  l_mix : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code@{v v w v w} s1 G1 V1) w1 t v t' v', c ≈[w, w1] c1 ->
    E (rl c _ _ c1) D w w1 t v t v' -> E (rl c _ _ c) D w w t v t' v -> E (rl c _ _ c1) D w w1 t' v t' v' }.
Arguments l_eq2 {s G V c} _ {D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2}. Arguments l_eq {s G V c} _ {D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2}.
Arguments l_sym {s G V c} _ {D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 t v t' v'}. Arguments l_trans {s G V c} _ {D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 s3 G3 V3 c3 w3 t v t' v' t'' v''}.
Arguments up {s G V c} _ {D w s1 G1 V1 c1 w1}. Arguments dn {s G V c} _ {D w s1 G1 V1 c1 w1}. Arguments l_up {s G V c} _ {D w s1 G1 V1 c1 w1} H {t v}. Arguments l_dn {s G V c} _ {D w s1 G1 V1 c1 w1} H {t v}.
Arguments l_mix2 {s G V c} _ {D w s1 G1 V1 c1 w1 t v t' v'}. Arguments l_mix {s G V c} _ {D w s1 G1 V1 c1 w1 t v t' v'}.

Section Handle.
Context {s G V} (c : code s G V) (H : Law c).
Lemma h_refl {D} {w : D ⊑ G} {s1 G1 V1} {c1 : code s1 G1 V1} {w1} : c ≈[w, w1] c1 -> c ≈[w, w] c. Proof. intros K; exact (l_eq2 H K K). Qed.
Lemma h_l {D} {w : D ⊑ G} {s1 G1 V1} {c1 : code s1 G1 V1} {w1 s2 G2 V2} {c2 : code s2 G2 V2} {w2 t v t' v'} : c ≈[w, w1] c1 -> c ≈[w, w2] c2 ->
  E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c1 _ _ c1) D w1 w1 t v t v.
Proof. intros H1 H2 K; exact (l_trans H H1 H2 H1 K (l_sym H H1 H2 K)). Qed.
Lemma h_r {D} {w : D ⊑ G} {s1 G1 V1} {c1 : code s1 G1 V1} {w1 s2 G2 V2} {c2 : code s2 G2 V2} {w2 t v t' v'} : c ≈[w, w1] c1 -> c ≈[w, w2] c2 ->
  E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c2) D w2 w2 t' v' t' v'.
Proof. intros H1 H2 K; exact (l_trans H H2 H1 H2 (l_sym H H1 H2 K) K). Qed.
(* a value of the handle related to a given one *)
Lemma h_h {D} {w : D ⊑ G} {s1 G1 V1} {c1 : code s1 G1 V1} {w1 s2 G2 V2} {c2 : code s2 G2 V2} {w2 t v t' v'} : c ≈[w, w1] c1 -> c ≈[w, w2] c2 ->
  E (rl c1 _ _ c2) D w1 w2 t v t' v' -> exists x, E (rl c _ _ c1) D w w1 t x t v /\ E (rl c _ _ c2) D w w2 t x t' v'.
Proof. intros H1 H2 K; exists (dn H H1 v); pose proof (l_dn H H1 (h_l H1 H2 K)) as M; split; [exact M|exact (l_trans H (h_refl H1) H1 H2 M K)]. Qed.
Lemma h_s {D} {w : D ⊑ G} {s1 G1 V1} {c1 : code s1 G1 V1} {w1} : c ≈[w, w1] c1 -> c1 ≈[w1, w] c. Proof. intros K; exact (l_eq H K (h_refl K)). Qed.
Lemma h_tr {D} {w : D ⊑ G} {s1 G1 V1} {c1 : code s1 G1 V1} {w1 s2 G2 V2} {c2 : code s2 G2 V2} {w2} : Law c1 -> c ≈[w, w1] c1 -> c1 ≈[w1, w2] c2 -> c ≈[w, w2] c2.
Proof. intros H1 K K'; exact (l_eq2 H K (l_eq H1 K' (l_eq2 H1 K' K'))). Qed.
(* the points related to a given one *)
Definition In {D} (w : D ⊑ G) t0 x0 {s1 G1 V1} (c1 : code s1 G1 V1) w1 t v := c ≈[w, w1] c1 /\ E (rl c _ _ c1) D w w1 t0 x0 t v.
Section In.
Context {D} {w : D ⊑ G} {t0 : term} {x0 : V D w}.
Lemma In_E {s1 G1 V1} {c1 : code s1 G1 V1} {w1 s2 G2 V2} {c2 : code s2 G2 V2} {w2 t v t' v'} : In w t0 x0 c1 w1 t v -> In w t0 x0 c2 w2 t' v' -> E (rl c1 _ _ c2) D w1 w2 t v t' v'.
Proof. intros [H1 M1] [H2 M2]; exact (l_trans H H1 (h_refl H1) H2 (l_sym H (h_refl H1) H1 M1) M2). Qed.
Lemma In_ext {s1 G1 V1} {c1 : code s1 G1 V1} {w1 s2 G2 V2} {c2 : code s2 G2 V2} {w2 t v t' v'} : In w t0 x0 c1 w1 t v -> c ≈[w, w2] c2 -> E (rl c1 _ _ c2) D w1 w2 t v t' v' -> In w t0 x0 c2 w2 t' v'.
Proof. intros [H1 M1] H2 M; split; [exact H2|exact (l_trans H (h_refl H1) H1 H2 M1 M)]. Qed.
Lemma In_ext' {s1 G1 V1} {c1 : code s1 G1 V1} {w1 s2 G2 V2} {c2 : code s2 G2 V2} {w2 t v t' v'} : In w t0 x0 c1 w1 t v -> c ≈[w, w2] c2 -> E (rl c2 _ _ c1) D w2 w1 t' v' t v -> In w t0 x0 c2 w2 t' v'.
Proof. intros I H2 M; exact (In_ext I H2 (l_sym H H2 (proj1 I) M)). Qed.
Lemma In_x {s1 G1 V1} {c1 : code s1 G1 V1} {w1 s2 G2 V2} {c2 : code s2 G2 V2} {w2 t v t' v'} : In w t0 x0 c1 w1 t v -> In w t0 x0 c2 w2 t' v' -> In w t0 x0 c1 w1 t' v.
Proof.
intros [H1 M1] [H2 M2]; pose proof (h_refl H1) as H0; split; [exact H1|].
pose proof (l_mix2 H H1 M1) as N1; pose proof (l_mix2 H H2 M2) as N2; pose proof (l_sym H H0 H0 N1) as N1'.
exact (l_trans H H0 H0 H1 N2 (l_mix H H1 (l_trans H H0 H0 H1 N1' M1) (l_trans H H0 H0 H0 N1' N2))).
Qed.
Lemma In_rst {s1 G1 V1} {c1 : code s1 G1 V1} {w1 t v} X (u : X ⊑ D) : In w t0 x0 c1 w1 t v -> In (u ∘ w) (Rh u t0) (rv c _ _ _ u x0) c1 (u ∘ w1) (Rh u t) (rv c1 _ _ _ u v).
Proof. intros [H1 M1]; split; [exact (Eq_rst _ _ _ _ _ _ _ _ u H1)|exact (E_rst _ _ _ _ _ _ _ _ u _ _ _ _ H1 M1)]. Qed.
End In.
Lemma In_of {D} {w : D ⊑ G} {s1 G1 V1} {c1 : code s1 G1 V1} {w1 s2 G2 V2} {c2 : code s2 G2 V2} {w2 t v t' v'} : c ≈[w, w1] c1 -> c ≈[w, w2] c2 ->
  E (rl c1 _ _ c2) D w1 w2 t v t' v' -> exists x, In w t x c1 w1 t v /\ In w t x c2 w2 t' v'.
Proof. intros H1 H2 K; destruct (h_h H1 H2 K) as (x&M1&M2); exists x; split; split; assumption. Qed.
End Handle.
Lemma E_hidv {s s' X V V'} (c : code s X V) (c' : code s' X V') t v t' v' : E (rl c _ _ c') X hid hid t (rv c X hid X hid v) t' (rv c' X hid X hid v') -> E (rl c _ _ c') X hid hid t v t' v'.
Proof. intros H; destruct c, c'; try exact H; cbn in H; rewrite !Lr_id in H; exact H. Qed.
Lemma E_hidw {s G V s' G' V'} (c : code s G V) (c' : code s' G' V') X w w' t v t' v' : E (rl c _ _ c') X w w' t (rv c X w X hid v) t' (rv c' X w' X hid v') -> E (rl c _ _ c') X w w' t v t' v'.
Proof. intros H; destruct c, c'; try exact H; cbn in H; rewrite !Lr_id in H; exact H. Qed.
Lemma FR {G X Y} (y : Y ⊑ X) (u : X ⊑ G) t : tFst (Rh (y ∘ u) t) = Rh y (tFst (Rh u t)). Proof. rewrite <- Rh_comp; reflexivity. Qed.
Lemma SR {G X Y} (y : Y ⊑ X) (u : X ⊑ G) t : tSnd (Rh (y ∘ u) t) = Rh y (tSnd (Rh u t)). Proof. rewrite <- Rh_comp; reflexivity. Qed.

Section LawP.
Context {G G0} (w0 : G ⊑ G0) (so : sort) {Va} (a : code so G0 Va) (K : forall D (w : D ⊑ G0), term -> Va D w -> Prop)
  {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w), K D w b v -> forall X, X ⊑ D -> Type} (f : forall D (w : D ⊑ G0) b (v : Va D w) k, code set D (Vf D w b v k)).
Context (IHa : Law a) (IHf : forall D w b v k, Law (f D w b v k)).
Definition cPw := cP G G0 w0 so Va a K Vf f.
(* the domain is validity, on both sides *)
Lemma Kl {s1 G1 V1} {a1 : code s1 G1 V1} {K1 D} {w : D ⊑ G0} {w1 : D ⊑ G1} : a ≈[w, w1] a1 -> Ks (rl a _ _ a1) K K1 D w w1 ->
  forall X (u : X ⊑ D) b v, K X (u ∘ w) b v <-> E (rl a _ _ a) X (u ∘ w) (u ∘ w) b v b v.
Proof.
intros Ha [S _] X u b v; pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha) as X1; split.
- intros k; apply S in k; destruct k as (b'&v'&k); exact (h_l a IHa (h_refl a IHa X1) X1 k).
- intros k; apply S; eexists _, _; exact (l_up IHa X1 k).
Qed.
Lemma Kr {s1 G1 V1} {a1 : code s1 G1 V1} {K1 D} {w : D ⊑ G0} {w1 : D ⊑ G1} : a ≈[w, w1] a1 -> Ks (rl a _ _ a1) K K1 D w w1 ->
  forall X (u : X ⊑ D) b v, K1 X (u ∘ w1) b v <-> E (rl a1 _ _ a1) X (u ∘ w1) (u ∘ w1) b v b v.
Proof.
intros Ha [_ S] X u b v; pose proof (Eq_rst _ _ _ _ _ _ _ _ u Ha) as X1; split.
- intros k; apply S in k; destruct k as (b'&v'&k); exact (h_r a IHa (h_refl a IHa X1) X1 k).
- intros k; apply S; eexists _, _; exact (l_dn IHa X1 k).
Qed.
(* conversely, for any pair of codes equivalent to the handle *)
Lemma Ks_of {s1 G1 V1} {a1 : code s1 G1 V1} {K1 D} {w : D ⊑ G0} {w1 : D ⊑ G1} {s2 G2 V2} {a2 : code s2 G2 V2} {K2} {w2 : D ⊑ G2} : a ≈[w, w1] a1 -> a ≈[w, w2] a2 ->
  (forall X (u : X ⊑ D) b v, K1 X (u ∘ w1) b v <-> E (rl a1 _ _ a1) X (u ∘ w1) (u ∘ w1) b v b v) ->
  (forall X (u : X ⊑ D) b v, K2 X (u ∘ w2) b v <-> E (rl a2 _ _ a2) X (u ∘ w2) (u ∘ w2) b v b v) -> Ks (rl a1 _ _ a2) K1 K2 D w1 w2.
Proof.
intros H1 H2 S1 S2; split; intros X u b v; pose proof (Eq_rst _ _ _ _ _ _ _ _ u H1) as X1; pose proof (Eq_rst _ _ _ _ _ _ _ _ u H2) as X2; pose proof (h_refl a IHa X1) as X0.
- split; [intros k; apply S1 in k|intros (b'&v'&k); apply S1; exact (h_l a IHa X1 X2 k)].
  pose proof (l_dn IHa X1 k) as M; pose proof (l_up IHa X2 (h_l a IHa X0 X1 M)) as N.
  eexists _, _; exact (l_trans IHa X1 X0 X2 (l_sym IHa X0 X1 M) N).
- split; [intros k; apply S2 in k|intros (b'&v'&k); apply S2; exact (h_r a IHa X1 X2 k)].
  pose proof (l_dn IHa X2 k) as M; pose proof (l_up IHa X1 (h_l a IHa X0 X2 M)) as N.
  eexists _, _; exact (l_trans IHa X1 X0 X2 (l_sym IHa X0 X1 N) M).
Qed.

(* validity of an argument, and of its restriction *)
Definition Kv {s G V} (c : code s G V) (K : forall D (w : D ⊑ G), term -> V D w -> Prop) D w := forall X (u : X ⊑ D) b v, K X (u ∘ w) b v <-> E (rl c _ _ c) X (u ∘ w) (u ∘ w) b v b v.
Lemma Kv2 {s1 G1 V1} {a1 : code s1 G1 V1} {K1 D} {w1 : D ⊑ G1} : a1 ≈[w1, w1] a1 -> Kv a1 K1 D w1 ->
  forall X (u : X ⊑ D) b v Y (y : Y ⊑ X), E (rl a1 _ _ a1) X (u ∘ w1) (u ∘ w1) b v b v -> K1 X (u ∘ w1) b v /\ K1 Y (y ∘ u ∘ w1) (Rh y b) (rv a1 _ _ _ y v).
Proof. intros H S X u b v Y y HE; split; [now apply S|]; apply (S Y (y ∘ u)); exact (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (Eq_rst _ _ _ _ _ _ _ _ u H) HE). Qed.
Notation X_ u H := (Eq_rst _ _ _ _ _ _ _ _ u H).

Lemma P_eq2 : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code s1 G1 V1) w1 {s2} G2 V2 (c2 : code s2 G2 V2) w2, cPw ≈[w, w1] c1 -> c2 ≈[w2, w1] c1 -> cPw ≈[w, w2] c2.
Proof.
intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 H1 H2; destruct c1 as [| | | | |G1 G1' w01 so1 Va1 a1 K1 Vf1 f1|]; try contradiction; destruct c2 as [| | | | |G2 G2' w02 so2 Va2 a2 K2 Vf2 f2|]; try contradiction.
destruct H1 as (e1&Ha1&S1&Hf1), H2 as (e2&Ha2&S2&Hf2); subst so1 so2.
pose proof (l_eq2 IHa Ha1 Ha2) as Ha; pose proof (Kl Ha1 S1) as L0; pose proof (Kr Ha1 S1) as L1; pose proof (h_refl a IHa Ha) as Hr.
assert (L2 : Kv a2 K2 D (w2 ∘ w02)).
{ intros X u b v; pose proof (X_ u Ha1) as X1; pose proof (X_ u Ha) as X2; pose proof (h_refl a IHa X1) as X0; split.
  - intros k; apply (proj1 S2) in k; destruct k as (b'&v'&k); exact (h_l a IHa X2 X1 k).
  - intros k; apply (proj1 S2); pose proof (l_dn IHa X2 k) as M; pose proof (l_up IHa X1 (h_l a IHa X0 X2 M)) as N.
    eexists _, _; exact (l_trans IHa X2 X0 X1 (l_sym IHa X0 X2 M) N). }
split; [reflexivity|split; [exact Ha|split; [exact (Ks_of Hr Ha L0 L2)|]]].
intros X u b v b2 v2 Hb Y y k ky k2 k2y; cbv zeta.
pose proof (X_ u Ha1) as Xa1; pose proof (X_ u Ha) as Xa; pose proof (h_refl a IHa Xa1) as Xr.
pose proof (l_up IHa Xa1 (h_l a IHa Xr Xa Hb)) as M1; pose proof (l_trans IHa Xa Xr Xa1 (l_sym IHa Xr Xa Hb) M1) as M2.
destruct (Kv2 (l_eq IHa Ha1 Ha1) L1 _ u _ _ _ y (h_r a IHa Xr Xa1 M1)) as [k1 k1y].
destruct (Hf1 X u _ _ _ _ M1 Y y k ky k1 k1y) as (A1&A2&A3&A4), (Hf2 X u _ _ _ _ M2 Y y k2 k2y k1 k1y) as (B1&B2&B3&B4).
split; [exact (l_eq2 (IHf _ _ _ _ _) A1 B1)|split; [exact (l_eq2 (IHf _ _ _ _ _) A1 B3)|split; [exact (l_eq2 (IHf _ _ _ _ _) A3 B1)|exact (l_eq2 (IHf _ _ _ _ _) A3 B3)]]].
Qed.
Lemma P_eq : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code s1 G1 V1) w1 {s2} G2 V2 (c2 : code s2 G2 V2) w2, cPw ≈[w, w1] c1 -> cPw ≈[w, w2] c2 -> c1 ≈[w1, w2] c2.
Proof.
intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 H1 H2; destruct c1 as [| | | | |G1 G1' w01 so1 Va1 a1 K1 Vf1 f1|]; try contradiction; destruct c2 as [| | | | |G2 G2' w02 so2 Va2 a2 K2 Vf2 f2|]; try contradiction.
destruct H1 as (e1&Ha1&S1&Hf1), H2 as (e2&Ha2&S2&Hf2); subst so1 so2; split; [reflexivity|split; [exact (l_eq IHa Ha1 Ha2)|split; [exact (Ks_of Ha1 Ha2 (Kr Ha1 S1) (Kr Ha2 S2))|]]].
intros X u b v b2 v2 Hb Y y k1 k1y k2 k2y; cbv zeta.
destruct (h_h a IHa (X_ u Ha1) (X_ u Ha2) Hb) as (x&M1&M2).
destruct (Kv2 (h_refl a IHa Ha1) (Kl Ha1 S1) _ u _ _ _ y (h_l a IHa (h_refl a IHa (X_ u Ha1)) (X_ u Ha1) M1)) as [k ky].
destruct (Hf1 X u _ _ _ _ M1 Y y k ky k1 k1y) as (A1&A2&A3&A4), (Hf2 X u _ _ _ _ M2 Y y k ky k2 k2y) as (B1&B2&B3&B4).
split; [exact (l_eq (IHf _ _ _ _ _) A1 B1)|split; [exact (l_eq (IHf _ _ _ _ _) A1 B2)|split; [exact (l_eq (IHf _ _ _ _ _) A2 B1)|exact (l_eq (IHf _ _ _ _ _) A2 B2)]]].
Qed.
Lemma P_sym : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code s1 G1 V1) w1 {s2} G2 V2 (c2 : code s2 G2 V2) w2 t v t' v', cPw ≈[w, w1] c1 -> cPw ≈[w, w2] c2 ->
    E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c1) D w2 w1 t' v' t v.
Proof.
intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 t g t' g' H1 H2 H; destruct c1 as [| | | | |G1 G1' w01 so1 Va1 a1 K1 Vf1 f1|]; try contradiction; destruct c2 as [| | | | |G2 G2' w02 so2 Va2 a2 K2 Vf2 f2|]; try contradiction.
destruct H1 as (e1&Ha1&S1&Hf1), H2 as (e2&Ha2&S2&Hf2); subst so1 so2.
intros X u b2 v2 b v Hb' Y y k2 k2y k1 k1y; cbv zeta.
pose proof (X_ u Ha1) as X1; pose proof (X_ u Ha2) as X2; pose proof (l_sym IHa X2 X1 Hb') as Hb.
destruct (h_h a IHa X1 X2 Hb) as (x&M1&M2).
destruct (Kv2 (h_refl a IHa Ha1) (Kl Ha1 S1) _ u _ _ _ y (h_l a IHa (h_refl a IHa X1) X1 M1)) as [k ky].
destruct (Hf1 X u _ _ _ _ M1 Y y k ky k1 k1y) as (A1&A2&A3&A4), (Hf2 X u _ _ _ _ M2 Y y k ky k2 k2y) as (B1&B2&B3&B4), (H X u _ _ _ _ Hb Y y k1 k1y k2 k2y) as (C1&C2&C3&C4).
split; [exact (l_sym (IHf _ _ _ _ _) A1 B1 C1)|split; [exact (l_sym (IHf _ _ _ _ _) A2 B1 C3)|split; [exact (l_sym (IHf _ _ _ _ _) A1 B2 C2)|exact (l_sym (IHf _ _ _ _ _) A2 B2 C4)]]].
Qed.
Lemma P_trans : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code s1 G1 V1) w1 {s2} G2 V2 (c2 : code s2 G2 V2) w2 {s3} G3 V3 (c3 : code s3 G3 V3) w3 t v t' v' t'' v'',
    cPw ≈[w, w1] c1 -> cPw ≈[w, w2] c2 -> cPw ≈[w, w3] c3 ->
    E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c3) D w2 w3 t' v' t'' v'' -> E (rl c1 _ _ c3) D w1 w3 t v t'' v''.
Proof.
intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 s3 G3 V3 c3 w3 t g t' g' t'' g'' H1 H2 H3 H H'; destruct c1 as [| | | | |G1 G1' w01 so1 Va1 a1 K1 Vf1 f1|]; try contradiction;
  destruct c2 as [| | | | |G2 G2' w02 so2 Va2 a2 K2 Vf2 f2|]; try contradiction; destruct c3 as [| | | | |G3 G3' w03 so3 Va3 a3 K3 Vf3 f3|]; try contradiction.
destruct H1 as (e1&Ha1&S1&Hf1), H2 as (e2&Ha2&S2&Hf2), H3 as (e3&Ha3&S3&Hf3); subst so1 so2 so3.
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
Context {G1 G1'} (w01 : G1 ⊑ G1') (so1 : sort) {Va1} (a1 : code so1 G1' Va1) (K1 : forall D (w : D ⊑ G1'), term -> Va1 D w -> Prop)
  {Vf1 : forall D (w : D ⊑ G1') (b : term) (v : Va1 D w), K1 D w b v -> forall X, X ⊑ D -> Type} (f1 : forall D (w : D ⊑ G1') b (v : Va1 D w) k, code set D (Vf1 D w b v k)).
Context D (w : D ⊑ G) (w1 : D ⊑ G1) (H : cPw ≈[w, w1] cP G1 G1' w01 so1 Va1 a1 K1 Vf1 f1).
Let Ha := proj1 (proj2 H).
Let KK := Kl Ha (proj1 (proj2 (proj2 H))).
Let KK1 := Kr Ha (proj1 (proj2 (proj2 H))).
Let Xa {X} (u : X ⊑ D) := X_ u Ha.
Lemma c_dn {X} (u : X ⊑ D) {b v1} (k1 : K1 X (u ∘ w1 ∘ w01) b v1) : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b (dn IHa (Xa u) v1) b v1.
Proof. exact (l_dn IHa (Xa u) (proj1 (KK1 _ u _ _) k1)). Qed.
Lemma c_up {X} (u : X ⊑ D) {b v} (k : K X (u ∘ w ∘ w0) b v) : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b v b (up IHa (Xa u) v).
Proof. exact (l_up IHa (Xa u) (proj1 (KK _ u _ _) k)). Qed.
Lemma c_k {X} (u : X ⊑ D) {b v b1 v1} : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b v b1 v1 -> K X (u ∘ w ∘ w0) b v.
Proof. intros M; apply (KK _ u); exact (h_l a IHa (h_refl a IHa (Xa u)) (Xa u) M). Qed.
Lemma c_k1 {X} (u : X ⊑ D) {b v b1 v1} : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b v b1 v1 -> K1 X (u ∘ w1 ∘ w01) b1 v1.
Proof. intros M; apply (KK1 _ u); exact (h_r a IHa (h_refl a IHa (Xa u)) (Xa u) M). Qed.
Lemma c_f {X} (u : X ⊑ D) {b v b1 v1} (M : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b v b1 v1) k k1 : f X (u ∘ w ∘ w0) b v k ≈[hid, hid] f1 X (u ∘ w1 ∘ w01) b1 v1 k1.
Proof.
refine (proj1 (proj2 (proj2 (proj2 H)) X u _ _ _ _ M X hid k _ k1 _)); [exact (c_k u (E_rst _ _ _ _ _ _ _ _ hid _ _ _ _ (Xa u) M))|exact (c_k1 u (E_rst _ _ _ _ _ _ _ _ hid _ _ _ _ (Xa u) M))].
Qed.
Definition P_up (g : forall X (u : X ⊑ D) b (v : Va X (u ∘ w ∘ w0)) (k : K X (u ∘ w ∘ w0) b v), Vf X (u ∘ w ∘ w0) b v k X hid) :
  forall X (u : X ⊑ D) b (v : Va1 X (u ∘ w1 ∘ w01)) (k : K1 X (u ∘ w1 ∘ w01) b v), Vf1 X (u ∘ w1 ∘ w01) b v k X hid :=
  fun X u b v1 k1 => up (IHf _ _ _ _ _) (c_f u (c_dn u k1) (c_k u (c_dn u k1)) k1) (g X u b _ (c_k u (c_dn u k1))).
Definition P_dn (g : forall X (u : X ⊑ D) b (v : Va1 X (u ∘ w1 ∘ w01)) (k : K1 X (u ∘ w1 ∘ w01) b v), Vf1 X (u ∘ w1 ∘ w01) b v k X hid) :
  forall X (u : X ⊑ D) b (v : Va X (u ∘ w ∘ w0)) (k : K X (u ∘ w ∘ w0) b v), Vf X (u ∘ w ∘ w0) b v k X hid :=
  fun X u b v k => dn (IHf _ _ _ _ _) (c_f u (c_up u k) k (c_k1 u (c_up u k))) (g X u b _ (c_k1 u (c_up u k))).
Notation P1 := (cP G1 G1' w01 so1 Va1 a1 K1 Vf1 f1).
Lemma c_refl {X} (u : X ⊑ D) : a ≈[u ∘ w ∘ w0, u ∘ w ∘ w0] a. Proof. exact (h_refl a IHa (Xa u)). Qed.
Lemma c_refl1 : a1 ≈[w1 ∘ w01, w1 ∘ w01] a1. Proof. exact (l_eq IHa Ha Ha). Qed.
Notation Hf := (proj2 (proj2 (proj2 H))).
(* the codomain at a related argument, and at an argument related to the restriction *)
Lemma c_F1 {X} (u : X ⊑ D) {t0} {x0 : Va X (u ∘ w ∘ w0)} {b} {v : Va1 X (u ∘ w1 ∘ w01)} (I : In a (u ∘ w ∘ w0) t0 x0 a1 (u ∘ w1 ∘ w01) b v) k0 k1 Y (y : Y ⊑ X) : f X (u ∘ w ∘ w0) t0 x0 k0 ≈[y, y] f1 X (u ∘ w1 ∘ w01) b v k1.
Proof. exact (Eq_rst _ _ _ _ _ _ _ _ y (c_f u (proj2 I) k0 k1)). Qed.
Lemma c_F2 {X} (u : X ⊑ D) {t0} {x0 : Va X (u ∘ w ∘ w0)} k0 Y (y : Y ⊑ X) {b} {v : Va1 Y (y ∘ u ∘ w1 ∘ w01)} (I : In a (y ∘ u ∘ w ∘ w0) (Rh y t0) (rv a _ _ _ y x0) a1 (y ∘ u ∘ w1 ∘ w01) b v) k1 :
  f X (u ∘ w ∘ w0) t0 x0 k0 ≈[y, hid] f1 Y (y ∘ u ∘ w1 ∘ w01) b v k1.
Proof.
pose proof (proj2 (proj2 (proj2 (P_eq2 _ _ _ _ _ _ _ _ _ _ H H)))) as Hf0; pose proof (proj1 (KK _ u _ _) k0) as V0.
destruct (Kv2 (h_refl a IHa Ha) KK _ u _ _ _ y V0) as [_ ky].
destruct (Hf0 X u _ _ _ _ V0 Y y k0 ky k0 ky) as (_&A&_); exact (h_tr _ (IHf _ _ _ _ _) (IHf _ _ _ _ _) A (c_f (y ∘ u) (proj2 I) ky k1)).
Qed.
Lemma P_l_up t g : E (rl cPw _ _ cPw) D w w t g t g -> E (rl cPw _ _ P1) D w w1 t g t (P_up g).
Proof.
intros Hg; pose proof (proj2 (proj2 (proj2 (P_eq2 _ _ _ _ _ _ _ _ _ _ H H)))) as Hf0; assert (e : so = so1) by exact (proj1 H).
intros X u b v b1 v1 Hb Y y k ky k1 k1y; cbv zeta; replace (tApp (Rh u t) b1 so1) with (tApp (Rh u t) b1 so) by now rewrite e.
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
Lemma P_l_dn t g : E (rl P1 _ _ P1) D w1 w1 t g t g -> E (rl cPw _ _ P1) D w w1 t (P_dn g) t g.
Proof.
intros Hg; pose proof (proj2 (proj2 (proj2 (P_eq2 _ _ _ _ _ _ _ _ _ _ H H)))) as Hf0; assert (e : so = so1) by exact (proj1 H).
intros X u b v b1 v1 Hb Y y k ky k1 k1y; cbv zeta; replace (tApp (Rh u t) b so) with (tApp (Rh u t) b so1) by now rewrite e.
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
Lemma P_mix2 : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code s1 G1 V1) w1 t v t' v', cPw ≈[w, w1] c1 -> E (rl cPw _ _ c1) D w w1 t v t' v' -> E (rl cPw _ _ cPw) D w w t v t' v.
Proof.
intros D w s1 G1 V1 c1 w1 t g t' g' He H; destruct c1 as [| | | | |G1 G1' w01 so1 Va1 a1 K1 Vf1 f1|]; try contradiction.
pose proof (P_eq2 _ _ _ _ _ _ _ _ _ _ He He) as H0; pose proof (P_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 He H0 H (P_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 He H)) as Hg.
pose proof He as (e&Ha&S&Hf); subst so1.
intros X u b1 x1 b2 x2 Hb Y y k ky k2 k2y; pose proof (X_ u Ha) as Ha'; pose proof (h_refl a IHa Ha') as Hl.
pose proof (l_up IHa Ha' (h_r a IHa Hl Hl Hb)) as M0; destruct (Kv2 (l_eq IHa Ha Ha) (Kr Ha S) _ u _ _ _ y (h_r a IHa Hl Ha' M0)) as [k' k'y].
destruct (Hg X u _ _ _ _ Hb Y y k ky k2 k2y) as (A1&A2&A3&A4), (H X u _ _ _ _ M0 Y y k2 k2y k' k'y) as (B1&B2&B3&B4), (Hf X u _ _ _ _ M0 Y y k2 k2y k' k'y) as (C1&C2&C3&C4).
destruct (proj2 (proj2 (proj2 H0)) X u _ _ _ _ Hb Y y k ky k2 k2y) as (F1&F2&F3&F4); cbv zeta in *.
pose proof (l_mix2 (IHf _ _ _ _ _) C1 B1) as M; pose proof (l_mix2 (IHf _ _ _ _ _) C3 B3) as M'.
split; [exact (l_trans (IHf _ _ _ _ _) (h_refl _ (IHf _ _ _ _ _) F1) F1 F1 A1 M)|split; [exact (l_trans (IHf _ _ _ _ _) (h_refl _ (IHf _ _ _ _ _) F1) F2 F2 A2 M')|split;
  [exact (l_trans (IHf _ _ _ _ _) (h_refl _ (IHf _ _ _ _ _) F3) F3 F3 A3 M)|exact (l_trans (IHf _ _ _ _ _) (h_refl _ (IHf _ _ _ _ _) F4) F4 F4 A4 M')]]].
Qed.
Lemma P_mix : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code s1 G1 V1) w1 t v t' v', cPw ≈[w, w1] c1 ->
  E (rl cPw _ _ c1) D w w1 t v t v' -> E (rl cPw _ _ cPw) D w w t v t' v -> E (rl cPw _ _ c1) D w w1 t' v t' v'.
Proof.
intros D w s1 G1 V1 c1 w1 t g t' g' He H H'; destruct c1 as [| | | | |G1 G1' w01 so1 Va1 a1 K1 Vf1 f1|]; try contradiction.
pose proof (P_eq2 _ _ _ _ _ _ _ _ _ _ He He) as H0; pose proof (P_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 H0 H0 (P_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 H0 H') H') as Hg.
pose proof He as (e&Ha&S&Hf); subst so1.
intros X u b1 x1 b2 x2 Hb Y y k ky k' k'y; pose proof (X_ u Ha) as Ha'; pose proof (h_refl a IHa Ha') as Hl.
pose proof (l_dn IHa Ha' (h_r a IHa Hl Ha' Hb)) as M0; pose proof (h_l a IHa Hl Ha' M0) as K0; destruct (Kv2 (h_refl a IHa Ha) (Kl Ha S) _ u _ _ _ y K0) as [kx kxy].
pose proof (l_trans IHa Hl Ha' Hl Hb (l_sym IHa Hl Ha' M0)) as Hb'.
destruct (Hg X u _ _ _ _ Hb' Y y k ky kx kxy) as (A1&_&A3&_), (H X u _ _ _ _ M0 Y y kx kxy k' k'y) as (B1&B2&_), (H' X u _ _ _ _ K0 Y y kx kxy kx kxy) as (D1&_), (Hf X u _ _ _ _ M0 Y y kx kxy k' k'y) as (C1&C2&_).
destruct (proj2 (proj2 (proj2 H0)) X u _ _ _ _ Hb' Y y k ky kx kxy) as (F1&_&F3&_); cbv zeta in *.
pose proof (l_mix (IHf _ _ _ _ _) C1 B1 D1) as M; pose proof (l_mix (IHf _ _ _ _ _) C2 B2 D1) as M'.
pose proof (h_s _ (IHf _ _ _ _ _) F1) as F1'; pose proof (h_s _ (IHf _ _ _ _ _) F3) as F3'; pose proof (h_refl _ (IHf _ _ _ _ _) C1) as C0.
split; [exact (l_trans (IHf _ _ _ _ _) F1' C0 C1 A1 M)|split; [exact (l_trans (IHf _ _ _ _ _) F1' C0 C2 A1 M')|split; [exact (l_trans (IHf _ _ _ _ _) F3' C0 C1 A3 M)|exact (l_trans (IHf _ _ _ _ _) F3' C0 C2 A3 M')]]].
Qed.
Definition P_law : Law cPw.
Proof.
unshelve refine {| l_eq2 := P_eq2; l_eq := P_eq; l_sym := P_sym; l_trans := P_trans; l_mix2 := P_mix2; l_mix := P_mix;
  up := fun D w s1 G1 V1 c1 => match c1 in code _ G1 V1 return forall w1, cPw ≈[w, w1] c1 -> _ -> V1 D w1 with
    | cP G1 G1' w01 so1 Va1 a1 K1 Vf1 f1 => fun w1 H => P_up w01 so1 a1 K1 f1 D w w1 H | _ => fun _ H => False_rect _ H end;
  dn := fun D w s1 G1 V1 c1 => match c1 in code _ G1 V1 return forall w1, cPw ≈[w, w1] c1 -> V1 D w1 -> _ with
    | cP G1 G1' w01 so1 Va1 a1 K1 Vf1 f1 => fun w1 H => P_dn w01 so1 a1 K1 f1 D w w1 H | _ => fun _ H => False_rect _ H end |}.
- intros D w s1 G1 V1 c1 w1 H t v; destruct c1; try contradiction; apply P_l_up.
- intros D w s1 G1 V1 c1 w1 H t v; destruct c1; try contradiction; apply P_l_dn.
Defined.
End LawP.

(* pairs: the equivalence is that of products *)
(* the first projections of two pairs are related, at an extension and at its restrictions *)
Definition G_fst {s1 G1 V1} (a1 : code s1 G1 V1) {s2 G2 V2} (a2 : code s2 G2 V2) {D} (w1 : D ⊑ G1) (w2 : D ⊑ G2) t (g : forall X (u : X ⊑ D), V1 X (u ∘ w1)) t' (g' : forall X (u : X ⊑ D), V2 X (u ∘ w2)) : Prop :=
  forall X (u : X ⊑ D) Y (y : Y ⊑ X), let T := tFst (Rh (y ∘ u) t) in let T' := tFst (Rh (y ∘ u) t') in
    let h := rv a1 X (u ∘ w1) Y y (g X u) in let h1 := g Y (y ∘ u) in let h' := rv a2 X (u ∘ w2) Y y (g' X u) in let h1' := g' Y (y ∘ u) in
    let R := E (rl a1 _ _ a2) Y (y ∘ u ∘ w1) (y ∘ u ∘ w2) in R T h T' h' /\ R T h T' h1' /\ R T h1 T' h' /\ R T h1 T' h1'.
Section LawG.
Context {G G0} (w0 : G ⊑ G0) {Va} (a : code set G0 Va) (K : forall D (w : D ⊑ G0), term -> Va D w -> Prop)
  {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w), K D w b v -> forall X, X ⊑ D -> Type} (f : forall D (w : D ⊑ G0) b (v : Va D w) k, code set D (Vf D w b v k)).
Context (IHa : Law a) (IHf : forall D w b v k, Law (f D w b v k)).
Definition cGw := cG G G0 w0 Va a K Vf f.
Notation X_ u H := (Eq_rst _ _ _ _ _ _ _ _ u H).
Notation In1 u := (In a (u ∘ _ ∘ w0)).
Lemma G_eq2 : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code s1 G1 V1) w1 {s2} G2 V2 (c2 : code s2 G2 V2) w2, cGw ≈[w, w1] c1 -> c2 ≈[w2, w1] c1 -> cGw ≈[w, w2] c2.
Proof.
intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 H1 H2; destruct c1 as [| | | | | |G1 G1' w01 Va1 a1 K1 Vf1 f1]; try contradiction; destruct c2 as [| | | | | |G2 G2' w02 Va2 a2 K2 Vf2 f2]; try contradiction.
exact (P_eq2 w0 set a K f IHa IHf D w _ _ (cP G1 G1' w01 set Va1 a1 K1 Vf1 f1) w1 _ _ (cP G2 G2' w02 set Va2 a2 K2 Vf2 f2) w2 H1 H2).
Qed.
Lemma G_eq : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code s1 G1 V1) w1 {s2} G2 V2 (c2 : code s2 G2 V2) w2, cGw ≈[w, w1] c1 -> cGw ≈[w, w2] c2 -> c1 ≈[w1, w2] c2.
Proof.
intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 H1 H2; destruct c1 as [| | | | | |G1 G1' w01 Va1 a1 K1 Vf1 f1]; try contradiction; destruct c2 as [| | | | | |G2 G2' w02 Va2 a2 K2 Vf2 f2]; try contradiction.
exact (P_eq w0 set a K f IHa IHf D w _ _ (cP G1 G1' w01 set Va1 a1 K1 Vf1 f1) w1 _ _ (cP G2 G2' w02 set Va2 a2 K2 Vf2 f2) w2 H1 H2).
Qed.
(* the facts on one code related to the handle *)
Section One.
Context {G1 G1'} (w01 : G1 ⊑ G1') {Va1} (a1 : code set G1' Va1) (K1 : forall D (w : D ⊑ G1'), term -> Va1 D w -> Prop)
  {Vf1 : forall D (w : D ⊑ G1') (b : term) (v : Va1 D w), K1 D w b v -> forall X, X ⊑ D -> Type} (f1 : forall D (w : D ⊑ G1') b (v : Va1 D w) k, code set D (Vf1 D w b v k)).
Context D (w : D ⊑ G) (w1 : D ⊑ G1) (H : cGw ≈[w, w1] cG G1 G1' w01 Va1 a1 K1 Vf1 f1).
Let H' : cPw w0 set a K f ≈[w, w1] cP G1 G1' w01 set Va1 a1 K1 Vf1 f1 := H.
Lemma o_a {X} (u : X ⊑ D) : a ≈[u ∘ w ∘ w0, u ∘ w1 ∘ w01] a1. Proof. exact (X_ u (proj1 (proj2 H))). Qed.
Lemma o_r {X} (u : X ⊑ D) : a ≈[u ∘ w ∘ w0, u ∘ w ∘ w0] a. Proof. exact (h_refl a IHa (o_a u)). Qed.
Lemma o_k {X} (u : X ⊑ D) {t0} {x0 : Va X (u ∘ w ∘ w0)} {b} {v : Va1 X (u ∘ w1 ∘ w01)} : In1 u t0 x0 a1 (u ∘ w1 ∘ w01) b v -> K1 X (u ∘ w1 ∘ w01) b v.
Proof. intros [_ I]; exact (c_k1 w0 set a K f IHa w01 set a1 K1 f1 D w w1 H' u I). Qed.
Lemma o_k0 {X} (u : X ⊑ D) {t0} {x0 : Va X (u ∘ w ∘ w0)} {b} {v : Va1 X (u ∘ w1 ∘ w01)} : In1 u t0 x0 a1 (u ∘ w1 ∘ w01) b v -> K X (u ∘ w ∘ w0) t0 x0.
Proof. intros [_ I]; exact (c_k w0 set a K f IHa w01 set a1 K1 f1 D w w1 H' u I). Qed.
Lemma o_1 {X} (u : X ⊑ D) {t0} {x0 : Va X (u ∘ w ∘ w0)} {b} {v : Va1 X (u ∘ w1 ∘ w01)} (I : In1 u t0 x0 a1 (u ∘ w1 ∘ w01) b v) k0 k1 Y (y : Y ⊑ X) : f X (u ∘ w ∘ w0) t0 x0 k0 ≈[y, y] f1 X (u ∘ w1 ∘ w01) b v k1.
Proof. exact (c_F1 w0 set a K f IHa w01 set a1 K1 f1 D w w1 H' u I k0 k1 Y y). Qed.
Lemma o_2 {X} (u : X ⊑ D) {t0} {x0 : Va X (u ∘ w ∘ w0)} k0 Y (y : Y ⊑ X) {b} {v : Va1 Y (y ∘ u ∘ w1 ∘ w01)} (I : In a (y ∘ u ∘ w ∘ w0) (Rh y t0) (rv a _ _ _ y x0) a1 (y ∘ u ∘ w1 ∘ w01) b v) k1 :
  f X (u ∘ w ∘ w0) t0 x0 k0 ≈[y, hid] f1 Y (y ∘ u ∘ w1 ∘ w01) b v k1.
Proof. exact (c_F2 w0 set a K f IHa IHf w01 set a1 K1 f1 D w w1 H' u k0 Y y I k1). Qed.
End One.
(* the first projections, at an extension and at its restrictions, are in the same class *)
Section Two.
Context {G1 G1'} {w01 : G1 ⊑ G1'} {Va1} {a1 : code set G1' Va1} {K1 : forall D (w : D ⊑ G1'), term -> Va1 D w -> Prop}
  {Vf1 : forall D (w : D ⊑ G1') (b : term) (v : Va1 D w), K1 D w b v -> forall X, X ⊑ D -> Type} {f1 : forall D (w : D ⊑ G1') b (v : Va1 D w) k, code set D (Vf1 D w b v k)}.
Context {G2 G2'} {w02 : G2 ⊑ G2'} {Va2} {a2 : code set G2' Va2} {K2 : forall D (w : D ⊑ G2'), term -> Va2 D w -> Prop}
  {Vf2 : forall D (w : D ⊑ G2') (b : term) (v : Va2 D w), K2 D w b v -> forall X, X ⊑ D -> Type} {f2 : forall D (w : D ⊑ G2') b (v : Va2 D w) k, code set D (Vf2 D w b v k)}.
Notation C1 := (cG G1 G1' w01 Va1 a1 K1 Vf1 f1). Notation C2 := (cG G2 G2' w02 Va2 a2 K2 Vf2 f2).
Lemma G_cl0 {D} {w : D ⊑ G} {w1 : D ⊑ G1} {w2 : D ⊑ G2} (H1 : cGw ≈[w, w1] C1) (H2 : cGw ≈[w, w2] C2) {t} {g : sgv (fun X (u : X ⊑ D) => Va1 X (u ∘ w1 ∘ w01)) (fun X u b v => K1 X (u ∘ w1 ∘ w01) b v) (fun X u b v k => Vf1 X (u ∘ w1 ∘ w01) b v k X hid)} {t'} {g' : sgv (fun X (u : X ⊑ D) => Va2 X (u ∘ w2 ∘ w02)) (fun X u b v => K2 X (u ∘ w2 ∘ w02) b v) (fun X u b v k => Vf2 X (u ∘ w2 ∘ w02) b v k X hid)} : G_fst a1 a2 (w1 ∘ w01) (w2 ∘ w02) t (g1 g) t' (g1 g') ->
  forall X (u : X ⊑ D), exists x0, In1 u (tFst (Rh u t)) x0 a1 (u ∘ w1 ∘ w01) (tFst (Rh u t)) (g1 g X u) /\ In1 u (tFst (Rh u t)) x0 a2 (u ∘ w2 ∘ w02) (tFst (Rh u t')) (g1 g' X u) /\
  forall Y (y : Y ⊑ X), In a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (rv a _ _ _ y x0) a1 (y ∘ u ∘ w1 ∘ w01) (Rh y (tFst (Rh u t))) (g1 g Y (y ∘ u)) /\
    In a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (rv a _ _ _ y x0) a2 (y ∘ u ∘ w2 ∘ w02) (Rh y (tFst (Rh u t'))) (g1 g' Y (y ∘ u)).
Proof.
intros A X u; pose proof (o_a _ _ _ _ _ _ _ H1 u) as Ha1; pose proof (o_a _ _ _ _ _ _ _ H2 u) as Ha2.
assert (M : E (rl a1 _ _ a2) X (u ∘ w1 ∘ w01) (u ∘ w2 ∘ w02) (tFst (Rh u t)) (g1 g X u) (tFst (Rh u t')) (g1 g' X u)) by exact (proj2 (proj2 (proj2 (A X u X hid)))).
destruct (In_of a IHa Ha1 Ha2 M) as (x0&I1&I2).
exists x0; split; [exact I1|split; [exact I2|]]; intros Y y.
pose proof (A X u Y y) as (A1&A2&A3&A4); cbv zeta in *; rewrite !FR in *.
pose proof (In_rst a Y y I1) as J1; pose proof (In_rst a Y y I2) as J2.
split; [exact (In_ext' a IHa J2 (X_ y Ha1) A3)|exact (In_ext a IHa J1 (X_ y Ha2) A2)].
Qed.
Lemma G_cl {D} {w : D ⊑ G} {w1 : D ⊑ G1} {w2 : D ⊑ G2} (H1 : cGw ≈[w, w1] C1) (H2 : cGw ≈[w, w2] C2) {t g t' g'} : E (rl C1 _ _ C2) D w1 w2 t g t' g' ->
  forall X (u : X ⊑ D), exists x0, In1 u (tFst (Rh u t)) x0 a1 (u ∘ w1 ∘ w01) (tFst (Rh u t)) (g1 g X u) /\ In1 u (tFst (Rh u t)) x0 a2 (u ∘ w2 ∘ w02) (tFst (Rh u t')) (g1 g' X u) /\
  forall Y (y : Y ⊑ X), In a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (rv a _ _ _ y x0) a1 (y ∘ u ∘ w1 ∘ w01) (Rh y (tFst (Rh u t))) (g1 g Y (y ∘ u)) /\
    In a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (rv a _ _ _ y x0) a2 (y ∘ u ∘ w2 ∘ w02) (Rh y (tFst (Rh u t'))) (g1 g' Y (y ∘ u)).
Proof. intros [A _]; exact (G_cl0 H1 H2 A). Qed.
End Two.
Lemma G_sym : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code s1 G1 V1) w1 {s2} G2 V2 (c2 : code s2 G2 V2) w2 t v t' v', cGw ≈[w, w1] c1 -> cGw ≈[w, w2] c2 ->
    E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c1) D w2 w1 t' v' t v.
Proof.
intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 t g t' g' H1 H2 H; destruct c1 as [| | | | | |G1 G1' w01 Va1 a1 K1 Vf1 f1]; try contradiction; destruct c2 as [| | | | | |G2 G2' w02 Va2 a2 K2 Vf2 f2]; try contradiction.
pose proof (G_cl H1 H2 H) as CL; destruct H as (A&B&B'&C).
assert (Q1 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ H1 u); assert (Q2 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ H2 u).
split; [|split; [|split]].
- intros X u Y y; destruct (A X u Y y) as (A1&A2&A3&A4); pose proof (Q1 Y (y ∘ u)) as q1; pose proof (Q2 Y (y ∘ u)) as q2.
  split; [exact (l_sym IHa q1 q2 A1)|split; [exact (l_sym IHa q1 q2 A3)|split; [exact (l_sym IHa q1 q2 A2)|exact (l_sym IHa q1 q2 A4)]]].
- intros X u b Hb; exact (B' X u b (l_sym IHa (Q2 X u) (Q1 X u) Hb)).
- intros X u b Hb; exact (B X u b (l_sym IHa (Q2 X u) (Q1 X u) Hb)).
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; destruct (CL X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2]; pose proof (o_k0 _ _ _ _ _ _ _ H1 u I1) as k0.
  pose proof (In_ext' a IHa I1 (Q2 X u) Hb) as Ib; pose proof (In_ext a IHa I2 (Q1 X u) Hb') as Ib'.
  pose proof (In_x a IHa J2 (In_rst a Y y Ib)) as Jb; pose proof (In_x a IHa J1 (In_rst a Y y Ib')) as Jb'.
  destruct (C X u b' b (l_sym IHa (Q2 X u) (Q1 X u) Hb') (l_sym IHa (Q2 X u) (Q1 X u) Hb) Y y k' k1' k k1 q' q1' q q1) as (C1&C2&C3&C4); cbv zeta in *.
  pose proof (o_1 _ _ _ _ _ _ _ H1 u Ib' k0 k' Y y) as F1; pose proof (o_2 _ _ _ _ _ _ _ H1 u k0 Y y Jb' k1') as F1'.
  pose proof (o_1 _ _ _ _ _ _ _ H2 u Ib k0 k Y y) as F2; pose proof (o_2 _ _ _ _ _ _ _ H2 u k0 Y y Jb k1) as F2'.
  split; [exact (l_sym (IHf _ _ _ _ _) F1 F2 C1)|split; [exact (l_sym (IHf _ _ _ _ _) F1' F2 C3)|split; [exact (l_sym (IHf _ _ _ _ _) F1 F2' C2)|exact (l_sym (IHf _ _ _ _ _) F1' F2' C4)]]].
Qed.
Lemma G_trans : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code s1 G1 V1) w1 {s2} G2 V2 (c2 : code s2 G2 V2) w2 {s3} G3 V3 (c3 : code s3 G3 V3) w3 t v t' v' t'' v'',
    cGw ≈[w, w1] c1 -> cGw ≈[w, w2] c2 -> cGw ≈[w, w3] c3 ->
    E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c3) D w2 w3 t' v' t'' v'' -> E (rl c1 _ _ c3) D w1 w3 t v t'' v''.
Proof.
intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 s3 G3 V3 c3 w3 t g t' g' t'' g'' H1 H2 H3 H H'; destruct c1 as [| | | | | |G1 G1' w01 Va1 a1 K1 Vf1 f1]; try contradiction;
  destruct c2 as [| | | | | |G2 G2' w02 Va2 a2 K2 Vf2 f2]; try contradiction; destruct c3 as [| | | | | |G3 G3' w03 Va3 a3 K3 Vf3 f3]; try contradiction.
pose proof (G_cl H1 H2 H) as CL; destruct H as (A&B&B'&C), H' as (A'&N&N'&C').
assert (Q1 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ H1 u); assert (Q2 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ H2 u); assert (Q3 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ H3 u).
assert (A0 : forall X (u : X ⊑ D), E (rl a2 _ _ a3) X (u ∘ w2 ∘ w02) (u ∘ w3 ∘ w03) (tFst (Rh u t')) (g1 g' X u) (tFst (Rh u t'')) (g1 g'' X u)) by (intros X u; exact (proj2 (proj2 (proj2 (A' X u X hid))))).
split; [|split; [|split]].
- intros X u Y y; destruct (A X u Y y) as (A1&A2&A3&A4), (A' X u Y y) as (P1&P2&P3&P4); pose proof (Q1 Y (y ∘ u)) as q1; pose proof (Q2 Y (y ∘ u)) as q2; pose proof (Q3 Y (y ∘ u)) as q3.
  split; [exact (l_trans IHa q1 q2 q3 A1 P1)|split; [exact (l_trans IHa q1 q2 q3 A1 P2)|split; [exact (l_trans IHa q1 q2 q3 A3 P1)|exact (l_trans IHa q1 q2 q3 A3 P2)]]].
- intros X u b Hb; exact (B X u b (l_trans IHa (Q1 X u) (Q3 X u) (Q2 X u) Hb (l_sym IHa (Q2 X u) (Q3 X u) (A0 X u)))).
- intros X u b Hb; destruct (CL X u) as (x0&I1&I2&_); exact (N' X u b (l_trans IHa (Q2 X u) (Q1 X u) (Q3 X u) (In_E a IHa I2 I1) Hb)).
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; destruct (CL X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2]; pose proof (o_k0 _ _ _ _ _ _ _ H1 u I1) as k0.
  pose proof (In_ext a IHa I2 (Q3 X u) (A0 X u)) as I3; pose proof (A0 Y (y ∘ u)) as A0'; rewrite !FR in A0'; pose proof (In_ext a IHa J2 (Q3 Y (y ∘ u)) A0') as J3.
  pose proof (In_ext' a IHa I3 (Q1 X u) Hb) as Ib; pose proof (In_ext a IHa I1 (Q3 X u) Hb') as Ib'.
  pose proof (In_x a IHa J1 (In_rst a Y y Ib)) as Jb; pose proof (In_x a IHa J3 (In_rst a Y y Ib')) as Jb'.
  pose proof (o_k _ _ _ _ _ _ _ H2 u I2) as k2; pose proof (o_k _ _ _ _ _ _ _ H2 (y ∘ u) J2) as k2y; pose proof (B' X u _ (In_E a IHa I1 I2)) as q2.
  assert (q2y : gR g' Y (y ∘ u) (Rh y (tFst (Rh u t')))) by (apply (B' Y (y ∘ u)); rewrite FR; exact (In_E a IHa J1 J2)).
  destruct (C X u b _ (In_E a IHa Ib I2) (In_E a IHa I1 I2) Y y k k1 k2 k2y q q1 q2 q2y) as (C1&C2&C3&C4).
  destruct (C' X u _ b' (In_E a IHa I2 I3) (In_E a IHa I2 Ib') Y y k2 k2y k' k1' q2 q2y q' q1') as (O1&O2&O3&O4); cbv zeta in *.
  pose proof (o_1 _ _ _ _ _ _ _ H1 u Ib k0 k Y y) as F1; pose proof (o_2 _ _ _ _ _ _ _ H1 u k0 Y y Jb k1) as F1'.
  pose proof (o_1 _ _ _ _ _ _ _ H2 u I2 k0 k2 Y y) as F2; pose proof (o_1 _ _ _ _ _ _ _ H3 u Ib' k0 k' Y y) as F3; pose proof (o_2 _ _ _ _ _ _ _ H3 u k0 Y y Jb' k1') as F3'.
  split; [exact (l_trans (IHf _ _ _ _ _) F1 F2 F3 C1 O1)|split; [exact (l_trans (IHf _ _ _ _ _) F1 F2 F3' C1 O2)|split;
    [exact (l_trans (IHf _ _ _ _ _) F1' F2 F3 C3 O1)|exact (l_trans (IHf _ _ _ _ _) F1' F2 F3' C3 O2)]]].
Qed.
Lemma G_mix2 : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code s1 G1 V1) w1 t v t' v', cGw ≈[w, w1] c1 -> E (rl cGw _ _ c1) D w w1 t v t' v' -> E (rl cGw _ _ cGw) D w w t v t' v.
Proof.
intros D w s1 G1 V1 c1 w1 t g t' g' H1 H; destruct c1 as [| | | | | |G1 G1' w01 Va1 a1 K1 Vf1 f1]; try contradiction.
pose proof (G_eq2 _ _ _ _ _ _ _ _ _ _ H1 H1) as H0; pose proof (G_cl H0 H1 H) as CL; destruct H as (A&B&B'&C).
assert (Q0 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ H0 u); assert (Q1 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ H1 u).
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
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; destruct (CL X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2]; pose proof (o_k0 _ _ _ _ _ _ _ H1 u I2) as k0.
  pose proof (In_ext' a IHa (In_x a IHa I1 I2) (Q0 X u) Hb) as Ib; pose proof (In_ext a IHa I1 (Q0 X u) Hb') as Ib'.
  pose proof (In_x a IHa J1 (In_rst a Y y Ib)) as Jb; pose proof (In_x a IHa J1 (In_rst a Y y Ib')) as Jb'.
  pose proof (o_k _ _ _ _ _ _ _ H1 u I2) as k2; pose proof (o_k _ _ _ _ _ _ _ H1 (y ∘ u) J2) as k2y; pose proof (B' X u _ (In_E a IHa I1 I2)) as q2.
  assert (q2y : gR g' Y (y ∘ u) (Rh y (tFst (Rh u t')))) by (apply (B' Y (y ∘ u)); rewrite FR; exact (In_E a IHa J1 J2)).
  destruct (C X u b _ (In_E a IHa Ib I2) (In_E a IHa I1 I2) Y y k k1 k2 k2y q q1 q2 q2y) as (C1&_&C3&_).
  destruct (C X u b' _ (In_E a IHa Ib' I2) (In_E a IHa I1 I2) Y y k' k1' k2 k2y q' q1' q2 q2y) as (O1&_&O3&_); cbv zeta in *.
  pose proof (o_1 _ _ _ _ _ _ _ H0 u Ib k0 k Y y) as F1; pose proof (o_2 _ _ _ _ _ _ _ H0 u k0 Y y Jb k1) as F1'.
  pose proof (o_1 _ _ _ _ _ _ _ H1 u I2 k0 k2 Y y) as F2; pose proof (o_1 _ _ _ _ _ _ _ H0 u Ib' k0 k' Y y) as F3; pose proof (o_2 _ _ _ _ _ _ _ H0 u k0 Y y Jb' k1') as F3'.
  destruct (In_of _ (IHf _ _ _ _ _) F1 F2 C1) as (z0&U1&U2).
  pose proof (In_ext' _ (IHf _ _ _ _ _) U2 F1' C3) as U1'; pose proof (In_x _ (IHf _ _ _ _ _) (In_ext' _ (IHf _ _ _ _ _) U2 F3 O1) U2) as U3; pose proof (In_x _ (IHf _ _ _ _ _) (In_ext' _ (IHf _ _ _ _ _) U2 F3' O3) U2) as U3'.
  split; [exact (In_E _ (IHf _ _ _ _ _) U1 U3)|split; [exact (In_E _ (IHf _ _ _ _ _) U1 U3')|split; [exact (In_E _ (IHf _ _ _ _ _) U1' U3)|exact (In_E _ (IHf _ _ _ _ _) U1' U3')]]].
Qed.
Lemma G_mix : forall D (w : D ⊑ G) {s1} G1 V1 (c1 : code s1 G1 V1) w1 t v t' v', cGw ≈[w, w1] c1 ->
  E (rl cGw _ _ c1) D w w1 t v t v' -> E (rl cGw _ _ cGw) D w w t v t' v -> E (rl cGw _ _ c1) D w w1 t' v t' v'.
Proof.
intros D w s1 G1 V1 c1 w1 t g t' g' H1 H H'; destruct c1 as [| | | | | |G1 G1' w01 Va1 a1 K1 Vf1 f1]; try contradiction.
pose proof (G_eq2 _ _ _ _ _ _ _ _ _ _ H1 H1) as H0; pose proof (G_cl H0 H1 H) as CL; destruct H as (A&B&B'&C), H' as (A'&N&N'&C').
assert (Q0 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ H0 u); assert (Q1 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ H1 u).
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
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; destruct (R X u) as (x0&I1&I2&I3&I4&J); destruct (J Y y) as [J3 J4]; pose proof (o_k0 _ _ _ _ _ _ _ H0 u I1) as k0.
  pose proof (In_ext' a IHa I4 (Q0 X u) Hb) as Ib; pose proof (In_ext a IHa I3 (Q1 X u) Hb') as Ib'.
  pose proof (In_x a IHa J3 (In_rst a Y y Ib)) as Jb; pose proof (In_x a IHa J4 (In_rst a Y y Ib')) as Jb'.
  pose proof (o_k _ _ _ _ _ _ _ H0 u I3) as k2; pose proof (o_k _ _ _ _ _ _ _ H0 (y ∘ u) J3) as k2y; pose proof (N' X u _ (In_E a IHa I1 I3)) as q2.
  assert (q2y : gR g Y (y ∘ u) (Rh y (tFst (Rh u t')))).
  { apply (N' Y (y ∘ u)); rewrite FR; exact (In_E a IHa (In_x a IHa J3 (In_rst a Y y I1)) J3). }
  destruct (C X u b b' (In_E a IHa Ib I2) (In_E a IHa I1 Ib') Y y k k1 k' k1' q q1 q' q1') as (C1&C2&C3&C4).
  destruct (C' X u b _ (In_E a IHa Ib I3) (In_E a IHa I1 I3) Y y k k1 k2 k2y q q1 q2 q2y) as (O1&_); cbv zeta in *.
  pose proof (o_1 _ _ _ _ _ _ _ H0 u Ib k0 k Y y) as F1; pose proof (o_2 _ _ _ _ _ _ _ H0 u k0 Y y Jb k1) as F1'.
  pose proof (o_1 _ _ _ _ _ _ _ H0 u I3 k0 k2 Y y) as F2; pose proof (o_1 _ _ _ _ _ _ _ H1 u Ib' k0 k' Y y) as F3; pose proof (o_2 _ _ _ _ _ _ _ H1 u k0 Y y Jb' k1') as F3'.
  destruct (In_of _ (IHf _ _ _ _ _) F1 F3 C1) as (z0&U1&U3); pose proof (In_ext _ (IHf _ _ _ _ _) U1 F2 O1) as U2.
  pose proof (In_ext _ (IHf _ _ _ _ _) U1 F3' C2) as U3'; pose proof (In_ext' _ (IHf _ _ _ _ _) U3 F1' C3) as U1'.
  pose proof (In_x _ (IHf _ _ _ _ _) U1 U2) as W1; pose proof (In_x _ (IHf _ _ _ _ _) U1' U2) as W1'; pose proof (In_x _ (IHf _ _ _ _ _) U3 U2) as W3; pose proof (In_x _ (IHf _ _ _ _ _) U3' U2) as W3'.
  split; [exact (In_E _ (IHf _ _ _ _ _) W1 W3)|split; [exact (In_E _ (IHf _ _ _ _ _) W1 W3')|split; [exact (In_E _ (IHf _ _ _ _ _) W1' W3)|exact (In_E _ (IHf _ _ _ _ _) W1' W3')]]].
Qed.
Section CastG.
Context {G1 G1'} (w01 : G1 ⊑ G1') {Va1} (a1 : code set G1' Va1) (K1 : forall D (w : D ⊑ G1'), term -> Va1 D w -> Prop)
  {Vf1 : forall D (w : D ⊑ G1') (b : term) (v : Va1 D w), K1 D w b v -> forall X, X ⊑ D -> Type} (f1 : forall D (w : D ⊑ G1') b (v : Va1 D w) k, code set D (Vf1 D w b v k)).
Context D (w : D ⊑ G) (w1 : D ⊑ G1) (H : cGw ≈[w, w1] cG G1 G1' w01 Va1 a1 K1 Vf1 f1).
Notation C1 := (cG G1 G1' w01 Va1 a1 K1 Vf1 f1).
Let H' : cPw w0 set a K f ≈[w, w1] cP G1 G1' w01 set Va1 a1 K1 Vf1 f1 := H.
Let Xa {X} (u : X ⊑ D) := X_ u (proj1 (proj2 H)).
Lemma g_dn {X} (u : X ⊑ D) {b v1} (k1 : K1 X (u ∘ w1 ∘ w01) b v1) : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b (dn IHa (Xa u) v1) b v1.
Proof. exact (c_dn w0 set a K f IHa w01 set a1 K1 f1 D w w1 H' u k1). Qed.
Lemma g_up {X} (u : X ⊑ D) {b v} (k : K X (u ∘ w ∘ w0) b v) : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b v b (up IHa (Xa u) v).
Proof. exact (c_up w0 set a K f IHa w01 set a1 K1 f1 D w w1 H' u k). Qed.
Lemma g_f {X} (u : X ⊑ D) {b v b1 v1} (M : E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b v b1 v1) k k1 : f X (u ∘ w ∘ w0) b v k ≈[hid, hid] f1 X (u ∘ w1 ∘ w01) b1 v1 k1.
Proof. exact (c_f w0 set a K f IHa w01 set a1 K1 f1 D w w1 H' u M k k1). Qed.
Notation SV := (sgv (fun X (u : X ⊑ D) => Va X (u ∘ w ∘ w0)) (fun X u b v => K X (u ∘ w ∘ w0) b v) (fun X u b v k => Vf X (u ∘ w ∘ w0) b v k X hid)).
Notation SV1 := (sgv (fun X (u : X ⊑ D) => Va1 X (u ∘ w1 ∘ w01)) (fun X u b v => K1 X (u ∘ w1 ∘ w01) b v) (fun X u b v k => Vf1 X (u ∘ w1 ∘ w01) b v k X hid)).
(* the representatives are also required to be valid at the initial value *)
Definition G_up (g : SV) : SV1 := mkG (fun X u => up IHa (Xa u) (g1 g X u)) (fun X u b => K X (u ∘ w ∘ w0) b (g1 g X u) /\ gR g X u b)
  (fun X u b k1 q => up (IHf _ _ _ _ _) (g_f u (g_up u (proj1 q)) (proj1 q) k1) (g2 g X u b (proj1 q) (proj2 q))).
Definition G_dn (g : SV1) : SV := mkG (fun X u => dn IHa (Xa u) (g1 g X u)) (fun X u b => K1 X (u ∘ w1 ∘ w01) b (g1 g X u) /\ gR g X u b)
  (fun X u b k q => dn (IHf _ _ _ _ _) (g_f u (g_dn u (proj1 q)) k (proj1 q)) (g2 g X u b (proj1 q) (proj2 q))).
Lemma G_l_up t g : E (rl cGw _ _ cGw) D w w t g t g -> E (rl cGw _ _ C1) D w w1 t g t (G_up g).
Proof.
intros Hg; pose proof (G_eq2 _ _ _ _ _ _ _ _ _ _ H H) as H0; pose proof (G_cl H0 H0 Hg) as CL; destruct Hg as (A&B&B'&C).
assert (Q0 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ H0 u); assert (Q1 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ H u).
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
- intros X u b Hb; destruct (R X u) as (x0&I1&I2&_); pose proof (In_x a IHa I1 (In_ext a IHa I1 (Q1 X u) Hb)) as Ib; split; [exact (o_k _ _ _ _ _ _ _ H0 u Ib)|exact (B' X u b (In_E a IHa I1 Ib))].
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; pose (kb := proj1 q'); pose (qb := proj2 q'); pose (kby := proj1 q1'); pose (qby := proj2 q1'); destruct (R X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2]; pose proof (o_k0 _ _ _ _ _ _ _ H0 u I1) as k0.
  pose proof (In_ext' a IHa I2 (Q0 X u) Hb) as Ib; pose proof (In_ext a IHa I1 (Q1 X u) Hb') as Ib'; pose proof (In_x a IHa I1 Ib') as Ic.
  pose proof (In_x a IHa J1 (In_rst a Y y Ib)) as Jb; pose proof (In_x a IHa J2 (In_rst a Y y Ib')) as Jb'; pose proof (In_x a IHa J1 (In_rst a Y y Ib')) as Jc.
  destruct (C X u b b' (In_E a IHa Ib I1) (In_E a IHa I1 Ic) Y y k k1 kb kby q q1 qb qby) as (C1&C2&C3&C4).
  assert (D1 : E (rl (f X (u ∘ w ∘ w0) b' (g1 g X u) kb) _ _ (f X (u ∘ w ∘ w0) b' (g1 g X u) kb)) X hid hid (tSnd (Rh u t)) (g2 g X u b' kb qb) (tSnd (Rh u t)) (g2 g X u b' kb qb)).
  { assert (kh : K X (hid ∘ u ∘ w ∘ w0) (Rh (@hid X) b') (g1 g X (hid ∘ u))) by (rewrite Rh_id; exact kb). assert (qh : gR g X (hid ∘ u) (Rh (@hid X) b')) by (rewrite Rh_id; exact qb).
    exact (E_hidv _ _ _ _ _ _ (proj1 (C X u b' b' (In_E a IHa Ic I1) (In_E a IHa I1 Ic) X hid kb kh kb kh qb qh qb qh))). }
  assert (D2 : E (rl (f Y (y ∘ u ∘ w ∘ w0) (Rh y b') (g1 g Y (y ∘ u)) kby) _ _ (f Y (y ∘ u ∘ w ∘ w0) (Rh y b') (g1 g Y (y ∘ u)) kby)) Y hid hid (tSnd (Rh (y ∘ u) t)) (g2 g Y (y ∘ u) (Rh y b') kby qby) (tSnd (Rh (y ∘ u) t)) (g2 g Y (y ∘ u) (Rh y b') kby qby)).
  { exact (proj2 (proj2 (proj2 (C X u b' b' (In_E a IHa Ic I1) (In_E a IHa I1 Ic) Y y kb kby kb kby qb qby qb qby)))). }
  pose proof (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (g_f u (g_up u kb) kb k') (l_up (IHf _ _ _ _ _) (g_f u (g_up u kb) kb k') D1)) as S1; rewrite <- SR in S1.
  pose proof (l_up (IHf _ _ _ _ _) (g_f (y ∘ u) (g_up (y ∘ u) kby) kby k1') D2) as S2; cbv zeta in *.
  pose proof (o_1 _ _ _ _ _ _ _ H0 u Ib k0 k Y y) as F1; pose proof (o_2 _ _ _ _ _ _ _ H0 u k0 Y y Jb k1) as F1'.
  pose proof (o_1 _ _ _ _ _ _ _ H0 u Ic k0 kb Y y) as F2; pose proof (o_2 _ _ _ _ _ _ _ H0 u k0 Y y Jc kby) as F2'.
  pose proof (o_1 _ _ _ _ _ _ _ H u Ib' k0 k' Y y) as F3; pose proof (o_2 _ _ _ _ _ _ _ H u k0 Y y Jb' k1') as F3'.
  split; [exact (l_trans (IHf _ _ _ _ _) F1 F2 F3 C1 S1)|split; [exact (l_trans (IHf _ _ _ _ _) F1 F2' F3' C2 S2)|split;
    [exact (l_trans (IHf _ _ _ _ _) F1' F2 F3 C3 S1)|exact (l_trans (IHf _ _ _ _ _) F1' F2' F3' C4 S2)]]].
Qed.
Lemma G_l_dn t g : E (rl C1 _ _ C1) D w1 w1 t g t g -> E (rl cGw _ _ C1) D w w1 t (G_dn g) t g.
Proof.
intros Hg; pose proof (G_eq2 _ _ _ _ _ _ _ _ _ _ H H) as H0; pose proof (G_cl H H Hg) as CL; destruct Hg as (A&B&B'&C).
assert (Q0 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ H0 u); assert (Q1 := fun X (u : X ⊑ D) => o_a _ _ _ _ _ _ _ H u).
assert (R : forall X (u : X ⊑ D), exists x0, In1 u (tFst (Rh u t)) x0 a (u ∘ w ∘ w0) (tFst (Rh u t)) (g1 (G_dn g) X u) /\ In1 u (tFst (Rh u t)) x0 a1 (u ∘ w1 ∘ w01) (tFst (Rh u t)) (g1 g X u) /\
  forall Y (y : Y ⊑ X), In a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (rv a _ _ _ y x0) a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (g1 (G_dn g) Y (y ∘ u)) /\
    In a (y ∘ u ∘ w ∘ w0) (Rh y (tFst (Rh u t))) (rv a _ _ _ y x0) a1 (y ∘ u ∘ w1 ∘ w01) (Rh y (tFst (Rh u t))) (g1 g Y (y ∘ u))).
{ intros X u; destruct (CL X u) as (x0&I1&_&J); exists x0.
  split; [exact (In_ext' a IHa I1 (Q0 X u) (l_dn IHa (Xa u) (In_E a IHa I1 I1)))|split; [exact I1|]]; intros Y y; destruct (J Y y) as [J1 _].
  split; [exact (In_ext' a IHa J1 (Q0 Y (y ∘ u)) (l_dn IHa (Xa (y ∘ u)) (In_E a IHa J1 J1)))|exact J1]. }
split; [|split; [|split]].
- intros X u Y y; destruct (R X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2]; pose proof (In_rst a Y y I1) as M1; pose proof (In_rst a Y y I2) as M2; cbv zeta; rewrite !FR.
  split; [exact (In_E a IHa M1 M2)|split; [exact (In_E a IHa M1 J2)|split; [exact (In_E a IHa J1 M2)|exact (In_E a IHa J1 J2)]]].
- intros X u b Hb; destruct (R X u) as (x0&I1&I2&_); pose proof (In_x a IHa I2 (In_ext' a IHa I2 (Q0 X u) Hb)) as Ib; split; [exact (o_k _ _ _ _ _ _ _ H u Ib)|exact (B X u b (In_E a IHa Ib I2))].
- intros X u b Hb; destruct (R X u) as (x0&I1&I2&_); exact (B' X u b (In_E a IHa I2 (In_ext a IHa I1 (Q1 X u) Hb))).
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; pose (kb := proj1 q); pose (qb := proj2 q); pose (kby := proj1 q1); pose (qby := proj2 q1); destruct (R X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2]; pose proof (o_k0 _ _ _ _ _ _ _ H u I2) as k0.
  pose proof (In_ext' a IHa I2 (Q0 X u) Hb) as Ib; pose proof (In_ext a IHa I1 (Q1 X u) Hb') as Ib'; pose proof (In_x a IHa I2 Ib) as Ic.
  pose proof (In_x a IHa J1 (In_rst a Y y Ib)) as Jb; pose proof (In_x a IHa J2 (In_rst a Y y Ib')) as Jb'; pose proof (In_x a IHa J2 (In_rst a Y y Ib)) as Jc.
  destruct (C X u b b' (In_E a IHa Ic I2) (In_E a IHa I2 Ib') Y y kb kby k' k1' qb qby q' q1') as (C1&C2&C3&C4).
  assert (D1 : E (rl (f1 X (u ∘ w1 ∘ w01) b (g1 g X u) kb) _ _ (f1 X (u ∘ w1 ∘ w01) b (g1 g X u) kb)) X hid hid (tSnd (Rh u t)) (g2 g X u b kb qb) (tSnd (Rh u t)) (g2 g X u b kb qb)).
  { assert (kh : K1 X (hid ∘ u ∘ w1 ∘ w01) (Rh (@hid X) b) (g1 g X (hid ∘ u))) by (rewrite Rh_id; exact kb). assert (qh : gR g X (hid ∘ u) (Rh (@hid X) b)) by (rewrite Rh_id; exact qb).
    exact (E_hidv _ _ _ _ _ _ (proj1 (C X u b b (In_E a IHa Ic I2) (In_E a IHa I2 Ic) X hid kb kh kb kh qb qh qb qh))). }
  assert (D2 : E (rl (f1 Y (y ∘ u ∘ w1 ∘ w01) (Rh y b) (g1 g Y (y ∘ u)) kby) _ _ (f1 Y (y ∘ u ∘ w1 ∘ w01) (Rh y b) (g1 g Y (y ∘ u)) kby)) Y hid hid (tSnd (Rh (y ∘ u) t)) (g2 g Y (y ∘ u) (Rh y b) kby qby) (tSnd (Rh (y ∘ u) t)) (g2 g Y (y ∘ u) (Rh y b) kby qby)).
  { exact (proj2 (proj2 (proj2 (C X u b b (In_E a IHa Ic I2) (In_E a IHa I2 Ic) Y y kb kby kb kby qb qby qb qby)))). }
  pose proof (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (g_f u (g_dn u kb) k kb) (l_dn (IHf _ _ _ _ _) (g_f u (g_dn u kb) k kb) D1)) as S1; rewrite <- SR in S1.
  pose proof (l_dn (IHf _ _ _ _ _) (g_f (y ∘ u) (g_dn (y ∘ u) kby) k1 kby) D2) as S2; cbv zeta in *.
  pose proof (o_1 _ _ _ _ _ _ _ H0 u Ib k0 k Y y) as F1; pose proof (o_2 _ _ _ _ _ _ _ H0 u k0 Y y Jb k1) as F1'.
  pose proof (o_1 _ _ _ _ _ _ _ H u Ic k0 kb Y y) as F2; pose proof (o_2 _ _ _ _ _ _ _ H u k0 Y y Jc kby) as F2'.
  pose proof (o_1 _ _ _ _ _ _ _ H u Ib' k0 k' Y y) as F3; pose proof (o_2 _ _ _ _ _ _ _ H u k0 Y y Jb' k1') as F3'.
  split; [exact (l_trans (IHf _ _ _ _ _) F1 F2 F3 S1 C1)|split; [exact (l_trans (IHf _ _ _ _ _) F1 F2 F3' S1 C2)|split;
    [exact (l_trans (IHf _ _ _ _ _) F1' F2' F3 S2 C3)|exact (l_trans (IHf _ _ _ _ _) F1' F2' F3' S2 C4)]]].
Qed.
End CastG.
(* the equivalences behind the second components *)
Lemma G_E4 D (w : D ⊑ G) G1 G1' (w01 : G1 ⊑ G1') Va1 a1 K1 Vf1 f1 w1 (H1 : cGw ≈[w, w1] cG G1 G1' w01 Va1 a1 K1 Vf1 f1) t (g : sgv (fun X (u : X ⊑ D) => Va X (u ∘ w ∘ w0)) (fun X u b v => K X (u ∘ w ∘ w0) b v) (fun X u b v k => Vf X (u ∘ w ∘ w0) b v k X hid)) t' (g' : sgv (fun X (u : X ⊑ D) => Va1 X (u ∘ w1 ∘ w01)) (fun X u b v => K1 X (u ∘ w1 ∘ w01) b v) (fun X u b v k => Vf1 X (u ∘ w1 ∘ w01) b v k X hid)) :
  G_fst a a1 (w ∘ w0) (w1 ∘ w01) t (g1 g) t' (g1 g') -> forall X (u : X ⊑ D) b b', E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) b (g1 g X u) (tFst (Rh u t')) (g1 g' X u) ->
  E (rl a _ _ a1) X (u ∘ w ∘ w0) (u ∘ w1 ∘ w01) (tFst (Rh u t)) (g1 g X u) b' (g1 g' X u) -> forall Y (y : Y ⊑ X) k k1 k' k1',
  let c := f X (u ∘ w ∘ w0) b (g1 g X u) k in let c1 := f Y (y ∘ u ∘ w ∘ w0) (Rh y b) (g1 g Y (y ∘ u)) k1 in
  let c' := f1 X (u ∘ w1 ∘ w01) b' (g1 g' X u) k' in let c1' := f1 Y (y ∘ u ∘ w1 ∘ w01) (Rh y b') (g1 g' Y (y ∘ u)) k1' in
  Eq (rl c _ _ c') Y y y /\ Eq (rl c _ _ c1') Y y hid /\ Eq (rl c1 _ _ c') Y hid y /\ Eq (rl c1 _ _ c1') Y hid hid.
Proof.
intros H X u b b' Hb Hb' Y y k k1 k' k1'; pose proof (G_eq2 _ _ _ _ _ _ _ _ _ _ H1 H1) as H0; destruct (G_cl0 H0 H1 H X u) as (x0&I1&I2&J); destruct (J Y y) as [J1 J2].
pose proof (o_k0 _ _ _ _ _ _ _ H0 u I1) as k0.
pose proof (In_ext' a IHa I2 (o_a _ _ _ _ _ _ _ H0 u) Hb) as Ib; pose proof (In_ext a IHa I1 (o_a _ _ _ _ _ _ _ H1 u) Hb') as Ib'.
pose proof (In_x a IHa J1 (In_rst a Y y Ib)) as Jb; pose proof (In_x a IHa J2 (In_rst a Y y Ib')) as Jb'.
pose proof (o_1 _ _ _ _ _ _ _ H0 u Ib k0 k Y y) as F1; pose proof (o_2 _ _ _ _ _ _ _ H0 u k0 Y y Jb k1) as F1'.
pose proof (o_1 _ _ _ _ _ _ _ H1 u Ib' k0 k' Y y) as F3; pose proof (o_2 _ _ _ _ _ _ _ H1 u k0 Y y Jb' k1') as F3'.
exact (conj (l_eq (IHf _ _ _ _ _) F1 F3) (conj (l_eq (IHf _ _ _ _ _) F1 F3') (conj (l_eq (IHf _ _ _ _ _) F1' F3) (l_eq (IHf _ _ _ _ _) F1' F3')))).
Qed.
Definition G_law : Law cGw.
Proof.
unshelve refine {| l_eq2 := G_eq2; l_eq := G_eq; l_sym := G_sym; l_trans := G_trans; l_mix2 := G_mix2; l_mix := G_mix;
  up := fun D w s1 G1 V1 c1 => match c1 in code _ G1 V1 return forall w1, cGw ≈[w, w1] c1 -> _ -> V1 D w1 with
    | cG G1 G1' w01 Va1 a1 K1 Vf1 f1 => fun w1 H => G_up w01 a1 K1 f1 D w w1 H | _ => fun _ H => False_rect _ H end;
  dn := fun D w s1 G1 V1 c1 => match c1 in code _ G1 V1 return forall w1, cGw ≈[w, w1] c1 -> V1 D w1 -> _ with
    | cG G1 G1' w01 Va1 a1 K1 Vf1 f1 => fun w1 H => G_dn w01 a1 K1 f1 D w w1 H | _ => fun _ H => False_rect _ H end |}.
- intros D w s1 G1 V1 c1 w1 H t v; destruct c1; try contradiction; apply G_l_up.
- intros D w s1 G1 V1 c1 w1 H t v; destruct c1; try contradiction; apply G_l_dn.
Defined.
End LawG.


Local Ltac inv c := destruct c; try contradiction.
Lemma Et_mix D t t' : Et D t t' -> Et D t t.
Proof. intros H; exact (Basics.N0_trans _ _ _ _ H (Basics.N0_sym _ _ _ H)). Qed.
Definition laws {s G V} (c : code s G V) : Law c.
Proof.
induction c as [G|G P|G|G|G l|G G0 w0 so Va a IHa K Vf f IHf|G G0 w0 Va a IHa K Vf f IHf]; [| | | | |exact (P_law w0 so a K f IHa IHf)|exact (G_law w0 a K f IHa IHf)].
- unshelve refine {| up := fun D w s1 G1 V1 c1 w1 H _ => dv c1 D w1; dn := fun _ _ _ _ _ _ _ _ _ => tt |}.
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 H H'; inv c1; inv c2; exact I.
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 H H'; inv c1; inv c2; exact I.
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 t v t' v' H H'; inv c1; inv c2; apply Basics.N0_sym.
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 s3 G3 V3 c3 w3 t v t' v' t'' v'' H H' H''; inv c1; inv c2; inv c3; apply Basics.N0_trans.
  + intros D w s1 G1 V1 c1 w1 H t v; inv c1; intros K; exact K.
  + intros D w s1 G1 V1 c1 w1 H t v; inv c1; intros K; exact K.
  + intros D w s1 G1 V1 c1 w1 t v t' v' H; inv c1; intros K; exact K.
  + intros D w s1 G1 V1 c1 w1 t v t' v' H; inv c1; intros _ K; exact (Et_mix _ _ _ (Basics.N0_sym _ _ _ K)).
- assert (T : forall D (w : D ⊑ G) G1 (P1 : prp G1) w1 G2 (P2 : prp G2) w2, cS G P ≈[w, w1] cS G1 P1 -> cS G P ≈[w, w2] cS G2 P2 ->
    tv (rst w1 P1) /\ tv (rst w2 P2) /\ eqp (rst w1 P1) (rst w2 P2)).
  { intros D w G1 P1 w1 G2 P2 w2 (H1&H2&H3) (K1&K2&K3); split; [exact H2|split; [exact K2|exact (eqp_trans _ _ _ _ (eqp_sym _ _ _ H3) K3)]]. }
  unshelve refine {| up := fun D w s1 G1 V1 c1 w1 H _ => dv c1 D w1; dn := fun _ _ _ _ _ _ _ _ _ => tt |}.
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 H H'; inv c1; inv c2; destruct H as (H1&H2&H3), H' as (K1&K2&K3).
    split; [exact H1|split; [exact K1|exact (eqp_trans _ _ _ _ H3 (eqp_sym _ _ _ K3))]].
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 H H'; inv c1; inv c2; exact (T _ _ _ _ _ _ _ _ H H').
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 t v t' v' H H'; inv c1; inv c2; intros [K K']; exact (conj K' K).
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 s3 G3 V3 c3 w3 t v t' v' t'' v'' H H' H''; inv c1; inv c2; inv c3; intros [K _] [_ M]; exact (conj K M).
  + intros D w s1 G1 V1 c1 w1 H t v; inv c1; destruct H as (_&_&Q); intros [K _]; split; [exact K|exact (proj1 (Q D hid) K)].
  + intros D w s1 G1 V1 c1 w1 H t v; inv c1; destruct H as (_&_&Q); intros [K _]; split; [exact (proj2 (Q D hid) K)|exact K].
  + intros D w s1 G1 V1 c1 w1 t v t' v' H; inv c1; intros [K _]; exact (conj K K).
  + intros D w s1 G1 V1 c1 w1 t v t' v' H; inv c1; intros K _; exact K.
- unshelve refine {| up := fun D w s1 G1 V1 c1 => match c1 in code _ G1 V1 return forall w1, cN G ≈[w, w1] c1 -> num -> V1 D w1 with cN _ => fun _ _ v => v | _ => fun _ H => False_rect _ H end;
    dn := fun D w s1 G1 V1 c1 => match c1 in code _ G1 V1 return forall w1, cN G ≈[w, w1] c1 -> V1 D w1 -> num with cN _ => fun _ _ v => v | _ => fun _ H => False_rect _ H end |}.
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 H H'; inv c1; inv c2; exact I.
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 H H'; inv c1; inv c2; exact I.
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 t v t' v' H H'; inv c1; inv c2; intros [e K]; cbn in *; subst; split; [reflexivity|now apply nrel_sym].
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 s3 G3 V3 c3 w3 t v t' v' t'' v'' H H' H''; inv c1; inv c2; inv c3; intros [e K] [e' K']; cbn in *; subst; split; [reflexivity|now apply (nrel_trans _ _ _ t')].
  + intros D w s1 G1 V1 c1 w1 H t v; inv c1; intros K; exact K.
  + intros D w s1 G1 V1 c1 w1 H t v; inv c1; intros K; exact K.
  + intros D w s1 G1 V1 c1 w1 t v t' v' H; inv c1; intros [_ K]; exact (conj eq_refl K).
  + intros D w s1 G1 V1 c1 w1 t v t' v' H; inv c1; intros [e _] [_ K]; exact (conj e (nrel_trans _ _ _ _ _ (nrel_sym _ _ _ _ K) K)).
- unshelve refine {| up := fun D w s1 G1 V1 c1 => match c1 in code _ G1 V1 return forall w1, cT G ≈[w, w1] c1 -> prp D -> V1 D w1 with cT _ => fun _ _ v => v | _ => fun _ H => False_rect _ H end;
    dn := fun D w s1 G1 V1 c1 => match c1 in code _ G1 V1 return forall w1, cT G ≈[w, w1] c1 -> V1 D w1 -> prp D with cT _ => fun _ _ v => v | _ => fun _ H => False_rect _ H end |}.
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 H H'; inv c1; inv c2; exact I.
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 H H'; inv c1; inv c2; exact I.
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 t v t' v' H H'; inv c1; inv c2; intros (H1&H2&H3&H4).
    split; [now apply cv_sym|split; [exact H3|split; [exact H2|now apply eqp_sym]]].
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 s3 G3 V3 c3 w3 t v t' v' t'' v'' H H' H''; inv c1; inv c2; inv c3; intros (H1&H2&H3&H4) (K1&K2&K3&K4).
    split; [exact (cv_trans _ _ _ H1 K1)|split; [exact H2|split; [exact K3|exact (eqp_trans _ _ _ _ H4 K4)]]].
  + intros D w s1 G1 V1 c1 w1 H t v; inv c1; intros K; exact K.
  + intros D w s1 G1 V1 c1 w1 H t v; inv c1; intros K; exact K.
  + intros D w s1 G1 V1 c1 w1 t v t' v' H; inv c1; intros (H1&H2&_&_); split; [exact H1|split; [exact H2|split; [exact H2|apply eqp_refl]]].
  + intros D w s1 G1 V1 c1 w1 t v t' v' H; inv c1; intros (_&M) (K&_); exact (conj (cv_r _ _ K) M).
- unshelve refine {| up := fun D w s1 G1 V1 c1 => match c1 in code _ G1 V1 return forall w1, cL G l ≈[w, w1] c1 -> LV L D -> V1 D w1 with cL _ _ => fun _ _ v => v | _ => fun _ H => False_rect _ H end;
    dn := fun D w s1 G1 V1 c1 => match c1 in code _ G1 V1 return forall w1, cL G l ≈[w, w1] c1 -> V1 D w1 -> LV L D with cL _ _ => fun _ _ v => v | _ => fun _ H => False_rect _ H end |}.
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 H H'; inv c1; inv c2; exact I.
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 H H'; inv c1; inv c2; exact I.
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 t v t' v' H H'; inv c1; inv c2; apply L_sym.
  + intros D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2 s3 G3 V3 c3 w3 t v t' v' t'' v'' H H' H''; inv c1; inv c2; inv c3; apply L_trans.
  + intros D w s1 G1 V1 c1 w1 H t v; inv c1; intros K; exact K.
  + intros D w s1 G1 V1 c1 w1 H t v; inv c1; intros K; exact K.
  + intros D w s1 G1 V1 c1 w1 t v t' v' H; inv c1; exact (L_mix2 L _ _ _ _ _).
  + intros D w s1 G1 V1 c1 w1 t v t' v' H; inv c1; exact (L_mix L _ _ _ _ _).
Defined.

(** ** Symmetry and transitivity without a handle *)
Section Sym.
Context {s1 G1 V1} (c1 : code s1 G1 V1) {s2 G2 V2} (c2 : code s2 G2 V2) {s3 G3 V3} (c3 : code s3 G3 V3) {D} {w1 : D ⊑ G1} {w2 : D ⊑ G2} {w3 : D ⊑ G3}.
Lemma q_sym : c1 ≈[w1, w2] c2 -> c2 ≈[w2, w1] c1.
Proof. intros H; exact (l_eq (laws c1) H (l_eq2 (laws c1) H H)). Qed.
Lemma q_l : c1 ≈[w1, w2] c2 -> c1 ≈[w1, w1] c1.
Proof. intros H; exact (l_eq2 (laws c1) H H). Qed.
Lemma q_r : c1 ≈[w1, w2] c2 -> c2 ≈[w2, w2] c2.
Proof. intros H; exact (l_eq (laws c1) H H). Qed.
End Sym.
Section Trans.
Context {s1 G1 V1} (c1 : code s1 G1 V1) {s2 G2 V2} (c2 : code s2 G2 V2) {s3 G3 V3} (c3 : code s3 G3 V3) {D} {w1 : D ⊑ G1} {w2 : D ⊑ G2} {w3 : D ⊑ G3}.
Lemma q_trans : c1 ≈[w1, w2] c2 -> c2 ≈[w2, w3] c3 -> c1 ≈[w1, w3] c3.
Proof. intros H H'; exact (l_eq (laws c2) (q_sym c1 c2 H) H'). Qed.
Context {t : term} {v : V1 D w1} {t' : term} {v' : V2 D w2}.
Lemma e_sym : c1 ≈[w1, w2] c2 -> E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c1) D w2 w1 t' v' t v.
Proof. intros H; exact (l_sym (laws c1) (q_l c1 c2 H) H). Qed.
Lemma e_trans {t'' v''} : c1 ≈[w1, w2] c2 -> c2 ≈[w2, w3] c3 ->
  E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c3) D w2 w3 t' v' t'' v'' -> E (rl c1 _ _ c3) D w1 w3 t v t'' v''.
Proof. intros H H'; exact (l_trans (laws c2) (q_sym c1 c2 H) (q_l c2 c3 H') H'). Qed.
End Trans.
Section Refl.
Context {s1 G1 V1} (c1 : code s1 G1 V1) {s2 G2 V2} (c2 : code s2 G2 V2) {D} {w1 : D ⊑ G1} {w2 : D ⊑ G2}.
Lemma e_l {t v t' v'} : c1 ≈[w1, w2] c2 -> E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c1 _ _ c1) D w1 w1 t v t v.
Proof. intros H K; exact (e_trans _ _ _ H (q_sym _ _ H) K (e_sym _ _ H K)). Qed.
Lemma e_r {t v t' v'} : c1 ≈[w1, w2] c2 -> E (rl c1 _ _ c2) D w1 w2 t v t' v' -> E (rl c2 _ _ c2) D w2 w2 t' v' t' v'.
Proof. intros H K; exact (e_trans _ _ _ (q_sym _ _ H) H (e_sym _ _ H K) K). Qed.
(* values can be moved along an equivalence *)
Lemma e_to {t v} : c1 ≈[w1, w2] c2 -> E (rl c1 _ _ c1) D w1 w1 t v t v -> exists v', E (rl c1 _ _ c2) D w1 w2 t v t v'.
Proof. intros H K; eexists; exact (l_up (laws c1) H K). Qed.
Lemma e_from {t v'} : c1 ≈[w1, w2] c2 -> E (rl c2 _ _ c2) D w2 w2 t v' t v' -> exists v, E (rl c1 _ _ c2) D w1 w2 t v t v'.
Proof. intros H K; eexists; exact (l_dn (laws c1) H K). Qed.
End Refl.
Lemma rv_dv {s G V} (c : code s G V) D (w : D ⊑ G) X (u : X ⊑ D) : rv c D w X u (dv c D w) = dv c X (u ∘ w).
Proof. destruct c; try reflexivity; apply Lr_d. Qed.
(* related arguments are valid, and so are their restrictions *)
Lemma Ks_get {s G V} {a : code s G V} {s' G' V'} {a' : code s' G' V'} {K K' D} {w : D ⊑ G} {w' : D ⊑ G'} : a ≈[w, w'] a' -> Ks (rl a _ _ a') K K' D w w' ->
  forall X (u : X ⊑ D) b v b' v', E (rl a _ _ a') X (u ∘ w) (u ∘ w') b v b' v' -> forall Y (y : Y ⊑ X),
  K X (u ∘ w) b v /\ K Y (y ∘ u ∘ w) (Rh y b) (rv a _ _ _ y v) /\ K' X (u ∘ w') b' v' /\ K' Y (y ∘ u ∘ w') (Rh y b') (rv a' _ _ _ y v').
Proof.
intros Ha [S1 S2] X u b v b' v' H Y y; pose proof (E_rst _ _ _ _ _ _ _ _ y _ _ _ _ (Eq_rst _ _ _ _ _ _ _ _ u Ha) H) as H'.
split; [apply S1; eexists _, _; exact H|split; [apply (S1 Y (y ∘ u)); eexists _, _; exact H'|split; [apply S2; eexists _, _; exact H|apply (S2 Y (y ∘ u)); eexists _, _; exact H']]].
Qed.
End Codes.
Arguments Eq {G V G' V'}. Arguments E {G V G' V'}.
Arguments l_eq {L s G V c} _ {D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2}. Arguments l_eq2 {L s G V c} _ {D w s1 G1 V1 c1 w1 s2 G2 V2 c2 w2}.
Arguments l_mix2 {L s G V c} _ {D w s1 G1 V1 c1 w1 t v t' v'}. Arguments l_mix {L s G V c} _ {D w s1 G1 V1 c1 w1 t v t' v'}.
Arguments l_up {L s G V c} _ {D w s1 G1 V1 c1 w1} H {t v}. Arguments l_dn {L s G V c} _ {D w s1 G1 V1 c1 w1} H {t v}.
Arguments q_sym {L s1 G1 V1 c1 s2 G2 V2 c2 D w1 w2} H. Arguments q_l {L s1 G1 V1 c1 s2 G2 V2 c2 D w1 w2} H. Arguments q_r {L s1 G1 V1 c1 s2 G2 V2 c2 D w1 w2} H.
Arguments q_trans {L s1 G1 V1 c1 s2 G2 V2 c2 s3 G3 V3 c3 D w1 w2 w3} H H'.
Arguments e_sym {L s1 G1 V1 c1 s2 G2 V2 c2 D w1 w2 t v t' v'} H K.
Arguments e_trans {L s1 G1 V1 c1 s2 G2 V2 c2 s3 G3 V3 c3 D w1 w2 w3 t v t' v' t'' v''} H H' K K'.
Arguments e_l {L s1 G1 V1 c1 s2 G2 V2 c2 D w1 w2 t v t' v'} H K. Arguments e_r {L s1 G1 V1 c1 s2 G2 V2 c2 D w1 w2 t v t' v'} H K.
Arguments e_to {L s1 G1 V1 c1 s2 G2 V2 c2 D w1 w2 t v} H K. Arguments e_from {L s1 G1 V1 c1 s2 G2 V2 c2 D w1 w2 t v'} H K.
Arguments Ks_get {L s G V a s' G' V' a' K K' D w w'}.
Notation "c ≈[ w , w' ] c'" := (Eq (rl _ c _ _ c') _ w w') (at level 70).
