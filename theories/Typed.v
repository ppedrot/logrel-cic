(* The typed part of the model: over the codes of the untyped logical relation, which provide normal forms and their uniqueness,
   the types with a given code, and their elements with a given value, are strongly typed. These are predicates, not relations:
   conversion is recovered from the equality of normal forms, by soundness. Worlds are restricted to well-formed contexts. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Import Values Codes Escape Levels.
From ImpredToy Require Import Typing Decl Strong.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, sc, bot, bot_dec).
Set Universe Polymorphism.

(** * Weakenings *)
Definition wfx (D : context) : Prop := inhabited ([ ⊢ D ]).
Definition wkr {X D} (u : X ⊑ D) : nat -> nat := wk_to_ren (wk (act u X wk_id)).
Lemma Rh_rn X D (u : X ⊑ D) t : Rh u t = rn (wkr u) t. Proof. reflexivity. Qed.
Lemma Cw_wk {X D} (u : X ⊑ D) : wfx X -> Cw X (wkr u) D.
Proof.
intros HX; split; [exact HX|exact (wk_inj _)|]; intros n A s H; exists (rn (wkr u) A); pose proof (in_ctx_wk _ _ _ _ _ (act u X wk_id) H) as K.
split; [constructor; exact K|split; [|intros _; now left]]; destruct HX as [HX]; apply cT_refl; constructor; exact (in_ty HX K).
Qed.
Lemma sbs_eq X D (u : X ⊑ D) B b : sbs u B b = (rn (up1 (wkr u)) B)[b..]. Proof. reflexivity. Qed.
Section Rst.
Context {X D} (u : X ⊑ D) (HX : wfx X).
Lemma WT_rst {l s A} : WT l D s A -> WT l X s (Rh u A). Proof. intros H; exact (proj1 W_ren _ _ _ _ H _ _ (Cw_wk u HX)). Qed.
Lemma WE_rst {A t} : WE D A t -> WE X (Rh u A) (Rh u t). Proof. intros H; exact (proj1 (proj2 (proj2 W_ren)) _ _ _ H _ _ (Cw_wk u HX)). Qed.
Lemma WNt_rst {t} : WNt D t -> WNt X (Rh u t). Proof. intros H; exact (proj1 (proj2 (proj2 (proj2 W_ren))) _ _ H _ _ (Cw_wk u HX)). Qed.
Lemma CT_rst {s A B} : CT D s A B -> CT X s (Rh u A) (Rh u B). Proof. exact (Cw_CT (Cw_wk u HX)). Qed.
Lemma tm_rst {s A t} : tm D s A t -> tm X s (Rh u A) (Rh u t). Proof. exact (Cw_tm (Cw_wk u HX)). Qed.
Lemma cE_rst {s A t t'} : cE D s A t t' -> cE X s (Rh u A) (Rh u t) (Rh u t'). Proof. exact (Cw_cE (Cw_wk u HX)). Qed.
Lemma rd_rst {t t'} : rd t t' -> rd (Rh u t) (Rh u t'). Proof. exact (rd_rn (wk_inj _)). Qed.
Lemma WT_rst1 {l l' s s' F B} : WT l D s F -> WT l' (D ,, F @ s) s' B -> WT l' (X ,, Rh u F @ s) s' (rn (up1 (wkr u)) B).
Proof. intros HF HB; exact (proj1 W_ren _ _ _ _ HB _ _ (Cw_WT (WT_rst HF) (Cw_wk u HX))). Qed.
End Rst.

(** * Neutral terms *)
Definition NE D A t : Prop := exists n T, cE D set A t n /\ rd t n /\ WN D T n /\ CT D set T A.
Definition posT D A : Prop := exists P, CT D set A P /\ pos P.
Lemma NE_WE {D A t} : posT D A -> NE D A t -> WE D A t.
Proof. intros (P&HP&H) (n&T&E&R&W&HT); exact (eNe _ _ P _ n T HP H (cE_conv E (proj1 HP)) R W (CT_trans HT HP)). Qed.
Lemma NE_tm {D A t} : NE D A t -> tm D set A t. Proof. intros (n&T&E&_); exact (cE_l E). Qed.
Lemma NE_rst {X D} (u : X ⊑ D) {A t} : wfx X -> NE D A t -> NE X (Rh u A) (Rh u t).
Proof.
intros HX (n&T&E&R&W&HT); exists (Rh u n), (Rh u T); split; [now apply cE_rst|split; [now apply rd_rst|split; [|now apply CT_rst]]].
exact (proj2 (proj2 (proj2 (proj2 W_ren))) _ _ _ W _ _ (Cw_wk u HX)).
Qed.
Lemma NE_conv {D A A' t} : CT D set A A' -> NE D A t -> NE D A' t.
Proof. intros H (n&T&E&R&W&HT); exists n, T; split; [exact (cE_conv E (proj1 H))|split; [exact R|split; [exact W|exact (CT_trans HT H)]]]. Qed.
Lemma NE_exp {D A t t1} : cE D set A t t1 -> rd t t1 -> NE D A t1 -> NE D A t.
Proof. intros H K (n&T&E&R&W&HT); exists n, T; split; [exact (cE_trans H E)|split; [exact (rd_trans K R)|split; assumption]]. Qed.
Lemma NE_i {D A n} : WN D A n -> CT D set A A -> NE D A n.
Proof. intros H K; exists n, A; split; [exact (cE_refl (WN_tm H))|split; [constructor; reflexivity|split; assumption]]. Qed.
Lemma NE_N0 {D A t} : bot D -> NE D A t -> Basics.N0r D t t.
Proof.
intros B (n&T&E&[R]&W&HT); pose proof (proj2 (proj2 (WN_cv W))) as N; destruct (WN_ne W) as [(m&[M]&[Wm]) _].
apply (Basics.N0i _ _ _ m m B); [|now etransitivity|now etransitivity|exact Wm|exact Wm].
exact (cv_tm (cE_l E) (cE_l E) (eqN_exp (inhabits R) (inhabits R) N)).
Qed.
Lemma WT_CTs {l l' D s F B a a'} : WT l' (D ,, F @ s) set B -> cE D s F a a' -> WT l D set B[a..] -> WT l D set B[a'..] -> (s = set -> cv D a a') -> CT D set B[a..] B[a'..].
Proof.
intros HB H K K' Hc; pose proof (WT_ty HB) as T; split; [exact (cT_sub T H)|exact (cv_ty (WT_ty K) (WT_ty K') (eqN_sub1 T T (cv_N (WT_cv HB)) Hc K K'))].
Qed.
Lemma NE_app {D F s B f a} : NE D (tProd F s B) f -> WT true D s F -> WT true (D ,, F @ s) set B -> tm D s F a -> (s = set -> WE D F a) -> WT true D set B[a..] -> NE D B[a..] (tApp f a s).
Proof.
intros (n&T&E&[R]&W&HT) HF HB Ha Ha' HI; exists (tApp n a s), B[a..]; split; [|split; [constructor; now apply redalg_app|split; [|exact (WT_CT HI)]]].
- exact (cE_app (WT_ty HF) (WT_ty HB) E (cE_refl Ha) (cT_refl (WT_ty HI))).
- destruct s; [exact (wApp _ _ _ _ _ _ W HT HF HB (Ha' eq_refl) HI)|exact (wAppP _ _ _ _ _ _ W HT HF HB Ha HI)].
Qed.
Lemma NE_fst {D F B p} : NE D (tSig F B) p -> WT true D set F -> WT true (D ,, F @ set) set B -> NE D F (tFst p).
Proof.
intros (n&T&E&[R]&W&HT) HF HB; exists (tFst n), F; split; [exact (cE_fst (WT_ty HF) (WT_ty HB) E)|split; [constructor; now apply redalg_fst|split; [exact (wFst _ _ _ _ _ W HT HF HB)|exact (WT_CT HF)]]].
Qed.
(* the type is an instance by any term convertible to the first projection *)
Lemma NE_snd {D F B p b} : NE D (tSig F B) p -> WT true D set F -> WT true (D ,, F @ set) set B -> (forall n, NE D F (tFst n) -> cE D set F (tFst p) (tFst n) -> rd (tFst p) (tFst n) -> WT true D set B[(tFst n)..]) ->
  cE D set F b (tFst p) -> eqN b (tFst p) -> WT true D set B[b..] -> NE D B[b..] (tSnd p).
Proof.
intros (n&T&E&[R]&W&HT) HF HB HI Hb Nb HBb; pose proof (wFst _ _ _ _ _ W HT HF HB) as Wf; pose proof (cE_fst (WT_ty HF) (WT_ty HB) E) as Ef.
assert (Rf : rd (tFst p) (tFst n)) by (constructor; now apply redalg_fst).
pose proof (HI n (NE_i Wf (WT_CT HF)) Ef Rf) as In; pose proof (cE_trans Hb Ef) as Ebn.
assert (Nn : eqN b (tFst n)) by (refine (eqN_trans Nb (eqN_exp Rf (inhabits redIdAlg) (cv_N (WN_cv Wf))))).
pose proof (WT_CTs HB Ebn HBb In (fun _ => cv_tm (cE_l Ebn) (cE_r Ebn) Nn)) as C.
exists (tSnd n), B[(tFst n)..]; split; [|split; [constructor; now apply redalg_snd|split; [exact (wSnd _ _ _ _ _ W HT HF HB In)|exact (CT_sym C)]]].
exact (cE_conv (cE_snd (WT_ty HF) (WT_ty HB) E (cT_sub (WT_ty HB) Ef)) (cT_sub (WT_ty HB) (cE_sym Hb))).
Qed.

(* instances of convertible types *)
Lemma cT_inst {D s F s' B B' b} : ty D s F -> cT (D ,, F @ s) s' B B' -> tm D s F b -> cT D s' B[b..] B'[b..].
Proof.
intros [hf] [((h1&h2)&h3)] [hb]; assert (Z : Sb D (b..) (D ,, F @ s)).
{ intros n C s0 Hn; inversion Hn; subst; rewrite sb_wk1; cbn; [exact hb|]; now constructor; [exact (wf_E hb)|]. }
pose proof (wf_E hb) as hd; exact (inhabits (pr (pr (sb_T h1 hd Z) (sb_T h2 hd Z)) (sb_cT h3 hd Z))).
Qed.
Lemma CT_inst {D s F s' B B' b} : ty D s F -> cT (D ,, F @ s) s' B B' -> eqN B B' -> tm D s F b -> (s = set -> cv D b b) -> cv D B[b..] B[b..] -> cv D B'[b..] B'[b..] -> CT D s' B[b..] B'[b..].
Proof.
intros HF HB N Hb Nb K K'; split; [exact (cT_inst HF HB Hb)|]; destruct (cT_l HB) as [h1], (cT_r HB) as [h2]; exact (Basics.cv_subst2 _ _ _ _ _ (ty_rsc h1) (ty_rsc h2) N Nb K K').
Qed.

Lemma NE_emp {D P e} : NE D (tEmpty set) e -> WT true (D ,, tEmpty set @ set) set P -> WT true D set P[e..] -> (forall n, NE D (tEmpty set) n -> WT true D set P[n..]) -> NE D P[e..] (tEmptyElim set P e).
Proof.
intros (n&T&E&[R]&W&HT) HP He HI; pose proof (HI n (ex_intro _ n (ex_intro _ T (conj (cE_refl (cE_r E)) (conj (inhabits redIdAlg) (conj W HT)))))) as Hn; exists (tEmptyElim set P n), P[n..].
assert (C : CT D set P[n..] P[e..]) by exact (WT_CTs HP (cE_sym E) Hn He (fun _ => cv_tm (cE_r E) (cE_l E) (eqN_sym (eqN_exp (inhabits R) (inhabits redIdAlg) (cv_N (WN_cv W)))))).
split; [exact (cE_emp (cT_refl (WT_ty HP)) E (cT_sym (proj1 C)))|split; [constructor; now apply redalg_natEmpty|split; [exact (wEmp _ _ _ _ HP W HT Hn)|exact C]]].
Qed.
Lemma NE_nat {D P a b m} : NE D tNat m -> WT true (D ,, tNat @ set) set P -> WT true D set P[tZero..] -> WE D P[tZero..] a -> WT true D set (elimSuccHypTy set P) -> WE D (elimSuccHypTy set P) b ->
  WT true D set P[m..] -> (forall n, NE D tNat n -> WT true D set P[n..]) -> NE D P[m..] (tNatElim set P a b m).
Proof.
intros (n&T&E&[R]&W&HT) HP HZ Ha HS Hb He HI; pose proof (HI n (ex_intro _ n (ex_intro _ T (conj (cE_refl (cE_r E)) (conj (inhabits redIdAlg) (conj W HT)))))) as Hn; exists (tNatElim set P a b n), P[n..].
assert (C : CT D set P[n..] P[m..]) by exact (WT_CTs HP (cE_sym E) Hn He (fun _ => cv_tm (cE_r E) (cE_l E) (eqN_sym (eqN_exp (inhabits R) (inhabits redIdAlg) (cv_N (WN_cv W)))))).
split; [exact (cE_nat (cT_refl (WT_ty HP)) (cT_refl (WT_ty HZ)) (cT_refl (WT_ty HS)) (cE_refl (WE_tm Ha)) (cE_refl (WE_tm Hb)) E (cT_sym (proj1 C)))|].
split; [constructor; now apply redalg_natElim|split; [exact (wNat _ _ _ _ _ _ HP HZ Ha HS Hb W HT Hn)|exact C]].
Qed.

(** * Typed elements, and typed types *)
Section Typed.
Context (L : leaf) (LT : forall D, term -> LV L D -> Prop).
Notation code := (code L).
Notation X_ u H := (Eq_rst L _ _ _ _ _ _ _ _ u H).
Notation lam F s B D X u b := (sbs u B b) (only parsing).
(* [TR c D w A t v]: [t] is a strongly typed term of type [A], whose code is [c], and its value is [v] *)
Fixpoint TR {s G V} (c : code s G V) : forall D (w : D ⊑ G), term -> term -> V D w -> Prop := match c in Codes.code _ s G V return forall D (w : D ⊑ G), term -> term -> V D w -> Prop with
| Codes.cE _ G => fun D w A t _ => NE D A t
| Codes.cS _ G P => fun D w A t _ => tm D prop A t
| Codes.cN _ G => fun D w A t _ => CT D set A tNat /\ WNt D t
| Codes.cT _ G => fun D w A t _ => CT D set A (tSort prop) /\ WT false D prop t
| Codes.cL _ G l => fun D w A t v => CT D set A (tSort set) /\ WT false D set t /\ LT D t v
| Codes.cP _ G G0 w0 so Va a K Vf f => fun D w A t g => exists F B, CT D set A (tProd F so B) /\ WT true D so F /\ WT true (D ,, F @ so) set B /\ tm D set (tProd F so B) t /\
    forall X (u : X ⊑ D) b v (k : K X (u ∘ w ∘ w0) b v), wfx X -> TR a X (u ∘ w ∘ w0) (Rh u F) b v -> TR (f X (u ∘ w ∘ w0) b v k) X hid (sbs u B b) (tApp (Rh u t) b so) (g X u b v k)
| Codes.cG _ G G0 w0 Va a K Vf f => fun D w A t g => exists F B, CT D set A (tSig F B) /\ WT true D set F /\ WT true (D ,, F @ set) set B /\ tm D set (tSig F B) t /\
    forall X (u : X ⊑ D), wfx X -> TR a X (u ∘ w ∘ w0) (Rh u F) (tFst (Rh u t)) (g1 g X u) /\
      forall b (k : K X (u ∘ w ∘ w0) b (g1 g X u)) (q : gR g X u b), TR a X (u ∘ w ∘ w0) (Rh u F) b (g1 g X u) ->
        E (rl L a _ _ a) X (u ∘ w ∘ w0) (u ∘ w ∘ w0) b (g1 g X u) (tFst (Rh u t)) (g1 g X u) -> cE X set (Rh u F) b (tFst (Rh u t)) -> TR (f X (u ∘ w ∘ w0) b (g1 g X u) k) X hid (sbs u B b) (tSnd (Rh u t)) (g2 g X u b k q) end.
(* [TY c D w A]: [A] is a strongly typed type whose code is [c] *)
Fixpoint TY {s G V} (c : code s G V) : forall D (w : D ⊑ G), term -> Prop := match c in Codes.code _ s G V return forall D (w : D ⊑ G), term -> Prop with
| Codes.cE _ G => fun D w A => WT true D set A /\ posT D A
| Codes.cS _ G P => fun D w A => WT true D prop A
| Codes.cN _ G => fun D w A => WT true D set A /\ CT D set A tNat
| Codes.cT _ G => fun D w A => WT true D set A /\ CT D set A (tSort prop)
| Codes.cL _ G l => fun D w A => WT true D set A /\ CT D set A (tSort set)
| Codes.cP _ G G0 w0 so Va a K Vf f => fun D w A => WT true D set A /\ exists F B, CT D set A (tProd F so B) /\ WT true (D ,, F @ so) set B /\ TY a D (w ∘ w0) F /\
    forall X (u : X ⊑ D) b v (k : K X (u ∘ w ∘ w0) b v), wfx X -> TR a X (u ∘ w ∘ w0) (Rh u F) b v -> TY (f X (u ∘ w ∘ w0) b v k) X hid (sbs u B b)
| Codes.cG _ G G0 w0 Va a K Vf f => fun D w A => WT true D set A /\ exists F B, CT D set A (tSig F B) /\ WT true (D ,, F @ set) set B /\ TY a D (w ∘ w0) F /\
    forall X (u : X ⊑ D) b v (k : K X (u ∘ w ∘ w0) b v), wfx X -> TR a X (u ∘ w ∘ w0) (Rh u F) b v -> TY (f X (u ∘ w ∘ w0) b v k) X hid (sbs u B b) end.
Lemma TY_WT {s G V} (c : code s G V) {D} {w : D ⊑ G} {A} : TY c D w A -> WT true D s A.
Proof. destruct c; try (intros [H _]; exact H); exact (fun H => H). Qed.
Lemma TR_tm {s G V} (c : code s G V) {D} {w : D ⊑ G} {A t v} : TR c D w A t v -> tm D s A t.
Proof.
destruct c as [g|g p|g|g|g l|g g0 w0 so Va a Ka Vf f|g g0 w0 Va a Ka Vf f]; cbn.
- exact NE_tm.
- exact (fun H => H).
- intros [H K]; exact (tm_conv (WNt_tm K) (cT_sym (proj1 H))).
- intros [H K]; exact (tm_conv (WT_el K) (cT_sym (proj1 H))).
- intros (H&K&_); exact (tm_conv (WT_el K) (cT_sym (proj1 H))).
- intros (F&B&H&_&_&K&_); exact (tm_conv K (cT_sym (proj1 H))).
- intros (F&B&H&_&_&K&_); exact (tm_conv K (cT_sym (proj1 H))).
Qed.

Lemma TR_CT {s G V} (c : code s G V) {D} {w : D ⊑ G} {A t v} : s = set -> TR c D w A t v -> CT D set A A.
Proof.
intros e; destruct c; try discriminate e; cbn.
- intros (n&T&_&_&_&H); exact (CT_r H).
- intros [H _]; exact (CT_l H).
- intros [H _]; exact (CT_l H).
- intros [H _]; exact (CT_l H).
- intros (F&B&H&_); exact (CT_l H).
- intros (F&B&H&_); exact (CT_l H).
Qed.

(** ** Conversion of the type *)
Lemma TR_conv {s G V} (c : code s G V) {D} {w : D ⊑ G} {A A' t v} : CT D s A A' -> TR c D w A t v -> TR c D w A' t v.
Proof.
destruct c as [g|g p|g|g|g l|g g0 w0 so Va a Ka Vf f|g g0 w0 Va a Ka Vf f]; cbn; intros C; pose proof (CT_sym C) as C'.
- now apply NE_conv.
- intros H; exact (tm_conv H (proj1 C)).
- intros [H K]; exact (conj (CT_trans C' H) K).
- intros [H K]; exact (conj (CT_trans C' H) K).
- intros [H K]; exact (conj (CT_trans C' H) K).
- intros (F&B&H&K); exists F, B; exact (conj (CT_trans C' H) K).
- intros (F&B&H&K); exists F, B; exact (conj (CT_trans C' H) K).
Qed.
Lemma TY_conv {s G V} (c : code s G V) {D} {w : D ⊑ G} {A A'} : CT D s A A' -> WT true D s A' -> TY c D w A -> TY c D w A'.
Proof.
destruct c as [g|g p|g|g|g l|g g0 w0 so Va a Ka Vf f|g g0 w0 Va a Ka Vf f]; cbn; intros C W; pose proof (CT_sym C) as C'.
- intros [_ (P&H&K)]; split; [exact W|exists P; split; [exact (CT_trans C' H)|exact K]].
- intros _; exact W.
- intros [_ H]; exact (conj W (CT_trans C' H)).
- intros [_ H]; exact (conj W (CT_trans C' H)).
- intros [_ H]; exact (conj W (CT_trans C' H)).
- intros [_ (F&B&H&K)]; split; [exact W|exists F, B; exact (conj (CT_trans C' H) K)].
- intros [_ (F&B&H&K)]; split; [exact W|exists F, B; exact (conj (CT_trans C' H) K)].
Qed.

(** ** Restriction *)
Context (LT_rst : forall D X (u : X ⊑ D) t v, wfx X -> LT D t v -> LT X (Rh u t) (Lr L D X u v)).
Lemma TR_rst {s G V} (c : code s G V) {D} {w : D ⊑ G} {A t v} {X} (u : X ⊑ D) : wfx X -> TR c D w A t v -> TR c X (u ∘ w) (Rh u A) (Rh u t) (rv L c D w X u v).
Proof.
intros HX; destruct c as [g|g p|g|g|g l|g g0 w0 so Va a Ka Vf f|g g0 w0 Va a Ka Vf f]; cbn.
- now apply NE_rst.
- now apply tm_rst.
- intros [H K]; exact (conj (CT_rst u HX H) (WNt_rst u HX K)).
- intros [H K]; exact (conj (CT_rst u HX H) (WT_rst u HX K)).
- intros (H&K&M); exact (conj (CT_rst u HX H) (conj (WT_rst u HX K) (LT_rst _ _ _ _ _ HX M))).
- intros (F&B&H&HF&HB&Ht&K); exists (Rh u F), (rn (up1 (wkr u)) B); split; [exact (CT_rst u HX H)|split; [exact (WT_rst u HX HF)|split; [exact (WT_rst1 u HX HF HB)|split; [exact (tm_rst u HX Ht)|]]]].
  intros Y y b v0 k HY Hb; rewrite !Rh_comp in *; unfold wkr; rewrite sbs_comp; exact (K Y (y ∘ u) b v0 k HY Hb).
- intros (F&B&H&HF&HB&Ht&K); exists (Rh u F), (rn (up1 (wkr u)) B); split; [exact (CT_rst u HX H)|split; [exact (WT_rst u HX HF)|split; [exact (WT_rst1 u HX HF HB)|split; [exact (tm_rst u HX Ht)|]]]].
  intros Y y HY; rewrite !Rh_comp in *; destruct (K Y (y ∘ u) HY) as [K1 K2]; split; [exact K1|].
  intros b k q Hb He Hq; unfold wkr; rewrite sbs_comp; exact (K2 b k q Hb He Hq).
Qed.
Lemma TY_rst {s G V} (c : code s G V) : forall {D} {w : D ⊑ G} {A} {X} (u : X ⊑ D), wfx X -> TY c D w A -> TY c X (u ∘ w) (Rh u A).
Proof.
induction c as [G|G P|G|G|G l|G G0 w0 so Va a IHa K Vf f _|G G0 w0 Va a IHa K Vf f _]; intros D w A X u HX.
- intros [H (P&HP&N)]; split; [exact (WT_rst u HX H)|exists (Rh u P); split; [exact (CT_rst u HX HP)|]].
  destruct N as [->|N]; [now left|right; exact (ene_rn (wk_inj _) N)].
- exact (WT_rst u HX).
- intros [H K]; exact (conj (WT_rst u HX H) (CT_rst u HX K)).
- intros [H K]; exact (conj (WT_rst u HX H) (CT_rst u HX K)).
- intros [H K]; exact (conj (WT_rst u HX H) (CT_rst u HX K)).
- intros [H (F&B&C&HB&HF&M)]; split; [exact (WT_rst u HX H)|exists (Rh u F), (rn (up1 (wkr u)) B); split; [exact (CT_rst u HX C)|split; [exact (WT_rst1 u HX (TY_WT _ HF) HB)|split; [exact (IHa _ _ _ _ u HX HF)|]]]].
  intros Y y b v0 k HY Hb; rewrite !Rh_comp in *; unfold wkr; rewrite sbs_comp; exact (M Y (y ∘ u) b v0 k HY Hb).
- intros [H (F&B&C&HB&HF&M)]; split; [exact (WT_rst u HX H)|exists (Rh u F), (rn (up1 (wkr u)) B); split; [exact (CT_rst u HX C)|split; [exact (WT_rst1 u HX (TY_WT _ HF) HB)|split; [exact (IHa _ _ _ _ u HX HF)|]]]].
  intros Y y b v0 k HY Hb; rewrite !Rh_comp in *; unfold wkr; rewrite sbs_comp; exact (M Y (y ∘ u) b v0 k HY Hb).
Qed.

(** ** Equivalent codes and related values *)
Context (LT_eq : forall D t v v', LE L D t v t v' -> LT D t v -> LT D t v').
Lemma E_mixv {s G V s' G' V'} (c : code s G V) (c' : code s' G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} {t v v' b} : c ≈[w, w'] c' ->
  E (rl L c _ _ c') D w w' t v t v' -> E (rl L c' _ _ c') D w' w' b v' t v' -> E (rl L c _ _ c') D w w' b v b v' /\ E (rl L c _ _ c') D w w' b v t v'.
Proof.
intros H M N; pose proof (e_trans H (q_r H) M (e_sym (q_r H) N)) as M1; pose proof (l_mix (laws L c) H M (l_mix2 (laws L c) H M1)) as M2.
split; [exact M2|exact (e_trans H (q_r H) M2 N)].
Qed.
Lemma E_mixl {s G V s' G' V'} (c : code s G V) (c' : code s' G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} {t v v' b} : c ≈[w, w'] c' ->
  E (rl L c _ _ c') D w w' t v t v' -> E (rl L c _ _ c) D w w b v t v -> E (rl L c _ _ c') D w w' b v b v' /\ E (rl L c _ _ c') D w w' t v b v'.
Proof.
intros H M N; destruct (E_mixv c' c (q_sym H) (e_sym H M) N) as [M1 M2]; split; [exact (e_sym (q_sym H) M1)|exact (e_sym (q_sym H) M2)].
Qed.
Theorem TR_eq {s G V} (c : code s G V) : forall {s' G' V'} (c' : code s' G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} {A t v v'}, c ≈[w, w'] c' -> E (rl L c _ _ c') D w w' t v t v' ->
  (TR c D w A t v <-> TR c' D w' A t v').
Proof.
induction c as [G|G P|G|G|G l|G G0 w0 so Va a IHa K Vf f IHf|G G0 w0 Va a IHa K Vf f IHf]; intros s' G' V' c' D w w' A t v v' He Ht;
  destruct c' as [G'|G' P'|G'|G'|G' l'|G' G0' w0' so' Va' a' K' Vf' f'|G' G0' w0' Va' a' K' Vf' f']; try contradiction; try reflexivity.
- split; intros (H&K&M); (split; [exact H|split; [exact K|]]); [exact (LT_eq _ _ _ _ Ht M)|exact (LT_eq _ _ _ _ (L_sym L _ _ _ _ _ Ht) M)].
- destruct He as (<-&Ha&S&Hf).
  assert (Z : forall X (u : X ⊑ D) b x x' k k' B, E (rl L a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b x b x' ->
    (TR (f X (u ∘ w ∘ w0) b x k) X hid B (tApp (Rh u t) b so) (v X u b x k) <-> TR (f' X (u ∘ w' ∘ w0') b x' k') X hid B (tApp (Rh u t) b so) (v' X u b x' k'))).
  { intros X u b x x' k k' B M; destruct (Ks_get Ha S X u _ _ _ _ M X hid) as (_&ky&_&ky').
    refine (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (Hf X u _ _ _ _ M X hid k ky k' ky')) _).
    exact (E_hid L _ _ _ _ _ _ (proj1 (Ht X u _ _ _ _ M X hid k ky k' ky'))). }
  split; intros (F&B&C&HF&HB&Hm&M); exists F, B; do 4 (split; [assumption|]); intros X u b x k HX Hb; pose proof (X_ u Ha) as Ha'.
  + destruct (proj1 (proj2 S X u b x) k) as (b1&x1&N); destruct (e_from Ha' (e_r Ha' N)) as [y N']; pose proof (proj1 (Ks_get Ha S X u _ _ _ _ N' X hid)) as k0.
    exact (proj1 (Z X u b y x k0 k _ N') (M X u b y k0 HX (proj2 (IHa _ _ _ a' _ _ _ _ _ _ _ Ha' N') Hb))).
  + destruct (proj1 (proj1 S X u b x) k) as (b1&x1&N); destruct (e_to Ha' (e_l Ha' N)) as [y N']; pose proof (proj1 (proj2 (proj2 (Ks_get Ha S X u _ _ _ _ N' X hid)))) as k0.
    exact (proj2 (Z X u b x y k k0 _ N') (M X u b y k0 HX (proj1 (IHa _ _ _ a' _ _ _ _ _ _ _ Ha' N') Hb))).
- destruct He as (_&Ha&S&Hf); destruct Ht as (HA&N1&N2&HB0).
  assert (A0 : forall X (u : X ⊑ D), E (rl L a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') (tFst (Rh u t)) (g1 v X u) (tFst (Rh u t)) (g1 v' X u)) by (intros X u; exact (proj2 (proj2 (proj2 (HA X u X hid))))).
  assert (Z : forall X (u : X ⊑ D) b k k' q q' B, E (rl L a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b (g1 v X u) (tFst (Rh u t)) (g1 v' X u) ->
     E (rl L a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') (tFst (Rh u t)) (g1 v X u) b (g1 v' X u) -> E (rl L a _ _ a') X (u ∘ w ∘ w0) (u ∘ w' ∘ w0') b (g1 v X u) b (g1 v' X u) ->
    (TR (f X (u ∘ w ∘ w0) b (g1 v X u) k) X hid B (tSnd (Rh u t)) (g2 v X u b k q) <-> TR (f' X (u ∘ w' ∘ w0') b (g1 v' X u) k') X hid B (tSnd (Rh u t)) (g2 v' X u b k' q'))).
  { intros X u b k k' q q' B M1 M2 M; destruct (Ks_get Ha S X u _ _ _ _ M X hid) as (_&ky&_&ky').
    refine (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (Hf X u _ _ _ _ M X hid k ky k' ky')) _).
    assert (kh : K X (hid ∘ u ∘ w ∘ w0) (Rh (@hid X) b) (g1 v X (hid ∘ u))) by (rewrite Rh_id; exact k). assert (kh' : K' X (hid ∘ u ∘ w' ∘ w0') (Rh (@hid X) b) (g1 v' X (hid ∘ u))) by (rewrite Rh_id; exact k').
    assert (qh : gR v X (hid ∘ u) (Rh (@hid X) b)) by (rewrite Rh_id; exact q). assert (qh' : gR v' X (hid ∘ u) (Rh (@hid X) b)) by (rewrite Rh_id; exact q').
    exact (E_hidv L _ _ _ _ _ _ (proj1 (HB0 X u b b M1 M2 X hid k kh k' kh' q qh q' qh'))). }
  split; intros (F&B&C&HF&HB&Hm&M); exists F, B; do 4 (split; [assumption|]); intros X u HX; pose proof (X_ u Ha) as Ha'; destruct (M X u HX) as [M1 M2]; pose proof (A0 X u) as A1.
  + split; [exact (proj1 (IHa _ _ _ a' _ _ _ _ _ _ _ Ha' A1) M1)|]; intros b k q Hb He Hq.
    destruct (E_mixv _ _ Ha' A1 He) as [P1 P2]; pose proof (e_trans Ha' (q_r Ha') A1 (e_sym (q_r Ha') He)) as P3.
    pose proof (proj1 (Ks_get Ha S X u _ _ _ _ P1 X hid)) as k0; pose proof (N1 X u b P2) as q0.
    exact (proj1 (Z X u b k0 k q0 q _ P2 P3 P1) (M2 b k0 q0 (proj2 (IHa _ _ _ a' _ _ _ _ _ _ _ Ha' P1) Hb) (l_mix2 (laws L a) Ha' P2) Hq)).
  + split; [exact (proj2 (IHa _ _ _ a' _ _ _ _ _ _ _ Ha' A1) M1)|]; intros b k q Hb He Hq.
    destruct (E_mixl _ _ Ha' A1 He) as [P1 P3]; pose proof (e_trans (q_l Ha') Ha' He A1) as P2.
    pose proof (proj1 (proj2 (proj2 (Ks_get Ha S X u _ _ _ _ P1 X hid)))) as k0; pose proof (N2 X u b P3) as q0.
    refine (proj2 (Z X u b k k0 q q0 _ P2 P3 P1) (M2 b k0 q0 (proj1 (IHa _ _ _ a' _ _ _ _ _ _ _ Ha' P1) Hb) _ _)).
    2: exact Hq. exact (e_trans (q_sym Ha') Ha' (e_sym Ha' P1) P2).
Qed.
Theorem TY_eq {s G V} (c : code s G V) : forall {s' G' V'} (c' : code s' G' V') {D} {w : D ⊑ G} {w' : D ⊑ G'} {A}, c ≈[w, w'] c' -> TY c D w A -> TY c' D w' A.
Proof.
induction c as [G|G P|G|G|G l|G G0 w0 so Va a IHa K Vf f IHf|G G0 w0 Va a IHa K Vf f IHf]; intros s' G' V' c' D w w' A He;
  destruct c' as [G'|G' P'|G'|G'|G' l'|G' G0' w0' so' Va' a' K' Vf' f'|G' G0' w0' Va' a' K' Vf' f']; try contradiction; try exact (fun H => H);
  destruct He as (e&Ha&S&Hf); try subst so'; intros [W (F&B&C&HB&HF&M)]; (split; [exact W|exists F, B; do 2 (split; [assumption|]); split; [exact (IHa _ _ _ _ _ _ _ _ Ha HF)|]]);
  intros X u b x k HX Hb; pose proof (X_ u Ha) as Ha';
  destruct (proj1 (proj2 S X u b x) k) as (b1&x1&N); destruct (e_from Ha' (e_r Ha' N)) as [y N']; destruct (Ks_get Ha S X u _ _ _ _ N' X hid) as (k0&ky&_&ky');
  exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (Hf X u _ _ _ _ N' X hid k0 ky k ky')) (M X u b y k0 HX (proj2 (TR_eq a a' Ha' N') Hb))).
Qed.

(** ** Closure under expansion *)
Context (LT_exp : forall D t t1 v, cE D set (tSort set) t t1 -> rd t t1 -> WT false D set t -> LE L D t v t1 v -> LT D t1 v -> LT D t v).
Theorem TR_exp {s G V} (c : code s G V) : forall {D} {w : D ⊑ G} {A t t1 v}, c ≈[w, w] c -> cE D s A t t1 -> rd t t1 -> E (rl L c _ _ c) D w w t v t1 v -> TR c D w A t1 v -> TR c D w A t v.
Proof.
induction c as [G|G P|G|G|G l|G G0 w0 so Va a IHa K Vf f IHf|G G0 w0 Va a IHa K Vf f IHf]; intros D w A t t1 v He Hc Hr Ht.
- now apply NE_exp.
- intros _; exact (cE_l Hc).
- intros [H M]; exact (conj H (WNt_exp (cE_conv Hc (proj1 H)) Hr M)).
- intros [H M]; exact (conj H (WT_exp (l := false) (cE_conv Hc (proj1 H)) Hr M)).
- intros (H&M&N); pose proof (cE_conv Hc (proj1 H)) as Hc'; pose proof (WT_exp (l := false) Hc' Hr M) as M'; exact (conj H (conj M' (LT_exp _ _ _ _ Hc' Hr M' Ht N))).
- destruct He as (_&Ha&S&Hf); intros (F&B&C&HF&HB&Hm&M); pose proof (cE_conv Hc (proj1 C)) as Hc'; exists F, B; do 3 (split; [assumption|]); split; [exact (cE_l Hc')|]; intros X u b x k HX Hb.
  destruct (proj1 (proj1 S X u b x) k) as (b1&x1&N); pose proof (e_l (X_ u Ha) N) as N'; destruct (Ks_get Ha S X u _ _ _ _ N' X hid) as (_&ky&_&_).
  refine (IHf _ _ _ _ _ _ _ _ _ _ _ (proj1 (Hf X u _ _ _ _ N' X hid k ky k ky)) _ _ (E_hid L _ _ _ _ _ _ (proj1 (Ht X u _ _ _ _ N' X hid k ky k ky))) (M X u b x k HX Hb)).
  + pose proof (cE_refl (TR_tm _ Hb)) as Eb; exact (cE_app (WT_ty (WT_rst u HX HF)) (WT_ty (WT_rst1 u HX HF HB)) (cE_rst u HX Hc') Eb (cT_sub (WT_ty (WT_rst1 u HX HF HB)) Eb)).
  + destruct (rd_rst u Hr) as [R]; constructor; now apply redalg_app.
- destruct He as (_&Ha&S&Hf); destruct Ht as (HA&N1&N2&HB0); intros (F&B&C&HF&HB&Hm&M); pose proof (cE_conv Hc (proj1 C)) as Hc'; exists F, B; do 3 (split; [assumption|]); split; [exact (cE_l Hc')|]; intros X u HX.
  pose proof (X_ u Ha) as Ha'; destruct (M X u HX) as [M1 M2]; assert (A0 : E (rl L a _ _ a) X (u ∘ w ∘ w0) (u ∘ w ∘ w0) (tFst (Rh u t)) (g1 v X u) (tFst (Rh u t1)) (g1 v X u)) by exact (proj2 (proj2 (proj2 (HA X u X hid)))).
  destruct (rd_rst u Hr) as [R]; pose proof (WT_ty (WT_rst u HX HF)) as TF; pose proof (WT_ty (WT_rst1 u HX HF HB)) as TB; pose proof (cE_rst u HX Hc') as Hu.
  pose proof (cE_fst TF TB Hu) as Ef; split; [exact (IHa _ _ _ _ _ _ Ha' Ef (inhabits (redalg_fst R)) A0 M1)|]; intros b k q Hb He Hq.
  pose proof (e_trans Ha' Ha' He A0) as P1; pose proof (e_sym Ha' He) as P2; pose proof (e_l Ha' He) as P3; pose proof (proj1 (proj2 (Ks_get Ha S X u _ _ _ _ P3 X hid))) as ky.
  refine (IHf _ _ _ _ _ _ _ _ _ _ _ (proj1 (Hf X u _ _ _ _ P3 X hid k ky k ky)) _ (inhabits (redalg_snd R)) _ (M2 b k q Hb P1 (cE_trans Hq Ef))).
  + exact (cE_conv (cE_snd TF TB Hu (cT_sub TB Ef)) (cT_sub TB (cE_sym Hq))).
  + assert (kh : K X (hid ∘ u ∘ w ∘ w0) (Rh (@hid X) b) (g1 v X (hid ∘ u))) by (rewrite Rh_id; exact k). assert (qh : gR v X (hid ∘ u) (Rh (@hid X) b)) by (rewrite Rh_id; exact q).
    exact (E_hidv L _ _ _ _ _ _ (proj1 (HB0 X u b b P1 P2 X hid k kh k kh q qh q qh))).
Qed.

(** ** Reification: typed elements are strongly typed; reflection: neutral terms are typed elements *)
Context (LT_ne : forall D t, wfx D -> WT false D set t -> posT D t -> LT D t (Ld L D)).
Definition nx D s F : (D ,, F @ s) ⊑ D := of_wk (@wk1 D s F).
Lemma Rh_nx D s F t : Rh (nx D s F) t = rn shift t.
Proof. unfold Rh; cbn; rewrite Basics.idl; unfold Basics.R; apply extRen_term; intros n; apply wk1_ren. Qed.
Lemma sbs_nx D s F B : sbs (nx D s F) B (tRel 0) = B.
Proof.
rewrite sbs_eq, renSubst_term; etransitivity; [|apply instId'_term]; apply ext_term; intros [|n]; [reflexivity|]; cbn; unfold core.funcomp; cbn.
pose proof (Rh_nx D s F (tRel n)) as e; rewrite Rh_rn in e; cbn in e; injection e; intros ->; reflexivity.
Qed.
Lemma wfx_ext {D s F} : ty D s F -> wfx (D ,, F @ s). Proof. intros [H]; constructor; exact (ext_C H). Qed.
Lemma NE_var {D F} : WT true D set F -> NE (D ,, F @ set) (Rh (nx D set F) F) (tRel 0).
Proof.
intros HF; destruct (wfx_ext (WT_ty HF)) as [HX]; rewrite Rh_nx; pose proof (CT_rst (nx D set F) (inhabits HX) (WT_CT HF)) as C; rewrite Rh_nx in C.
refine (NE_i (wVar _ 0 (rn shift F) _ (inhabits (pr HX _)) C) C); exact (in_here D F set).
Qed.
Lemma tm_var0 {D F s} : ty D s F -> tm (D ,, F @ s) s (Rh (nx D s F) F) (tRel 0).
Proof. intros [HF]; rewrite Rh_nx; constructor; exact (tmVar _ 0 _ s (ext_C HF) (in_here D F s)). Qed.
Lemma cE_wf {D s A t u} : cE D s A t u -> wfx D. Proof. intros [((H&_)&_)]; constructor; exact (wf_E H). Qed.
Theorem TR_rr {s G V} (c : code s G V) : forall {D} {w : D ⊑ G} {A}, wfx D -> c ≈[w, w] c -> TY c D w A ->
  (s = set -> forall t v, E (rl L c _ _ c) D w w t v t v -> TR c D w A t v -> WE D A t) /\
  (bot D -> forall t, (s = set -> NE D A t) -> (s = prop -> tm D prop A t) -> TR c D w A t (dv L c D w)).
Proof.
induction c as [G|G P|G|G|G l|G G0 w0 so Va a IHa K Vf f IHf|G G0 w0 Va a IHa K Vf f IHf]; intros D w A HD He HA.
- destruct HA as [_ HP]; split; [intros _ t v _; exact (NE_WE HP)|intros _ t H _; exact (H eq_refl)].
- split; [discriminate|intros _ t _ H; exact (H eq_refl)].
- destruct HA as [_ HP]; split; [intros _ t v _ [_ H]; exact (eNat _ _ _ HP H)|intros _ t H _; split; [exact HP|]].
  destruct (H eq_refl) as (n&T&E&R&W&HT); exact (nN _ _ n T (cE_conv E (proj1 HP)) R W (CT_trans HT HP)).
- destruct HA as [_ HP]; split; [intros _ t v _ [_ H]; exact (eU _ _ prop _ HP H)|intros _ t H _; split; [exact HP|]].
  destruct (H eq_refl) as (n&T&E&R&W&HT); exact (WTi false _ prop _ n (cE_conv E (proj1 HP)) R (hNe _ _ prop T n W (CT_trans HT HP))).
- destruct HA as [_ HP]; split; [intros _ t v _ (_&H&_); exact (eU _ _ set _ HP H)|intros _ t H _].
  destruct (H eq_refl) as (n&T&E&R&W&HT); pose proof (CT_trans HT HP) as HT'; pose proof (cE_conv E (proj1 HP)) as E'; pose proof (hNe false _ set T n W HT') as Hh.
  pose proof (WTi false _ set _ n E' R Hh) as Hn; split; [exact HP|split; [exact Hn|apply LT_ne; [exact HD|exact Hn|]]].
  exists n; split; [|right; exact (proj1 (WN_ne W))]; split; [exact (cE_univ E')|exact (cv_ty (cT_l (cE_univ E')) (cT_r (cE_univ E')) (eqN_exp R (inhabits redIdAlg) (cv_N (WN_cv W))))].
- destruct He as (_&Ha&S&Hf); destruct HA as [W (F&B&C&HB&HF&M)]; pose proof (TY_WT _ HF) as WF.
  assert (Kv : forall X (u : X ⊑ D) b x, K X (u ∘ w ∘ w0) b x -> E (rl L a _ _ a) X (u ∘ w ∘ w0) (u ∘ w ∘ w0) b x b x) by (intros X u b x k; destruct (proj1 (proj1 S X u b x) k) as (b1&x1&N); exact (e_l (X_ u Ha) N)).
  split.
  + intros _ t g Ht (F'&B'&C'&HF'&HB'&Hm&N).
    assert (I : cT D set (tProd F so B) (tProd F' so B') /\ eqN (tProd F so B) (tProd F' so B')) by (pose proof (CTN C C') as I; exact (conj (proj1 I) (cv_N (proj2 I)))).
    destruct I as [I1 I2]; destruct (eqN_prod I2) as (_&NF&NB).
    pose proof (sound_ty WF HF' NF) as CF; pose proof (CT_i WF HF' CF NF) as CF'; pose proof (sound_ty HB (WT_ctx CF' HB') NB) as CB.
    set (X := (D ,, F @ so)); set (u := nx D so F); pose proof (wfx_ext (WT_ty WF)) as HX; pose proof (X_ u Ha) as Ha'; assert (BX : bot X) by discriminate.
    pose proof (proj2 (IHa _ _ _ HX Ha' (TY_rst a u HX HF)) BX (tRel 0)) as Hv.
    assert (Tv : TR a X (u ∘ w ∘ w0) (Rh u F) (tRel 0) (dv L a X (u ∘ w ∘ w0))) by (apply Hv; intros e; clear Hv; subst so; [exact (NE_var WF)|exact (tm_var0 (WT_ty WF))]).
    assert (E0 : E (rl L a _ _ a) X (u ∘ w ∘ w0) (u ∘ w ∘ w0) (tRel 0) (dv L a _ _) (tRel 0) (dv L a _ _)).
    { apply (neutral L a a Ha' BX); intros e; clear - e; subst so; exact (Basics.N0_var _ _ 0 (in_here D F set)). }
    destruct (Ks_get Ha S X u _ _ _ _ E0 X hid) as (k&ky&_&_).
    pose proof (N X u _ _ k HX (TR_conv a (CT_rst u HX CF') Tv)) as T1; pose proof (M X u _ _ k HX Tv) as T2.
    assert (CB2 : CT X set (sbs u B' (tRel 0)) (sbs u B (tRel 0))) by (unfold X, u; rewrite !sbs_nx; exact (CT_sym (conj CB (cv_ty (cT_l CB) (cT_r CB) NB)))).
    pose proof (TR_conv _ CB2 T1) as T1'.
    pose proof (proj1 (IHf _ _ _ _ _ _ _ _ HX (proj1 (Hf X u _ _ _ _ E0 X hid k ky k ky)) T2) eq_refl _ _ (E_hid L _ _ _ _ _ _ (proj1 (Ht X u _ _ _ _ E0 X hid k ky k ky))) T1') as R.
    unfold u, X in R; rewrite sbs_nx, Rh_nx in R; exact (eProd _ _ F so B _ C WF HB (tm_conv Hm (cT_sym I1)) R).
  + intros Bo t Hn _; specialize (Hn eq_refl); pose proof (NE_conv C Hn) as Hn'; exists F, B; do 3 (split; [assumption|]); split; [exact (NE_tm Hn')|].
    intros X u b x k HX Hb; pose proof (Kv X u b x k) as Eb; destruct (Ks_get Ha S X u _ _ _ _ Eb X hid) as (_&ky&_&_); pose proof (M X u b x k HX Hb) as T2.
    refine (proj2 (IHf _ _ _ _ _ _ _ _ HX (proj1 (Hf X u _ _ _ _ Eb X hid k ky k ky)) T2) (act_ne _ _ u Bo) _ (fun _ => _) ltac:(discriminate)).
    refine (NE_app (NE_rst u HX Hn') (WT_rst u HX WF) (WT_rst1 u HX WF HB) (TR_tm _ Hb) _ (TY_WT _ T2)).
    intros es; exact (proj1 (IHa _ _ _ HX (X_ u Ha) (TY_rst a u HX HF)) es _ _ Eb Hb).
- destruct He as (_&Ha&S&Hf); destruct HA as [W (F&B&C&HB&HF&M)]; pose proof (TY_WT _ HF) as WF; split.
  + intros _ t g (HA&N1&N2&HB0) (F'&B'&C'&HF'&HB'&Hm&N).
    assert (I : cT D set (tSig F B) (tSig F' B') /\ eqN (tSig F B) (tSig F' B')) by (pose proof (CTN C C') as I; exact (conj (proj1 I) (cv_N (proj2 I)))).
    destruct I as [I1 I2]; destruct (eqN_sig I2) as (NF&NB).
    pose proof (sound_ty WF HF' NF) as CF; pose proof (CT_i WF HF' CF NF) as CF'; pose proof (sound_ty HB (WT_ctx CF' HB') NB) as CB.
    pose proof (proj2 (proj2 (proj2 (HA D hid D hid)))) as E0; cbv zeta in E0; change (@hid D ∘ hid) with (@hid D) in E0.
    destruct (N D hid HD) as [T1 T2]; pose proof (TR_conv a (CT_sym (CT_rst hid HD CF')) T1) as T1'.
    destruct (Ks_get Ha S D hid _ _ _ _ E0 D hid) as (k&ky&_&_); pose proof (N1 D hid _ E0) as q.
    assert (kh : K D (hid ∘ hid ∘ w ∘ w0) (Rh (@hid D) (tFst (Rh (@hid D) t))) (g1 g D (hid ∘ hid))) by (rewrite !Rh_id in *; exact k).
    assert (qh : gR g D (hid ∘ hid) (Rh (@hid D) (tFst (Rh (@hid D) t)))) by (rewrite !Rh_id in *; exact q).
    pose proof (M D hid _ _ k HD T1') as T3; pose proof (T2 _ k q T1 E0 (cE_refl (TR_tm _ T1))) as T4.
    pose proof (proj1 (IHa _ _ _ HD Ha HF) eq_refl (tFst t) (g1 g D hid)) as R1.
    pose proof (proj1 (Hf D hid _ _ _ _ E0 D hid k ky k ky)) as Fk.
    pose proof (E_hidv L _ _ _ _ _ _ (proj1 (HB0 D hid _ _ E0 E0 D hid k kh k kh q qh q qh))) as E1.
    pose proof (cE_refl (TR_tm _ T1)) as Ef.
    pose proof (sound_ty (WT_rst1 hid HD WF HB) (WT_ctx (CT_rst hid HD CF') (WT_rst1 hid HD HF' HB')) (eqN_rn (upRen_term_term_inj _ (wk_inj (act hid D wk_id))) NB)) as CB1.
    assert (C5 : CT D set (@sbs D D hid B (tFst (Rh (@hid D) t))) (@sbs D D hid B' (tFst (Rh (@hid D) t)))).
    { 
      refine (CT_inst (WT_ty (WT_rst hid HD WF)) CB1 (eqN_rn (upRen_term_term_inj _ (wk_inj (act hid D wk_id))) NB) (TR_tm _ T1') (fun _ => escape L a a Ha E0) (WT_cv (TY_WT _ T3)) (proj2 (TR_CT _ eq_refl T4))). }
    pose proof (TR_conv _ (CT_sym C5) T4) as T4'.
    pose proof (proj1 (IHf _ _ _ _ _ _ _ _ HD Fk T3) eq_refl _ _ E1 T4') as R2.
    pose proof (TY_WT _ T3) as W3; clear T3 T4 T4' Fk E1; rewrite ?Rh_id in *; rewrite sbs_hid in *; change (hid ∘ w ∘ w0) with (w ∘ w0) in *.
    exact (eSig _ _ F B _ (tFst t) C WF HB (tm_conv Hm (cT_sym I1)) (R1 E0 T1') (cE_refl (TR_tm _ T1')) (cv_N (WE_cv (R1 E0 T1'))) W3 R2).
  + intros Bo t Hn _; specialize (Hn eq_refl); pose proof (NE_conv C Hn) as Hn'; exists F, B; do 3 (split; [assumption|]); split; [exact (NE_tm Hn')|].
    intros X u HX; pose proof (X_ u Ha) as Ha'; pose proof (act_ne _ _ u Bo) as BX; pose proof (WT_rst u HX WF) as WF'; pose proof (WT_rst1 u HX WF HB) as WB'; pose proof (NE_rst u HX Hn') as Hu.
    pose proof (proj2 (IHa _ _ _ HX Ha' (TY_rst a u HX HF)) BX) as Hr.
    split; [apply Hr; [intros _; exact (NE_fst Hu WF' WB')|discriminate]|]; intros b k q Hb He Hq; pose proof (e_l Ha' He) as Eb; destruct (Ks_get Ha S X u _ _ _ _ Eb X hid) as (_&ky&_&_).
    pose proof (M X u b _ k HX Hb) as T2; refine (proj2 (IHf _ _ _ _ _ _ _ _ HX (proj1 (Hf X u _ _ _ _ Eb X hid k ky k ky)) T2) BX _ (fun _ => _) ltac:(discriminate)).
    refine (NE_snd Hu WF' WB' _ Hq (cv_N (escape L a a Ha' He)) (TY_WT _ T2)); intros n Hf1 _ _.
    pose proof (Hr (tFst n) (fun _ => Hf1) ltac:(discriminate)) as Tn; pose proof (neutral L a a Ha' BX (fun _ => NE_N0 BX Hf1)) as En.
    exact (TY_WT _ (M X u _ _ (proj1 (Ks_get Ha S X u _ _ _ _ En X hid)) HX Tn)).
Qed.

(** ** Expansion, from the reduct only *)
Lemma TR_red {s G V} (c : code s G V) {D} {w : D ⊑ G} {A t t1 v} : c ≈[w, w] c -> cE D s A t t1 -> [t ⤳* t1] -> E (rl L c _ _ c) D w w t1 v t1 v -> TR c D w A t1 v -> TR c D w A t v.
Proof.
intros He Hc Hr E1 H; refine (TR_exp c He Hc (inhabits Hr) _ H); refine (E_exp L c _ _ _ c _ _ _ _ _ _ _ _ _ He _ Hr _ E1); [|reflexivity].
intros e; subst s; destruct Hc as [((h&h')&_)]; exact (conj (tm_rsc h) (tm_rsc h')).
Qed.

(** ** Elements of products and pairs, at given components *)
Lemma TR_prodE {G G0} {w0 : G ⊑ G0} {so Va} {a : code so G0 Va} {K : forall D (w : D ⊑ G0), term -> Va D w -> Prop} {Vf : forall D (w : D ⊑ G0) b v, K D w b v -> forall X, X ⊑ D -> Type}
  {f : forall D (w : D ⊑ G0) b v (k : K D w b v), code set D (Vf D w b v k)} {D} {w : D ⊑ G} {F B t g} :
  cP L G G0 w0 so Va a K Vf f ≈[w, w] cP L G G0 w0 so Va a K Vf f -> WT true D so F -> WT true (D ,, F @ so) set B ->
  (forall X (u : X ⊑ D) b v, K X (u ∘ w ∘ w0) b v -> wfx X -> TR a X (u ∘ w ∘ w0) (Rh u F) b v -> WT true X set (sbs u B b)) ->
  TR (cP L G G0 w0 so Va a K Vf f) D w (tProd F so B) t g ->
  forall X (u : X ⊑ D) b v (k : K X (u ∘ w ∘ w0) b v), wfx X -> TR a X (u ∘ w ∘ w0) (Rh u F) b v -> TR (f X (u ∘ w ∘ w0) b v k) X hid (sbs u B b) (tApp (Rh u t) b so) (g X u b v k).
Proof.
intros (_&Ha&S&_) HF HB HI (F'&B'&C&HF'&HB'&_&M) X u b v k HX Hb; destruct (eqN_prod (cv_N (proj2 C))) as (_&NF&NB).
pose proof (sound_ty HF HF' NF) as CF; pose proof (CT_i HF HF' CF NF) as CF'; pose proof (sound_ty HB (WT_ctx CF' HB') NB) as CB; pose proof (M X u b v k HX (TR_conv a (CT_rst u HX CF') Hb)) as R.
destruct (proj1 (proj1 S X u b v) k) as (b1&x1&N); pose proof (e_l (X_ u Ha) N) as Eb; refine (TR_conv _ (CT_sym _) R).
pose proof (sound_ty (WT_rst1 u HX HF HB) (WT_ctx (CT_rst u HX CF') (WT_rst1 u HX HF' HB')) (eqN_rn (upRen_term_term_inj _ (wk_inj (act u X wk_id))) NB)) as CB1.
refine (CT_inst (WT_ty (WT_rst u HX HF)) CB1 (eqN_rn (upRen_term_term_inj _ (wk_inj (act u X wk_id))) NB) (TR_tm _ Hb) _ (WT_cv (HI X u b v k HX Hb)) (proj2 (TR_CT _ eq_refl R))).
intros e; clear - Ha Eb e; subst so; exact (escape L a a (X_ u Ha) Eb).
Qed.
Lemma TR_sigE {G G0} {w0 : G ⊑ G0} {Va} {a : code set G0 Va} {K : forall D (w : D ⊑ G0), term -> Va D w -> Prop} {Vf : forall D (w : D ⊑ G0) b v, K D w b v -> forall X, X ⊑ D -> Type}
  {f : forall D (w : D ⊑ G0) b v (k : K D w b v), code set D (Vf D w b v k)} {D} {w : D ⊑ G} {F B t g} :
  cG L G G0 w0 Va a K Vf f ≈[w, w] cG L G G0 w0 Va a K Vf f -> WT true D set F -> WT true (D ,, F @ set) set B ->
  (forall X (u : X ⊑ D) b v, K X (u ∘ w ∘ w0) b v -> wfx X -> TR a X (u ∘ w ∘ w0) (Rh u F) b v -> WT true X set (sbs u B b)) ->
  TR (cG L G G0 w0 Va a K Vf f) D w (tSig F B) t g -> forall X (u : X ⊑ D), wfx X -> TR a X (u ∘ w ∘ w0) (Rh u F) (tFst (Rh u t)) (g1 g X u) /\
      forall b (k : K X (u ∘ w ∘ w0) b (g1 g X u)) (q : gR g X u b), TR a X (u ∘ w ∘ w0) (Rh u F) b (g1 g X u) ->
        E (rl L a _ _ a) X (u ∘ w ∘ w0) (u ∘ w ∘ w0) b (g1 g X u) (tFst (Rh u t)) (g1 g X u) -> cE X set (Rh u F) b (tFst (Rh u t)) -> TR (f X (u ∘ w ∘ w0) b (g1 g X u) k) X hid (sbs u B b) (tSnd (Rh u t)) (g2 g X u b k q).
Proof.
intros (_&Ha&S&_) HF HB HI (F'&B'&C&HF'&HB'&_&M) X u HX; destruct (eqN_sig (cv_N (proj2 C))) as (NF&NB).
pose proof (sound_ty HF HF' NF) as CF; pose proof (CT_i HF HF' CF NF) as CF'; pose proof (sound_ty HB (WT_ctx CF' HB') NB) as CB; pose proof (CT_rst u HX CF') as Cu.
destruct (M X u HX) as [M1 M2]; split; [exact (TR_conv a (CT_sym Cu) M1)|]; intros b k q Hb He Hq; pose proof (M2 b k q (TR_conv a Cu Hb) He (cE_conv Hq (proj1 Cu))) as R; refine (TR_conv _ (CT_sym _) R).
pose proof (sound_ty (WT_rst1 u HX HF HB) (WT_ctx (CT_rst u HX CF') (WT_rst1 u HX HF' HB')) (eqN_rn (upRen_term_term_inj _ (wk_inj (act u X wk_id))) NB)) as CB1.
exact (CT_inst (WT_ty (WT_rst u HX HF)) CB1 (eqN_rn (upRen_term_term_inj _ (wk_inj (act u X wk_id))) NB) (TR_tm _ Hb) (fun _ => cv_l _ _ (escape L a a (X_ u Ha) He)) (WT_cv (HI X u b _ k HX Hb)) (proj2 (TR_CT _ eq_refl R))).
Qed.
End Typed.

(** * Small types are types *)
Lemma WT_up {l D s A} : WT l D s A -> WT true D s A.
Proof.
assert (K : forall l D s A, JC l D s A A -> JC true D s A A) by (intros l0 D0 s0 A0; exact JC_cT).
assert (H : (forall l D s A, WT l D s A -> WT true D s A) /\ (forall l D s A, WTh l D s A -> WTh true D s A) /\ (forall D A t, WE D A t -> True) /\ (forall D t, WNt D t -> True) /\ (forall D T n, WN D T n -> True)).
{ apply W_r; intros; try exact I.
  - eapply WTi; [exact (JC_cT H)|eassumption|assumption].
  - apply hSort; exact (JC_cT H).
  - apply hNat; exact (JC_cT H).
  - apply hEmpty; exact (JC_cT H).
  - apply hProd; [destruct sB; assumption|assumption].
  - now apply hSig.
  - now apply hId.
  - eapply hNe; eassumption. }
exact (proj1 H _ _ _ _).
Qed.
Lemma WT_h {l D s A} : JC l D s A A -> WTh l D s A -> WT l D s A. Proof. intros H K; exact (WTi _ _ _ _ _ H (inhabits redIdAlg) K). Qed.
Lemma JC_ty {D s A} : ty D s A -> JC true D s A A. Proof. exact cT_refl. Qed.
Lemma JC_tm {l D s A} : tm D set (tSort s) A -> JC l D s A A. Proof. intros H; apply JC_i; exact (cE_refl H). Qed.
