(* Conversion determined by normal forms, for declarative typing: strongly typed types and terms, whose normal forms are
   hereditarily well typed. Two of them with the same normal form are convertible (soundness), without injectivity of type
   formers: the types of the subterms are recorded all along. The predicates are closed by renaming and conversion of contexts and types. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Import Basics Typing Decl.

(** * Normal forms *)
Definition eqN t u : Prop := inhabited (eqNf t u).
Lemma eqN_sym {t u} : eqN t u -> eqN u t. Proof. intros [H]; constructor; now symmetry. Qed.
Lemma eqN_trans {t u v} : eqN t u -> eqN u v -> eqN t v. Proof. intros [H] [K]; constructor; now etransitivity. Qed.
Lemma cv_N {G t u} : cv G t u -> eqN t u. Proof. intros (_&_&H); exact H. Qed.
Lemma eqNf_rn {ρ t u} : ren_inj ρ -> eqNf t u -> eqNf (rn ρ t) (rn ρ u).
Proof.
intros Hρ [a b [H Ha] [K Hb] e]; exists (rn ρ a) (rn ρ b); [split; [now apply gcredalg_wk|now apply dnf_ren]|split; [now apply gcredalg_wk|now apply dnf_ren]|now apply eqnf_ren].
Qed.
Definition Srt (Δ : context) (ρ : nat -> nat) (Γ : context) : Prop := forall n, List.nth_error (srt Γ) n = Some set -> List.nth_error (srt Δ) (ρ n) = Some set.
Lemma cv_rn {Γ Δ ρ t u} : ren_inj ρ -> Srt Δ ρ Γ -> cv Γ t u -> cv Δ (rn ρ t) (rn ρ u).
Proof. intros Hρ HS (H&K&[L]); split; [exact (rscoped_ren _ _ _ _ HS H)|split; [exact (rscoped_ren _ _ _ _ HS K)|constructor; now apply eqNf_rn]]. Qed.

(* substitution of the last two variables, a relevant one and a proof *)
Lemma strip_two γ P e y : relevant (prop :: set :: γ)%list (strip P) -> strip P[e .: y..] = (strip P)[(tRel 0)..][(strip y)..].
Proof.
intros HP; rewrite strip_subst; etransitivity; [|symmetry; apply substSubst_term]; eapply relevant_ext; [exact HP|].
intros [|[|n]]; cbn; [discriminate|reflexivity|reflexivity].
Qed.
Lemma eqnf_two γ P Q e y e' y' v w : rscoped (prop :: set :: γ)%list P -> rscoped (prop :: set :: γ)%list Q -> rscoped γ y -> rscoped γ y' ->
  eqNf P Q -> eqNf y y' -> isNf P[e .: y..] v -> isNf Q[e' .: y'..] w -> eqnf v w.
Proof.
intros HP HQ Hy Hy' [p q Np Nq E] [a b Na Nb E'] Hv Hw; apply eqnf_strip_rev.
pose proof (rsc_two _ _ e _ HP Hy) as S1; pose proof (rsc_two _ _ e' _ HQ Hy') as S2.
assert (A : forall P p e y a, rscoped (prop :: set :: γ)%list P -> rscoped γ y -> isNf P p -> isNf y a -> [strip P[e .: y..] ⇉* (strip p)[(tRel 0)..][(strip a)..]]).
{ clear; intros P p e y a HP Hy Np Na; rewrite (strip_two γ) by exact HP.
  apply (sim_clos_subst1 γ set); [|exact (sim_clos_subst1 _ prop _ _ _ _ HP (strip_sim_clos _ _ _ HP Np) (sim_clos_refl _))|exact (strip_sim_clos _ _ _ Hy Na)].
  eapply relevant_subst1; [exact HP|discriminate]. }
refine (eqnf_isNf_sim_clos γ _ _ _ _ _ _ S1 S2 (A _ _ e _ _ HP Hy Np Na) (A _ _ e' _ _ HQ Hy' Nq Nb) _ (isNf_strip _ _ _ S1 Hv) (isNf_strip _ _ _ S2 Hw)).
assert (B : forall f f' g g', eqnf f f' -> eqnf g g' -> eqnf f[g..] f'[g'..]).
{ clear; intros * Hf Hg; unfold eqnf in *; rewrite (erase_subst f), (erase_subst f'), Hf; f_equal; apply ext_term; intros []; cbn; eauto. }
apply B; [apply B; [now apply eqnf_strip|reflexivity]|now apply eqnf_strip].
Qed.
Lemma cv_two {G P Q e y e' y'} : rscoped (prop :: set :: srt G)%list P -> rscoped (prop :: set :: srt G)%list Q -> eqN P Q -> cv G y y' ->
  cv G P[e .: y..] P[e .: y..] -> cv G Q[e' .: y'..] Q[e' .: y'..] -> cv G P[e .: y..] Q[e' .: y'..].
Proof.
intros HP HQ [H] (Y1&Y2&[Y]) (S1&_&[[v v' N _ _]]) (S2&_&[[w w' N' _ _]]); split; [exact S1|split; [exact S2|constructor]].
exists v w; auto; exact (eqnf_two _ _ _ _ _ _ _ _ _ HP HQ Y1 Y2 H Y N N').
Qed.
(* a substitution which is the same on both sides *)
Lemma sim_clos_sub γ t t' σ : relevant γ t -> [t ⇉* t'] -> [t[σ] ⇉* t'[σ]].
Proof.
intros Ht H; induction H as [t|t u r H _ IH]; [constructor|]; econstructor; [exact (sim_subst _ _ _ _ _ H Ht (fun n => sim_refl_term _))|apply IH; now eapply relevant_sim].
Qed.
Lemma eqnf_sub γ δ t u σ v w : rscoped γ t -> rscoped γ u -> (forall n, List.nth_error γ n = Some set -> rscoped δ (σ n)) -> eqNf t u -> isNf t[σ] v -> isNf u[σ] w -> eqnf v w.
Proof.
intros Ht Hu Hσ [a b Na Nb E] Hv Hw; apply eqnf_strip_rev.
pose proof (rscoped_subst _ _ _ _ Hσ Ht) as S1; pose proof (rscoped_subst _ _ _ _ Hσ Hu) as S2.
pose (τ := fun n => strip (σ n)).
refine (eqnf_isNf_sim_clos δ _ _ (strip a)[τ] (strip b)[τ] _ _ S1 S2 _ _ _ (isNf_strip _ _ _ S1 Hv) (isNf_strip _ _ _ S2 Hw)).
- rewrite strip_subst; exact (sim_clos_sub _ _ _ _ Ht (strip_sim_clos _ _ _ Ht Na)).
- rewrite strip_subst; exact (sim_clos_sub _ _ _ _ Hu (strip_sim_clos _ _ _ Hu Nb)).
- apply eqnf_strip in E; unfold eqnf in *; now rewrite (erase_subst (strip a)), (erase_subst (strip b)), E.
Qed.
Lemma cv_succ {G s P Q} : rscoped (set :: srt G)%list P -> rscoped (set :: srt G)%list Q -> eqN P Q ->
  cv G (elimSuccHypTy s P) (elimSuccHypTy s P) -> cv G (elimSuccHypTy s Q) (elimSuccHypTy s Q) -> cv G (elimSuccHypTy s P) (elimSuccHypTy s Q).
Proof.
intros HP HQ [H] (S1&_&[[v v' [N Dv] _ _]]) (S2&_&[[w w' [N' Dw] _ _]]); split; [exact S1|split; [exact S2|constructor]].
destruct (prod_nf _ _ _ _ N Dv) as (n1&c1&->&I1&J1), (prod_nf _ _ _ _ N' Dw) as (n2&c2&->&I2&J2).
destruct J1 as [J1 D1], J2 as [J2 D2]; destruct (prod_nf _ _ _ _ J1 D1) as (p1&q1&->&K1&L1), (prod_nf _ _ _ _ J2 D2) as (p2&q2&->&K2&L2).
exists (tProd n1 set (tProd p1 s q1)) (tProd n2 set (tProd p2 s q2)); [now split|now split|].
rewrite <- (isNf_dnf_det _ _ dnf_tNat I1), <- (isNf_dnf_det _ _ dnf_tNat I2).
apply eqnf_tProd; [reflexivity|]; apply eqnf_tProd; [destruct H as [a b Ha Hb E]; now rewrite (isNf_irr _ _ _ K1 Ha), (isNf_irr _ _ _ K2 Hb)|].
pose (σ := fun n => match n with 0 => tSucc (tRel 1) | S n => tRel (S (S n)) end).
assert (A : forall P, P[tSucc (tRel 0)]⇑⟨↑⟩ = P[σ]).
{ clear; intros P; rewrite substRen_term; apply ext_term; intros [|n]; reflexivity. }
rewrite A in L1, L2; refine (eqnf_sub _ (s :: set :: srt G)%list _ _ σ _ _ HP HQ _ H L1 L2).
intros [|n] e; exact e.
Qed.

(** ** Terms which evaluate to neutral ones; equality of their normal forms *)
Definition ene t : Prop := exists n, inhabited ([t ⤳* n]) /\ inhabited (whne n).
Definition nf t v : Prop := inhabited (isNf t v).
Lemma nf_ex {t} : eqN t t -> exists v, nf t v. Proof. intros [[v w H _ _]]; exists v; now constructor. Qed.
Lemma nf_eqN {t v} : nf t v -> eqN t t. Proof. intros [H]; constructor; exists v v; auto; reflexivity. Qed.
Lemma nf_inj {t u v w} : eqN t u -> nf t v -> nf u w -> eqnf v w.
Proof. intros [[a b Ha Hb e]] [H] [K]; now rewrite (isNf_irr _ _ _ H Ha), (isNf_irr _ _ _ K Hb). Qed.
Lemma nf_i {t u v w} : nf t v -> nf u w -> eqnf v w -> eqN t u. Proof. intros [H] [K] e; constructor; now exists v w. Qed.
Definition nsh t : Prop := match t with
| tRel n => True
| tApp f a s => exists f0 a0, nf f f0 /\ (s = set -> nf a a0) /\ nf t (tApp f0 a0 s)
| tFst p => exists p0, nf p p0 /\ nf t (tFst p0)
| tSnd p => exists p0, nf p p0 /\ nf t (tSnd p0)
| tNatElim s P a b n => exists P0 a0 b0 n0, nf P P0 /\ nf a a0 /\ nf b b0 /\ nf n n0 /\ nf t (tNatElim s P0 a0 b0 n0)
| tEmptyElim s P e => exists P0 e0, nf P P0 /\ (s = set -> nf e e0) /\ nf t (tEmptyElim s P0 e0)
| tIdElim A x P h y e => exists A0 x0 P0 h0 y0, nf A A0 /\ nf x x0 /\ nf P P0 /\ nf h h0 /\ nf y y0 /\ nf t (tIdElim A0 x0 P0 h0 y0 e)
| _ => False end.
Definition ninv t u : Prop := match t, u with
| tRel n, tRel m => n = m
| tApp f a s, tApp g b s' => s = s' /\ eqN f g /\ (s = set -> eqN a b)
| tFst p, tFst q => eqN p q
| tSnd p, tSnd q => eqN p q
| tNatElim s P a b n, tNatElim s' P' a' b' n' => s = s' /\ eqN P P' /\ eqN a a' /\ eqN b b' /\ eqN n n'
| tEmptyElim s P e, tEmptyElim s' P' e' => s = s' /\ eqN P P' /\ (s = set -> eqN e e')
| tIdElim A x P h y _, tIdElim A' x' P' h' y' _ => eqN A A' /\ eqN x x' /\ eqN P P' /\ eqN h h' /\ eqN y y'
| _, _ => False end.
Lemma nsh_nf t : nsh t -> eqN t t.
Proof.
destruct t; cbn; try contradiction; intros H; repeat match goal with H : exists _, _ |- _ => destruct H as [? H] | H : _ /\ _ |- _ => destruct H end; try (eapply nf_eqN; eassumption).
constructor; apply isNf_eqNf, dnf_isNf; do 2 constructor.
Qed.
Lemma nf_rel {n v} : nf (tRel n) v -> v = tRel n. Proof. intros [H]; symmetry; apply (isNf_dnf_det _ _ (dnf_dne dne_tRel) H). Qed.
Lemma nsh_inv t u : nsh t -> nsh u -> eqN t u -> ninv t u.
Proof.
intros H K E; assert (R : forall n, nf (tRel n) (tRel n)) by (intros n; constructor; apply dnf_isNf; do 2 constructor).
destruct t; cbn in H; try contradiction; destruct u; cbn in K; try contradiction;
  repeat match goal with H : exists _, _ |- _ => destruct H as [? H] | H : _ /\ _ |- _ => destruct H end; cbn.
all: match type of E with eqN ?t ?u =>
  assert (F : forall v w, nf t v -> nf u w -> eqnf v w) by (intros v w; exact (nf_inj E)) end.
all: match type of E with eqN ?t ?u =>
  let a := match t with tRel ?n => constr:(R n) | _ => match goal with A : nf t _ |- _ => A end end in
  let b := match u with tRel ?n => constr:(R n) | _ => match goal with A : nf u _ |- _ => A end end in
  pose proof (F _ _ a b) as e; unfold eqnf in e; cbn in e end.
all: repeat match goal with s : sort |- _ => destruct s end; cbn in e; try discriminate e; injection e; intros; subst; repeat match goal with |- _ /\ _ => split end; try reflexivity; try discriminate; intros;
  repeat match goal with H : ?a = ?a -> _ |- _ => specialize (H eq_refl) end; eapply nf_i; eassumption.
Qed.

(** * Strongly typed types and terms *)
(* conversion of types, together with equality of normal forms *)
Definition CT Γ s A B : Prop := cT Γ s A B /\ cv Γ A B.
Lemma CT_sym {Γ s A B} : CT Γ s A B -> CT Γ s B A. Proof. intros [H K]; split; [now apply cT_sym|now apply cv_sym]. Qed.
Lemma CT_trans {Γ s A B C} : CT Γ s A B -> CT Γ s B C -> CT Γ s A C. Proof. intros [H K] [H' K']; split; [exact (cT_trans H H')|exact (cv_trans _ _ _ K K')]. Qed.
Lemma CT_l {Γ s A B} : CT Γ s A B -> CT Γ s A A. Proof. intros H; exact (CT_trans H (CT_sym H)). Qed.
Lemma CT_r {Γ s A B} : CT Γ s A B -> CT Γ s B B. Proof. intros H; exact (CT_trans (CT_sym H) H). Qed.
(* conversion of types ([true]), or of small types, as elements of their universe ([false]) *)
Definition JC (l : bool) Γ s A B : Prop := if l then cT Γ s A B else cE Γ set (tSort s) A B.
Lemma JC_cT {l Γ s A B} : JC l Γ s A B -> cT Γ s A B. Proof. destruct l; [exact (fun H => H)|exact cE_univ]. Qed.
Lemma JC_sym {l Γ s A B} : JC l Γ s A B -> JC l Γ s B A. Proof. destruct l; [exact cT_sym|exact cE_sym]. Qed.
Lemma JC_trans {l Γ s A B C} : JC l Γ s A B -> JC l Γ s B C -> JC l Γ s A C. Proof. destruct l; [exact cT_trans|exact cE_trans]. Qed.
(* the size of the domain of a product: any for propositions *)
Definition dom l s : bool := match s with set => l | prop => true end.
Definition rd t u : Prop := inhabited ([t ⤳* u]).
(* the types without eta nor constructors *)
Definition pos A : Prop := A = tEmpty set \/ ene A.

(* [WT l Γ s A]: [A] is a strongly typed type; [WTh] is for those in weak-head normal form. [WE Γ A t]: [t] is a strongly typed
   term of type [A], which is relevant; the shape of [A] is given up to conversion. [WNt] is for natural numbers. [WN Γ T n]: [n] is neutral, up to the evaluation of its head.
   The type of a second projection is an instance of the codomain by any term convertible to the first one, so that terms can be expanded.
   Eliminations record that all the types involved are strongly typed, including instances. *)
Inductive WT : bool -> context -> sort -> term -> Prop :=
| WTi l Γ s A A' : JC l Γ s A A' -> rd A A' -> WTh l Γ s A' -> WT l Γ s A
with WTh : bool -> context -> sort -> term -> Prop :=
| hSort l Γ s : JC l Γ set (tSort s) (tSort s) -> WTh l Γ set (tSort s)
| hNat l Γ : JC l Γ set tNat tNat -> WTh l Γ set tNat
| hEmpty l Γ s : JC l Γ s (tEmpty s) (tEmpty s) -> WTh l Γ s (tEmpty s)
| hProd l Γ sA A sB B : WT (dom l sB) Γ sA A -> WT l (Γ ,, A @ sA) sB B -> WTh l Γ sB (tProd A sA B)
| hSig l Γ A B : WT l Γ set A -> WT l (Γ ,, A @ set) set B -> WTh l Γ set (tSig A B)
| hId l Γ A x y : WT true Γ set A -> WE Γ A x -> WE Γ A y -> WTh l Γ prop (tId A x y)
| hNe l Γ s T n : WN Γ T n -> CT Γ set T (tSort s) -> WTh l Γ s n
with WE : context -> term -> term -> Prop :=
| eU Γ A s t : CT Γ set A (tSort s) -> WT false Γ s t -> WE Γ A t
| eNat Γ A t : CT Γ set A tNat -> WNt Γ t -> WE Γ A t
| eNe Γ A P t n T : CT Γ set A P -> pos P -> cE Γ set P t n -> rd t n -> WN Γ T n -> CT Γ set T P -> WE Γ A t
| eProd Γ A F s B f : CT Γ set A (tProd F s B) -> WT true Γ s F -> WT true (Γ ,, F @ s) set B -> tm Γ set (tProd F s B) f ->
    WE (Γ ,, F @ s) B (tApp (rn shift f) (tRel 0) s) -> WE Γ A f
| eSig Γ A F B p a : CT Γ set A (tSig F B) -> WT true Γ set F -> WT true (Γ ,, F @ set) set B -> tm Γ set (tSig F B) p ->
    WE Γ F (tFst p) -> cE Γ set F (tFst p) a -> eqN (tFst p) a -> WT true Γ set B[a..] -> WE Γ B[a..] (tSnd p) -> WE Γ A p
with WNt : context -> term -> Prop :=
| nZ Γ t : cE Γ set tNat t tZero -> rd t tZero -> WNt Γ t
| nS Γ t m : cE Γ set tNat t (tSucc m) -> rd t (tSucc m) -> WNt Γ m -> WNt Γ t
| nN Γ t n T : cE Γ set tNat t n -> rd t n -> WN Γ T n -> CT Γ set T tNat -> WNt Γ t
with WN : context -> term -> term -> Prop :=
| wVar Γ n A T : inhabited ([ ⊢ Γ ] * in_ctx Γ n A set) -> CT Γ set A T -> WN Γ T (tRel n)
| wApp Γ T f F B a : WN Γ T f -> CT Γ set T (tProd F set B) -> WT true Γ set F -> WT true (Γ ,, F @ set) set B -> WE Γ F a -> WT true Γ set B[a..] ->
    WN Γ B[a..] (tApp f a set)
| wAppP Γ T f F B a : WN Γ T f -> CT Γ set T (tProd F prop B) -> WT true Γ prop F -> WT true (Γ ,, F @ prop) set B -> tm Γ prop F a -> WT true Γ set B[a..] ->
    WN Γ B[a..] (tApp f a prop)
| wFst Γ T p F B : WN Γ T p -> CT Γ set T (tSig F B) -> WT true Γ set F -> WT true (Γ ,, F @ set) set B -> WN Γ F (tFst p)
| wSnd Γ T p F B : WN Γ T p -> CT Γ set T (tSig F B) -> WT true Γ set F -> WT true (Γ ,, F @ set) set B -> WT true Γ set B[(tFst p)..] -> WN Γ B[(tFst p)..] (tSnd p)
| wNat Γ T P a b n : WT true (Γ ,, tNat @ set) set P -> WT true Γ set P[tZero..] -> WE Γ P[tZero..] a -> WT true Γ set (elimSuccHypTy set P) -> WE Γ (elimSuccHypTy set P) b ->
    WN Γ T n -> CT Γ set T tNat -> WT true Γ set P[n..] -> WN Γ P[n..] (tNatElim set P a b n)
| wEmp Γ T P e : WT true (Γ ,, tEmpty set @ set) set P -> WN Γ T e -> CT Γ set T (tEmpty set) -> WT true Γ set P[e..] -> WN Γ P[e..] (tEmptyElim set P e)
| wEmpP Γ P e : WT true (Γ ,, tEmpty prop @ prop) set P -> tm Γ prop (tEmpty prop) e -> WT true Γ set P[e..] -> WN Γ P[e..] (tEmptyElim prop P e)
| wId Γ A x P h y e : WT true Γ set A -> WE Γ A x -> WE Γ A y -> ~ eqN x y -> WT true (Γ ,, A @ set ,, idMotTy A x @ prop) set P ->
    WT true Γ set P[(tRefl A x) .: x..] -> WE Γ P[(tRefl A x) .: x..] h -> tm Γ prop (tId A x y) e -> WT true Γ set P[e .: y..] -> WN Γ P[e .: y..] (tIdElim A x P h y e).
Scheme WT_r := Minimality for WT Sort Prop with WTh_r := Minimality for WTh Sort Prop with WE_r := Minimality for WE Sort Prop
with WNt_r := Minimality for WNt Sort Prop with WN_r := Minimality for WN Sort Prop.
Combined Scheme W_r from WT_r, WTh_r, WE_r, WNt_r, WN_r.

(** ** They are typed *)
Lemma WT_ty {l Γ s A} : WT l Γ s A -> ty Γ s A. Proof. intros [? ? ? ? ? H _ _]; exact (cT_l (JC_cT H)). Qed.
Lemma WNt_tm {Γ t} : WNt Γ t -> tm Γ set tNat t. Proof. intros H; destruct H; eapply cE_l; eassumption. Qed.
Lemma WE_ty {Γ A t} : WE Γ A t -> CT Γ set A A. Proof. intros H; destruct H; eapply CT_l; eassumption. Qed.
Lemma WT_el {Γ s A} : WT false Γ s A -> tm Γ set (tSort s) A. Proof. intros H; inversion H; subst; match goal with K : JC false _ _ _ _ |- _ => exact (cE_l K) end. Qed.
Lemma WE_tm {Γ A t} : WE Γ A t -> tm Γ set A t.
Proof.
intros H; destruct H as [? ? ? ? HA H|? ? ? HA H|? ? ? ? ? ? HA ? H|? ? ? ? ? ? HA ? ? H|? ? ? ? ? ? HA ? ? H]; refine (tm_conv _ (cT_sym (proj1 HA))); try assumption.
- now apply WT_el.
- now apply WNt_tm.
- exact (cE_l H).
Qed.
Lemma WN_tm {Γ T n} : WN Γ T n -> tm Γ set T n.
Proof.
intros H; induction H as [Γ n A T [[HG Hn]] HA|? ? ? ? ? ? _ IH HT HF HB Ha HI|? ? ? ? ? ? _ IH HT HF HB [Ha] HI|? ? ? ? ? _ IH HT HF HB|? ? ? ? ? _ IH HT HF HB HI|
  ? ? ? ? ? ? HP H0 Ha HS Hb _ IH HT HI|? ? ? ? HP _ IH HT HI|? ? ? HP [He] HI|? ? ? ? ? ? ? HA Hx Hy HN HP H0 Hh [He] HI];
  try (pose proof (tm_conv IH (proj1 HT)) as [K]; clear IH); repeat match goal with H : WT _ _ _ _ |- _ => apply WT_ty in H; destruct H | H : WE _ _ _ |- _ => apply WE_tm in H; destruct H end.
- refine (tm_conv _ (proj1 HA)); constructor; now constructor.
- constructor; apply (tmApp _ _ _ F set B set); assumption.
- constructor; apply (tmApp _ _ _ F prop B set); assumption.
- constructor; apply (tmFst _ F B); assumption.
- constructor; apply (tmSnd _ F B); assumption.
- constructor; apply tmElim; assumption.
- constructor; apply tmEmptyElim; assumption.
- constructor; apply tmEmptyElim; assumption.
- constructor; apply tmIdElim; assumption.
Qed.

(** ** They have normal forms *)
Lemma eqN_exp {t t' u u'} : rd t t' -> rd u u' -> eqN t' u' -> eqN t u. Proof. intros [H] [K] [L]; constructor; exact (eqNf_exp _ _ _ _ H K L). Qed.
Lemma eqN_red {t t' u u'} : rd t t' -> rd u u' -> eqN t u -> eqN t' u'. Proof. intros [H] [K] [L]; constructor; exact (eqNf_red _ _ _ _ H K L). Qed.
Lemma ene_nf {f f0} : ene f -> nf f f0 -> exists g, rd f g /\ inhabited (whne g) /\ nf g f0.
Proof. intros (g&[R]&W) [H]; exists g; split; [now constructor|split; [exact W|constructor; exact (isNf_red _ _ _ R H)]]. Qed.
Ltac un := repeat match goal with H : inhabited _ |- _ => destruct H as [H] | H : eqN _ _ |- _ => destruct H as [H] | H : exists _, _ |- _ => destruct H as [? H] | H : _ /\ _ |- _ => destruct H end.
Lemma ne_app f a s : ene f -> eqN f f -> (s = set -> eqN a a) -> ene (tApp f a s) /\ nsh (tApp f a s).
Proof.
intros Hf Ef Ha; destruct (nf_ex Ef) as [f0 F]; destruct (ene_nf Hf F) as (g&[R]&[W]&[G]); split.
- exists (tApp g a s); split; constructor; [now apply redalg_app|now constructor].
- destruct s; [destruct (nf_ex (Ha eq_refl)) as [a0 A]; exists f0, a0|exists f0, a]; (split; [exact F|split]); try discriminate; auto; [destruct A|]; constructor; refine (isNf_exp _ _ _ (redalg_app R) _);
    [now apply isNf_tApp|now apply isNf_tAppProp].
Qed.
Lemma ne_fst p : ene p -> eqN p p -> ene (tFst p) /\ nsh (tFst p).
Proof.
intros Hf Ef; destruct (nf_ex Ef) as [f0 F]; destruct (ene_nf Hf F) as (g&[R]&[W]&[G]); split.
- exists (tFst g); split; constructor; [now apply redalg_fst|now constructor].
- exists f0; split; [exact F|constructor; refine (isNf_exp _ _ _ (redalg_fst R) _); now apply isNf_tFst].
Qed.
Lemma ne_snd p : ene p -> eqN p p -> ene (tSnd p) /\ nsh (tSnd p).
Proof.
intros Hf Ef; destruct (nf_ex Ef) as [f0 F]; destruct (ene_nf Hf F) as (g&[R]&[W]&[G]); split.
- exists (tSnd g); split; constructor; [now apply redalg_snd|now constructor].
- exists f0; split; [exact F|constructor; refine (isNf_exp _ _ _ (redalg_snd R) _); now apply isNf_tSnd].
Qed.
Lemma ne_nat s P a b n : ene n -> eqN n n -> eqN P P -> eqN a a -> eqN b b -> ene (tNatElim s P a b n) /\ nsh (tNatElim s P a b n).
Proof.
intros Hf Ef EP Ea Eb; destruct (nf_ex Ef) as [f0 F], (nf_ex EP) as [P0 NP], (nf_ex Ea) as [a0 Na], (nf_ex Eb) as [b0 Nb]; destruct (ene_nf Hf F) as (g&[R]&[W]&[G]); split.
- exists (tNatElim s P a b g); split; constructor; [now apply redalg_natElim|now constructor].
- exists P0, a0, b0, f0; do 4 (split; [assumption|]); destruct NP, Na, Nb; constructor; refine (isNf_exp _ _ _ (redalg_natElim R) _); now apply isNf_tNatElim.
Qed.
Lemma ne_emp P e : ene e -> eqN e e -> eqN P P -> ene (tEmptyElim set P e) /\ nsh (tEmptyElim set P e).
Proof.
intros Hf Ef EP; destruct (nf_ex Ef) as [f0 F], (nf_ex EP) as [P0 NP]; destruct (ene_nf Hf F) as (g&[R]&[W]&[G]); split.
- exists (tEmptyElim set P g); split; constructor; [now apply redalg_natEmpty|now constructor].
- exists P0, f0; split; [assumption|split; [auto|]]; destruct NP; constructor; refine (isNf_exp _ _ _ (redalg_natEmpty R) _); now apply isNf_tEmptyElim.
Qed.
Lemma ne_empP P e : eqN P P -> ene (tEmptyElim prop P e) /\ nsh (tEmptyElim prop P e).
Proof.
intros EP; destruct (nf_ex EP) as [P0 NP]; split.
- exists (tEmptyElim prop P e); split; constructor; [reflexivity|constructor].
- exists P0, e; split; [assumption|split; [discriminate|]]; destruct NP; constructor; now apply isNf_tEmptyPropElim.
Qed.
Lemma ne_id A x P h y e : ~ eqN x y -> eqN A A -> eqN x x -> eqN P P -> eqN h h -> eqN y y -> ene (tIdElim A x P h y e) /\ nsh (tIdElim A x P h y e).
Proof.
intros HN EA Ex EP Eh Ey; destruct (nf_ex EA) as [A0 [NA]], (nf_ex Ex) as [x0 [Nx]], (nf_ex EP) as [P0 [NP]], (nf_ex Eh) as [h0 [Nh]], (nf_ex Ey) as [y0 [Ny]].
assert (HN' : ~ eqnf x0 y0) by (intros e0; apply HN; constructor; now exists x0 y0).
assert (R : [tIdElim A x P h y e ⤳* tIdElim A x0 P h y0 e]) by (destruct Nx, Ny; now apply redalg_idElim).
pose proof (isnf_dnf _ _ Nx) as Dx; pose proof (isnf_dnf _ _ Ny) as Dy; split.
- exists (tIdElim A x0 P h y0 e); split; constructor; [exact R|now constructor].
- exists A0, x0, P0, h0, y0; do 5 (split; [now constructor|]); constructor; exact (isNf_exp _ _ _ R (isNf_tIdElim _ _ _ _ _ _ _ _ _ Dx Dy HN' NA NP Nh)).
Qed.
Lemma eqN_dnf t : dnf t -> eqN t t. Proof. intros H; constructor; now apply isNf_eqNf, dnf_isNf. Qed.
Theorem W_nf : (forall l Γ s A, WT l Γ s A -> eqN A A) /\ (forall l Γ s A, WTh l Γ s A -> eqN A A) /\ (forall Γ A t, WE Γ A t -> eqN t t) /\ (forall Γ t, WNt Γ t -> eqN t t) /\
  (forall Γ T n, WN Γ T n -> ene n /\ nsh n).
Proof.
apply (W_r (fun _ _ _ A => eqN A A) (fun _ _ _ A => eqN A A) (fun _ _ t => eqN t t) (fun _ t => eqN t t) (fun _ _ n => ene n /\ nsh n)); intros;
  repeat match goal with H : ene _ /\ nsh _ |- _ => destruct H as [? H]; pose proof (nsh_nf _ H) end; try assumption.
- eapply eqN_exp; eassumption.
- apply eqN_dnf; constructor.
- apply eqN_dnf; constructor.
- apply eqN_dnf; constructor.
- un; constructor; now apply eqNf_tProd.
- un; constructor; now apply eqNf_tSig.
- un; constructor; now apply eqNf_tId.
- eapply eqN_exp; eassumption.
- un; constructor; eapply eqNf_eta_tLambda; eassumption.
- un; constructor; now apply eqNf_eta_tPair.
- eapply eqN_exp; [eassumption|eassumption|apply eqN_dnf; constructor].
- eapply eqN_exp; [eassumption|eassumption|un; constructor; now apply eqNf_tSucc].
- eapply eqN_exp; eassumption.
- split; [exists (tRel n); split; constructor; [reflexivity|constructor]|exact I].
- now apply ne_app.
- apply ne_app; [assumption|assumption|discriminate].
- now apply ne_fst.
- now apply ne_snd.
- now apply ne_nat.
- now apply ne_emp.
- now apply ne_empP.
- now apply ne_id.
Qed.
Lemma WT_cv {l Γ s A} : WT l Γ s A -> cv Γ A A. Proof. intros H; destruct (WT_ty H) as [K]; pose proof (ty_rsc K); split; [assumption|split; [assumption|exact (proj1 W_nf _ _ _ _ H)]]. Qed.
Lemma WE_cv {Γ A t} : WE Γ A t -> cv Γ t t.
Proof. intros H; destruct (WE_tm H) as [K]; pose proof (tm_rsc K); split; [assumption|split; [assumption|exact (proj1 (proj2 (proj2 W_nf)) _ _ _ H)]]. Qed.
Lemma WN_ne {Γ T n} : WN Γ T n -> ene n /\ nsh n. Proof. exact (proj2 (proj2 (proj2 (proj2 W_nf))) _ _ _). Qed.
Lemma WN_cv {Γ T n} : WN Γ T n -> cv Γ n n.
Proof. intros H; destruct (WN_tm H) as [K]; pose proof (tm_rsc K); split; [assumption|split; [assumption|exact (nsh_nf _ (proj2 (WN_ne H)))]]. Qed.
Lemma WT_CT {l Γ s A} : WT l Γ s A -> CT Γ s A A. Proof. intros H; exact (conj (cT_refl (WT_ty H)) (WT_cv H)). Qed.

(** ** Conversion of types *)
Lemma WE_conv {Γ A B t} : WE Γ A t -> CT Γ set A B -> WE Γ B t.
Proof.
intros H E; apply CT_sym in E; destruct H as [? ? ? ? H|? ? ? H|? ? ? ? ? ? H|? ? ? ? ? ? H|? ? ? ? ? ? H]; pose proof (CT_trans E H).
- eapply eU; eassumption.
- eapply eNat; eassumption.
- eapply eNe; eassumption.
- eapply eProd; eassumption.
- eapply eSig; eassumption.
Qed.

(** ** Renaming, which includes weakening and the conversion of contexts *)
Record Cw (Δ : context) (ρ : nat -> nat) (Γ : context) : Prop := {
  cw_wf : inhabited ([ ⊢ Δ ]);
  cw_inj : ren_inj ρ;
  cw_v : forall n A s, in_ctx Γ n A s -> exists A', inhabited (in_ctx Δ (ρ n) A' s) /\ cT Δ s A' (rn ρ A) /\ (s = set -> A' = rn ρ A \/ cv Δ A' (rn ρ A)) }.
Lemma in_ctx_dec : forall Γ n, List.nth_error (srt Γ) n = Some set -> { A & in_ctx Γ n A set }.
Proof.
induction Γ as [|[A s] Γ IH]; intros [|n]; cbn; try discriminate; intros H; [injection H; intros ->; eexists; constructor|].
destruct (IH _ H) as [B HB]; eexists; constructor; exact HB.
Qed.
Lemma Cw_srt {Δ ρ Γ} : Cw Δ ρ Γ -> Srt Δ ρ Γ.
Proof. intros H n Hn; destruct (in_ctx_dec _ _ Hn) as [A HA]; destruct (cw_v _ _ _ H _ _ _ HA) as (A'&[K]&_); now apply in_ctx_sorts in K. Qed.
Lemma Srt_shift Γ d : Srt (cons d Γ) shift Γ. Proof. intros n H; exact H. Qed.
Lemma cv_sh {Γ d t u} : cv Γ t u -> cv (cons d Γ) (rn shift t) (rn shift u). Proof. exact (cv_rn shift_inj (Srt_shift _ _)). Qed.
Lemma cT_sh {Γ s A s' B C} : ty Γ s A -> cT Γ s' B C -> cT (Γ ,, A @ s) s' (rn shift B) (rn shift C).
Proof. intros [HA] [((H&K)&L)]; exact (inhabits (pr (pr (sh_T HA H) (sh_T HA K)) (sh_cT HA L))). Qed.
Lemma Cw_up {Δ ρ Γ A s} : ty Δ s (rn ρ A) -> Cw Δ ρ Γ -> Cw (Δ ,, rn ρ A @ s) (up1 ρ) (Γ ,, A @ s).
Proof.
intros HA [H1 H2 H3]; pose proof HA as [KA]; split; [constructor; exact (ext_C KA)|now apply upRen_term_term_inj|].
intros n B s' Hn; remember (Γ ,, A @ s) as G eqn:e; destruct Hn as [G' A0 s'|G' A0 s' d n Hn]; injection e; intros; subst; nr; rewrite rn_shf.
- exists (rn shift (rn ρ A)); split; [constructor; exact (in_here _ _ _)|split; [exact (cT_sh HA (cT_refl HA))|intros _; now left]].
- destruct (H3 _ _ _ Hn) as (A'&[K]&L&M); exists (rn shift A'); split; [constructor; exact (in_there _ _ _ _ _ K)|split; [exact (cT_sh HA L)|intros e'; destruct (M e') as [->|M']; [now left|right; exact (cv_sh M')]]].
Qed.
Lemma ctx_choice (P : nat -> term -> sort -> Type) : forall Γ, (forall n A s, in_ctx Γ n A s -> inhabited (P n A s)) -> inhabited (forall n A s, in_ctx Γ n A s -> P n A s).
Proof.
intros Γ; revert P; induction Γ as [|[A s] Γ IH]; intros P H; [constructor; intros n A s K; inversion K|].
destruct (H _ _ _ (in_here _ _ _)) as [H0], (IH (fun n B s' => P (S n) (rn shift B) s') (fun n B s' K => H _ _ _ (in_there _ _ _ _ _ K))) as [H1]; constructor.
intros n B s' K; remember (Γ ,, A @ s) as G eqn:e; destruct K; injection e; intros; subst; auto.
Qed.
Lemma Cw_Cn {Δ ρ Γ} : Cw Δ ρ Γ -> inhabited ([ ⊢ Δ ] * Cn Δ ρ Γ).
Proof.
intros [[H1] _ H]; destruct (ctx_choice (fun n A s => [ Δ ⊢ tRel (ρ n) : rn ρ A @ s ]) Γ) as [K]; [|constructor; split; [exact H1|exact K]].
intros n A s Hn; destruct (H _ _ _ Hn) as (A'&[K]&[(_&L)]&_); constructor; exact (tmConv _ _ _ _ _ (tmVar _ _ _ _ H1 K) L).
Qed.
Lemma Cw_ty {Δ ρ Γ s A} : Cw Δ ρ Γ -> ty Γ s A -> ty Δ s (rn ρ A).
Proof. intros H [K]; destruct (Cw_Cn H) as [(H1&H2)]; constructor; exact (Cn_T H1 H2 K). Qed.
Lemma Cw_tm {Δ ρ Γ s A t} : Cw Δ ρ Γ -> tm Γ s A t -> tm Δ s (rn ρ A) (rn ρ t).
Proof. intros H [K]; destruct (Cw_Cn H) as [(H1&H2)]; constructor; exact (Cn_E H1 H2 K). Qed.
Lemma Cw_cT {Δ ρ Γ s A B} : Cw Δ ρ Γ -> cT Γ s A B -> cT Δ s (rn ρ A) (rn ρ B).
Proof. intros H [((K&K')&L)]; destruct (Cw_Cn H) as [(H1&H2)]; exact (inhabits (pr (pr (Cn_T H1 H2 K) (Cn_T H1 H2 K')) (Cn_cT H1 H2 L))). Qed.
Lemma Cw_cE {Δ ρ Γ s A t u} : Cw Δ ρ Γ -> cE Γ s A t u -> cE Δ s (rn ρ A) (rn ρ t) (rn ρ u).
Proof. intros H [((K&K')&L)]; destruct (Cw_Cn H) as [(H1&H2)]; exact (inhabits (pr (pr (Cn_E H1 H2 K) (Cn_E H1 H2 K')) (Cn_cE H1 H2 L))). Qed.
Lemma Cw_JC {l Δ ρ Γ s A B} : Cw Δ ρ Γ -> JC l Γ s A B -> JC l Δ s (rn ρ A) (rn ρ B). Proof. destruct l; [exact Cw_cT|exact Cw_cE]. Qed.
Lemma Cw_CT {Δ ρ Γ s A B} : Cw Δ ρ Γ -> CT Γ s A B -> CT Δ s (rn ρ A) (rn ρ B).
Proof. intros H [K L]; split; [exact (Cw_cT H K)|exact (cv_rn (cw_inj _ _ _ H) (Cw_srt H) L)]. Qed.
Lemma rd_rn {ρ t u} : ren_inj ρ -> rd t u -> rd (rn ρ t) (rn ρ u). Proof. intros H [K]; constructor; now apply gcredalg_wk. Qed.
Lemma ene_rn {ρ t} : ren_inj ρ -> ene t -> ene (rn ρ t). Proof. intros H (n&[R]&[W]); exists (rn ρ n); split; constructor; [now apply gcredalg_wk|now apply whne_ren]. Qed.
Lemma eqN_rn {ρ t u} : ren_inj ρ -> eqN t u -> eqN (rn ρ t) (rn ρ u). Proof. intros H [K]; constructor; now apply eqNf_rn. Qed.
Lemma eqN_rn_rev {ρ t u} : ren_inj ρ -> eqN t t -> eqN u u -> eqN (rn ρ t) (rn ρ u) -> eqN t u.
Proof.
intros Hρ Ht Hu H; destruct (nf_ex Ht) as [a [Na]], (nf_ex Hu) as [b [Nb]]; assert (A : forall t a, isNf t a -> nf (rn ρ t) (rn ρ a)).
{ intros x v [K Hv]; constructor; split; [now apply gcredalg_wk|now apply dnf_ren]. }
pose proof (nf_inj H (A _ _ Na) (A _ _ Nb)) as e; apply (nf_i (inhabits Na) (inhabits Nb)); exact (eqnf_ren_rev _ _ _ Hρ e).
Qed.
Lemma Cw_nat {Δ ρ Γ} : Cw Δ ρ Γ -> Cw (Δ ,, tNat @ set) (up1 ρ) (Γ ,, tNat @ set).
Proof. intros H; destruct (cw_wf _ _ _ H) as [K]; apply (Cw_up (A := tNat)); [exact (inhabits (tyNat _ K))|exact H]. Qed.
Lemma Cw_emp {Δ ρ Γ} s : Cw Δ ρ Γ -> Cw (Δ ,, tEmpty s @ s) (up1 ρ) (Γ ,, tEmpty s @ s).
Proof. intros H; destruct (cw_wf _ _ _ H) as [K]; apply (Cw_up (A := tEmpty s)); [exact (inhabits (tyEmpty _ s K))|exact H]. Qed.
Lemma Cw_WT {l Δ ρ Γ A s} : WT l Δ s (rn ρ A) -> Cw Δ ρ Γ -> Cw (Δ ,, rn ρ A @ s) (up1 ρ) (Γ ,, A @ s).
Proof. intros HA; exact (Cw_up (WT_ty HA)). Qed.
Lemma idMot_ty {Γ A x} : ty Γ set A -> tm Γ set A x -> ty (Γ ,, A @ set) prop (idMotTy A x).
Proof. intros [H] [K]; constructor; apply (tyUniv _ _ prop), tmId; [exact (sh_T H H)|exact (sh_E H K)|exact (tmVar _ _ _ _ (ext_C H) (in_here _ _ _))]. Qed.
Lemma Cw_idMot {Δ ρ Γ A x} : WT true Δ set (rn ρ A) -> WE Δ (rn ρ A) (rn ρ x) -> Cw Δ ρ Γ ->
  Cw (Δ ,, rn ρ A @ set ,, idMotTy (rn ρ A) (rn ρ x) @ prop) (up2 ρ) (Γ ,, A @ set ,, idMotTy A x @ prop).
Proof.
intros HA Hx H; pose proof (Cw_WT HA H) as H'; assert (e : rn (up1 ρ) (idMotTy A x) = idMotTy (rn ρ A) (rn ρ x)) by (cbn; nr; now rewrite !rn_shf).
rewrite <- e; apply Cw_up; [rewrite e; exact (idMot_ty (WT_ty HA) (WE_tm Hx))|exact H'].
Qed.
Theorem W_ren : (forall l Γ s A, WT l Γ s A -> forall Δ ρ, Cw Δ ρ Γ -> WT l Δ s (rn ρ A)) /\ (forall l Γ s A, WTh l Γ s A -> forall Δ ρ, Cw Δ ρ Γ -> WTh l Δ s (rn ρ A)) /\
  (forall Γ A t, WE Γ A t -> forall Δ ρ, Cw Δ ρ Γ -> WE Δ (rn ρ A) (rn ρ t)) /\ (forall Γ t, WNt Γ t -> forall Δ ρ, Cw Δ ρ Γ -> WNt Δ (rn ρ t)) /\
  (forall Γ T n, WN Γ T n -> forall Δ ρ, Cw Δ ρ Γ -> WN Δ (rn ρ T) (rn ρ n)).
Proof.
apply (W_r (fun l Γ s A => forall Δ ρ, Cw Δ ρ Γ -> WT l Δ s (rn ρ A)) (fun l Γ s A => forall Δ ρ, Cw Δ ρ Γ -> WTh l Δ s (rn ρ A)) (fun Γ A t => forall Δ ρ, Cw Δ ρ Γ -> WE Δ (rn ρ A) (rn ρ t))
  (fun Γ t => forall Δ ρ, Cw Δ ρ Γ -> WNt Δ (rn ρ t)) (fun Γ T n => forall Δ ρ, Cw Δ ρ Γ -> WN Δ (rn ρ T) (rn ρ n))).
- intros l Γ s A A' H R _ IH Δ ρ C; exact (WTi _ _ _ _ _ (Cw_JC C H) (rd_rn (cw_inj _ _ _ C) R) (IH _ _ C)).
- intros l Γ s H Δ ρ C; exact (hSort _ _ _ (Cw_JC C H)).
- intros l Γ H Δ ρ C; exact (hNat _ _ (Cw_JC C H)).
- intros l Γ s H Δ ρ C; exact (hEmpty _ _ _ (Cw_JC C H)).
- intros l Γ sA A sB B _ IA _ IB Δ ρ C; pose proof (IA _ _ C) as KA; exact (hProd _ _ _ _ _ _ KA (IB _ _ (Cw_WT KA C))).
- intros l Γ A B _ IA _ IB Δ ρ C; pose proof (IA _ _ C) as KA; exact (hSig _ _ _ _ KA (IB _ _ (Cw_WT KA C))).
- intros l Γ A x y _ IA _ Ix _ Iy Δ ρ C; exact (hId _ _ _ _ _ (IA _ _ C) (Ix _ _ C) (Iy _ _ C)).
- intros l Γ s T n _ IH H Δ ρ C; exact (hNe _ _ _ _ _ (IH _ _ C) (Cw_CT C H)).
- intros Γ A s t H _ IH Δ ρ C; exact (eU _ _ _ _ (Cw_CT C H) (IH _ _ C)).
- intros Γ A t H _ IH Δ ρ C; exact (eNat _ _ _ (Cw_CT C H) (IH _ _ C)).
- intros Γ A P t n T H HP E R _ IH HT Δ ρ C; refine (eNe _ _ _ _ _ _ (Cw_CT C H) _ (Cw_cE C E) (rd_rn (cw_inj _ _ _ C) R) (IH _ _ C) (Cw_CT C HT)).
  destruct HP as [->|HP]; [now left|right; exact (ene_rn (cw_inj _ _ _ C) HP)].
- intros Γ A F s B f H _ IF _ IB Hf _ IH Δ ρ C; pose proof (IF _ _ C) as KF; pose proof (Cw_WT KF C) as C'.
  refine (eProd _ _ _ _ _ _ (Cw_CT C H) KF (IB _ _ C') (Cw_tm C Hf) _); specialize (IH _ _ C'); cbn in IH; nr; rewrite rn_shf in IH; exact IH.
- intros Γ A F B p a H _ IF _ IB Hf _ I1 Ha Na _ I0 _ I2 Δ ρ C; pose proof (IF _ _ C) as KF; pose proof (Cw_WT KF C) as C'; specialize (I0 _ _ C); specialize (I2 _ _ C); rewrite rn_one in I0, I2.
  exact (eSig _ _ _ _ _ _ (Cw_CT C H) KF (IB _ _ C') (Cw_tm C Hf) (I1 _ _ C) (Cw_cE C Ha) (eqN_rn (cw_inj _ _ _ C) Na) I0 I2).
- intros Γ t H R Δ ρ C; exact (nZ _ _ (Cw_cE C H) (rd_rn (cw_inj _ _ _ C) R)).
- intros Γ t m H R _ IH Δ ρ C; exact (nS _ _ _ (Cw_cE C H) (rd_rn (cw_inj _ _ _ C) R) (IH _ _ C)).
- intros Γ t n T H R _ IH HT Δ ρ C; exact (nN _ _ _ _ (Cw_cE C H) (rd_rn (cw_inj _ _ _ C) R) (IH _ _ C) (Cw_CT C HT)).
- intros Γ n A T [[_ Hn]] H Δ ρ C; destruct (cw_v _ _ _ C _ _ _ Hn) as (A'&[K]&L&M), (cw_wf _ _ _ C) as [W].
  refine (wVar _ _ _ _ (inhabits (pr W K)) _); destruct (M eq_refl) as [->|M']; [exact (Cw_CT C H)|exact (CT_trans (conj L M') (Cw_CT C H))].
- intros Γ T f F B a _ I1 H _ IF _ IB _ Ia _ I0 Δ ρ C; pose proof (IF _ _ C) as KF; pose proof (IB _ _ (Cw_WT KF C)) as KB; specialize (I0 _ _ C); rewrite rn_one in *.
  exact (wApp _ _ _ _ _ _ (I1 _ _ C) (Cw_CT C H) KF KB (Ia _ _ C) I0).
- intros Γ T f F B a _ I1 H _ IF _ IB Ha _ I0 Δ ρ C; pose proof (IF _ _ C) as KF; pose proof (IB _ _ (Cw_WT KF C)) as KB; specialize (I0 _ _ C); rewrite rn_one in *.
  exact (wAppP _ _ _ _ _ _ (I1 _ _ C) (Cw_CT C H) KF KB (Cw_tm C Ha) I0).
- intros Γ T p F B _ I1 H _ IF _ IB Δ ρ C; pose proof (IF _ _ C) as KF; pose proof (IB _ _ (Cw_WT KF C)) as KB; exact (wFst _ _ _ _ _ (I1 _ _ C) (Cw_CT C H) KF KB).
- intros Γ T p F B _ I1 H _ IF _ IB _ I0 Δ ρ C; pose proof (IF _ _ C) as KF; pose proof (IB _ _ (Cw_WT KF C)) as KB; specialize (I0 _ _ C); rewrite rn_one in *.
  exact (wSnd _ _ _ _ _ (I1 _ _ C) (Cw_CT C H) KF KB I0).
- intros Γ T P a b n _ IP _ I0 _ Ia _ IS _ Ib _ In H _ I1 Δ ρ C; specialize (I0 _ _ C); specialize (Ia _ _ C); specialize (IS _ _ C); specialize (Ib _ _ C); specialize (I1 _ _ C).
  rewrite rn_one in *; rewrite rn_succ in *; exact (wNat _ _ _ _ _ _ (IP _ _ (Cw_nat C)) I0 Ia IS Ib (In _ _ C) (Cw_CT C H) I1).
- intros Γ T P e _ IP _ In H _ I1 Δ ρ C; specialize (I1 _ _ C); rewrite rn_one in *; exact (wEmp _ _ _ _ (IP _ _ (Cw_emp set C)) (In _ _ C) (Cw_CT C H) I1).
- intros Γ P e _ IP He _ I1 Δ ρ C; specialize (I1 _ _ C); rewrite rn_one in *; exact (wEmpP _ _ _ (IP _ _ (Cw_emp prop C)) (Cw_tm C He) I1).
- intros Γ A x P h y e _ IA Wx Ix Wy Iy HN _ IP _ I0 _ Ih He _ I1 Δ ρ C; specialize (IA _ _ C); specialize (Ix _ _ C); specialize (I0 _ _ C); specialize (Ih _ _ C); specialize (I1 _ _ C); rewrite rn_two in *.
  refine (wId _ _ _ _ _ _ _ IA Ix (Iy _ _ C) _ (IP _ _ (Cw_idMot IA Ix C)) I0 Ih (Cw_tm C He) I1).
  intros E; apply HN; exact (eqN_rn_rev (cw_inj _ _ _ C) (cv_N (WE_cv Wx)) (cv_N (WE_cv Wy)) E).
Qed.
(* conversion of the last types of a context *)
Lemma in_ty {Γ n A s} : [ ⊢ Γ ] -> in_ctx Γ n A s -> [ Γ ⊢ A @ s ].
Proof. intros HG H; revert HG; induction H as [Γ A s|Γ A s [B s'] n H IH]; intros HG; inversion HG; subst; [now apply sh_T|]; apply sh_T; [assumption|apply IH; eapply wf_T; eassumption]. Qed.
Lemma Cw_id {Γ} : inhabited ([ ⊢ Γ ]) -> Cw Γ (fun n => n) Γ.
Proof.
intros [H]; split; [now constructor|intros n m e; exact e|].
intros n A s Hn; exists A; rewrite rinstId'_term; split; [now constructor|split; [exact (cT_refl (inhabits (in_ty H Hn)))|now left]].
Qed.
Lemma Cw_snoc {Δ ρ Γ A B s} : cT Δ s B (rn ρ A) -> (s = set -> cv Δ B (rn ρ A)) -> Cw Δ ρ Γ -> Cw (Δ ,, B @ s) (up1 ρ) (Γ ,, A @ s).
Proof.
intros HA HN [H1 H2 H3]; pose proof (cT_l HA) as HB; pose proof HB as [KB]; split; [constructor; exact (ext_C KB)|now apply upRen_term_term_inj|].
intros n C s' Hn; remember (Γ ,, A @ s) as G eqn:e; destruct Hn as [G' A0 s'|G' A0 s' d n Hn]; injection e; intros; subst; nr; rewrite rn_shf.
- exists (rn shift B); split; [constructor; exact (in_here _ _ _)|split; [exact (cT_sh HB HA)|intros e'; right; exact (cv_sh (HN e'))]].
- destruct (H3 _ _ _ Hn) as (A'&[K]&L&M); exists (rn shift A'); split; [constructor; exact (in_there _ _ _ _ _ K)|split; [exact (cT_sh HB L)|intros e'; destruct (M e') as [->|M']; [now left|right; exact (cv_sh M')]]].
Qed.
Lemma rn_id1 t : rn (up1 (fun n => n)) t = t. Proof. transitivity (rn id t); [apply extRen_term; now intros [|n]|apply rinstId'_term]. Qed.
Lemma rn_id2 t : rn (up2 (fun n => n)) t = t. Proof. transitivity (rn id t); [apply extRen_term; now intros [|[|n]]|apply rinstId'_term]. Qed.
Lemma cT_wf {Γ s A B} : cT Γ s A B -> inhabited ([ ⊢ Γ ]). Proof. intros [((H&_)&_)]; constructor; exact (wf_T H). Qed.
Lemma Cw_ctx {Γ s A A'} : CT Γ s A A' -> Cw (Γ ,, A @ s) (up1 (fun n => n)) (Γ ,, A' @ s).
Proof. intros [H N]; apply Cw_snoc; [now rewrite rinstId'_term|intros _; now rewrite rinstId'_term|exact (Cw_id (cT_wf H))]. Qed.
Lemma WT_ctx {l Γ s A A' s' B} : CT Γ s A A' -> WT l (Γ ,, A' @ s) s' B -> WT l (Γ ,, A @ s) s' B.
Proof. intros H K; rewrite <- (rn_id1 B); exact (proj1 W_ren _ _ _ _ K _ _ (Cw_ctx H)). Qed.
Lemma WE_ctx {Γ s A A' B t} : CT Γ s A A' -> WE (Γ ,, A' @ s) B t -> WE (Γ ,, A @ s) B t.
Proof. intros H K; rewrite <- (rn_id1 B), <- (rn_id1 t); exact (proj1 (proj2 (proj2 W_ren)) _ _ _ K _ _ (Cw_ctx H)). Qed.
Lemma cE_sh {Γ s A s' B t u} : ty Γ s A -> cE Γ s' B t u -> cE (Γ ,, A @ s) s' (rn shift B) (rn shift t) (rn shift u).
Proof. intros [HA] [((H&K)&L)]; exact (inhabits (pr (pr (sh_E HA H) (sh_E HA K)) (sh_cE HA L))). Qed.
Lemma cT_idMot {Γ A A' x x'} : cT Γ set A A' -> cE Γ set A x x' -> cT (Γ ,, A @ set) prop (idMotTy A x) (idMotTy A' x').
Proof.
intros HA Hx; pose proof (cT_l HA) as [K]; apply cE_univ, cE_id; [exact (cT_sh (cT_l HA) HA)|exact (cE_sh (cT_l HA) Hx)|apply cE_refl; constructor; exact (tmVar _ _ _ _ (ext_C K) (in_here _ _ _))].
Qed.
Lemma WT_idMot {l Γ A A' x x' s P} : CT Γ set A A' -> cE Γ set A x x' -> WT l (Γ ,, A' @ set ,, idMotTy A' x' @ prop) s P -> WT l (Γ ,, A @ set ,, idMotTy A x @ prop) s P.
Proof.
intros HA Hx K; rewrite <- (rn_id2 P); refine (proj1 W_ren _ _ _ _ K _ _ (Cw_snoc _ _ (Cw_ctx HA))); [|discriminate].
rewrite rn_id1; exact (cT_idMot (proj1 HA) Hx).
Qed.

(** * Soundness: strongly typed types and terms with the same normal form are convertible *)
(** ** Heads *)
Inductive tg A : nat -> Prop := tgi B n : rd A B -> tagw B n -> tg A n.
Lemma tg_c A n : tag A <> 0 -> tag A = n -> tg A n. Proof. intros H <-; exists A; [constructor; reflexivity|now constructor]. Qed.
Lemma tg_n A : ene A -> tg A 0. Proof. intros (n&R&[W]); exists n; [exact R|now constructor]. Qed.
Lemma tg_eq {A A' n n'} : eqN A A' -> tg A n -> tg A' n' -> n = n'.
Proof.
intros H [B ? R W] [B' ? R' W']; destruct (eqN_red R R' H) as [[v v' N N' e]].
assert (A0 : forall b w m, isNf b w -> tagw b m -> tag (erase w) = m).
{ intros b w m Nw [Hb|Hb]; [apply tag_ne; exact (whne_nf _ _ Hb Nw)|destruct Nw; now apply tag_nf]. }
rewrite <- (A0 _ _ _ N W), <- (A0 _ _ _ N' W'); unfold eqnf in e; now rewrite e.
Qed.
Lemma eqN_prod {F s B F' s' B'} : eqN (tProd F s B) (tProd F' s' B') -> s = s' /\ eqN F F' /\ eqN B B'.
Proof.
intros [[v v' [H Hv] [H' Hv'] e]]; destruct (prod_nf _ _ _ _ H Hv) as (A0&B0&->&K1&K2), (prod_nf _ _ _ _ H' Hv') as (A1&B1&->&K1'&K2').
unfold eqnf in e; cbn in e; injection e; intros e1 e2 e3; split; [exact e2|split; constructor; [now exists A0 A1|now exists B0 B1]].
Qed.
Lemma eqN_sig {F B F' B'} : eqN (tSig F B) (tSig F' B') -> eqN F F' /\ eqN B B'.
Proof.
intros [[v v' [H Hv] [H' Hv'] e]]; destruct (sig_nf _ _ _ H Hv) as (A0&B0&->&K1&K2), (sig_nf _ _ _ H' Hv') as (A1&B1&->&K1'&K2').
unfold eqnf in e; cbn in e; injection e; intros e1 e2; split; constructor; [now exists A0 A1|now exists B0 B1].
Qed.
Lemma id_nf A x y v : [tId A x y ⇶* v] -> dnf v -> ∑ A0 x0 y0, v = tId A0 x0 y0 × isNf A A0 × isNf x x0 × isNf y y0.
Proof.
intros H; remember (tId A x y) as t eqn:e; revert A x y e; induction H as [t|t t' v H _ IH]; intros A x y -> Hv.
- inversion Hv; subst; [|match goal with K : dne _ |- _ => inversion K end]; eexists _, _, _; split; [reflexivity|repeat split; try now apply dnf_isNf]; try reflexivity; assumption.
- inversion H; subst; destruct (IH _ _ _ eq_refl Hv) as (A0&x0&y0&->&N1&N2&N3); eexists _, _, _; (split; [reflexivity|split; [|split]]); try assumption;
    (eapply isNf_dred; [|eassumption]); assumption.
Qed.
Lemma eqN_id {A x y A' x' y'} : eqN (tId A x y) (tId A' x' y') -> eqN A A' /\ eqN x x' /\ eqN y y'.
Proof.
intros [[v v' [H Hv] [H' Hv'] e]]; destruct (id_nf _ _ _ _ H Hv) as (A0&x0&y0&->&K1&K2&K3), (id_nf _ _ _ _ H' Hv') as (A1&x1&y1&->&L1&L2&L3).
unfold eqnf in e; cbn in e; injection e; intros e1 e2 e3; split; [|split]; constructor; [now exists A0 A1|now exists x0 x1|now exists y0 y1].
Qed.
Lemma eqN_nfs {t u} : dnf t -> dnf u -> eqN t u -> eqnf t u. Proof. intros H K [E]; now apply eqNf_dnf. Qed.
Lemma eqN_sort {s s'} : eqN (tSort s) (tSort s') -> s = s'. Proof. intros H; apply eqN_nfs in H; [injection H; auto|constructor|constructor]. Qed.
Lemma eqN_succ {t u} : eqN (tSucc t) (tSucc u) -> eqN t u.
Proof.
intros [[v v' [H Hv] [H' Hv'] e]]; destruct (redalg_succ_adj _ _ H) as [v0 ->], (redalg_succ_adj _ _ H') as [v1 ->]; constructor; exists v0 v1.
- split; [now apply redalg_succ_inv|inversion Hv; [assumption|match goal with K : dne _ |- _ => inversion K end]].
- split; [now apply redalg_succ_inv|inversion Hv'; [assumption|match goal with K : dne _ |- _ => inversion K end]].
- unfold eqnf in *; cbn in e; now injection e.
Qed.

(** ** The theorem *)
Lemma CT_i {l l' Γ s A A'} : WT l Γ s A -> WT l' Γ s A' -> cT Γ s A A' -> eqN A A' -> CT Γ s A A'.
Proof. intros H H' K E; split; [exact K|split; [apply (WT_cv H)|split; [apply (WT_cv H')|exact E]]]. Qed.
Lemma cv_ty {Γ s A A'} : ty Γ s A -> ty Γ s A' -> eqN A A' -> cv Γ A A'.
Proof. intros [H] [K] E; split; [exact (ty_rsc H)|split; [exact (ty_rsc K)|exact E]]. Qed.
Lemma cv_tm {Γ A A' t t'} : tm Γ set A t -> tm Γ set A' t' -> eqN t t' -> cv Γ t t'.
Proof. intros [H] [K] E; split; [exact (tm_rsc H)|split; [exact (tm_rsc K)|exact E]]. Qed.
(* instances of convertible families *)
Lemma eqN_sub1 {l Γ s F F' s' B B' a a'} : ty (Γ ,, F @ s) s' B -> ty (Γ ,, F' @ s) s' B' -> eqN B B' -> (s = set -> cv Γ a a') -> WT l Γ s' B[a..] -> WT l Γ s' B'[a'..] -> eqN B[a..] B'[a'..].
Proof. intros [H] [H'] E Ha K K'; exact (cv_N (cv_subst2 _ _ _ _ _ (ty_rsc H) (ty_rsc H') E Ha (WT_cv K) (WT_cv K'))). Qed.
Lemma WN_inv {Γ T n} : WN Γ T n -> match n with
| tRel n => exists A, inhabited ([ ⊢ Γ ] * in_ctx Γ n A set) /\ CT Γ set A T
| tApp f a s => exists T0 F B, T = B[a..] /\ WN Γ T0 f /\ CT Γ set T0 (tProd F s B) /\ WT true Γ s F /\ WT true (Γ ,, F @ s) set B /\ tm Γ s F a /\ (s = set -> WE Γ F a) /\ WT true Γ set B[a..]
| tFst p => exists T0 B, WN Γ T0 p /\ CT Γ set T0 (tSig T B) /\ WT true Γ set T /\ WT true (Γ ,, T @ set) set B
| tSnd p => exists T0 F B, T = B[(tFst p)..] /\ WN Γ T0 p /\ CT Γ set T0 (tSig F B) /\ WT true Γ set F /\ WT true (Γ ,, F @ set) set B /\ WT true Γ set B[(tFst p)..]
| tNatElim s P a b n => s = set /\ T = P[n..] /\ WT true (Γ ,, tNat @ set) set P /\ WT true Γ set P[tZero..] /\ WE Γ P[tZero..] a /\ WT true Γ set (elimSuccHypTy set P) /\ WE Γ (elimSuccHypTy set P) b /\
    (exists T0, WN Γ T0 n /\ CT Γ set T0 tNat) /\ WT true Γ set P[n..]
| tEmptyElim s P e => T = P[e..] /\ WT true (Γ ,, tEmpty s @ s) set P /\ tm Γ s (tEmpty s) e /\ (s = set -> exists T0, WN Γ T0 e /\ CT Γ set T0 (tEmpty set)) /\ WT true Γ set P[e..]
| tIdElim A x P h y e => T = P[e .: y..] /\ WT true Γ set A /\ WE Γ A x /\ WE Γ A y /\ WT true (Γ ,, A @ set ,, idMotTy A x @ prop) set P /\
    WT true Γ set P[(tRefl A x) .: x..] /\ WE Γ P[(tRefl A x) .: x..] h /\ tm Γ prop (tId A x y) e /\ WT true Γ set P[e .: y..]
| _ => False end.
Proof.
intros H; destruct H.
- eauto.
- eexists _, _, _; repeat (split; [first [reflexivity|eassumption|now apply WE_tm|now intros _]|]); assumption.
- eexists _, _, _; repeat (split; [first [reflexivity|eassumption|discriminate]|]); assumption.
- eexists _, _; repeat (split; [eassumption|]); assumption.
- eexists _, _, _; repeat (split; [first [reflexivity|eassumption]|]); assumption.
- repeat (split; [first [reflexivity|eassumption|eexists; split; eassumption]|]); assumption.
- repeat (split; [first [reflexivity|eassumption|intros _; eexists; split; eassumption|exact (tm_conv (WN_tm ltac:(eassumption)) (proj1 ltac:(eassumption)))]|]); assumption.
- repeat (split; [first [reflexivity|eassumption|discriminate]|]); assumption.
- repeat (split; [first [reflexivity|eassumption]|]); assumption.
Qed.
Lemma JC_prod {l Γ sA A A' sB B B'} : JC (dom l sB) Γ sA A A' -> JC l (Γ ,, A @ sA) sB B B' -> JC l Γ sB (tProd A sA B) (tProd A' sA B').
Proof. destruct l, sB; cbn; [exact cT_prod|exact cT_prod|exact cE_prodU|exact cE_prodP]. Qed.
Lemma JC_sig {l Γ A A' B B'} : JC l Γ set A A' -> JC l (Γ ,, A @ set) set B B' -> JC l Γ set (tSig A B) (tSig A' B').
Proof. destruct l; [exact cT_sig|exact cE_sig]. Qed.
Lemma JC_i {l Γ s A B} : cE Γ set (tSort s) A B -> JC l Γ s A B. Proof. destruct l; [exact cE_univ|exact (fun H => H)]. Qed.
Ltac tgo := first [match goal with H : tg ?A _ |- tg ?A _ => exact H end|apply tg_n; assumption|apply tg_n; eapply WN_ne; eassumption|apply tg_c; [discriminate|reflexivity]].
Ltac clash E := exfalso; let K := fresh in unshelve epose proof (K := tg_eq E _ _); [| |tgo|tgo|discriminate K].
Lemma WTh_tg {l Γ s A} : WTh l Γ s A -> tg A (tag A) \/ tg A 0.
Proof. intros H; destruct H; try (left; apply tg_c; [discriminate|reflexivity]); right; tgo. Qed.
Lemma var0_cv {Γ F s} : s = set -> cv (Γ ,, F @ s) (tRel 0) (tRel 0). Proof. intros ->; apply cv_dnf; [reflexivity|do 2 constructor]. Qed.
Lemma CTN {Γ A S S'} : CT Γ set A S -> CT Γ set A S' -> CT Γ set S S'. Proof. intros H K; exact (CT_trans (CT_sym H) K). Qed.
Lemma pos_tg {A} : pos A -> tg A 4 \/ tg A 0. Proof. intros [->|H]; [left|right]; tgo. Qed.
(* the shapes of a type *)
Ltac shp H1 H2 := let E := fresh "ES" in pose proof (CTN H1 H2) as E; let N := fresh "EN" in pose proof (cv_N (proj2 E)) as N;
  repeat match goal with P : pos _ |- _ => apply pos_tg in P; destruct P end; try clash N.
(* the values of natural numbers *)
Lemma ene_erase {n v} : ene n -> isNf n v -> erase v <> tZero /\ forall m, erase v <> tSucc m.
Proof.
intros (g&[R]&[W]) H; pose proof (whne_nf _ _ W (isNf_red _ _ _ R H)) as D; destruct D; cbn; try (destruct s; cbn); split; discriminate.
Qed.
Lemma eqN_z {n} : ene n -> ~ eqN tZero n.
Proof. intros H [[v w Hv Hw e]]; destruct (ene_erase H Hw) as [K _]; apply K; rewrite <- (isNf_dnf_det _ _ dnf_tZero Hv) in e; now symmetry. Qed.
Lemma eqN_s {m n} : ene n -> ~ eqN (tSucc m) n.
Proof. intros H [[v w [Hv _] Hw e]]; destruct (ene_erase H Hw) as [_ K]; destruct (redalg_succ_adj _ _ Hv) as [v0 ->]; apply (K (erase v0)); now symmetry. Qed.
Lemma eqN_zs {m} : ~ eqN tZero (tSucc m).
Proof. intros [[v w Hv [Hw _] e]]; destruct (redalg_succ_adj _ _ Hw) as [v0 ->]; rewrite <- (isNf_dnf_det _ _ dnf_tZero Hv) in e; discriminate e. Qed.
(* eliminations, where the second one is typed on its own *)
Lemma cE_app2 {Γ s F B F' B' f f' a a'} : ty Γ s F -> ty (Γ ,, F @ s) set B -> ty Γ s F' -> ty (Γ ,, F' @ s) set B' -> cT Γ set (tProd F s B) (tProd F' s B') -> cT Γ s F F' ->
  cE Γ set (tProd F s B) f f' -> cE Γ s F a a' -> cT Γ set B[a..] B'[a'..] -> cE Γ set B[a..] (tApp f a s) (tApp f' a' s).
Proof.
intros [H1] [H2] [H1'] [H2'] [(_&HP)] [(_&HF)] [((K1&K2)&K3)] [((L1&L2)&L3)] [(_&E)].
exact (inhabits (pr (pr (tmApp _ _ _ _ _ _ _ H1 H2 K1 L1) (tmConv _ _ _ _ _ (tmApp _ _ _ _ _ _ _ H1' H2' (tmConv _ _ _ _ _ K2 HP) (tmConv _ _ _ _ _ L2 HF)) (ceSym _ _ _ _ E))) (cqApp _ _ _ _ _ _ _ _ _ H1 H2 K3 L3))).
Qed.
Lemma cE_snd2 {Γ F B F' B' p p'} : ty Γ set F -> ty (Γ ,, F @ set) set B -> ty Γ set F' -> ty (Γ ,, F' @ set) set B' -> cT Γ set (tSig F B) (tSig F' B') ->
  cE Γ set (tSig F B) p p' -> cT Γ set B[(tFst p)..] B'[(tFst p')..] -> cE Γ set B[(tFst p)..] (tSnd p) (tSnd p').
Proof.
intros [H1] [H2] [H1'] [H2'] [(_&HP)] [((K1&K2)&K3)] [(_&E)].
exact (inhabits (pr (pr (tmSnd _ _ _ _ H1 H2 K1) (tmConv _ _ _ _ _ (tmSnd _ _ _ _ H1' H2' (tmConv _ _ _ _ _ K2 HP)) (ceSym _ _ _ _ E))) (cqSnd _ _ _ _ _ H1 H2 K3))).
Qed.
Lemma WE_ty_cE {Γ A t A' t'} : CT Γ set A A' -> WE Γ A' t' -> (forall u, WE Γ A u -> eqN t u -> cE Γ set A t u) -> eqN t t' -> cE Γ set A t t'.
Proof. intros H W IH E; exact (IH _ (WE_conv W (CT_sym H)) E). Qed.
Ltac neu H' E Hs := let I := fresh "I" in pose proof (nsh_inv _ _ (proj2 (WN_ne Hs)) (proj2 (WN_ne H')) E) as I; apply WN_inv in H';
  match type of E with eqN _ ?n => destruct n; cbn in I; try contradiction end.
Theorem soundness : (forall l Γ s A, WT l Γ s A -> forall A', WT l Γ s A' -> eqN A A' -> JC l Γ s A A') /\
  (forall l Γ s A, WTh l Γ s A -> forall A', WTh l Γ s A' -> eqN A A' -> JC l Γ s A A') /\
  (forall Γ A t, WE Γ A t -> forall t', WE Γ A t' -> eqN t t' -> cE Γ set A t t') /\ (forall Γ t, WNt Γ t -> forall t', WNt Γ t' -> eqN t t' -> cE Γ set tNat t t') /\
  (forall Γ T n, WN Γ T n -> forall T' n', WN Γ T' n' -> eqN n n' -> CT Γ set T T' /\ cE Γ set T n n').
Proof.
apply (W_r (fun l Γ s A => forall A', WT l Γ s A' -> eqN A A' -> JC l Γ s A A') (fun l Γ s A => forall A', WTh l Γ s A' -> eqN A A' -> JC l Γ s A A')
  (fun Γ A t => forall t', WE Γ A t' -> eqN t t' -> cE Γ set A t t') (fun Γ t => forall t', WNt Γ t' -> eqN t t' -> cE Γ set tNat t t')
  (fun Γ T n => forall T' n', WN Γ T' n' -> eqN n n' -> CT Γ set T T' /\ cE Γ set T n n')).
- intros l Γ s A A1 H R _ IH A' H' E; inversion H' as [? ? ? ? A1' K R' W']; subst.
  exact (JC_trans H (JC_trans (IH _ W' (eqN_red R R' E)) (JC_sym K))).
- intros l Γ s H A' H' E; inversion H'; subst; try clash E; apply eqN_sort in E; subst; assumption.
- intros l Γ H A' H' E; inversion H'; subst; try clash E; assumption.
- intros l Γ s H A' H' E; inversion H'; subst; try clash E; assumption.
- intros l Γ sA A sB B WA IA WB IB A' H' E; inversion H' as [| | |? ? sA' F' ? B' WA' WB'| | |]; subst; try clash E.
  destruct (eqN_prod E) as (<-&E1&E2); pose proof (IA _ WA' E1) as J; pose proof (CT_i WA WA' (JC_cT J) E1) as C.
  exact (JC_prod J (IB _ (WT_ctx C WB') E2)).
- intros l Γ A B WA IA WB IB A' H' E; inversion H' as [| | | |? ? F' B' WA' WB'| |]; subst; try clash E.
  destruct (eqN_sig E) as (E1&E2); pose proof (IA _ WA' E1) as J; pose proof (CT_i WA WA' (JC_cT J) E1) as C.
  exact (JC_sig J (IB _ (WT_ctx C WB') E2)).
- intros l Γ A x y WA IA Wx Ix Wy Iy A' H' E; inversion H' as [| | | | |? ? F' x' y' WA' Wx' Wy'|]; subst; try clash E.
  destruct (eqN_id E) as (E1&E2&E3); pose proof (IA _ WA' E1) as J; pose proof (CT_i WA WA' J E1) as C.
  exact (JC_i (cE_id J (Ix _ (WE_conv Wx' (CT_sym C)) E2) (Iy _ (WE_conv Wy' (CT_sym C)) E3))).
- intros l Γ s T n Wn IH H A' H' E; inversion H' as [| | | | | |? ? ? T' n' Wn' HT']; subst; try clash E.
  destruct (IH _ _ Wn' E) as [_ K]; exact (JC_i (cE_conv K (proj1 H))).
(* terms *)
- intros Γ A s t H W IH t' H' E; destruct H' as [? ? s' t' H2 W'|? ? t' H2 W'|? ? P' t' n' T' H2 HP' K R' W' HT'|? ? F' s' B' f' H2 WF' WB' Hf' W'|? ? F' B' p' a' H2 WF' WB' Hp' W1' Ha' Na' WI' W2']; shp H H2.
  apply eqN_sort in EN; subst s'; exact (cE_conv (IH _ W' E) (cT_sym (proj1 H))).
- intros Γ A t H W IH t' H' E; destruct H' as [? ? s' t' H2 W'|? ? t' H2 W'|? ? P' t' n' T' H2 HP' K R' W' HT'|? ? F' s' B' f' H2 WF' WB' Hf' W'|? ? F' B' p' a' H2 WF' WB' Hp' W1' Ha' Na' WI' W2']; shp H H2.
  exact (cE_conv (IH _ W' E) (cT_sym (proj1 H))).
- intros Γ A P t n T H HP K R W IH HT t' H' E; destruct H' as [? ? s' t' H2 W'|? ? t' H2 W'|? ? P' t' n' T' H2 HP' K' R' W' HT'|? ? F' s' B' f' H2 WF' WB' Hf' W'|? ? F' B' p' a' H2 WF' WB' Hp' W1' Ha' Na' WI' W2'].
  3:{ destruct (IH _ _ W' (eqN_red R R' E)) as [_ L]; pose proof (cT_sym (proj1 H)) as HA.
      exact (cE_trans (cE_conv K HA) (cE_trans (cE_conv (cE_conv L (proj1 HT)) HA) (cE_sym (cE_conv K' (cT_sym (proj1 H2)))))). }
  all: shp H H2.
- intros Γ A F s B f H WF IF WB IB Hf W IH t' H' E; destruct H' as [? ? s' t' H2 W'|? ? t' H2 W'|? ? P' t' n' T' H2 HP' K R' W' HT'|? ? F' s' B' f' H2 WF' WB' Hf' W'|? ? F' B' p' a' H2 WF' WB' Hp' W1' Ha' Na' WI' W2']; shp H H2.
  destruct (eqN_prod EN) as (<-&E1&E2); pose proof (CT_i WF WF' (IF _ WF' E1) E1) as C; pose proof (WT_ctx C WB') as WB2; pose proof (CT_i WB WB2 (IB _ WB2 E2) E2) as C'.
  pose proof (WE_conv (WE_ctx C W') (CT_sym C')) as W2.
  refine (cE_conv (cE_eta (WT_ty WF) (WT_ty WB) Hf (tm_conv Hf' (cT_sym (proj1 ES))) (IH _ W2 _)) (cT_sym (proj1 H))).
  exact (cv_N (cv_app2 _ _ _ _ _ (cv_sh (cv_tm Hf Hf' E)) var0_cv (WE_cv W) (WE_cv W2))).
- intros Γ A F B p a H WF IF WB IB Hp W1 I1 Ha Na WI II W2 I2 t' H' E; destruct H' as [? ? s' t' H2 W'|? ? t' H2 W'|? ? P' t' n' T' H2 HP' K R' W' HT'|? ? F' s' B' f' H2 WF' WB' Hf' W'|? ? F' B' p' a' H2 WF' WB' Hp' W1' Ha' Na' WI' W2']; shp H H2.
  destruct (eqN_sig EN) as (E1&E2); pose proof (CT_i WF WF' (IF _ WF' E1) E1) as C; pose proof (WT_ctx C WB') as WB2.
  pose proof (cv_tm Hp Hp' E) as Ep; pose proof (cv_fst2 _ _ Ep (WE_cv W1) (WE_cv W1')) as Ef; pose proof (cv_snd2 _ _ Ep (WE_cv W2) (WE_cv W2')) as Es.
  pose proof (cv_tm (cE_r Ha) (cE_r Ha') (eqN_trans (eqN_sym Na) (eqN_trans (cv_N Ef) Na'))) as Ka.
  pose proof (eqN_sub1 (WT_ty WB) (WT_ty WB') E2 (fun _ => Ka) WI WI') as Ei; pose proof (CT_i WI WI' (II _ WI' Ei) Ei) as Ci.
  refine (cE_conv (cE_etaS (WT_ty WF) (WT_ty WB) Hp (tm_conv Hp' (cT_sym (proj1 ES))) (I1 _ (WE_conv W1' (CT_sym C)) (cv_N Ef)) (cE_conv (I2 _ (WE_conv W2' (CT_sym Ci)) (cv_N Es)) (cT_sym (cT_sub (WT_ty WB) Ha)))) (cT_sym (proj1 H))).
(* numerals *)
- intros Γ t H R t' H' E; destruct H' as [? t' H2 R'|? t' m' H2 R' W'|? t' n' T' H2 R' W' HT']; pose proof (eqN_red R R' E) as E'.
  + exact (cE_trans H (cE_sym H2)).
  + destruct (eqN_zs E').
  + destruct (eqN_z (proj1 (WN_ne W')) E').
- intros Γ t m H R W IH t' H' E; destruct H' as [? t' H2 R'|? t' m' H2 R' W'|? t' n' T' H2 R' W' HT']; pose proof (eqN_red R R' E) as E'.
  + destruct (eqN_zs (eqN_sym E')).
  + exact (cE_trans H (cE_trans (cE_succ (IH _ W' (eqN_succ E'))) (cE_sym H2))).
  + destruct (eqN_s (proj1 (WN_ne W')) E').
- intros Γ t n T H R W IH HT t' H' E; destruct H' as [? t' H2 R'|? t' m' H2 R' W'|? t' n' T' H2 R' W' HT']; pose proof (eqN_red R R' E) as E'.
  + destruct (eqN_z (proj1 (WN_ne W)) (eqN_sym E')).
  + destruct (eqN_s (proj1 (WN_ne W)) (eqN_sym E')).
  + exact (cE_trans H (cE_trans (cE_conv (proj2 (IH _ _ W' E')) (proj1 HT)) (cE_sym H2))).
(* neutral terms *)
- intros Γ n A T Hn H T' n' H' E; pose proof (wVar _ _ _ _ Hn H) as Hs; neu H' E Hs; subst; destruct H' as (A'&[[_ K']]&H2), Hn as [[_ K]].
  destruct (in_ctx_inj _ _ _ _ _ _ K K') as [e _]; subst A'; exact (conj (CTN H H2) (cE_refl (WN_tm Hs))).
- intros Γ T f F B a Wf If HT WF IF WB IB Wa Ia WI II T' n' H' E; pose proof (wApp _ _ _ _ _ _ Wf HT WF WB Wa WI) as Hs; neu H' E Hs.
  destruct I as (<-&Ef&Ea), H' as (T1&F'&B'&->&Wf'&HT'&WF'&WB'&_&Wa'&WI'); specialize (Ea eq_refl); specialize (Wa' eq_refl); destruct (If _ _ Wf' Ef) as [CT1 Kf].
  pose proof (CT_trans (CT_sym HT) (CT_trans CT1 HT')) as CP; destruct (eqN_prod (cv_N (proj2 CP))) as (_&E1&E2).
  pose proof (CT_i WF WF' (IF _ WF' E1) E1) as C; pose proof (Ia _ (WE_conv Wa' (CT_sym C)) Ea) as Ka.
  pose proof (eqN_sub1 (WT_ty WB) (WT_ty WB') E2 (fun _ => cv_tm (WE_tm Wa) (WE_tm Wa') Ea) WI WI') as Ei; pose proof (CT_i WI WI' (II _ WI' Ei) Ei) as Ci.
  split; [exact Ci|exact (cE_app2 (WT_ty WF) (WT_ty WB) (WT_ty WF') (WT_ty WB') (proj1 CP) (proj1 C) (cE_conv Kf (proj1 HT)) Ka (proj1 Ci))].
- intros Γ T f F B a Wf If HT WF IF WB IB Ha WI II T' n' H' E; pose proof (wAppP _ _ _ _ _ _ Wf HT WF WB Ha WI) as Hs; neu H' E Hs.
  destruct I as (<-&Ef&_), H' as (T1&F'&B'&->&Wf'&HT'&WF'&WB'&Ha'&_&WI'); destruct (If _ _ Wf' Ef) as [CT1 Kf].
  pose proof (CT_trans (CT_sym HT) (CT_trans CT1 HT')) as CP; destruct (eqN_prod (cv_N (proj2 CP))) as (_&E1&E2).
  pose proof (CT_i WF WF' (IF _ WF' E1) E1) as C; pose proof (cE_irr Ha (tm_conv Ha' (cT_sym (proj1 C)))) as Ka.
  pose proof (eqN_sub1 (a := a) (a' := n'2) (WT_ty WB) (WT_ty WB') E2 ltac:(discriminate) WI WI') as Ei; pose proof (CT_i WI WI' (II _ WI' Ei) Ei) as Ci.
  split; [exact Ci|exact (cE_app2 (WT_ty WF) (WT_ty WB) (WT_ty WF') (WT_ty WB') (proj1 CP) (proj1 C) (cE_conv Kf (proj1 HT)) Ka (proj1 Ci))].
- intros Γ T p F B Wp Ip HT WF IF WB IB T' n' H' E; pose proof (wFst _ _ _ _ _ Wp HT WF WB) as Hs; neu H' E Hs.
  destruct H' as (T1&B'&Wp'&HT'&WF'&WB'), (Ip _ _ Wp' I) as [CT1 Kp].
  pose proof (CT_trans (CT_sym HT) (CT_trans CT1 HT')) as CP; destruct (eqN_sig (cv_N (proj2 CP))) as (E1&E2).
  split; [exact (CT_i WF WF' (IF _ WF' E1) E1)|exact (cE_fst (WT_ty WF) (WT_ty WB) (cE_conv Kp (proj1 HT)))].
- intros Γ T p F B Wp Ip HT WF IF WB IB WI II T' n' H' E; pose proof (wSnd _ _ _ _ _ Wp HT WF WB WI) as Hs; neu H' E Hs.
  destruct H' as (T1&F'&B'&->&Wp'&HT'&WF'&WB'&WI'), (Ip _ _ Wp' I) as [CT1 Kp].
  pose proof (CT_trans (CT_sym HT) (CT_trans CT1 HT')) as CP; destruct (eqN_sig (cv_N (proj2 CP))) as (E1&E2).
  pose proof (cv_fst2 _ _ (cv_tm (WN_tm Wp) (WN_tm Wp') I) (WN_cv (wFst _ _ _ _ _ Wp HT WF WB)) (WN_cv (wFst _ _ _ _ _ Wp' HT' WF' WB'))) as Ef.
  pose proof (eqN_sub1 (WT_ty WB) (WT_ty WB') E2 (fun _ => Ef) WI WI') as Ei; pose proof (CT_i WI WI' (II _ WI' Ei) Ei) as Ci.
  split; [exact Ci|exact (cE_snd2 (WT_ty WF) (WT_ty WB) (WT_ty WF') (WT_ty WB') (proj1 CP) (cE_conv Kp (proj1 HT)) (proj1 Ci))].
- intros Γ T P a b n WP IP W0 I0 Wa Ia WS IS Wb Ib Wn In HT WI II T' n' H' E; pose proof (wNat _ _ _ _ _ _ WP W0 Wa WS Wb Wn HT WI) as Hs; neu H' E Hs.
  destruct I as (<-&EP&Ea&Eb&En), H' as (_&->&WP'&W0'&Wa'&WS'&Wb'&(T1&Wn'&HT')&WI').
  destruct (In _ _ Wn' En) as [_ Kn]; apply (fun K => cE_conv K (proj1 HT)) in Kn; pose proof (IP _ WP' EP) as KP.
  assert (Z : cv Γ tZero tZero) by (apply cv_dnf; [exact I|constructor]).
  pose proof (eqN_sub1 (WT_ty WP) (WT_ty WP') EP (fun _ => Z) W0 W0') as E0; pose proof (CT_i W0 W0' (I0 _ W0' E0) E0) as C0.
  destruct (WT_ty WP) as [TP], (WT_ty WP') as [TP']; pose proof (cv_N (cv_succ (ty_rsc TP) (ty_rsc TP') EP (WT_cv WS) (WT_cv WS'))) as ES; pose proof (CT_i WS WS' (IS _ WS' ES) ES) as CS.
  pose proof (eqN_sub1 (WT_ty WP) (WT_ty WP') EP (fun _ => cv_tm (WN_tm Wn) (WN_tm Wn') En) WI WI') as Ei; pose proof (CT_i WI WI' (II _ WI' Ei) Ei) as Ci.
  split; [exact Ci|exact (cE_nat KP (proj1 C0) (proj1 CS) (WE_ty_cE C0 Wa' Ia Ea) (WE_ty_cE CS Wb' Ib Eb) Kn (proj1 Ci))].
- intros Γ T P e WP IP Wn In HT WI II T' n' H' E; pose proof (wEmp _ _ _ _ WP Wn HT WI) as Hs; neu H' E Hs.
  destruct I as (<-&EP&En), H' as (->&WP'&_&Wn'&WI'); destruct (Wn' eq_refl) as (T1&Wn1&HT'); specialize (En eq_refl).
  destruct (In _ _ Wn1 En) as [_ Kn]; apply (fun K => cE_conv K (proj1 HT)) in Kn; pose proof (IP _ WP' EP) as KP.
  pose proof (eqN_sub1 (WT_ty WP) (WT_ty WP') EP (fun _ => cv_tm (WN_tm Wn) (WN_tm Wn1) En) WI WI') as Ei; pose proof (CT_i WI WI' (II _ WI' Ei) Ei) as Ci.
  split; [exact Ci|exact (cE_emp KP Kn (proj1 Ci))].
- intros Γ P e WP IP He WI II T' n' H' E; pose proof (wEmpP _ _ _ WP He WI) as Hs; neu H' E Hs.
  destruct I as (<-&EP&_), H' as (->&WP'&He'&_&WI'); pose proof (IP _ WP' EP) as KP.
  pose proof (eqN_sub1 (a := e) (a' := n'2) (WT_ty WP) (WT_ty WP') EP ltac:(discriminate) WI WI') as Ei; pose proof (CT_i WI WI' (II _ WI' Ei) Ei) as Ci.
  split; [exact Ci|exact (cE_emp KP (cE_irr He He') (proj1 Ci))].
- intros Γ A x P h y e WA IA Wx Ix Wy Iy HN WP IP W0 I0 Wh Ih He WI II T' n' H' E; pose proof (wId _ _ _ _ _ _ _ WA Wx Wy HN WP W0 Wh He WI) as Hs; neu H' E Hs.
  destruct I as (EA&Ex&EP&Eh&Ey), H' as (->&WA'&Wx'&Wy'&WP'&W0'&Wh'&He'&WI').
  pose proof (CT_i WA WA' (IA _ WA' EA) EA) as CA; pose proof (WE_ty_cE CA Wx' Ix Ex) as Kx; pose proof (WE_ty_cE CA Wy' Iy Ey) as Ky.
  pose proof (IP _ (WT_idMot CA Kx WP') EP) as KP; destruct (WT_ty WP) as [TP], (WT_ty WP') as [TP'].
  pose proof (cv_N (cv_two (ty_rsc TP) (ty_rsc TP') EP (cv_tm (WE_tm Wx) (WE_tm Wx') Ex) (WT_cv W0) (WT_cv W0'))) as E0; pose proof (CT_i W0 W0' (I0 _ W0' E0) E0) as C0.
  pose proof (cv_N (cv_two (ty_rsc TP) (ty_rsc TP') EP (cv_tm (WE_tm Wy) (WE_tm Wy') Ey) (WT_cv WI) (WT_cv WI'))) as Ei; pose proof (CT_i WI WI' (II _ WI' Ei) Ei) as Ci.
  split; [exact Ci|exact (cE_idElim (proj1 CA) Kx KP (WT_ty WP') (proj1 C0) (WE_ty_cE C0 Wh' Ih Eh) Ky He He' (proj1 Ci))].
Qed.

(** * Consequences *)
Theorem sound_ty {Γ s A B} : WT true Γ s A -> WT true Γ s B -> eqN A B -> cT Γ s A B. Proof. intros H; exact (proj1 soundness _ _ _ _ H _). Qed.
Theorem sound_tm {Γ A t u} : WE Γ A t -> WE Γ A u -> eqN t u -> cE Γ set A t u. Proof. intros H; exact (proj1 (proj2 (proj2 soundness)) _ _ _ H _). Qed.
Theorem sound_ne {Γ T T' n n'} : WN Γ T n -> WN Γ T' n' -> eqN n n' -> CT Γ set T T' /\ cE Γ set T n n'. Proof. intros H; exact (proj2 (proj2 (proj2 (proj2 soundness))) _ _ _ H _ _). Qed.

(** ** Closure under expansion *)
Lemma rd_trans {t u v} : rd t u -> rd u v -> rd t v. Proof. intros [H] [K]; constructor; now etransitivity. Qed.
Lemma WT_exp {l Γ s A A'} : JC l Γ s A A' -> rd A A' -> WT l Γ s A' -> WT l Γ s A.
Proof. intros H R W; inversion W; subst; eapply WTi; [eapply JC_trans; eassumption|eapply rd_trans; eassumption|assumption]. Qed.
Lemma WNt_exp {Γ t u} : cE Γ set tNat t u -> rd t u -> WNt Γ u -> WNt Γ t.
Proof.
intros H R W; destruct W as [Γ u K R'|Γ u m K R' W|Γ u n T K R' W HT].
- exact (nZ _ _ (cE_trans H K) (rd_trans R R')).
- exact (nS _ _ _ (cE_trans H K) (rd_trans R R') W).
- exact (nN _ _ _ _ (cE_trans H K) (rd_trans R R') W HT).
Qed.
Lemma eta_app {Γ F s B f g} : ty Γ s F -> ty (Γ ,, F @ s) set B -> cE Γ set (tProd F s B) f g ->
  cE (Γ ,, F @ s) set B (tApp (rn shift f) (tRel 0) s) (tApp (rn shift g) (tRel 0) s).
Proof.
intros HF HB H; pose proof HF as [KF]; destruct HB as [KB]; pose proof (sh_T KF KF) as KF'.
assert (e : B = (rn (up1 shift) B)[(tRel 0)..]) by (rewrite renSubst_term; symmetry; etransitivity; [|apply instId'_term]; apply ext_term; now intros [|n]).
rewrite e at 1; refine (cE_app (A := rn shift F) (inhabits KF') _ (cE_sh HF H) (cE_refl (inhabits (tmVar _ _ _ _ (ext_C KF) (in_here _ _ _)))) _).
- constructor; refine (Datatypes.snd (Datatypes.fst (Datatypes.snd weakening) _ _ _ KB) _ _ (ext_C KF') (Rn_up _ _ _ _ _ (Rn_shift _ _ _))).
- match type of e with _ = ?x => change (cT (Γ ,, F @ s) set x x) end; rewrite <- e; exact (cT_refl (inhabits KB)).
Qed.
Lemma WE_exp {Γ A u} : WE Γ A u -> forall t, cE Γ set A t u -> rd t u -> WE Γ A t.
Proof.
intros W; induction W as [Γ A s u H W|Γ A u H W|Γ A P u n T H HP K R W HT|Γ A F s B u H WF WB Hu W IH|Γ A F B u a H WF WB Hu W1 I1 Ha Na WI W2 I2]; intros t E R'.
- exact (eU _ _ _ _ H (WT_exp (l := false) (cE_conv E (proj1 H)) R' W)).
- exact (eNat _ _ _ H (WNt_exp (cE_conv E (proj1 H)) R' W)).
- exact (eNe _ _ _ _ _ _ H HP (cE_trans (cE_conv E (proj1 H)) K) (rd_trans R' R) W HT).
- pose proof (cE_conv E (proj1 H)) as E'; refine (eProd _ _ _ _ _ _ H WF WB (cE_l E') (IH _ (eta_app (WT_ty WF) (WT_ty WB) E') _)).
  destruct (rd_rn shift_inj R') as [R1]; constructor; now apply redalg_app.
- pose proof (cE_conv E (proj1 H)) as E'; pose proof (cE_fst (WT_ty WF) (WT_ty WB) E') as Ef; destruct R' as [R'].
  assert (Rf : rd (tFst t) (tFst u)) by (constructor; now apply redalg_fst); pose proof (cT_sub (WT_ty WB) Ef) as K1; pose proof (cT_sub (WT_ty WB) Ha) as K2.
  refine (eSig _ _ _ _ _ a H WF WB (cE_l E') (I1 _ Ef Rf) (cE_trans Ef Ha) (eqN_exp Rf (inhabits redIdAlg) Na) WI (I2 _ _ _)); [|constructor; now apply redalg_snd].
  exact (cE_conv (cE_snd (WT_ty WF) (WT_ty WB) E' K1) (cT_trans K1 K2)).
Qed.

(** ** The conversions of the generic interface *)
Definition Tcv Γ s A B : Prop := WT true Γ s A /\ WT true Γ s B /\ eqN A B.
Definition tcv Γ A t u : Prop := WE Γ A t /\ WE Γ A u /\ eqN t u.
Lemma Tcv_cT {Γ s A B} : Tcv Γ s A B -> cT Γ s A B. Proof. intros (H&K&E); now apply sound_ty. Qed.
Lemma tcv_cE {Γ A t u} : tcv Γ A t u -> cE Γ set A t u. Proof. intros (H&K&E); now apply sound_tm. Qed.
Lemma Tcv_CT {Γ s A B} : Tcv Γ s A B -> CT Γ s A B. Proof. intros H; pose proof (Tcv_cT H) as C; destruct H as (H&K&E); exact (CT_i H K C E). Qed.
Lemma Tcv_sym {Γ s A B} : Tcv Γ s A B -> Tcv Γ s B A. Proof. intros (H&K&E); exact (conj K (conj H (eqN_sym E))). Qed.
Lemma Tcv_trans {Γ s A B C} : Tcv Γ s A B -> Tcv Γ s B C -> Tcv Γ s A C. Proof. intros (H&K&E) (H'&K'&E'); exact (conj H (conj K' (eqN_trans E E'))). Qed.
Lemma tcv_sym {Γ A t u} : tcv Γ A t u -> tcv Γ A u t. Proof. intros (H&K&E); exact (conj K (conj H (eqN_sym E))). Qed.
Lemma tcv_trans {Γ A t u v} : tcv Γ A t u -> tcv Γ A u v -> tcv Γ A t v. Proof. intros (H&K&E) (H'&K'&E'); exact (conj H (conj K' (eqN_trans E E'))). Qed.
Lemma tcv_conv {Γ A B t u} : tcv Γ A t u -> Tcv Γ set A B -> tcv Γ B t u.
Proof. intros (H&K&E) C; apply Tcv_CT in C; exact (conj (WE_conv H C) (conj (WE_conv K C) E)). Qed.
Lemma tcv_exp {Γ A t t' u u'} : cE Γ set A t t' -> rd t t' -> cE Γ set A u u' -> rd u u' -> tcv Γ A t' u' -> tcv Γ A t u.
Proof. intros H R H' R' (K&K'&E); exact (conj (WE_exp K _ H R) (conj (WE_exp K' _ H' R') (eqN_exp R R' E))). Qed.
(* completeness: what the eliminator of equality requires *)
Lemma tcv_cpl {Γ A t t' u u'} : tcv Γ A t t' -> tcv Γ A u u' -> eqN t u -> tcv Γ A t u. Proof. intros (H&_) (K&_) E; exact (conj H (conj K E)). Qed.

(** ** Injectivity of type formers, and the computation rule of the eliminator of equality *)
Lemma rd_wh {A B} : whnf A -> rd A B -> A = B. Proof. intros H [R]; exact (red_whnf _ _ R H). Qed.
Lemma WT_prod {l Γ s F s' B} : WT l Γ s (tProd F s' B) -> WT (dom l s) Γ s' F /\ WT l (Γ ,, F @ s') s B.
Proof.
intros H; inversion H as [? ? ? ? A' _ R W]; subst; apply (rd_wh whnf_tProd) in R; subst A'; inversion W; subst; [now split|].
match goal with K : WN _ _ _ |- _ => destruct (WN_inv K) end.
Qed.
Lemma WT_sig {l Γ F B} : WT l Γ set (tSig F B) -> WT l Γ set F /\ WT l (Γ ,, F @ set) set B.
Proof.
intros H; inversion H as [? ? ? ? A' _ R W]; subst; apply (rd_wh whnf_tSig) in R; subst A'; inversion W; subst; [now split|].
match goal with K : WN _ _ _ |- _ => destruct (WN_inv K) end.
Qed.
Theorem prod_inj {Γ s F sF B F' sF' B'} : Tcv Γ s (tProd F sF B) (tProd F' sF' B') -> sF = sF' /\ cT Γ sF F F' /\ cT (Γ ,, F @ sF) s B B'.
Proof.
intros (H&K&E); destruct (WT_prod H) as [H1 H2], (WT_prod K) as [K1 K2], (eqN_prod E) as (<-&E1&E2); split; [reflexivity|].
assert (e : dom true s = true) by (destruct s; reflexivity); rewrite e in *; pose proof (sound_ty H1 K1 E1) as C; split; [exact C|].
exact (sound_ty H2 (WT_ctx (CT_i H1 K1 C E1) K2) E2).
Qed.
Theorem sig_inj {Γ F B F' B'} : Tcv Γ set (tSig F B) (tSig F' B') -> cT Γ set F F' /\ cT (Γ ,, F @ set) set B B'.
Proof.
intros (H&K&E); destruct (WT_sig H) as [H1 H2], (WT_sig K) as [K1 K2], (eqN_sig E) as (E1&E2); pose proof (sound_ty H1 K1 E1) as C; split; [exact C|].
exact (sound_ty H2 (WT_ctx (CT_i H1 K1 C E1) K2) E2).
Qed.
Theorem idElim_red {Γ s A x P h y e} : ty Γ set A -> WE Γ A x -> WE Γ A y -> eqN x y -> ty (Γ ,, A @ set ,, idMotTy A x @ prop) s P -> tm Γ s P[(tRefl A x) .: x..] h ->
  tm Γ prop (tId A x y) e -> inhabited ([ Γ ⊢ tIdElim A x P h y e ≡ h : P[e .: y..] @ s ]).
Proof.
intros [HA] Hx Hy E [HP] [Hh] [He]; destruct (sound_tm Hx Hy E) as [((Kx&Ky)&K)]; constructor; now apply cqIdBeta.
Qed.
Print Assumptions soundness. Print Assumptions prod_inj. Print Assumptions idElim_red. Print Assumptions WE_exp.
