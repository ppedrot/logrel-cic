(* Syntactic properties of declarative typing which do not need a model: renaming, conversion of contexts,
   relevant scoping, and rules for conversions together with the typing of both sides. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Import Typing.

(** * Renamings *)
Notation rn := ren_term. Notation up1 ρ := (upRen_term_term ρ). Notation up2 ρ := (up1 (up1 ρ)).
Ltac nr := repeat change (@ren1 _ _ _ Ren_term) with ren_term in *; repeat change (@subst1 _ _ _ Subst_term) with subst_term in *.
Lemma rn_shf ρ t : rn (up1 ρ) (rn shift t) = rn shift (rn ρ t).
Proof. rewrite !renRen_term; now apply extRen_term. Qed.
Lemma rn_one ρ t a : rn ρ (subst_term (a..) t) = subst_term ((rn ρ a)..) (rn (up1 ρ) t).
Proof. rewrite substRen_term, renSubst_term; apply ext_term; now intros [|n]. Qed.
Lemma rn_two ρ t a b : rn ρ (subst_term (a .: b..) t) = subst_term (rn ρ a .: (rn ρ b)..) (rn (up2 ρ) t).
Proof. rewrite substRen_term, renSubst_term; apply ext_term; now intros [|[|n]]. Qed.
Lemma rn_succ ρ s P : rn ρ (elimSuccHypTy s P) = elimSuccHypTy s (rn (up1 ρ) P).
Proof. unfold elimSuccHypTy; cbn; f_equal; f_equal; nr; rewrite !renRen_term, substRen_term, renSubst_term; [idtac..|]; rewrite ?substRen_term; apply ext_term; now intros [|n]. Qed.

Definition Rn (Δ : context) (ρ : nat -> nat) (Γ : context) : Type := forall n A s, in_ctx Γ n A s -> in_ctx Δ (ρ n) (rn ρ A) s.
Lemma Rn_up Δ ρ Γ A s : Rn Δ ρ Γ -> Rn (Δ ,, rn ρ A @ s) (up1 ρ) (Γ ,, A @ s).
Proof.
intros H n B s' Hn; remember (Γ ,, A @ s) as G eqn:e; destruct Hn as [G' A' s'|G' A' s' d n Hn]; injection e; intros; subst; nr; rewrite rn_shf; [exact (in_here _ _ _)|exact (in_there _ _ _ _ _ (H _ _ _ Hn))].
Qed.
(* the proof is by induction for any relation [Rn] between contexts which is stable by extension and gives the types of variables:
   it is used below for weakenings, and for the conversion of contexts *)
Section Ren.
Context (Rn : context -> (nat -> nat) -> context -> Type).
Context (Rn_up : forall Δ ρ Γ A s, [ Δ ⊢ rn ρ A @ s ] -> Rn Δ ρ Γ -> Rn (Δ ,, rn ρ A @ s) (up1 ρ) (Γ ,, A @ s)).
Context (Rn_var : forall Δ ρ Γ n A s, [ ⊢ Δ ] -> Rn Δ ρ Γ -> in_ctx Γ n A s -> [ Δ ⊢ tRel (ρ n) : rn ρ A @ s ]).
Fixpoint Wk (Γ : context) : Type := match Γ with nil => unit | cons d Γ => Wk Γ * forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ Γ -> [ Δ ⊢ rn ρ (decl_type d) @ decl_sort d ] end.
Notation RT Γ s A := (Wk Γ * forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ Γ -> [ Δ ⊢ rn ρ A @ s ])%type.
Notation RE Γ s t A := (Wk Γ * forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ Γ -> [ Δ ⊢ rn ρ t : rn ρ A @ s ])%type.
Notation RcT Γ s A B := (Wk Γ * forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ Γ -> [ Δ ⊢ rn ρ A ≡ rn ρ B @ s ])%type.
Notation RcE Γ s t u A := (Wk Γ * forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ Γ -> [ Δ ⊢ rn ρ t ≡ rn ρ u : rn ρ A @ s ])%type.
(* the renaming of a premise, below at most two binders *)
Ltac push hD hR := lazymatch type of hD with [ ⊢ ?D ] => lazymatch type of hR with Rn _ ?r ?G =>
  try match goal with W : Wk (?G ,, ?A @ ?s ,, ?I @ ?s') |- _ => pose proof (Datatypes.fst W : Wk (G ,, A @ s)) end;
  repeat match goal with
  | W : Wk (G ,, ?A @ ?s) |- _ => let hA := fresh "hA" in pose proof (Datatypes.snd W D r hD hR : [ D ⊢ rn r A @ s ]) as hA;
      let hD' := fresh "hD" in pose proof (cCons _ _ _ hD hA) as hD'; let hR' := fresh "hR" in pose proof (Rn_up _ _ _ A s hA hR) as hR';
      repeat match goal with
      | W' : Wk (G ,, A @ s ,, ?I @ ?s') |- _ => let hI := fresh "hI" in pose proof (Datatypes.snd W' _ _ hD' hR' : [ _ ⊢ rn _ I @ s' ]) as hI;
          let hD'' := fresh "hD" in pose proof (cCons _ _ _ hD' hI) as hD''; let hR'' := fresh "hR" in pose proof (Rn_up _ _ _ I s' hI hR') as hR'';
          repeat match goal with H : forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ (G ,, A @ s ,, I @ s') -> _ |- _ => specialize (H _ _ hD'' hR'') end; clear W' end;
      repeat match goal with H : forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ (G ,, A @ s) -> _ |- _ => specialize (H _ _ hD' hR') end; clear W end;
  repeat match goal with H : forall Δ ρ, [ ⊢ Δ ] -> Rn Δ ρ G -> _ |- _ => specialize (H _ _ hD hR) end end end.
Hint Rewrite rn_shf rn_one rn_two rn_succ : rn.
Ltac norm := cbn [ren_term] in *; nr; repeat match goal with H : _ |- _ => progress (autorewrite with rn in H; cbn [ren_term] in H; nr) end; autorewrite with rn; cbn [ren_term]; nr; autorewrite with rn.
Theorem renaming : (forall Γ, [ ⊢ Γ ] -> Wk Γ) * ((forall Γ s A, [ Γ ⊢ A @ s ] -> RT Γ s A) * ((forall Γ s t A, [ Γ ⊢ t : A @ s ] -> RE Γ s t A) *
  ((forall Γ s A B, [ Γ ⊢ A ≡ B @ s ] -> RcT Γ s A B) * (forall Γ s t u A, [ Γ ⊢ t ≡ u : A @ s ] -> RcE Γ s t u A)))).
Proof.
apply (typing_r Wk (fun Γ s A => RT Γ s A) (fun Γ s t A => RE Γ s t A) (fun Γ s A B => RcT Γ s A B) (fun Γ s t u A => RcE Γ s t u A)); intros.
1: exact tt.
1: assumption.
all: repeat match goal with H : (Wk _ * _)%type |- _ => destruct H end.
all: split; [assumption||match goal with W : Wk (cons _ _) |- _ => exact (Datatypes.fst W) | W : Wk (cons _ (cons _ _)) |- _ => exact (Datatypes.fst (Datatypes.fst W)) end|].
all: intros Δ ρ hD hR; push hD hR; norm.
all: try solve [econstructor; eassumption].
all: try solve [eapply Rn_var; eassumption].
Qed.
End Ren.
Definition weakening := renaming Rn (fun Δ ρ Γ A s _ => Rn_up Δ ρ Γ A s) (fun Δ ρ Γ n A s hD hR H => tmVar Δ (ρ n) _ s hD (hR n A s H)).

(** * Contexts, weakening by a variable, and conversion of contexts *)
Lemma wf_T {Γ s A} : [ Γ ⊢ A @ s ] -> [ ⊢ Γ ]. Proof. exact (Datatypes.fst (Datatypes.snd wf_ctx) _ _ _). Qed.
Lemma wf_E {Γ s t A} : [ Γ ⊢ t : A @ s ] -> [ ⊢ Γ ]. Proof. exact (Datatypes.fst (Datatypes.snd (Datatypes.snd wf_ctx)) _ _ _ _). Qed.
Lemma ext_C {Γ s A} : [ Γ ⊢ A @ s ] -> [ ⊢ (Γ ,, A @ s) ]. Proof. intros H; exact (cCons _ _ _ (wf_T H) H). Qed.
Lemma Rn_shift Γ A s : Rn (Γ ,, A @ s) shift Γ. Proof. intros n C s' H; exact (in_there _ _ _ _ _ H). Qed.
Lemma sh_T {Γ s A s' B} : [ Γ ⊢ A @ s ] -> [ Γ ⊢ B @ s' ] -> [ (Γ ,, A @ s) ⊢ rn shift B @ s' ].
Proof. intros HA HB; exact (Datatypes.snd (Datatypes.fst (Datatypes.snd weakening) _ _ _ HB) _ shift (ext_C HA) (Rn_shift _ _ _)). Qed.
Lemma sh_E {Γ s A s' t B} : [ Γ ⊢ A @ s ] -> [ Γ ⊢ t : B @ s' ] -> [ (Γ ,, A @ s) ⊢ rn shift t : rn shift B @ s' ].
Proof. intros HA HB; exact (Datatypes.snd (Datatypes.fst (Datatypes.snd (Datatypes.snd weakening)) _ _ _ _ HB) _ shift (ext_C HA) (Rn_shift _ _ _)). Qed.
Lemma sh_cT {Γ s A s' B C} : [ Γ ⊢ A @ s ] -> [ Γ ⊢ B ≡ C @ s' ] -> [ (Γ ,, A @ s) ⊢ rn shift B ≡ rn shift C @ s' ].
Proof. intros HA HB; exact (Datatypes.snd (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd weakening))) _ _ _ _ HB) _ shift (ext_C HA) (Rn_shift _ _ _)). Qed.
Lemma sh_cE {Γ s A s' t u B} : [ Γ ⊢ A @ s ] -> [ Γ ⊢ t ≡ u : B @ s' ] -> [ (Γ ,, A @ s) ⊢ rn shift t ≡ rn shift u : rn shift B @ s' ].
Proof. intros HA HB; exact (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd weakening))) _ _ _ _ _ HB) _ shift (ext_C HA) (Rn_shift _ _ _)). Qed.
(* renamings up to the conversion of the types of variables *)
Definition Cn (Δ : context) (ρ : nat -> nat) (Γ : context) : Type := forall n A s, in_ctx Γ n A s -> [ Δ ⊢ tRel (ρ n) : rn ρ A @ s ].
Lemma Cn_up Δ ρ Γ A s : [ Δ ⊢ rn ρ A @ s ] -> Cn Δ ρ Γ -> Cn (Δ ,, rn ρ A @ s) (up1 ρ) (Γ ,, A @ s).
Proof.
intros HA H n B s' Hn; remember (Γ ,, A @ s) as G eqn:e; destruct Hn as [G' A' s'|G' A' s' d n Hn]; injection e; intros; subst; nr; rewrite rn_shf; [exact (tmVar _ _ _ _ (ext_C HA) (in_here _ _ _))|].
exact (sh_E HA (H _ _ _ Hn)).
Qed.
Definition cn_ren := renaming Cn Cn_up (fun Δ ρ Γ n A s _ h K => h n A s K).
Lemma Cn_T {Δ ρ Γ s A} : [ ⊢ Δ ] -> Cn Δ ρ Γ -> [ Γ ⊢ A @ s ] -> [ Δ ⊢ rn ρ A @ s ].
Proof. intros HD H K; exact (Datatypes.snd (Datatypes.fst (Datatypes.snd cn_ren) _ _ _ K) _ _ HD H). Qed.
Lemma Cn_E {Δ ρ Γ s t A} : [ ⊢ Δ ] -> Cn Δ ρ Γ -> [ Γ ⊢ t : A @ s ] -> [ Δ ⊢ rn ρ t : rn ρ A @ s ].
Proof. intros HD H K; exact (Datatypes.snd (Datatypes.fst (Datatypes.snd (Datatypes.snd cn_ren)) _ _ _ _ K) _ _ HD H). Qed.
Lemma Cn_cT {Δ ρ Γ s A B} : [ ⊢ Δ ] -> Cn Δ ρ Γ -> [ Γ ⊢ A ≡ B @ s ] -> [ Δ ⊢ rn ρ A ≡ rn ρ B @ s ].
Proof. intros HD H K; exact (Datatypes.snd (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd cn_ren))) _ _ _ _ K) _ _ HD H). Qed.
Lemma Cn_cE {Δ ρ Γ s t u A} : [ ⊢ Δ ] -> Cn Δ ρ Γ -> [ Γ ⊢ t ≡ u : A @ s ] -> [ Δ ⊢ rn ρ t ≡ rn ρ u : rn ρ A @ s ].
Proof. intros HD H K; exact (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd cn_ren))) _ _ _ _ _ K) _ _ HD H). Qed.

(** * Typed terms are scoped: relevant variables have a type in [set] *)
Notation srt Γ := (ctx_sorts Γ).
Lemma rsc_shf γ s t : rscoped γ t -> rscoped (s :: γ)%list (rn shift t). Proof. apply rscoped_shift. Qed.
Lemma rsc_two γ P e y : rscoped (prop :: set :: γ)%list P -> rscoped γ y -> rscoped γ P[e .: y..].
Proof. intros HP Hy; apply (rscoped_subst P _ γ (e .: y..)) with (2 := HP); intros [|[|n]]; cbn; [discriminate|now intros _|exact (fun e => e)]. Qed.
Lemma rsc_succ γ s P : rscoped (set :: γ)%list P -> rscoped γ (elimSuccHypTy s P).
Proof.
intros HP; split; [exact I|split; [exact HP|]]; apply rsc_shf.
apply (rscoped_subst P _ (set :: γ)%list (tSucc (tRel 0) .: (shift >> tRel))) with (2 := HP); intros [|n]; cbn; [now intros _|exact (fun e => e)].
Qed.
Theorem typing_rsc : (forall Γ, [ ⊢ Γ ] -> True) * ((forall Γ s A, [ Γ ⊢ A @ s ] -> rscoped (srt Γ) A) * ((forall Γ s t A, [ Γ ⊢ t : A @ s ] -> s = set -> rscoped (srt Γ) t) *
  ((forall Γ s A B, [ Γ ⊢ A ≡ B @ s ] -> True) * (forall Γ s t u A, [ Γ ⊢ t ≡ u : A @ s ] -> True)))).
Proof.
apply (typing_r (fun Γ => True) (fun Γ _ A => rscoped (srt Γ) A) (fun Γ s t _ => s = set -> rscoped (srt Γ) t) (fun Γ _ A B => True) (fun Γ _ t u _ => True)); intros; try exact I; subst;
  try discriminate; repeat match goal with H : ?a = ?a -> _ |- _ => specialize (H eq_refl) end; unfold rscoped in *; cbn in *; repeat split; auto.
- match goal with K : in_ctx _ _ _ _ |- _ => now apply in_ctx_sorts in K end.
- destruct sA; cbn; auto.
- destruct s; cbn; auto.
Qed.
Lemma ty_rsc {Γ s A} : [ Γ ⊢ A @ s ] -> rscoped (srt Γ) A. Proof. exact (Datatypes.fst (Datatypes.snd typing_rsc) _ _ _). Qed.
Lemma tm_rsc {Γ t A} : [ Γ ⊢ t : A @ set ] -> rscoped (srt Γ) t. Proof. intros H; exact (Datatypes.fst (Datatypes.snd (Datatypes.snd typing_rsc)) _ _ _ _ H eq_refl). Qed.

(** * Conversions together with the typing of both sides, as propositions *)
Definition ty Γ s A : Prop := inhabited ([ Γ ⊢ A @ s ]).
Definition tm Γ s A t : Prop := inhabited ([ Γ ⊢ t : A @ s ]).
Definition cT Γ s A B : Prop := inhabited ([ Γ ⊢ A @ s ] * [ Γ ⊢ B @ s ] * [ Γ ⊢ A ≡ B @ s ]).
Definition cE Γ s A t u : Prop := inhabited ([ Γ ⊢ t : A @ s ] * [ Γ ⊢ u : A @ s ] * [ Γ ⊢ t ≡ u : A @ s ]).
Notation pr := Datatypes.pair.
Lemma cT_l {Γ s A B} : cT Γ s A B -> ty Γ s A. Proof. intros [((H&_)&_)]; now constructor. Qed.
Lemma cT_r {Γ s A B} : cT Γ s A B -> ty Γ s B. Proof. intros [((_&H)&_)]; now constructor. Qed.
Lemma cT_refl {Γ s A} : ty Γ s A -> cT Γ s A A. Proof. intros [H]; exact (inhabits (pr (pr H H) (ceRefl _ _ _ H))). Qed.
Lemma cT_sym {Γ s A B} : cT Γ s A B -> cT Γ s B A. Proof. intros [((H&K)&L)]; exact (inhabits (pr (pr K H) (ceSym _ _ _ _ L))). Qed.
Lemma cT_trans {Γ s A B C} : cT Γ s A B -> cT Γ s B C -> cT Γ s A C.
Proof. intros [((H&K)&L)] [((H'&K')&L')]; exact (inhabits (pr (pr H K') (ceTrans _ _ _ _ _ L L'))). Qed.
Lemma cE_l {Γ s A t u} : cE Γ s A t u -> tm Γ s A t. Proof. intros [((H&_)&_)]; now constructor. Qed.
Lemma cE_r {Γ s A t u} : cE Γ s A t u -> tm Γ s A u. Proof. intros [((_&H)&_)]; now constructor. Qed.
Lemma cE_refl {Γ s A t} : tm Γ s A t -> cE Γ s A t t. Proof. intros [H]; exact (inhabits (pr (pr H H) (cqRefl _ _ _ _ H))). Qed.
Lemma cE_sym {Γ s A t u} : cE Γ s A t u -> cE Γ s A u t. Proof. intros [((H&K)&L)]; exact (inhabits (pr (pr K H) (cqSym _ _ _ _ _ L))). Qed.
Lemma cE_trans {Γ s A t u v} : cE Γ s A t u -> cE Γ s A u v -> cE Γ s A t v.
Proof. intros [((H&K)&L)] [((H'&K')&L')]; exact (inhabits (pr (pr H K') (cqTrans _ _ _ _ _ _ L L'))). Qed.
Lemma tm_conv {Γ s A B t} : tm Γ s A t -> cT Γ s A B -> tm Γ s B t. Proof. intros [H] [(_&E)]; exact (inhabits (tmConv _ _ _ _ _ H E)). Qed.
Lemma cE_conv {Γ s A B t u} : cE Γ s A t u -> cT Γ s A B -> cE Γ s B t u.
Proof. intros [((H&K)&L)] [(_&E)]; exact (inhabits (pr (pr (tmConv _ _ _ _ _ H E) (tmConv _ _ _ _ _ K E)) (cqConv _ _ _ _ _ _ L E))). Qed.
Lemma cE_irr {Γ A t u} : tm Γ prop A t -> tm Γ prop A u -> cE Γ prop A t u. Proof. intros [H] [K]; exact (inhabits (pr (pr H K) (cqIrr _ _ _ _ H K))). Qed.
Lemma cE_univ {Γ s A B} : cE Γ set (tSort s) A B -> cT Γ s A B.
Proof. intros [((H&K)&L)]; exact (inhabits (pr (pr (tyUniv _ _ _ H) (tyUniv _ _ _ K)) (ceUniv _ _ _ _ L))). Qed.
(* the conversion of the last type of a context, and of the last two *)
Lemma Cn_id {Γ Δ} : (forall n A s, in_ctx Γ n A s -> [ Δ ⊢ tRel n : A @ s ]) -> Cn Δ (fun n => n) Γ.
Proof. intros H n A s K; rewrite rinstId'_term; exact (H _ _ _ K). Qed.
Lemma Cn_last {Γ s A A'} : [ Γ ⊢ A' @ s ] -> [ Γ ⊢ A ≡ A' @ s ] -> Cn (Γ ,, A' @ s) (fun n => n) (Γ ,, A @ s).
Proof.
intros HA' E; apply Cn_id; intros n B s' Hn; pose proof (ext_C HA') as HD; remember (Γ ,, A @ s) as G eqn:e; destruct Hn as [G' A0 s'|G' A0 s' d n Hn]; injection e; intros; subst.
- exact (tmConv _ _ _ _ _ (tmVar _ _ _ _ HD (in_here _ _ _)) (ceSym _ _ _ _ (sh_cT HA' E))).
- exact (tmVar _ _ _ _ HD (in_there _ _ _ _ _ Hn)).
Qed.
Lemma ctx_ty {Γ s A A' s' B} : cT Γ s A A' -> ty (Γ ,, A @ s) s' B -> ty (Γ ,, A' @ s) s' B.
Proof. intros [((_&H)&E)] [K]; constructor; rewrite <- (rinstId'_term B); exact (Cn_T (ext_C H) (Cn_last H E) K). Qed.

(** ** Rules *)
Lemma cT_prod {Γ sA A A' sB B B'} : cT Γ sA A A' -> cT (Γ ,, A @ sA) sB B B' -> cT Γ sB (tProd A sA B) (tProd A' sA B').
Proof.
intros HA HB; pose proof (ctx_ty HA (cT_r HB)) as [K]; destruct HA as [((H1&H2)&H3)], HB as [((K1&K2)&K3)].
exact (inhabits (pr (pr (tyProd _ _ _ _ _ H1 K1) (tyProd _ _ _ _ _ H2 K)) (ceProd _ _ _ _ _ _ _ H1 H3 K3))).
Qed.
Lemma ctx_tm {Γ s A A' s' B t} : cT Γ s A A' -> tm (Γ ,, A @ s) s' B t -> tm (Γ ,, A' @ s) s' B t.
Proof. intros [((_&H)&E)] [K]; constructor; rewrite <- (rinstId'_term B), <- (rinstId'_term t); exact (Cn_E (ext_C H) (Cn_last H E) K). Qed.
Lemma cE_prodP {Γ sA A A' B B'} : cT Γ sA A A' -> cE (Γ ,, A @ sA) set (tSort prop) B B' -> cE Γ set (tSort prop) (tProd A sA B) (tProd A' sA B').
Proof.
intros HA HB; pose proof (ctx_tm HA (cE_r HB)) as [K]; destruct HA as [((H1&H2)&H3)], HB as [((K1&K2)&K3)].
exact (inhabits (pr (pr (tmProdProp _ _ _ _ H1 K1) (tmProdProp _ _ _ _ H2 K)) (cqProdProp _ _ _ _ _ _ H1 H3 K3))).
Qed.
Lemma cE_prodU {Γ sA A A' B B'} : cE Γ set (tSort sA) A A' -> cE (Γ ,, A @ sA) set (tSort set) B B' -> cE Γ set (tSort set) (tProd A sA B) (tProd A' sA B').
Proof.
intros HA HB; pose proof (ctx_tm (cE_univ HA) (cE_r HB)) as [K]; destruct HA as [((H1&H2)&H3)], HB as [((K1&K2)&K3)].
exact (inhabits (pr (pr (tmProdSet _ _ _ _ H1 K1) (tmProdSet _ _ _ _ H2 K)) (cqProdSet _ _ _ _ _ _ H1 H3 K3))).
Qed.
Lemma cT_sig {Γ A A' B B'} : cT Γ set A A' -> cT (Γ ,, A @ set) set B B' -> cT Γ set (tSig A B) (tSig A' B').
Proof.
intros HA HB; pose proof (ctx_ty HA (cT_r HB)) as [K]; destruct HA as [((H1&H2)&H3)], HB as [((K1&K2)&K3)].
exact (inhabits (pr (pr (tySig _ _ _ H1 K1) (tySig _ _ _ H2 K)) (ceSig _ _ _ _ _ H3 K3))).
Qed.
Lemma cE_sig {Γ A A' B B'} : cE Γ set (tSort set) A A' -> cE (Γ ,, A @ set) set (tSort set) B B' -> cE Γ set (tSort set) (tSig A B) (tSig A' B').
Proof.
intros HA HB; pose proof (ctx_tm (cE_univ HA) (cE_r HB)) as [K]; destruct HA as [((H1&H2)&H3)], HB as [((K1&K2)&K3)].
exact (inhabits (pr (pr (tmSig _ _ _ H1 K1) (tmSig _ _ _ H2 K)) (cqSig _ _ _ _ _ H3 K3))).
Qed.
Lemma cE_id {Γ A A' x x' y y'} : cT Γ set A A' -> cE Γ set A x x' -> cE Γ set A y y' -> cE Γ set (tSort prop) (tId A x y) (tId A' x' y').
Proof.
intros HA Hx Hy; pose proof (cE_r (cE_conv Hx HA)) as [Kx]; pose proof (cE_r (cE_conv Hy HA)) as [Ky]; destruct HA as [((H1&H2)&H3)], Hx as [((X1&X2)&X3)], Hy as [((Y1&Y2)&Y3)].
exact (inhabits (pr (pr (tmId _ _ _ _ H1 X1 Y1) (tmId _ _ _ _ H2 Kx Ky)) (cqId _ _ _ _ _ _ _ H3 X3 Y3))).
Qed.
Lemma cE_rfl {Γ A A' x x'} : cT Γ set A A' -> cE Γ set A x x' -> cE Γ prop (tId A x x) (tRefl A x) (tRefl A' x').
Proof.
intros HA Hx; pose proof (cE_r (cE_conv Hx HA)) as [Kx]; pose proof (cE_univ (cE_id HA Hx Hx)) as E; destruct (cT_sym E) as [(_&E')]; destruct HA as [((H1&H2)&H3)], Hx as [((X1&X2)&X3)].
exact (inhabits (pr (pr (tmRefl _ _ _ H1 X1) (tmConv _ _ _ _ _ (tmRefl _ _ _ H2 Kx) E')) (cqIdRefl _ _ _ _ _ H3 X3))).
Qed.
Lemma cE_app {Γ A sA B sB f g a b} : ty Γ sA A -> ty (Γ ,, A @ sA) sB B -> cE Γ sB (tProd A sA B) f g -> cE Γ sA A a b -> cT Γ sB B[a..] B[b..] -> cE Γ sB B[a..] (tApp f a sA) (tApp g b sA).
Proof.
intros [HA] [HB] [((H1&H2)&H3)] [((K1&K2)&K3)] [(_&E)].
exact (inhabits (pr (pr (tmApp _ _ _ _ _ _ _ HA HB H1 K1) (tmConv _ _ _ _ _ (tmApp _ _ _ _ _ _ _ HA HB H2 K2) (ceSym _ _ _ _ E))) (cqApp _ _ _ _ _ _ _ _ _ HA HB H3 K3))).
Qed.
Lemma cE_fst {Γ A B p q} : ty Γ set A -> ty (Γ ,, A @ set) set B -> cE Γ set (tSig A B) p q -> cE Γ set A (tFst p) (tFst q).
Proof. intros [HA] [HB] [((H1&H2)&H3)]; exact (inhabits (pr (pr (tmFst _ _ _ _ HA HB H1) (tmFst _ _ _ _ HA HB H2)) (cqFst _ _ _ _ _ HA HB H3))). Qed.
Lemma cE_snd {Γ A B p q} : ty Γ set A -> ty (Γ ,, A @ set) set B -> cE Γ set (tSig A B) p q -> cT Γ set B[(tFst p)..] B[(tFst q)..] -> cE Γ set B[(tFst p)..] (tSnd p) (tSnd q).
Proof.
intros [HA] [HB] [((H1&H2)&H3)] [(_&E)].
exact (inhabits (pr (pr (tmSnd _ _ _ _ HA HB H1) (tmConv _ _ _ _ _ (tmSnd _ _ _ _ HA HB H2) (ceSym _ _ _ _ E))) (cqSnd _ _ _ _ _ HA HB H3))).
Qed.
Lemma cE_nat {Γ s P P' a a' b b' n n'} : cT (Γ ,, tNat @ set) s P P' -> cT Γ s P[tZero..] P'[tZero..] -> cT Γ s (elimSuccHypTy s P) (elimSuccHypTy s P') ->
  cE Γ s P[tZero..] a a' -> cE Γ s (elimSuccHypTy s P) b b' -> cE Γ set tNat n n' -> cT Γ s P[n..] P'[n'..] -> cE Γ s P[n..] (tNatElim s P a b n) (tNatElim s P' a' b' n').
Proof.
intros [((P1&P2)&P3)] [(_&E0)] [(_&ES)] [((A1&A2)&A3)] [((B1&B2)&B3)] [((N1&N2)&N3)] [(_&E)].
exact (inhabits (pr (pr (tmElim _ _ _ _ _ _ P1 A1 B1 N1) (tmConv _ _ _ _ _ (tmElim _ _ _ _ _ _ P2 (tmConv _ _ _ _ _ A2 E0) (tmConv _ _ _ _ _ B2 ES) N2) (ceSym _ _ _ _ E))) (cqElim _ _ _ _ _ _ _ _ _ _ P3 A3 B3 N3))).
Qed.
Lemma cE_emp {Γ s s' P P' e e'} : cT (Γ ,, tEmpty s @ s) s' P P' -> cE Γ s (tEmpty s) e e' -> cT Γ s' P[e..] P'[e'..] -> cE Γ s' P[e..] (tEmptyElim s P e) (tEmptyElim s P' e').
Proof.
intros [((P1&P2)&P3)] [((N1&N2)&N3)] [(_&E)].
exact (inhabits (pr (pr (tmEmptyElim _ _ _ _ _ P1 N1) (tmConv _ _ _ _ _ (tmEmptyElim _ _ _ _ _ P2 N2) (ceSym _ _ _ _ E))) (cqEmptyElim _ _ _ _ _ _ _ P3 N3))).
Qed.
(* [P'] is given in its own context, and in that of [P] *)
Lemma cE_idElim {Γ s A A' x x' P P' h h' y y' e e'} : cT Γ set A A' -> cE Γ set A x x' ->
  cT (Γ ,, A @ set ,, idMotTy A x @ prop) s P P' -> ty (Γ ,, A' @ set ,, idMotTy A' x' @ prop) s P' -> cT Γ s P[(tRefl A x) .: x..] P'[(tRefl A' x') .: x'..] ->
  cE Γ s P[(tRefl A x) .: x..] h h' -> cE Γ set A y y' -> tm Γ prop (tId A x y) e -> tm Γ prop (tId A' x' y') e' -> cT Γ s P[e .: y..] P'[e' .: y'..] ->
  cE Γ s P[e .: y..] (tIdElim A x P h y e) (tIdElim A' x' P' h' y' e').
Proof.
intros HA Hx [((P1&_)&P3)] [P2] [(_&E0)] [((H1&H2)&H3)] Hy He He' [(_&E)].
destruct (cE_irr He (tm_conv He' (cT_sym (cE_univ (cE_id HA Hx Hy))))) as [((E1&E2)&E3)], He' as [E4].
destruct (cE_r (cE_conv Hx HA)) as [Kx], (cE_r (cE_conv Hy HA)) as [Ky], HA as [((A1&A2)&A3)], Hx as [((X1&X2)&X3)], Hy as [((Y1&Y2)&Y3)].
exact (inhabits (pr (pr (tmIdElim _ _ _ _ _ _ _ _ A1 X1 P1 H1 Y1 E1) (tmConv _ _ _ _ _ (tmIdElim _ _ _ _ _ _ _ _ A2 Kx P2 (tmConv _ _ _ _ _ H2 E0) Ky E4) (ceSym _ _ _ _ E)))
  (cqIdElim _ _ _ _ _ _ _ _ _ _ _ _ _ _ A3 X3 P3 H3 Y3 E3))).
Qed.
Lemma cE_eta {Γ A sA B sB f g} : ty Γ sA A -> ty (Γ ,, A @ sA) sB B -> tm Γ sB (tProd A sA B) f -> tm Γ sB (tProd A sA B) g ->
  cE (Γ ,, A @ sA) sB B (tApp (rn shift f) (tRel 0) sA) (tApp (rn shift g) (tRel 0) sA) -> cE Γ sB (tProd A sA B) f g.
Proof.
intros [HA] [HB] [Hf] [Hg] [(_&H)]; refine (inhabits (pr (pr Hf Hg) (cqTrans _ _ _ _ _ _ (cqSym _ _ _ _ _ (cqEta _ _ _ _ _ _ HA HB Hf)) (cqTrans _ _ _ _ _ _ _ (cqEta _ _ _ _ _ _ HA HB Hg))))).
exact (cqLam _ _ _ _ _ _ _ _ _ HA (ceRefl _ _ _ HA) (ceRefl _ _ _ HA) H).
Qed.
Lemma cE_etaS {Γ A B p q} : ty Γ set A -> ty (Γ ,, A @ set) set B -> tm Γ set (tSig A B) p -> tm Γ set (tSig A B) q ->
  cE Γ set A (tFst p) (tFst q) -> cE Γ set B[(tFst p)..] (tSnd p) (tSnd q) -> cE Γ set (tSig A B) p q.
Proof.
intros [HA] [HB] [Hf] [Hg] [(_&H)] [(_&H')]; refine (inhabits (pr (pr Hf Hg) (cqTrans _ _ _ _ _ _ (cqSym _ _ _ _ _ (cqPairEta _ _ _ _ HA HB Hf)) (cqTrans _ _ _ _ _ _ _ (cqPairEta _ _ _ _ HA HB Hg))))).
exact (cqPair _ _ _ _ _ _ _ _ _ _ _ (ceRefl _ _ _ HA) (ceRefl _ _ _ HA) (ceRefl _ _ _ HB) (ceRefl _ _ _ HB) H H').
Qed.
Lemma cE_succ {Γ n n'} : cE Γ set tNat n n' -> cE Γ set tNat (tSucc n) (tSucc n').
Proof. intros [((H&K)&L)]; exact (inhabits (pr (pr (tmSucc _ _ H) (tmSucc _ _ K)) (cqSucc _ _ _ L))). Qed.

(** * Substitution, and conversion of the instances by convertible substitutions *)
Notation sb := subst_term. Notation ups σ := (up_term_term σ).
Lemma sb_shf σ t : sb (ups σ) (rn shift t) = rn shift (sb σ t).
Proof. rewrite renSubst_term, substRen_term; now apply ext_term. Qed.
Lemma sb_one σ t a : sb σ (sb (a..) t) = sb ((sb σ a)..) (sb (ups σ) t).
Proof.
rewrite !substSubst_term; apply ext_term; intros [|n]; [reflexivity|]; unfold funcomp, up_term_term; cbn; unfold funcomp.
rewrite renSubst_term; symmetry; etransitivity; [|apply instId'_term]; now apply ext_term.
Qed.
Lemma sb_two σ t a b : sb σ (sb (a .: b..) t) = sb (sb σ a .: (sb σ b)..) (sb (ups (ups σ)) t).
Proof.
rewrite !substSubst_term; apply ext_term; intros [|[|n]]; [reflexivity|reflexivity|]; unfold funcomp, up_term_term; cbn; unfold funcomp; cbn; unfold funcomp.
rewrite !renSubst_term; symmetry; etransitivity; [|apply instId'_term]; now apply ext_term.
Qed.
Lemma sb_succ σ s P : sb σ (elimSuccHypTy s P) = elimSuccHypTy s (sb (ups σ) P).
Proof.
unfold elimSuccHypTy; cbn; f_equal; f_equal; nr; rewrite sb_shf; f_equal; rewrite !substSubst_term; apply ext_term; intros [|n]; [reflexivity|].
unfold funcomp, up_term_term; cbn; unfold funcomp; rewrite renSubst_term, rinstInst'_term; now apply ext_term.
Qed.
Definition Sb (Δ : context) (σ : nat -> term) (Γ : context) : Type := forall n A s, in_ctx Γ n A s -> [ Δ ⊢ σ n : sb σ A @ s ].
Lemma Sb_snoc Δ σ Γ A B s : [ Δ ⊢ B @ s ] -> [ Δ ⊢ B ≡ sb σ A @ s ] -> Sb Δ σ Γ -> Sb (Δ ,, B @ s) (ups σ) (Γ ,, A @ s).
Proof.
intros HB E H n C s' Hn; remember (Γ ,, A @ s) as G eqn:e; destruct Hn as [G' A' s'|G' A' s' d n Hn]; injection e; intros; subst; nr; rewrite sb_shf.
- exact (tmConv _ _ _ _ _ (tmVar _ _ _ _ (ext_C HB) (in_here _ _ _)) (sh_cT HB E)).
- exact (sh_E HB (H _ _ _ Hn)).
Qed.
Lemma Sb_up Δ σ Γ A s : [ Δ ⊢ sb σ A @ s ] -> Sb Δ σ Γ -> Sb (Δ ,, sb σ A @ s) (ups σ) (Γ ,, A @ s).
Proof. intros HA H; exact (Sb_snoc _ _ _ _ _ _ HA (ceRefl _ _ _ HA) H). Qed.
Fixpoint SK (Γ : context) : Type := match Γ with nil => unit | cons d Γ => SK Γ * forall Δ σ, [ ⊢ Δ ] -> Sb Δ σ Γ -> [ Δ ⊢ sb σ (decl_type d) @ decl_sort d ] end.
Ltac pushs hD hR := lazymatch type of hD with [ ⊢ ?D ] => lazymatch type of hR with Sb _ ?r ?G =>
  try match goal with W : SK (?G ,, ?A @ ?s ,, ?I @ ?s') |- _ => pose proof (Datatypes.fst W : SK (G ,, A @ s)) end;
  repeat match goal with
  | W : SK (G ,, ?A @ ?s) |- _ => let hA := fresh "hA" in pose proof (Datatypes.snd W D r hD hR : [ D ⊢ sb r A @ s ]) as hA;
      let hD' := fresh "hD" in pose proof (cCons _ _ _ hD hA) as hD'; let hR' := fresh "hR" in pose proof (Sb_up _ _ _ A s hA hR) as hR';
      repeat match goal with
      | W' : SK (G ,, A @ s ,, ?I @ ?s') |- _ => let hI := fresh "hI" in pose proof (Datatypes.snd W' _ _ hD' hR' : [ _ ⊢ sb _ I @ s' ]) as hI;
          let hD'' := fresh "hD" in pose proof (cCons _ _ _ hD' hI) as hD''; let hR'' := fresh "hR" in pose proof (Sb_up _ _ _ I s' hI hR') as hR'';
          repeat match goal with H : forall Δ σ, [ ⊢ Δ ] -> Sb Δ σ (G ,, A @ s ,, I @ s') -> _ |- _ => specialize (H _ _ hD'' hR'') end; clear W' end;
      repeat match goal with H : forall Δ σ, [ ⊢ Δ ] -> Sb Δ σ (G ,, A @ s) -> _ |- _ => specialize (H _ _ hD' hR') end; clear W end;
  repeat match goal with H : forall Δ σ, [ ⊢ Δ ] -> Sb Δ σ G -> _ |- _ => specialize (H _ _ hD hR) end end end.
Hint Rewrite sb_shf sb_one sb_two sb_succ : sbs.
Ltac norms := cbn [subst_term] in *; nr; repeat match goal with H : _ |- _ => progress (autorewrite with sbs in H; cbn [subst_term] in H; nr) end; autorewrite with sbs; cbn [subst_term]; nr; autorewrite with sbs.
Theorem substitution : (forall Γ, [ ⊢ Γ ] -> SK Γ) * ((forall Γ s A, [ Γ ⊢ A @ s ] -> SK Γ * forall Δ σ, [ ⊢ Δ ] -> Sb Δ σ Γ -> [ Δ ⊢ sb σ A @ s ]) *
  ((forall Γ s t A, [ Γ ⊢ t : A @ s ] -> SK Γ * forall Δ σ, [ ⊢ Δ ] -> Sb Δ σ Γ -> [ Δ ⊢ sb σ t : sb σ A @ s ]) *
  ((forall Γ s A B, [ Γ ⊢ A ≡ B @ s ] -> SK Γ * forall Δ σ, [ ⊢ Δ ] -> Sb Δ σ Γ -> [ Δ ⊢ sb σ A ≡ sb σ B @ s ]) *
   (forall Γ s t u A, [ Γ ⊢ t ≡ u : A @ s ] -> SK Γ * forall Δ σ, [ ⊢ Δ ] -> Sb Δ σ Γ -> [ Δ ⊢ sb σ t ≡ sb σ u : sb σ A @ s ])))).
Proof.
apply (typing_r SK (fun Γ s A => SK Γ * forall Δ σ, [ ⊢ Δ ] -> Sb Δ σ Γ -> [ Δ ⊢ sb σ A @ s ])%type (fun Γ s t A => SK Γ * forall Δ σ, [ ⊢ Δ ] -> Sb Δ σ Γ -> [ Δ ⊢ sb σ t : sb σ A @ s ])%type
  (fun Γ s A B => SK Γ * forall Δ σ, [ ⊢ Δ ] -> Sb Δ σ Γ -> [ Δ ⊢ sb σ A ≡ sb σ B @ s ])%type (fun Γ s t u A => SK Γ * forall Δ σ, [ ⊢ Δ ] -> Sb Δ σ Γ -> [ Δ ⊢ sb σ t ≡ sb σ u : sb σ A @ s ])%type); intros.
1: exact tt.
1: assumption.
all: repeat match goal with H : (SK _ * _)%type |- _ => destruct H end.
all: split; [assumption||match goal with W : SK (cons _ _) |- _ => exact (Datatypes.fst W) | W : SK (cons _ (cons _ _)) |- _ => exact (Datatypes.fst (Datatypes.fst W)) end|].
all: intros Δ σ hD hR; pushs hD hR; norms.
all: try solve [econstructor; eassumption].
exact (hR _ _ _ ltac:(eassumption)).
Qed.
Lemma sb_T {Γ s A Δ σ} : [ Γ ⊢ A @ s ] -> [ ⊢ Δ ] -> Sb Δ σ Γ -> [ Δ ⊢ sb σ A @ s ]. Proof. intros H; exact (Datatypes.snd (Datatypes.fst (Datatypes.snd substitution) _ _ _ H) Δ σ). Qed.
Lemma sb_E {Γ s t A Δ σ} : [ Γ ⊢ t : A @ s ] -> [ ⊢ Δ ] -> Sb Δ σ Γ -> [ Δ ⊢ sb σ t : sb σ A @ s ].
Proof. intros H; exact (Datatypes.snd (Datatypes.fst (Datatypes.snd (Datatypes.snd substitution)) _ _ _ _ H) Δ σ). Qed.
Lemma sb_cT {Γ s A B Δ σ} : [ Γ ⊢ A ≡ B @ s ] -> [ ⊢ Δ ] -> Sb Δ σ Γ -> [ Δ ⊢ sb σ A ≡ sb σ B @ s ].
Proof. intros H; exact (Datatypes.snd (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd substitution))) _ _ _ _ H) Δ σ). Qed.

(* convertible substitutions *)
Record Sq Δ σ τ Γ : Type := { sq_wf : [ ⊢ Δ ]; sq_l : Sb Δ σ Γ; sq_r : Sb Δ τ Γ; sq_e : forall n A s, in_ctx Γ n A s -> [ Δ ⊢ σ n ≡ τ n : sb σ A @ s ] }.
Lemma Sq_up {Δ σ τ Γ A s} : [ Γ ⊢ A @ s ] -> [ Δ ⊢ sb σ A ≡ sb τ A @ s ] -> Sq Δ σ τ Γ -> Sq (Δ ,, sb σ A @ s) (ups σ) (ups τ) (Γ ,, A @ s).
Proof.
intros HA E [H1 H2 H3 H4]; pose proof (sb_T HA H1 H2) as K; split; [exact (ext_C K)|exact (Sb_up _ _ _ _ _ K H2)|exact (Sb_snoc _ _ _ _ _ _ K E H3)|].
intros n C s' Hn; remember (Γ ,, A @ s) as G eqn:e; destruct Hn as [G' A' s'|G' A' s' d n Hn]; injection e; intros; subst; nr; rewrite sb_shf.
- exact (cqRefl _ _ _ _ (tmVar _ _ _ _ (ext_C K) (in_here _ _ _))).
- exact (sh_cE K (H4 _ _ _ Hn)).
Qed.
Lemma ctx_hd {Γ A s} : [ ⊢ (Γ ,, A @ s) ] -> [ Γ ⊢ A @ s ]. Proof. intros H; inversion H; assumption. Qed.
Theorem sub_cong : (forall Γ, [ ⊢ Γ ] -> True) * ((forall Γ s A, [ Γ ⊢ A @ s ] -> forall Δ σ τ, Sq Δ σ τ Γ -> [ Δ ⊢ sb σ A ≡ sb τ A @ s ]) *
  ((forall Γ s t A, [ Γ ⊢ t : A @ s ] -> forall Δ σ τ, Sq Δ σ τ Γ -> [ Δ ⊢ sb σ t ≡ sb τ t : sb σ A @ s ]) *
  ((forall Γ s A B, [ Γ ⊢ A ≡ B @ s ] -> True) * (forall Γ s t u A, [ Γ ⊢ t ≡ u : A @ s ] -> True)))).
Proof.
apply (typing_r (fun _ => True) (fun Γ s A => forall Δ σ τ, Sq Δ σ τ Γ -> [ Δ ⊢ sb σ A ≡ sb τ A @ s ]) (fun Γ s t A => forall Δ σ τ, Sq Δ σ τ Γ -> [ Δ ⊢ sb σ t ≡ sb τ t : sb σ A @ s ])
  (fun _ _ _ _ => True) (fun _ _ _ _ _ => True)); intros; try exact I.
all: match goal with Q : Sq ?D ?a ?b ?G |- _ => pose proof (sq_wf _ _ _ _ Q) as hD; pose proof (sq_l _ _ _ _ Q) as hL; try solve [cbn; apply ceRefl; now constructor | cbn; apply cqRefl; now constructor] end.
all: repeat match goal with Q : Sq _ _ _ ?G, IH : forall Δ σ τ, Sq Δ σ τ ?G -> _ |- _ => specialize (IH _ _ _ Q) end.
all: repeat match goal with H : [ ?G ⊢ ?A : tSort ?s @ set ], K : [ _ ⊢ _ ≡ _ : sb _ (tSort ?s) @ set ] |- _ =>
  lazymatch goal with _ : [ G ⊢ A @ s ] |- _ => fail | _ => pose proof (tyUniv _ _ _ H); pose proof (ceUniv _ _ _ _ K) end end.
(* the last variable *)
all: repeat match goal with Q : Sq _ _ _ ?G, HA : [ ?G ⊢ ?A @ ?s ], EA : [ _ ⊢ _ ≡ _ @ ?s ], IH : forall Δ σ τ, Sq Δ σ τ (?G ,, ?A @ ?s) -> _ |- _ => specialize (IH _ _ _ (Sq_up HA EA Q)) end.
all: repeat match goal with H : [ ?G ⊢ _ @ _ ], K : Sb _ _ ?G |- _ => pose proof (sb_T H hD hL); revert H | H : [ ?G ⊢ _ : _ @ _ ], K : Sb _ _ ?G |- _ => pose proof (sb_E H hD hL); revert H end; intros.
all: repeat match goal with K : [ ?D ⊢ sb ?r ?A @ ?s ], H : [ (?G ,, ?A @ ?s) ⊢ _ @ _ ] |- _ => pose proof (sb_T H (ext_C K) (Sb_up _ _ _ _ _ K hL)); revert H
  | K : [ ?D ⊢ sb ?r ?A @ ?s ], H : [ (?G ,, ?A @ ?s) ⊢ _ : _ @ _ ] |- _ => pose proof (sb_E H (ext_C K) (Sb_up _ _ _ _ _ K hL)); revert H end; intros.
- cbn; now apply ceProd.
- cbn; now apply ceSig.
- match goal with K : [ _ ⊢ _ ≡ _ : _ @ set ] |- _ => exact (ceUniv _ _ _ _ K) end.
- match goal with Q : Sq _ _ _ _, H : in_ctx _ _ _ _ |- _ => exact (sq_e _ _ _ _ Q _ _ _ H) end.
- cbn; now apply cqProdSet.
- cbn; now apply cqProdProp.
- cbn; apply cqLam; try assumption; now apply ceRefl.
- rewrite sb_one; cbn; apply (cqApp _ _ _ _ _ (sb σ A) sA (sb (ups σ) B) sB); assumption.
- cbn; now apply cqSucc.
- match goal with Q : Sq _ _ _ _, K : [ Γ ⊢ n : _ @ _ ], IH : forall Δ σ τ, Sq Δ σ τ (Γ ,, tNat @ set) -> _ |- _ => pose proof (IH _ _ _ (Sq_up (tyNat _ (wf_E K)) (ceRefl _ _ _ (tyNat _ hD)) Q)) as KP end; norms; now apply cqElim.
- match goal with Q : Sq _ _ _ _, K : [ Γ ⊢ e : _ @ _ ], IH : forall Δ σ τ, Sq Δ σ τ (Γ ,, tEmpty s @ s) -> _ |- _ => pose proof (IH _ _ _ (Sq_up (tyEmpty _ s (wf_E K)) (ceRefl _ _ _ (tyEmpty _ s hD)) Q)) as KP end; norms; now apply cqEmptyElim.
- cbn; now apply cqId.
- cbn; now apply cqIdRefl.
- assert (HA : [ Γ ⊢ A @ set ]) by assumption; assert (Hx : [ Γ ⊢ x : A @ set ]) by assumption.
  match goal with Q : Sq _ _ _ _, E : [ _ ⊢ sb σ A ≡ sb τ A @ set ] |- _ => pose proof (Sq_up HA E Q) as Q1 end.
  assert (HI : [ (Γ ,, A @ set) ⊢ idMotTy A x @ prop ]) by (apply (tyUniv _ _ prop), tmId; [exact (sh_T HA HA)|exact (sh_E HA Hx)|exact (tmVar _ _ _ _ (ext_C HA) (in_here _ _ _))]).
  assert (EI : [ (Δ ,, sb σ A @ set) ⊢ sb (ups σ) (idMotTy A x) ≡ sb (ups τ) (idMotTy A x) @ prop ]).
  { cbn; nr; rewrite !sb_shf; pose proof (sq_wf _ _ _ _ Q1) as W; pose proof (ctx_hd W) as KA.
    apply (ceUniv _ _ _ prop), cqId; [apply sh_cT; assumption|apply sh_cE; assumption|apply cqRefl; exact (tmVar _ _ _ _ W (in_here _ _ _))]. }
  match goal with IH : forall Δ σ τ, Sq Δ σ τ _ -> _ |- _ => pose proof (IH _ _ _ (Sq_up HI EI Q1)) as KP end; norms; now apply cqIdElim.
- cbn; now apply cqSig.
- norms; apply cqPair; try assumption; now apply ceRefl.
- cbn; now apply (cqFst _ _ (sb (ups σ) B)).
- rewrite sb_one; cbn; now apply (cqSnd _ (sb σ A)).
- match goal with K : [ _ ⊢ _ ≡ _ : _ @ _ ], E : [ _ ⊢ A ≡ B @ _ ] |- _ => exact (cqConv _ _ _ _ _ _ K (sb_cT E hD hL)) end.
Qed.
Lemma sb_wk1 u t : sb (u..) (rn shift t) = t. Proof. rewrite renSubst_term; etransitivity; [|apply instId'_term]; now apply ext_term. Qed.
Lemma cT_sub {Γ s A s' B a a'} : ty (Γ ,, A @ s) s' B -> cE Γ s A a a' -> cT Γ s' B[a..] B[a'..].
Proof.
intros [HB] [((H&K)&L)]; pose proof (ctx_hd (wf_T HB)) as HA; pose proof (wf_T HA) as HG.
assert (Z : forall u, [ Γ ⊢ u : A @ s ] -> Sb Γ (u..) (Γ ,, A @ s)).
{ intros u Hu n C s0 Hn; remember (Γ ,, A @ s) as G eqn:e; destruct Hn as [G' A' s0|G' A' s0 d n Hn]; injection e; intros; subst; nr; rewrite sb_wk1; [exact Hu|exact (tmVar _ _ _ _ HG Hn)]. }
constructor; split; [split; [exact (sb_T HB HG (Z _ H))|exact (sb_T HB HG (Z _ K))]|]; apply (Datatypes.fst (Datatypes.snd sub_cong) _ _ _ HB); split; [exact HG|exact (Z _ H)|exact (Z _ K)|].
intros n C s0 Hn; remember (Γ ,, A @ s) as G eqn:e; destruct Hn as [G' A' s0|G' A' s0 d n Hn]; injection e; intros; subst; nr; rewrite sb_wk1; [exact L|exact (cqRefl _ _ _ _ (tmVar _ _ _ _ HG Hn))].
Qed.
