(* Main results, from the fundamental lemma at the three instances of the typing interface:
   - at the declarative one, completeness with respect to the syntax: boundary conditions;
   - at the declarative one with heads of types, injectivity of products and of types of pairs;
   - at the untyped one, normalisation, consistency and canonicity. *)
From Stdlib Require Import ConstructiveEpsilon.
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel IdRel LR Subst Irr Valid Sem Rules Nat Empty Id Prod Sig Acc AccElim Typing Fund Decl Inj Untyped.
Import Pred (cv, cv_sym, cv_trans).

(** * The identity environment *)
(* the generic context of a list of types *)
Fixpoint gc (Γ : ctx) : context := match Γ with nil => ε | Datatypes.cons A Γ => gc Γ ,, A @ set end.
Lemma er_gc Γ : er (gc Γ) = Γ. Proof. induction Γ as [|A Γ IH]; [reflexivity|cbn; now rewrite IH]. Qed.
Lemma closed_id : forall t k σ, closedn k t -> (forall n, n < k -> σ n = tRel n) -> t[σ] = t.
Proof.
assert (Hup : forall k σ, (forall n, n < k -> σ n = tRel n) -> forall n, n < S k -> up_term_term σ n = tRel n).
{ intros k σ H [|n] Hn; [reflexivity|]; cbn; unfold funcomp; rewrite H by Lia.lia; reflexivity. }
unfold closedn, is_true; induction t; cbn; intros k σ Hc H; repeat match goal with K : andb _ _ = true |- _ => apply Bool.andb_true_iff in K; destruct K end;
  try reflexivity; try (f_equal; eauto; fail).
apply H; now apply PeanoNat.Nat.ltb_lt.
Qed.
Section Id.
Context {GT : GenTyping}.
Definition IdEnv (Γ : ctx) (G : con) (r : env G) : Prop := ct G = gc Γ /\ forall t, closedn (length Γ) t -> inst r t = t.
Lemma id_env Γ : [ ⊢ Γ ] -> exists Δ, er Δ = Γ /\ exists (G : con) (r : env G), VE Δ r /\ IdEnv Γ G r.
Proof.
assert (K : [ ⊢ Γ ] -> exists Δ, er Δ = Γ /\ exists (G : con) (r : env G), VE Δ r /\ ct G = gc Γ /\ forall n, n < length Γ -> et (r n) = tRel n).
{ intros H; induction Γ as [|A Γ IH].
  - exists nil; split; [reflexivity|]; exists cnil, env0; split; [exact env0_VE|split; [reflexivity|]]; cbn; intros; Lia.lia.
  - assert (H' : [ ⊢ Γ ] * [ Γ ⊢ A ]) by (inversion H; subst; now split); destruct H' as [HG HA]; destruct (IH HG) as (Δ&e&G&r&Hr&HC&Hn).
    destruct (Datatypes.fst (Datatypes.snd fundamental) _ _ HA Δ e (ex_intro _ G (ex_intro _ r Hr))) as [s eA].
    assert (EA : inst r A = A) by exact (closed_id _ _ _ (Datatypes.fst (Datatypes.snd typing_closed) _ _ HA) Hn).
    pose proof (Tcv_l _ _ _ (ty_tcv _ _ _ _ eA _ _ _ Hr (proj1 Hr))) as K; destruct (fresh _ _ _ _ _ _ _ _ Hr (proj1 (ty_ok eA _ _ Hr)) K) as (KC&r1&V1&E1&E2).
    exists (Δ ,, A @ s); split; [cbn; now rewrite e|]; eexists _, r1; split; [exact V1|split; [cbn; now rewrite HC, EA|]].
    intros [|n] Hl; [exact (E2 (tRel 0))|]; rewrite (E1 n); change (Rh (nxt G (inst r A) KC) (et (r n)) = tRel (S n)); rewrite Hn by (cbn in Hl; Lia.lia); exact (Rh_nxt _ _ _ _). }
intros H; destruct (K H) as (Δ&e&G&r&Hr&HC&Hn); exists Δ; split; [exact e|]; exists G, r; split; [exact Hr|split; [exact HC|]].
intros t Ht; exact (closed_id _ _ _ Ht Hn).
Qed.
(* semantic validity implies the generic judgements *)
Theorem complete_tm Γ t u A : [ Γ ⊢ t ≡ u : A ] -> tcv (gc Γ) A t u.
Proof.
intros H; destruct (id_env Γ (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd wf_ctx))) _ _ _ _ H)) as (Δ&e&G&r&Hr&HC&HI).
destruct (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd fundamental))) _ _ _ _ H Δ e (ex_intro _ G (ex_intro _ r Hr))) as [s eH].
destruct (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd typing_closed))) _ _ _ _ H) as (C1&C2&C3).
pose proof (tm_tcv _ _ _ _ _ eH _ _ _ Hr (proj1 Hr)) as K; rewrite !HI, HC in K by assumption; exact K.
Qed.
Lemma complete_sty Γ A B : [ ⊢ Γ ] -> STy Γ A B -> closedn (length Γ) A -> closedn (length Γ) B -> Tcv (gc Γ) A B.
Proof.
intros HG H C1 C2; destruct (id_env Γ HG) as (Δ&e&G&r&Hr&HC&HI); destruct (H Δ e (ex_intro _ G (ex_intro _ r Hr))) as [s eH].
pose proof (ty_tcv _ _ _ _ eH _ _ _ Hr (proj1 Hr)) as K; rewrite !HI, HC in K by assumption; exact K.
Qed.
Theorem complete_ty Γ A B : [ Γ ⊢ A ≡ B ] -> Tcv (gc Γ) A B.
Proof.
intros H; destruct (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd typing_closed))) _ _ _ H) as (C1&C2).
exact (complete_sty _ _ _ (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd wf_ctx))) _ _ _ H) (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd fundamental))) _ _ _ H) C1 C2).
Qed.
(* the type of a term is a type *)
Theorem complete_type Γ t A : [ Γ ⊢ t : A ] -> Tcv (gc Γ) A A.
Proof.
intros H; destruct (id_env Γ (Datatypes.fst (Datatypes.snd (Datatypes.snd wf_ctx)) _ _ _ H)) as (Δ&e&G&r&Hr&HC&HI).
destruct (Datatypes.fst (Datatypes.snd (Datatypes.snd fundamental)) _ _ _ H Δ e (ex_intro _ G (ex_intro _ r Hr))) as [s eH].
destruct (Datatypes.fst (Datatypes.snd (Datatypes.snd typing_closed)) _ _ _ H) as (C1&C2).
pose proof (LR_Tcv _ _ _ _ _ _ (proj1 Hr) (proj1 (tm_ok eH _ _ Hr))) as K; pose proof (Tcv_l _ _ _ K) as K'; rewrite HI, HC in K' by assumption; exact K'.
Qed.
End Id.

(** * Completeness with respect to the syntax *)
Definition cs {Γ} : er (gc Γ) = Γ := er_gc Γ.
(* boundary conditions, without any syntactic lemma on substitution *)
Theorem boundary_tm Γ t A : [ Γ ⊢ t : A ] -> inhabited ([ Γ ⊢ A ]).
Proof. intros H; destruct (complete_type (GT := decl_typing) _ _ _ H) as [((K&_)&_)]; constructor; rewrite er_gc in K; exact K. Qed.
Theorem boundary_ty Γ A B : [ Γ ⊢ A ≡ B ] -> inhabited ([ Γ ⊢ A ] * [ Γ ⊢ B ]).
Proof. intros H; destruct (complete_ty (GT := decl_typing) _ _ _ H) as [((K&K')&_)]; constructor; rewrite er_gc in K, K'; exact (Datatypes.pair K K'). Qed.
Theorem boundary_cv Γ t u A : [ Γ ⊢ t ≡ u : A ] -> inhabited ([ Γ ⊢ t : A ] * [ Γ ⊢ u : A ]).
Proof. intros H; destruct (complete_tm (GT := decl_typing) _ _ _ _ H) as [((K&K')&_)]; constructor; rewrite er_gc in K, K'; exact (Datatypes.pair K K'). Qed.

(** * Injectivity of products, at both sorts, and of types of pairs *)
Lemma conv_hd Γ T U : [ Γ ⊢ T ≡ U ] -> hd Γ T U.
Proof. intros H; destruct (complete_ty (GT := inj_typing) _ _ _ H) as [_ K]; rewrite er_gc in K; exact K. Qed.
(* a type convertible to a product reduces to one, with convertible components *)
Theorem prod_inv Γ T A B : [ Γ ⊢ tProd A B ≡ T ] -> exists A' B', inhabited ([T ⤳* tProd A' B']) /\ inhabited ([ Γ ⊢ A ≡ A' ] * [ (Γ ,, A)%ctx ⊢ B ≡ B' ]).
Proof.
intros H; destruct (conv_hd _ _ _ H) as ((_&K&_)&_); destruct (K A B (rd_refl _)) as (A'&B'&R&[((_&E)&E')]); exists A', B'; split; [exact R|constructor; exact (Datatypes.pair E E')].
Qed.
Theorem sig_inv Γ T A B : [ Γ ⊢ tSig A B ≡ T ] -> exists A' B', inhabited ([T ⤳* tSig A' B']) /\ inhabited ([ Γ ⊢ A ≡ A' ] * [ (Γ ,, A)%ctx ⊢ B ≡ B' ]).
Proof.
intros H; destruct (conv_hd _ _ _ H) as ((_&_&K&_)&_); destruct (K A B (rd_refl _)) as (A'&B'&R&[((_&E)&E')]); exists A', B'; split; [exact R|constructor; exact (Datatypes.pair E E')].
Qed.
Theorem sort_inv Γ T s : [ Γ ⊢ tSort s ≡ T ] -> inhabited ([T ⤳* tSort s]).
Proof. intros H; destruct (conv_hd _ _ _ H) as ((K&_)&_); exact (K s (rd_refl _)). Qed.
Theorem prod_inj Γ A A' B B' : [ Γ ⊢ tProd A B ≡ tProd A' B' ] -> inhabited ([ Γ ⊢ A ≡ A' ] * [ (Γ ,, A)%ctx ⊢ B ≡ B' ]).
Proof. intros H; destruct (prod_inv _ _ _ _ H) as (C&D&R&E); apply rd_eq in R; [injection R; intros; subst; exact E|constructor]. Qed.
Theorem sig_inj Γ A A' B B' : [ Γ ⊢ tSig A B ≡ tSig A' B' ] -> inhabited ([ Γ ⊢ A ≡ A' ] * [ (Γ ,, A)%ctx ⊢ B ≡ B' ]).
Proof. intros H; destruct (sig_inv _ _ _ _ H) as (C&D&R&E); apply rd_eq in R; [injection R; intros; subst; exact E|constructor]. Qed.
Theorem acc_inj Γ A A' R R' x x' : [ Γ ⊢ tAcc A R x ≡ tAcc A' R' x' ] -> inhabited ([ Γ ⊢ A ≡ A' ] * [ Γ ⊢ R ≡ R' : accRelTy A ] * [ Γ ⊢ x ≡ x' : A ]).
Proof.
intros H; destruct (conv_hd _ _ _ H) as ((_&_&_&K&_)&_); destruct (K _ _ _ (rd_refl _)) as (B&S&y&E&[(((_&H1)&(_&H2))&(_&H3))]); apply rd_eq in E; [|constructor].
injection E; intros; subst; constructor; exact (Datatypes.pair (Datatypes.pair H1 H2) H3).
Qed.
Theorem id_inj Γ A A' x x' y y' : [ Γ ⊢ tId A x y ≡ tId A' x' y' ] -> inhabited ([ Γ ⊢ A ≡ A' ] * [ Γ ⊢ x ≡ x' : A ] * [ Γ ⊢ y ≡ y' : A ]).
Proof.
intros H; destruct (conv_hd _ _ _ H) as ((_&_&_&_&K)&_); destruct (K _ _ _ (rd_refl _)) as (B&S&z&E&[(((_&H1)&(_&H2))&(_&H3))]); apply rd_eq in E; [|constructor].
injection E; intros; subst; constructor; exact (Datatypes.pair (Datatypes.pair H1 H2) H3).
Qed.
(* in particular for products in PROP, whose code only has the relation of their proofs *)
Corollary prod_inj_tm Γ s A A' B B' : [ Γ ⊢ tProd A B ≡ tProd A' B' : tSort s ] -> inhabited ([ Γ ⊢ A ≡ A' ] * [ (Γ ,, A)%ctx ⊢ B ≡ B' ]).
Proof. intros H; exact (prod_inj _ _ _ _ _ (ceUniv _ _ _ _ H)). Qed.

(** * Normalisation and convertibility, at both sorts *)
Theorem conv_tm Γ t u A : [ Γ ⊢ t ≡ u : A ] -> cv t u. Proof. exact (complete_tm (GT := nf_typing) Γ t u A). Qed.
Theorem conv_ty Γ A B : [ Γ ⊢ A ≡ B ] -> cv A B. Proof. exact (complete_ty (GT := nf_typing) Γ A B). Qed.
Theorem norm_tm Γ t A : [ Γ ⊢ t : A ] -> exists v, inhabited (isNf t v).
Proof. intros H; destruct (conv_tm _ _ _ _ (cqRefl _ _ _ H)) as [[v _ Hv _ _]]; now exists v. Qed.
Theorem norm_ty Γ A : [ Γ ⊢ A ] -> exists v, inhabited (isNf A v).
Proof. intros H; destruct (conv_ty _ _ _ (ceRefl _ _ H)) as [[v _ Hv _ _]]; now exists v. Qed.

(** * Closed terms *)
Lemma red_closed t u : [t ⤳ u] -> closed0 t -> closed0 u.
Proof.
unfold closed0, is_true; intros H; remember false as d eqn:e; induction H; try (subst; discriminate); cbn; intros Hc; rewrite ?Bool.andb_true_iff in *; try tauto.
- destruct Hc as [[_ Ht] Ha]; exact (closedn_beta _ _ _ Ht Ha).
- destruct Hc as (HA&HR&HP&HF&Hx&_&_&_&Hf); pose proof (accRed_closed 0 A R P F x f HA HR HP HF Hx Hf) as K.
  unfold closedn, is_true in K; cbn in K; rewrite ?Bool.andb_true_iff in K; tauto.
Qed.
Lemma reds_closed t u : [t ⤳* u] -> closed0 t -> closed0 u.
Proof. induction 1; [auto|intros Hc; eauto using red_closed]. Qed.
Lemma cl_closed {t A} : [ ε ⊢ t : A ] -> closed0 t.
Proof. intros H; exact (proj1 (Datatypes.fst (Datatypes.snd (Datatypes.snd typing_closed)) _ _ _ H)). Qed.
Lemma inst0 {GT : GenTyping} t : closed0 t -> inst env0 t = t. Proof. intros H; apply (closed_id t 0 _ H); intros; Lia.lia. Qed.
(* there is no closed neutral term, hence no closed term which reduces to one *)
Lemma closed_N0 {GT : GenTyping} G A t t' : closed0 t -> N0r G A t t' -> False.
Proof. intros Ht H; destruct (N0_whd _ _ _ _ H) as (n&n'&[R]&_&[W]&_); exact (closed0_whne n (reds_closed _ _ R Ht) W). Qed.
Section Closed.
Context {GT : GenTyping}.
(* the fundamental lemma in the empty context, when the sort [s] of the type is known *)
Definition cl_tm {t A} (H : [ ε ⊢ t : A ]) : { s & ETm nil s t t A } := Datatypes.fst (Datatypes.snd (Datatypes.snd fundamental)) _ _ _ H nil eq_refl id_nil.
Definition cl_at {s t A} (H : [ ε ⊢ t : A ]) (h : hs nil s A) : ETm nil s t t A :=
  let (s', e) := cl_tm H in eq_rect_r (fun s => ETm nil s t t A) e (hs_uniq id_nil h (hs_t e)).
Lemma closed_empty t s : [ ε ⊢ t : tEmpty s ] -> False.
Proof.
intros H; destruct (empty_V2 _ _ _ _ (cl_at H (hs_l (ty_empty _ s))) _ _ env0_VE) as (_&_&K).
pose proof (cl_closed H) as Hc; rewrite (inst0 _ Hc) in K; destruct K as [K _]; exact (closed_N0 _ _ _ _ Hc K).
Qed.
Definition cl_num {t} (H : [ ε ⊢ t : tNat ]) : num := nv (cl_at H (hs_l (ty_nat _))) cnil env0 env0_VE.
Lemma cl_num_ok t (H : [ ε ⊢ t : tNat ]) : nrel cnil (cl_num H) t t.
Proof. destruct (nv_V2 _ _ (cl_at H (hs_l (ty_nat _))) _ _ env0_VE) as (_&_&_&K); rewrite (inst0 _ (cl_closed H)) in K; exact K. Qed.
Lemma cl_id A x y e : [ ε ⊢ e : tId A x y ] -> isRu e /\ tcv cnil A x y.
Proof.
intros H; destruct (cl_tm H) as [s e0]; pose proof (Datatypes.fst (Datatypes.snd (Datatypes.snd typing_closed)) _ _ _ H) as (Hc&HI); apply closedn_id in HI as (CA&Cx&Cy); destruct (tm_ok e0 _ _ env0_VE) as [H1 H2].
destruct (LR_inv _ _ _ _ _ _ H1) as [(o&A'&Hred&_)|(->&sA&V0&a&v&v'&HA&_&_&_&_&HQ)]; [inversion Hred|].
assert (HL : LR prop _ env0 (tId A x y) _ (cId a (inst env0 x) v (inst env0 y) v')) by (refine (LR_Q _ _ _ _ _ _ _ _ (proj1 env0_VE) H1 _); apply q_sym; exact HQ).
pose proof (cS_ty _ _ _ _ _ _ _ _ _ _ (proj1 env0_VE) H1 HL H2) as (_&_&[K _]); rewrite !inst0 in K by assumption.
destruct K as [K|(_&K&_&HE)]; [destruct (closed_N0 _ _ _ _ Hc K)|split; [exact (isR_u _ _ _ _ _ K)|]].
pose proof (escape _ _ _ (LR_wf _ _ _ _ _ _ HA) HE) as L; rewrite !Rh_id in L.
pose proof (LR_Tcv _ _ _ _ _ _ (proj1 env0_VE) HA) as T; rewrite inst0 in T by assumption; exact (tcv_conv _ _ _ _ _ L (Tcv_sym _ _ _ T)).
Qed.
End Closed.

(** * Consistency *)
Theorem consistency_empty t s : [ ε ⊢ t : tEmpty s ] -> False. Proof. exact (closed_empty (GT := nf_typing) t s). Qed.
(* falsity, as the product of all propositions, or of all small types *)
Definition Fls := tProd (tSort prop) (tRel 0).
Lemma Fls_ty : [ ε ⊢ Fls : tSort prop ].
Proof.
refine (tmProdProp _ _ _ (tySort _ prop cNil) _).
exact (tmVar _ 0 _ (cCons _ _ cNil (tySort _ prop cNil)) (ct_here ε (tSort prop))).
Qed.
Theorem consistency_all t s : [ ε ⊢ t : tProd (tSort s) (tRel 0) ] -> False.
Proof.
intros H; pose proof (tySort _ s cNil) as K; refine (consistency_empty (tApp t (tEmpty s)) s (tmApp _ _ _ (tSort s) (tRel 0) K _ H (tmEmpty _ s cNil))).
exact (tyUniv _ _ _ (tmVar _ 0 _ (cCons _ _ cNil K) (ct_here ε (tSort s)))).
Qed.
Theorem consistency t : [ ε ⊢ t : Fls ] -> False. Proof. exact (consistency_all t prop). Qed.
Theorem consistency_set t : [ ε ⊢ t : tProd (tSort set) (tRel 0) ] -> False. Proof. exact (consistency_all t set). Qed.

(** * Canonicity *)
(* evaluation is a function, so that normal forms can be extracted from their mere existence *)
Lemma nf_ex t v : inhabited ([t ⇊ v]) -> [t ⇊ v].
Proof.
intros H; assert (Hk : exists k, eval true t k <> None) by (destruct H as [H]; destruct (bigstep_eval _ _ _ H) as [k e]; exists k; rewrite e; discriminate).
apply constructive_indefinite_ground_description_nat in Hk; [|intros k; destruct (eval true t k); [left; discriminate|now right]].
destruct Hk as [k Hk]; destruct (eval true t k) as [u|] eqn:e; [|now destruct Hk]; apply eval_bigstep in e.
assert (E : u = v) by (destruct H as [H]; exact (bigstep_det _ _ _ _ e H)); now subst.
Qed.
Fixpoint to_nat (v : num) : nat := match v with vZ => 0 | vS v => S (to_nat v) | vN => 0 end.
(* a closed term related to itself at a numeral is not neutral *)
Lemma nrel_closed v : forall t, closed0 t -> nrel (GT := nf_typing) (cnil (GT := nf_typing)) v t t -> inhabited ([t ⇊ qNat (to_nat v)]).
Proof.
assert (K : forall t t' u, [t ⤳* t'] -> [t' ⇊ u] -> [t ⇊ u]).
{ intros t t' u R H; destruct (isNf_exp _ _ _ R (Build_isNf _ _ (bigstep_dredalg _ _ _ H) (bigstep_dnf _ _ H))); now apply dredalg_bigstep. }
induction v as [|v IH|]; intros t Ht H; cbn [to_nat qNat].
- destruct H as [[R] _]; constructor; refine (K _ _ _ R _); constructor.
- destruct H as (m&m'&[R]&[R']&H); pose proof (Pred.wh_det _ _ _ R R' ltac:(constructor) ltac:(constructor)) as e; injection e; intros; subst m'.
  destruct (IH m (reds_closed _ _ R Ht) H) as [IH']; constructor; refine (K _ _ _ R _); now constructor.
- destruct (closed_N0 _ _ _ _ Ht H).
Qed.
Theorem canonicity t : [ ε ⊢ t : tNat ] -> ∑ n : nat, [t ⇊ qNat n].
Proof. intros H; exists (to_nat (cl_num (GT := nf_typing) H)); apply nf_ex; apply nrel_closed; [exact (cl_closed H)|exact (cl_num_ok (GT := nf_typing) t H)]. Qed.
(* moreover, it is convertible to this numeral *)
Lemma nrel_decl v : forall t, closed0 t -> nrel (GT := decl_typing) (cnil (GT := decl_typing)) v t t -> inhabited ([ ε ⊢ t ≡ qNat (to_nat v) : tNat ]) /\ inhabited ([t ⇊ qNat (to_nat v)]).
Proof.
intros t Ht H; split; [|apply nrel_closed; [exact Ht|revert t Ht H]].
- revert t Ht H; induction v as [|v IH|]; intros t Ht H; cbn [to_nat qNat].
  + destruct H as [[(_&(_&E))] _]; constructor; exact E.
  + destruct H as (m&m'&[(R&(_&E))]&[(R'&_)]&H); pose proof (Pred.wh_det _ _ _ R R' ltac:(constructor) ltac:(constructor)) as e; injection e; intros; subst m'.
    destruct (IH m (reds_closed _ _ R Ht) H) as [IH']; constructor; exact (cqTrans _ _ _ _ _ E (cqSucc _ _ _ IH')).
  + destruct (closed_N0 _ _ _ _ Ht H).
- induction v as [|v IH|]; intros t Ht H.
  + destruct H as [[(R&_)] [(R'&_)]]; split; constructor; assumption.
  + destruct H as (m&m'&[(R&_)]&[(R'&_)]&H); pose proof (Pred.wh_det _ _ _ R R' ltac:(constructor) ltac:(constructor)) as e; injection e; intros; subst m'.
    exists m, m; split; [constructor; exact R|split; [constructor; exact R|exact (IH m (reds_closed _ _ R Ht) H)]].
  + destruct (closed_N0 _ _ _ _ Ht H).
Qed.
Theorem canonicity_conv t : [ ε ⊢ t : tNat ] -> exists n, inhabited ([ ε ⊢ t ≡ qNat n : tNat ]) /\ inhabited ([t ⇊ qNat n]).
Proof. intros H; exists (to_nat (cl_num (GT := decl_typing) H)); exact (nrel_decl _ _ (cl_closed H) (cl_num_ok (GT := decl_typing) t H)). Qed.
(* a closed equality proof reduces to reflexivity, and its two sides are convertible: equality is reflected in the empty context *)
Theorem canonicity_id A x y e : [ ε ⊢ e : tId A x y ] -> isRu e /\ inhabited ([ ε ⊢ x ≡ y : A ]) /\ cv x y.
Proof.
intros H; destruct (cl_id (GT := decl_typing) _ _ _ _ H) as [K [(_&E)]]; split; [exact K|split; [constructor; exact E|exact (conv_tm _ _ _ _ E)]].
Qed.
(* a closed element of a type of pairs reduces to a pair *)
Theorem canonicity_sig A B p : [ ε ⊢ p : tSig A B ] -> exists A' B' a b, inhabited ([p ⤳* tPair A' B' a b]).
Proof.
pose (GT := nf_typing); intros H; destruct (cl_tm (GT := GT) H) as [s e0]; destruct (tm_ok e0 _ _ env0_VE) as [H1 H2].
destruct (LR_inv _ _ _ _ _ _ H1) as [(o&A'&Hred&_)|(->&sA&sB&Bf&G0&w0&Va&a&Ka&Vf&f&HA&_&Hc&HQ)]; [inversion Hred|].
destruct (V2_cst _ _ _ _ _ _ _ (cSg _ Bf G0 w0 a f) _ (q_sym _ _ _ HQ) (proj1 env0_VE) H2) as (_&_&K).
pose proof (escape _ _ _ (LR_wf _ _ _ _ _ _ HA) (sg_A _ _ _ _ _ _ K)) as L; pose proof (cl_closed H) as Hp; rewrite (inst0 _ Hp) in L.
assert (L' : cv (tFst p) (tFst p)) by exact L; destruct L' as [[v _ [R N] _ _]].
pose proof (dredalg_bigstep _ _ R N) as E; inversion E; subst.
- eexists _, _, _, _; constructor; eapply bigstep_dredalg; eassumption.
- match goal with W : whne ?n, E' : bigstep false p ?n |- _ => destruct (closed0_whne n (reds_closed _ _ (bigstep_dredalg _ _ _ E') Hp) W) end.
Qed.
(* all of the results at once, as each query traverses the whole development *)
Definition results := (@norm_tm, @norm_ty, @conv_tm, @conv_ty, @consistency, @consistency_set, @consistency_empty, @canonicity, @canonicity_conv, @canonicity_id, @canonicity_sig, @boundary_tm, @boundary_ty, @boundary_cv, @prod_inv, @sig_inv, @sort_inv, @prod_inj, @sig_inj, @acc_inj, @id_inj, @prod_inj_tm).
Print Assumptions results.
