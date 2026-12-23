(* Injectivity of products, by a third instance of the interface: declarative typing, where in addition convertible types have the
   same head, and convertible components when they are products, types of pairs, or types of proofs of accessibility and equality. The logical relation need not remember the
   components of a product, which it does not for those in PROP. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Typing Decl.

(** * Heads of types *)
Definition rd t u : Prop := inhabited ([t ⤳* u]).
Definition srt A : Prop := exists s, rd A (tSort s).
Definition cmp Γ A A' B B' : Prop := inhabited (dT Γ A A' * [ (Γ ,, A)%ctx ⊢ B ≡ B' ]).
Definition hdc (c : term -> term -> term) Γ T U : Prop := forall A B, rd T (c A B) -> exists A' B', rd U (c A' B') /\ cmp Γ A A' B B'.
(* the same for [tAcc A R x] and [tId A x y]: the type of the second component is [τ A] *)
Definition cmp3 (τ : term -> term) Γ A A' b b' c c' : Prop := inhabited (dT Γ A A' * dE Γ (τ A) b b' * dE Γ A c c').
Definition hdt (c : term -> term -> term -> term) τ Γ T U : Prop := forall A a b, rd T (c A a b) -> exists A' a' b', rd U (c A' a' b') /\ cmp3 τ Γ A A' a a' b b'.
Definition idt (A : term) := A.
Definition hd1 Γ T U : Prop := (forall s, rd T (tSort s) -> rd U (tSort s)) /\ hdc tProd Γ T U /\ hdc tSig Γ T U /\ hdt tAcc accRelTy Γ T U /\ hdt tId idt Γ T U.
Definition hd Γ T U : Prop := hd1 Γ T U /\ hd1 Γ U T.

Lemma rd_trans t u v : rd t u -> rd u v -> rd t v. Proof. intros [H] [K]; constructor; exact (gred_trans _ _ _ _ H K). Qed.
Lemma rd_wh t u v : whnf u -> rd t u -> rd t v -> rd v u. Proof. intros W [H] [K]; constructor; exact (whred_red_det _ _ _ W H K). Qed.
Lemma rd_eq t u : whnf t -> rd t u -> t = u. Proof. intros W [H]; exact (red_whnf _ _ H W). Qed.
Lemma cmp_sym Γ A A' B B' : cmp Γ A A' B B' -> cmp Γ A' A B' B.
Proof. intros [(((H1&H2)&H3)&K)]; constructor; exact (Datatypes.pair (mkT H2 H1 (ceSym _ _ _ H3)) (ceSym _ _ _ (ctx_cv _ _ _ _ _ H1 H2 H3 K))). Qed.
Lemma cmp_trans Γ A A' A'' B B' B'' : cmp Γ A A' B B' -> cmp Γ A' A'' B' B'' -> cmp Γ A A'' B B''.
Proof.
intros [(((H1&H2)&H3)&K)] [(((L1&L2)&L3)&M)]; constructor.
exact (Datatypes.pair (mkT H1 L2 (ceTrans _ _ _ _ H3 L3)) (ceTrans _ _ _ _ K (ctx_cv _ _ _ _ _ H2 H1 (ceSym _ _ _ H3) M))).
Qed.
Lemma hdc_trans c Γ T U V : hdc c Γ T U -> hdc c Γ U V -> hdc c Γ T V.
Proof. intros H K A B R; destruct (H _ _ R) as (A'&B'&R'&C); destruct (K _ _ R') as (A''&B''&R''&C'); exists A'', B''; split; [exact R''|exact (cmp_trans _ _ _ _ _ _ _ C C')]. Qed.
Definition ext τ : Type := forall Γ A B, [ Γ ⊢ A ] -> [ Γ ⊢ A ≡ B ] -> [ Γ ⊢ τ A ≡ τ B ].
Lemma ext_idt : ext idt. Proof. intros Γ A B _ H; exact H. Qed.
Lemma cmp3_sym τ (Hτ : ext τ) Γ A A' b b' c c' : cmp3 τ Γ A A' b b' c c' -> cmp3 τ Γ A' A b' b c' c.
Proof.
intros [((((H1&H2)&H3)&K)&L)]; constructor; pose proof (Hτ _ _ _ H1 H3) as E.
exact (Datatypes.pair (Datatypes.pair (mkT H2 H1 (ceSym _ _ _ H3)) (dE_conv _ _ _ _ _ (dE_sym K) E)) (dE_conv _ _ _ _ _ (dE_sym L) H3)).
Qed.
Lemma cmp3_trans τ (Hτ : ext τ) Γ A A' A'' b b' b'' c c' c'' : cmp3 τ Γ A A' b b' c c' -> cmp3 τ Γ A' A'' b' b'' c' c'' -> cmp3 τ Γ A A'' b b'' c c''.
Proof.
intros [((((H1&H2)&H3)&K)&L)] [((((H1'&H2')&H3')&K')&L')]; constructor; pose proof (ceSym _ _ _ (Hτ _ _ _ H1 H3)) as E.
exact (Datatypes.pair (Datatypes.pair (mkT H1 H2' (ceTrans _ _ _ _ H3 H3')) (dE_trans K (dE_conv _ _ _ _ _ K' E))) (dE_trans L (dE_conv _ _ _ _ _ L' (ceSym _ _ _ H3)))).
Qed.
Lemma hdt_trans c τ (Hτ : ext τ) Γ T U V : hdt c τ Γ T U -> hdt c τ Γ U V -> hdt c τ Γ T V.
Proof.
intros H K A a b R; destruct (H _ _ _ R) as (A'&a'&b'&R'&C); destruct (K _ _ _ R') as (A''&a''&b''&R''&C'); exists A'', a'', b''; split; [exact R''|exact (cmp3_trans _ Hτ _ _ _ _ _ _ _ _ _ _ C C')].
Qed.
Lemma hd1_trans Γ T U V : hd1 Γ T U -> hd1 Γ U V -> hd1 Γ T V.
Proof. intros (H1&H2&H3&H4&H5) (K1&K2&K3&K4&K5); split; [now auto|repeat split; first [eapply hdc_trans; eassumption|eapply hdt_trans; first [eassumption|exact cv_rel|exact ext_idt]]]. Qed.
Lemma hd_sym Γ T U : hd Γ T U -> hd Γ U T. Proof. intros [H K]; now split. Qed.
Lemma hd_trans Γ T U V : hd Γ T U -> hd Γ U V -> hd Γ T V. Proof. intros [H K] [H' K']; split; eapply hd1_trans; eassumption. Qed.
Lemma hd1_exp Γ T T' U U' : rd T T' -> rd U U' -> hd1 Γ T' U' -> hd1 Γ T U.
Proof.
intros HT HU (H1&H2&H3&H4&H5); split; [|split; [|split; [|split]]].
- intros s R; exact (rd_trans _ _ _ HU (H1 s (rd_wh _ (tSort s) _ ltac:(constructor) R HT))).
- intros A B R; destruct (H2 _ _ (rd_wh _ (tProd A B) _ ltac:(constructor) R HT)) as (A'&B'&R'&C); exists A', B'; split; [exact (rd_trans _ _ _ HU R')|exact C].
- intros A B R; destruct (H3 _ _ (rd_wh _ (tSig A B) _ ltac:(constructor) R HT)) as (A'&B'&R'&C); exists A', B'; split; [exact (rd_trans _ _ _ HU R')|exact C].
- intros A u v R; destruct (H4 _ _ _ (rd_wh _ (tAcc A u v) _ ltac:(constructor) R HT)) as (A'&u'&v'&R'&C); exists A', u', v'; split; [exact (rd_trans _ _ _ HU R')|exact C].
- intros A u v R; destruct (H5 _ _ _ (rd_wh _ (tId A u v) _ ltac:(constructor) R HT)) as (A'&u'&v'&R'&C); exists A', u', v'; split; [exact (rd_trans _ _ _ HU R')|exact C].
Qed.
Lemma hd_exp Γ T T' U U' : rd T T' -> rd U U' -> hd Γ T' U' -> hd Γ T U. Proof. intros HT HU [H K]; split; eapply hd1_exp; eassumption. Qed.
(* weak-head normal forms *)
Definition nohd t : Prop := match t with tSort _ | tProd _ _ | tSig _ _ | tAcc _ _ _ | tId _ _ _ => False | _ => True end.
Lemma hd1_no Γ T U : whnf T -> nohd T -> hd1 Γ T U.
Proof. intros W N; split; [|split; [|split; [|split]]]; unfold hdc, hdt; intros; match goal with H : rd _ _ |- _ => apply (rd_eq _ _ W) in H; subst; destruct N end. Qed.
Lemma hd_no Γ T U : whnf T -> nohd T -> whnf U -> nohd U -> hd Γ T U. Proof. intros; split; now apply hd1_no. Qed.
Lemma hd_ne Γ T U : whne T -> whne U -> hd Γ T U.
Proof. intros H K; apply hd_no; try (now constructor); [destruct H|destruct K]; exact I. Qed.
Lemma rd_refl t : rd t t. Proof. constructor; exact redIdAlg. Qed.
Lemma hd_sort Γ s : hd Γ (tSort s) (tSort s).
Proof. assert (hd1 Γ (tSort s) (tSort s)); [|now split]; split; [now auto|]; unfold hdc, hdt; repeat split; intros; match goal with R : rd _ _ |- _ => apply rd_eq in R; try discriminate; constructor end. Qed.
Lemma hd1_prod Γ A A' B B' : cmp Γ A A' B B' -> hd1 Γ (tProd A B) (tProd A' B').
Proof.
intros H; split; [|split; [|split; [|split]]]; unfold hdc, hdt; intros; match goal with R : rd _ _ |- _ => apply rd_eq in R; try discriminate; try constructor; injection R; intros; subst end.
exists A', B'; split; [apply rd_refl|exact H].
Qed.
Lemma hd1_sig Γ A A' B B' : cmp Γ A A' B B' -> hd1 Γ (tSig A B) (tSig A' B').
Proof.
intros H; split; [|split; [|split; [|split]]]; unfold hdc, hdt; intros; match goal with R : rd _ _ |- _ => apply rd_eq in R; try discriminate; try constructor; injection R; intros; subst end.
exists A', B'; split; [apply rd_refl|exact H].
Qed.
Lemma hd_prod Γ A A' B B' : cmp Γ A A' B B' -> hd Γ (tProd A B) (tProd A' B'). Proof. intros H; split; apply hd1_prod; [exact H|now apply cmp_sym]. Qed.
Lemma hd_sig Γ A A' B B' : cmp Γ A A' B B' -> hd Γ (tSig A B) (tSig A' B'). Proof. intros H; split; apply hd1_sig; [exact H|now apply cmp_sym]. Qed.
Lemma hd1_acc Γ A A' R R' x x' : cmp3 accRelTy Γ A A' R R' x x' -> hd1 Γ (tAcc A R x) (tAcc A' R' x').
Proof.
intros H; split; [|split; [|split; [|split]]]; unfold hdc, hdt; intros; match goal with R : rd _ _ |- _ => apply rd_eq in R; try discriminate; try constructor; injection R; intros; subst end.
exists A', R', x'; split; [apply rd_refl|exact H].
Qed.
Lemma hd1_id Γ A A' x x' y y' : cmp3 idt Γ A A' x x' y y' -> hd1 Γ (tId A x y) (tId A' x' y').
Proof.
intros H; split; [|split; [|split; [|split]]]; unfold hdc, hdt; intros; match goal with R : rd _ _ |- _ => apply rd_eq in R; try discriminate; try constructor; injection R; intros; subst end.
exists A', x', y'; split; [apply rd_refl|exact H].
Qed.
Lemma hd_acc Γ A A' R R' x x' : cmp3 accRelTy Γ A A' R R' x x' -> hd Γ (tAcc A R x) (tAcc A' R' x').
Proof. intros H; split; apply hd1_acc; [exact H|exact (cmp3_sym _ cv_rel _ _ _ _ _ _ _ H)]. Qed.
Lemma hd_id Γ A A' x x' y y' : cmp3 idt Γ A A' x x' y y' -> hd Γ (tId A x y) (tId A' x' y').
Proof. intros H; split; apply hd1_id; [exact H|exact (cmp3_sym _ ext_idt _ _ _ _ _ _ _ H)]. Qed.
Lemma srt_no A : whnf A -> (forall s, A <> tSort s) -> ~ srt A. Proof. intros W N [s H]; exact (N s (rd_eq _ _ W H)). Qed.
Lemma srt_hd Γ A B : hd Γ A B -> srt B -> srt A. Proof. intros [_ [H _]] [s K]; exists s; now apply H. Qed.
(* weakening *)
Lemma rd_wk D G (w : D ≤ G) t u : rd t u -> rd (Pred.R w t) (Pred.R w u).
Proof. intros [H]; constructor; apply credalg_wk; [apply wk_inj|exact H]. Qed.
Lemma rd_unwk D G (w : D ≤ G) t v : rd (Pred.R w t) v -> exists u, v = Pred.R w u /\ rd t u.
Proof.
intros [H]; destruct (dredalg_ren_adj _ _ _ _ (wk_inj w) H) as [u e]; exists u; split; [exact e|]; constructor; rewrite e in H; exact (redalg_ren_inv _ _ _ _ (wk_inj w) H).
Qed.
Lemma cmp_wk D G (w : D ≤ G) A A' B B' : wfC (er D) -> cmp (er G) A A' B B' -> cmp (er D) (Pred.R w A) (Pred.R w A') (rn (up1 w) B) (rn (up1 w) B').
Proof.
intros HD [(((H1&H2)&H3)&K)]; constructor.
pose proof (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd weakening)))) as W; pose proof (er_Rn _ _ w) as R.
refine (Datatypes.pair (mkT (wkT w HD H1) (wkT w HD H2) (Datatypes.snd (W _ _ _ H3) _ _ HD R)) (Datatypes.snd (W _ _ _ K) _ _ (cCons _ _ HD (wkT w HD H1)) (Rn_up _ _ _ _ R))).
Qed.
Lemma cmp3_wk τ (Hτ : forall ρ A, rn ρ (τ A) = τ (rn ρ A)) D G (w : D ≤ G) A A' b b' c c' : wfC (er D) -> cmp3 τ (er G) A A' b b' c c' ->
  cmp3 τ (er D) (Pred.R w A) (Pred.R w A') (Pred.R w b) (Pred.R w b') (Pred.R w c) (Pred.R w c').
Proof.
intros HD [((((H1&H2)&H3)&K)&L)]; constructor; pose proof (wkcE w HD K) as K'; unfold Pred.R in K'; rewrite Hτ in K'.
refine (Datatypes.pair (Datatypes.pair (mkT (wkT w HD H1) (wkT w HD H2) _) K') (wkcE w HD L)).
exact (Datatypes.snd (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd weakening))) _ _ _ H3) _ _ HD (er_Rn _ _ w)).
Qed.
Lemma hd1_wk D G (w : D ≤ G) T U : wfC (er D) -> hd1 (er G) T U -> hd1 (er D) (Pred.R w T) (Pred.R w U).
Proof.
intros HD (H1&H2&H3&H4&H5); split; [|split; [|split; [|split]]].
- intros s R; destruct (rd_unwk _ _ w _ _ R) as (u&e&R'); destruct u; try discriminate e; injection e; intros; subst; exact (rd_wk _ _ w _ _ (H1 _ R')).
- intros A B R; destruct (rd_unwk _ _ w _ _ R) as (u&e&R'); destruct u; try discriminate e; injection e; intros; subst.
  destruct (H2 _ _ R') as (A'&B'&S&C); eexists _, _; split; [exact (rd_wk _ _ w _ _ S)|exact (cmp_wk _ _ w _ _ _ _ HD C)].
- intros A B R; destruct (rd_unwk _ _ w _ _ R) as (u&e&R'); destruct u; try discriminate e; injection e; intros; subst.
  destruct (H3 _ _ R') as (A'&B'&S&C); eexists _, _; split; [exact (rd_wk _ _ w _ _ S)|exact (cmp_wk _ _ w _ _ _ _ HD C)].
- intros A a b R; destruct (rd_unwk _ _ w _ _ R) as (u&e&R'); destruct u; try discriminate e; injection e; intros; subst.
  destruct (H4 _ _ _ R') as (A'&a'&b'&S&C); eexists _, _, _; split; [exact (rd_wk _ _ w _ _ S)|exact (cmp3_wk _ rn_rel _ _ w _ _ _ _ _ _ HD C)].
- intros A a b R; destruct (rd_unwk _ _ w _ _ R) as (u&e&R'); destruct u; try discriminate e; injection e; intros; subst.
  destruct (H5 _ _ _ R') as (A'&a'&b'&S&C); eexists _, _, _; split; [exact (rd_wk _ _ w _ _ S)|exact (cmp3_wk _ (fun _ _ => eq_refl) _ _ w _ _ _ _ _ _ HD C)].
Qed.
Lemma srt_wk D G (w : D ≤ G) A : srt (Pred.R w A) -> srt A.
Proof. intros [s R]; destruct (rd_unwk _ _ w _ _ R) as (u&e&R'); destruct u; try discriminate e; eexists; exact R'. Qed.

(** * The instance *)
(* the heads of terms are only compared at universes: this is not possible at types with eta *)
Notation dl := decl_typing.
Definition iT G A B : Prop := @Tcv dl G A B /\ hd (er G) A B.
Definition iE G A t u : Prop := @tcv dl G A t u /\ (srt A -> hd (er G) t u).
Lemma cmp_T G A A' B B' : @Tcv dl G A A' -> @Tcv dl (G ,, A @ set) B B' -> cmp (er G) A A' B B'.
Proof. intros [H] [(_&K)]; constructor; exact (Datatypes.pair H K). Qed.
Ltac un := repeat match goal with H : iT _ _ _ |- _ => destruct H | H : iE _ _ _ _ |- _ => destruct H end.
(* the declarative part of a rule *)
Ltac dcl L := un; first [exact L|eapply L; eassumption].
(* rules at a type which is not a universe *)
Ltac nosrt := let H := fresh in intros H; exfalso; revert H; apply srt_no; [constructor|discriminate].
Lemma srt_s s : srt (tSort s). Proof. exists s; apply rd_refl. Qed.
Definition inj_typing : GenTyping.
Proof.
refine {| wfc := @wfc dl; Tcv := iT; ttm := @ttm dl; tcv := iE; ncv := @ncv dl; trd := @trd dl |}.
- intros; dcl (@wfc_nil dl).
- intros; dcl (@wfc_ext dl).
- intros D G w A B [HD] [H K]; split; [exact (@Tcv_wk dl _ _ w _ _ (inhabits HD) H)|destruct K; split; now apply hd1_wk].
- intros; dcl (@ttm_wk dl).
- intros D G w A t u [HD] [H K]; split; [exact (@tcv_wk dl _ _ w _ _ _ (inhabits HD) H)|intros S; destruct (K (srt_wk _ _ w _ S)); split; now apply hd1_wk].
- intros; dcl (@ncv_wk dl).
- intros; dcl (@trd_wk dl).
- intros; split; [dcl (@Tcv_sym dl)|un; now apply hd_sym].
- intros; split; [dcl (@Tcv_trans dl)|un; eapply hd_trans; eassumption].
- intros; dcl (@ttm_conv dl).
- intros; dcl (@tcv_l dl).
- intros; split; [dcl (@tcv_sym dl)|un; intros; apply hd_sym; auto].
- intros; split; [dcl (@tcv_trans dl)|un; intros; eapply hd_trans; eauto].
- intros; split; [dcl (@tcv_conv dl)|un; intros S; match goal with K : srt _ -> _ |- _ => apply K; eapply srt_hd; eassumption end].
- intros; dcl (@ncv_l dl).
- intros; dcl (@ncv_sym dl).
- intros; dcl (@ncv_trans dl).
- intros; dcl (@ncv_conv dl).
- intros; dcl (@ncv_whne dl).
- intros; split; [dcl (@ncv_tcv dl)|intros _; match goal with H : ncv _ _ _ _ |- _ => destruct H as [((W&W')&_)]; now apply hd_ne end].
- intros; dcl (@trd_red dl).
- intros; dcl (@trd_l dl).
- intros; dcl (@trd_r dl).
- intros; dcl (@trd_refl dl).
- intros; dcl (@trd_trans dl).
- intros; dcl (@trd_conv dl).
- intros G A t t' u u' H H' [K L]; split; [exact (@tcv_exp dl _ _ _ _ _ _ H H' K)|intros S; exact (hd_exp _ _ _ _ _ (@trd_red dl _ _ _ _ H) (@trd_red dl _ _ _ _ H') (L S))].
- intros; dcl (@ncv_var dl).
- intros; split; [dcl (@Tcv_sort dl)|apply hd_sort].
- intros G A B s [H K]; split; [exact (@Tcv_tm dl _ _ _ _ H)|exact (K (srt_s s))].
- intros G A B [H K]; split; [exact (@tcv_cum dl _ _ _ H)|intros _; exact (K (srt_s prop))].
- intros; split; [dcl (@tcv_prop dl)|intros _; apply hd_sort].
- intros; split; [dcl (@tcv_nat dl)|intros _; apply hd_no; first [exact I|constructor]].
- intros; split; [dcl (@tcv_zero dl)|nosrt].
- intros; split; [dcl (@tcv_succ dl)|nosrt].
- intros; split; [dcl (@tcv_empty dl)|intros _; apply hd_no; first [exact I|constructor]].
- intros; split; [dcl (@Tcv_prod dl)|un; apply hd_prod, cmp_T; assumption].
- intros; split; [dcl (@tcv_prodU dl)|un; intros _; apply hd_prod, cmp_T; eapply (@Tcv_tm dl); eassumption].
- intros; split; [dcl (@tcv_prodP dl)|un; intros _; apply hd_prod, cmp_T; [assumption|eapply (@Tcv_tm dl); eassumption]].
- intros; dcl (@ttm_lam dl).
- intros; dcl (@ttm_app dl).
- intros; split; [dcl (@tcv_eta dl)|nosrt].
- intros; dcl (@ncv_app dl).
- intros; dcl (@trd_app dl).
- intros; dcl (@trd_beta dl).
- intros; split; [dcl (@Tcv_sig dl)|un; apply hd_sig, cmp_T; assumption].
- intros; split; [dcl (@tcv_sig dl)|un; intros _; apply hd_sig, cmp_T; eapply (@Tcv_tm dl); eassumption].
- intros; dcl (@ttm_pair dl).
- intros; dcl (@ttm_fst dl).
- intros; dcl (@ttm_snd dl).
- intros; split; [dcl (@tcv_etaS dl)|nosrt].
- intros; dcl (@ncv_fst dl).
- intros; dcl (@ncv_snd dl).
- intros; dcl (@trd_fst dl).
- intros; dcl (@trd_snd dl).
- intros; dcl (@trd_fstb dl).
- intros; dcl (@trd_sndb dl).
- intros; dcl (@ncv_natElim dl).
- intros; dcl (@trd_natElim dl).
- intros; dcl (@trd_natElimZ dl).
- intros; dcl (@trd_natElimS dl).
- intros; dcl (@ncv_emptyElim dl).
- intros; dcl (@trd_emptyElim dl).
- intros G A A' R R' x x' H K L; split; [dcl (@tcv_acc dl)|intros _; destruct H as [[H] _], K as [[K] _], L as [[L] _]; apply hd_acc; constructor; exact (Datatypes.pair (Datatypes.pair H K) L)].
- intros; split; [dcl (@tcv_accIntro dl)|nosrt].
- intros; dcl (@ncv_accElim dl).
- intros; dcl (@trd_accElim dl).
- intros; dcl (@trd_accBeta dl).
- intros G A A' x x' y y' H K L; split; [dcl (@tcv_id dl)|intros _; destruct H as [[H] _], K as [[K] _], L as [[L] _]; apply hd_id; constructor; exact (Datatypes.pair (Datatypes.pair H K) L)].
- intros; split; [dcl (@tcv_rfl dl)|nosrt].
- intros; dcl (@ncv_idElim dl).
- intros; dcl (@trd_idElim dl).
- intros; dcl (@trd_idBeta dl).
Defined.
