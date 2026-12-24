(* Presuppositions: both sides of a conversion are well-typed, and so are the types of terms. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Import Typing Decl Strong.

Lemma sb1 {Γ s F s' B a} : ty (Γ ,, F @ s) s' B -> tm Γ s F a -> ty Γ s' B[a..]. Proof. intros H K; exact (cT_l (cT_sub H (cE_refl K))). Qed.
Lemma Sb_one {Γ s F a} : [ Γ ⊢ a : F @ s ] -> Sb Γ (a..) (Γ ,, F @ s).
Proof. intros H n C s0 Hn; inversion Hn; subst; rewrite sb_wk1; cbn; [exact H|]; now constructor; [exact (wf_E H)|]. Qed.
Lemma cT_one {Γ s F s' B B' a a'} : cT (Γ ,, F @ s) s' B B' -> cE Γ s F a a' -> cT Γ s' B[a..] B'[a'..].
Proof.
intros H K; refine (cT_trans _ (cT_sub (cT_r H) K)); destruct H as [((h1&h2)&h3)], (cE_l K) as [k]; pose proof (Sb_one k) as Z; pose proof (wf_E k) as W.
exact (inhabits (pr (pr (sb_T h1 W Z) (sb_T h2 W Z)) (sb_cT h3 W Z))).
Qed.
Lemma tm_nat0 {Γ} : [ ⊢ Γ ] -> tm Γ set tNat tZero. Proof. intros H; constructor; now constructor. Qed.
(* the type of the branch for successors *)
Lemma succ_P_eq P : P[tSucc (tRel 0)]⇑⟨↑⟩ = rn shift (sb (tSucc (tRel 0) .: (fun n => tRel (S n))) P).
Proof. nr; rewrite !substRen_term; apply ext_term; intros [|n]; reflexivity. Qed.
Lemma Sb_succ {Γ} : [ ⊢ Γ ] -> Sb (Γ ,, tNat @ set) (tSucc (tRel 0) .: (fun n => tRel (S n))) (Γ ,, tNat @ set).
Proof.
intros H; pose proof (ext_C (tyNat _ H)) as HN; intros n C s Hn; inversion Hn; subst; cbn.
- apply tmSucc; exact (tmVar _ 0 _ _ HN (in_here Γ tNat set)).
- match goal with |- [ _ ⊢ _ : sb _ (rn shift ?d) @ _ ] => replace (sb (tSucc (tRel 0) .: (fun n => tRel (S n))) (rn shift d)) with (rn shift d) by (rewrite renSubst_term, rinstInst'_term; now apply ext_term) end.
  exact (tmVar _ _ _ _ HN (in_there _ _ _ _ _ ltac:(eassumption))).
Qed.
Lemma cT_succ {Γ s P P'} : cT (Γ ,, tNat @ set) s P P' -> cT Γ s (elimSuccHypTy s P) (elimSuccHypTy s P').
Proof.
intros H; pose proof H as [((h1&h2)&h3)]; pose proof (Datatypes.fst (Datatypes.pair (wf_T h1) tt)) as W; assert (WG : [ ⊢ Γ ]) by (inversion W; assumption).
pose proof (Sb_succ WG) as Z; unfold elimSuccHypTy; refine (cT_prod (cT_refl (inhabits (tyNat _ WG))) (cT_prod H _)); rewrite !succ_P_eq.
exact (inhabits (pr (pr (sh_T h1 (sb_T h1 W Z)) (sh_T h1 (sb_T h2 W Z))) (sh_cT h1 (sb_cT h3 W Z)))).
Qed.
(* two substitutions, for the elimination of equality *)
Lemma idMot_one A x y : (idMotTy A x)[y..] = tId A x y. Proof. cbn; nr; now rewrite !sb_wk1. Qed.
Lemma sb_two_sh {e y} B : sb (e .: y..) (rn shift B) = sb (y..) B. Proof. rewrite renSubst_term; now apply ext_term. Qed.
Lemma Sb_two {Γ A x y e} : [ Γ ⊢ y : A @ set ] -> [ Γ ⊢ e : tId A x y @ prop ] -> Sb Γ (e .: y..) (Γ ,, A @ set ,, idMotTy A x @ prop).
Proof.
intros Hy He n C s Hn; inversion Hn as [|? ? ? ? ? Hm]; subst; nr; rewrite sb_two_sh.
- pose proof (idMot_one A x y) as E; nr; rewrite E; exact He.
- exact (Sb_one Hy _ _ _ Hm).
Qed.
Lemma cT_two {Γ A x s P P' y y' e e'} : ty Γ set A -> tm Γ set A x -> cT (Γ ,, A @ set ,, idMotTy A x @ prop) s P P' -> cE Γ set A y y' -> tm Γ prop (tId A x y) e -> tm Γ prop (tId A x y') e' -> cT Γ s P[e .: y..] P'[e' .: y'..].
Proof.
intros HA Hx [((h1&h2)&h3)] Hy [e1] He2; pose proof (cE_univ (s := prop) (cE_id (cT_refl HA) (cE_refl Hx) Hy)) as CI; destruct (tm_conv He2 (cT_sym CI)) as [e2'], He2 as [e2], Hy as [((k1&k2)&k3)].
pose proof (wf_E k1) as W; pose proof (Sb_two k1 e1) as Z; pose proof (Sb_two k2 e2) as Z2.
refine (cT_trans (inhabits (pr (pr (sb_T h1 W Z) (sb_T h2 W Z)) (sb_cT h3 W Z))) (inhabits (pr (pr (sb_T h2 W Z) (sb_T h2 W Z2)) _))).
refine (Datatypes.fst (Datatypes.snd sub_cong) _ _ _ h2 _ _ _ _); split; [exact W|exact Z|exact Z2|]; intros n C s0 Hn; inversion Hn as [|? ? ? ? ? Hm]; subst; nr; rewrite sb_two_sh.
- pose proof (idMot_one A x y) as E; nr; rewrite E; exact (cqIrr _ _ _ _ e1 e2').
- inversion Hm as [|? ? ? ? ? Hk]; subst; nr; rewrite sb_wk1; cbn; [exact k3|]; exact (cqRefl _ _ _ _ (tmVar _ _ _ _ W Hk)).
Qed.

Notation ex := inhabits.
Lemma ctx_two {Γ A A' x x' s P} : cT Γ set A A' -> cE Γ set A x x' -> ty (Γ ,, A @ set ,, idMotTy A x @ prop) s P -> ty (Γ ,, A' @ set ,, idMotTy A' x' @ prop) s P.
Proof.
intros HA Hx HP; pose proof (cT_idMot HA Hx) as CI; destruct (ctx_ty CI HP) as [h]; destruct (ctx_ty HA (cT_r CI)) as [hI]; destruct HA as [((h1&h2)&h3)].
pose proof (Cn_up _ _ _ (idMotTy A' x') prop ltac:(rewrite rinstId'_term; exact hI) (Cn_last h2 h3)) as C; rewrite rinstId'_term in C; constructor; rewrite <- (rn_id1 P); exact (Cn_T (ext_C hI) C h).
Qed.
(* the application of the branch for successors *)
Lemma sb_sh2 u n P : sb (u..) (sb (ups (n..)) (P[tSucc (tRel 0)]⇑⟨↑⟩)) = P[(tSucc n)..].
Proof. rewrite succ_P_eq, sb_shf, sb_wk1, substSubst_term; apply ext_term; now intros [|m]. Qed.
Lemma succ_app {Γ s P n b t} : [ (Γ ,, tNat @ set) ⊢ P @ s ] -> [ Γ ⊢ n : tNat @ set ] -> [ Γ ⊢ b : elimSuccHypTy s P @ s ] -> [ Γ ⊢ t : P[n..] @ s ] -> [ Γ ⊢ tApp (tApp b n set) t s : P[(tSucc n)..] @ s ].
Proof.
intros hP hn hb ht; pose proof (wf_E hn) as W; pose proof (Sb_one hn) as Z; pose proof (sb_T hP W Z) as hPn.
assert (hQ : [ (Γ ,, tNat @ set ,, P @ s) ⊢ P[tSucc (tRel 0)]⇑⟨↑⟩ @ s ]) by (rewrite succ_P_eq; exact (sh_T hP (sb_T hP (wf_T hP) (Sb_succ W)))).
pose proof (tmApp _ _ _ _ _ _ _ (tyNat _ W) (tyProd _ _ _ _ _ hP hQ) hb hn) as h1; pose proof (sb_T hQ (ext_C hPn) (Sb_up _ _ _ _ _ hPn Z)) as hQn.
pose proof (tmApp _ _ _ _ _ _ _ hPn hQn h1 ht) as h2; nr; rewrite sb_sh2 in h2; exact h2.
Qed.

(** * The theorem *)
Lemma ctx_in {Γ A s} : [ ⊢ (Γ ,, A @ s) ] -> [ Γ ⊢ A @ s ]. Proof. exact ctx_hd. Qed.
Lemma ty_wf {Γ s A} : ty Γ s A -> inhabited ([ ⊢ Γ ]). Proof. intros [H]; constructor; exact (wf_T H). Qed.
Theorem presup : (forall Γ, [ ⊢ Γ ] -> True) * ((forall Γ s A, [ Γ ⊢ A @ s ] -> True) * ((forall Γ s t A, [ Γ ⊢ t : A @ s ] -> ty Γ s A) *
  ((forall Γ s A B, [ Γ ⊢ A ≡ B @ s ] -> cT Γ s A B) * (forall Γ s t u A, [ Γ ⊢ t ≡ u : A @ s ] -> cE Γ s A t u /\ ty Γ s A)))).
Proof.
apply (typing_r (fun _ => True) (fun _ _ _ => True) (fun Γ s _ A => ty Γ s A) cT (fun Γ s t u A => cE Γ s A t u /\ ty Γ s A)); try (intros; exact I).
- intros Γ n A s H _ Hn; exact (ex (in_ty H Hn)).
- intros; constructor; now constructor.
- intros; constructor; now constructor.
- intros Γ A sA B hA _ hB _; constructor; exact (tySort _ _ (wf_E hA)).
- intros Γ A sA B hA _ hB _; constructor; exact (tySort _ _ (wf_T hA)).
- intros Γ A sA B sB t hA _ ht [hB]; constructor; now constructor.
- intros Γ f a A sA B sB hA _ hB _ hf _ ha _; exact (sb1 (ex hB) (ex ha)).
- intros; constructor; now constructor.
- intros Γ n hn H; exact H.
- intros Γ s P a b n hP _ ha _ hb _ hn _; exact (sb1 (ex hP) (ex hn)).
- intros; constructor; now constructor.
- intros Γ s P e s' hP _ he _; exact (sb1 (ex hP) (ex he)).
- intros Γ A x y hA _ hx _ hy _; constructor; exact (tySort _ _ (wf_T hA)).
- intros Γ A x hA _ hx _; constructor; now apply (tyUniv _ _ prop), tmId.
- intros Γ s A x P hr y e hA _ hx _ hP _ hh _ hy _ he _; exact (cT_l (cT_two (ex hA) (ex hx) (cT_refl (ex hP)) (cE_refl (ex hy)) (ex he) (ex he))).
- intros Γ A B hA _ hB _; constructor; exact (tySort _ _ (wf_E hA)).
- intros Γ A B a b hA _ hB _ ha _ hb _; constructor; now constructor.
- intros Γ A B p hA _ hB _ hp _; now constructor.
- intros Γ A B p hA _ hB _ hp _; exact (sb1 (ex hB) (ex (tmFst _ _ _ _ hA hB hp))).
- intros Γ t A B s ht _ hc H; exact (cT_r H).
- intros Γ A B C D sA sB hA _ hAB H hCD H'; exact (cT_prod H H').
- intros Γ A A' B B' hA H hB H'; exact (cT_sig H H').
- intros Γ A s h _; exact (cT_refl (ex h)).
- intros Γ A B s h [H _]; exact (cE_univ H).
- intros Γ A B s h H; exact (cT_sym H).
- intros Γ A B C s h H h' H'; exact (cT_trans H H').
- intros Γ a t A sA B sB hA _ ht [hB] ha _; pose proof (wf_E ha) as W; split; [|exact (sb1 (ex hB) (ex ha))].
  exact (ex (pr (pr (tmApp _ _ _ _ _ _ _ hA hB (tmLam _ _ _ _ _ _ hA ht) ha) (sb_E ht W (Sb_one ha))) (cqBeta _ _ _ _ _ _ _ hA ht ha))).
- intros Γ f A sA B sB hA _ hB _ hf [hP]; split; [|exact (ex hP)]; refine (ex (pr (pr _ hf) (cqEta _ _ _ _ _ _ hA hB hf))); apply tmLam; [exact hA|].
  pose proof (tmApp _ _ _ _ _ _ _ (sh_T hA hA) (Cn_T (ext_C (sh_T hA hA)) (Cn_up _ _ _ _ _ (sh_T hA hA) (fun n A0 s H => tmVar _ _ _ _ (ext_C hA) (in_there _ _ _ _ _ H))) hB) (sh_E hA hf) (tmVar _ _ _ _ (ext_C hA) (in_here Γ A sA))) as K; nr.
  assert (e : sb ((tRel 0)..) (rn (up1 shift) B) = B) by (rewrite renSubst_term; etransitivity; [|apply instId'_term]; apply ext_term; now intros [|n]); rewrite e in K; exact K.
- intros Γ A B C D sA hA _ hAB [H _] hCD [H' _]; split; [exact (cE_prodU H H')|exact (ex (tySort _ _ (wf_E hA)))].
- intros Γ A B C D sA hA _ hAB H hCD [H' _]; split; [exact (cE_prodP H H')|exact (ex (tySort _ _ (wf_T hA)))].
- intros Γ f g a b A sA B sB hA _ hB _ hf [H _] ha [H' _]; split; [exact (cE_app (ex hA) (ex hB) H H' (cT_sub (ex hB) H'))|exact (sb1 (ex hB) (cE_l H'))].
- intros Γ t u A A' A'' sA B sB hA _ h1 H1 h2 H2 ht [[((K1&K2)&K3)] [hB]]; split; [|exact (ex (tyProd _ _ _ _ _ hA hB))]; destruct (cT_r H1) as [a1], (cT_r H2) as [a2].
  assert (Z : forall A1 x, [ Γ ⊢ A1 @ sA ] -> cT Γ sA A A1 -> [ (Γ ,, A @ sA) ⊢ x : B @ sB ] -> tm Γ sB (tProd A sA B) (tLambda A1 sA x)).
  { intros A1 x k1 k2 kx; destruct (ctx_tm k2 (ex kx)) as [kx'], (ctx_ty k2 (ex hB)) as [hB']; exact (tm_conv (ex (tmLam _ _ _ _ _ _ k1 kx')) (cT_prod (cT_sym k2) (cT_refl (ex hB')))). }
  destruct (Z _ _ a1 H1 K1) as [z1], (Z _ _ a2 H2 K2) as [z2]; exact (ex (pr (pr z1 z2) (cqLam _ _ _ _ _ _ _ _ _ hA h1 h2 ht))).
- intros Γ n n' h [H K]; exact (conj (cE_succ H) K).
- intros Γ s P P' a a' b b' n n' hP HP ha [H1 _] hb [H2 _] hn [H3 _]; split; [|exact (sb1 (cT_l HP) (cE_l H3))].
  exact (cE_nat HP (cT_one HP (cE_refl ltac:(destruct (ty_wf (cT_l HP)) as [W]; inversion W; now apply tm_nat0))) (cT_succ HP) H1 H2 H3 (cT_one HP H3)).
- intros Γ s P a b hP _ ha hT hb _; split; [|exact hT]; pose proof (tmZero _ (wf_E ha)) as hz; exact (ex (pr (pr (tmElim _ _ _ _ _ _ hP ha hb hz) ha) (cqElimZ _ _ _ _ _ hP ha hb))).
- intros Γ s P a b n hP _ ha _ hb _ hn _; split; [|exact (sb1 (ex hP) (ex (tmSucc _ _ hn)))]; pose proof (tmElim _ _ _ _ _ _ hP ha hb hn) as he; refine (ex (pr (pr (tmElim _ _ _ _ _ _ hP ha hb (tmSucc _ _ hn)) _) (cqElimS _ _ _ _ _ _ hP ha hb hn))); exact (succ_app hP hn hb he).
- intros Γ s P P' e e' s' hP HP he [He _]; exact (conj (cE_emp HP He (cT_one HP He)) (sb1 (cT_l HP) (cE_l He))).
- intros Γ A A' x x' y y' hA HA hx [Hx HT] hy [Hy _]; split; [exact (cE_id HA Hx Hy)|destruct HT as [HT]; exact (ex (tySort _ _ (wf_T HT)))].
- intros Γ A A' x x' hA HA hx [Hx _]; split; [exact (cE_rfl HA Hx)|exact (cT_l (cE_univ (s := prop) (cE_id HA Hx Hx)))].
- intros Γ s A A' x x' P P' hr hr' y y' e e' hA HA hx [Hx _] hP HP hh [Hh _] hy [Hy _] he [He _]; split; [|exact (cT_l (cT_two (cT_l HA) (cE_l Hx) HP (cE_refl (cE_l Hy)) (cE_l He) (cE_l He)))].
  pose proof (cE_univ (s := prop) (cE_id HA Hx Hy)) as CI; pose proof (cE_univ (s := prop) (cE_id (cT_refl (cT_l HA)) (cE_refl (cE_l Hx)) Hx)) as CR; pose proof (cE_rfl HA Hx) as Hrf.
  refine (cE_idElim HA Hx HP _ _ Hh Hy (cE_l He) (tm_conv (cE_r He) CI) _).
  + exact (ctx_two HA Hx (cT_r HP)).
  + exact (cT_two (cT_l HA) (cE_l Hx) HP Hx (cE_l Hrf) (tm_conv (cE_r Hrf) CR)).
  + exact (cT_two (cT_l HA) (cE_l Hx) HP Hy (cE_l He) (tm_conv (cE_r He) (cE_univ (s := prop) (cE_id (cT_refl (cT_l HA)) (cE_refl (cE_l Hx)) Hy)))).
- intros Γ s A x P hr y e hA _ hx _ hy _ hxy [Hxy _] hP _ hh _ he _; split; [|exact (cT_l (cT_two (ex hA) (ex hx) (cT_refl (ex hP)) (cE_refl (ex hy)) (ex he) (ex he)))].
  destruct (cT_two (ex hA) (ex hx) (cT_refl (ex hP)) Hxy (ex (tmRefl _ _ _ hA hx)) (ex he)) as [(_&C)]; exact (ex (pr (pr (tmIdElim _ _ _ _ _ _ _ _ hA hx hP hh hy he) (tmConv _ _ _ _ _ hh C)) (cqIdBeta _ _ _ _ _ _ _ _ hA hx hy hxy hP hh he))).
- intros Γ A A' B B' hA [HA HT] hB [HB _]; exact (conj (cE_sig HA HB) HT).
- intros Γ A A' A'' B B' B'' a a' b b' h1 H1 h2 H2 h3 H3 h4 H4 h5 [H5 _] h6 [H6 _]; split; [|exact (cT_l (cT_sig H1 H3))]; destruct (cT_l H1) as [hA], (cT_l H3) as [hB].
  assert (Z : forall A1 B1 x y, cT Γ set A A1 -> cT (Γ ,, A @ set) set B B1 -> cE Γ set A a x -> tm Γ set B[a..] y -> tm Γ set (tSig A B) (tPair A1 B1 x y)).
  { intros A1 B1 x y k1 k2 k3 k4; destruct (cT_r k1) as [m1], (ctx_ty k1 (cT_r k2)) as [m2], (tm_conv (cE_r k3) k1) as [m3], (tm_conv k4 (cT_one k2 k3)) as [m4].
    exact (tm_conv (ex (tmPair _ _ _ _ _ m1 m2 m3 m4)) (cT_sym (cT_sig k1 k2))). }
  destruct (Z _ _ _ _ H1 H3 (cE_refl (cE_l H5)) (cE_l H6)) as [z1], (Z _ _ _ _ H2 H4 H5 (cE_r H6)) as [z2]; exact (ex (pr (pr z1 z2) (cqPair _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6))).
- intros Γ A B p p' hA _ hB _ hp [Hp _]; exact (conj (cE_fst (ex hA) (ex hB) Hp) (ex hA)).
- intros Γ A B p p' hA _ hB _ hp [Hp _]; exact (conj (cE_snd (ex hA) (ex hB) Hp (cT_sub (ex hB) (cE_fst (ex hA) (ex hB) Hp))) (sb1 (ex hB) (cE_l (cE_fst (ex hA) (ex hB) Hp)))).
- intros Γ A B p hA _ hB _ hp HT; split; [|exact HT]; exact (ex (pr (pr (tmPair _ _ _ _ _ hA hB (tmFst _ _ _ _ hA hB hp) (tmSnd _ _ _ _ hA hB hp)) hp) (cqPairEta _ _ _ _ hA hB hp))).
- intros Γ A B a b hA _ hB _ ha _ hb _; split; [|exact (ex hA)]; exact (ex (pr (pr (tmFst _ _ _ _ hA hB (tmPair _ _ _ _ _ hA hB ha hb)) ha) (cqFstBeta _ _ _ _ _ hA hB ha hb))).
- intros Γ A B a b hA _ hB _ ha _ hb _; split; [|exact (sb1 (ex hB) (ex (tmFst _ _ _ _ hA hB (tmPair _ _ _ _ _ hA hB ha hb))))]; pose proof (tmPair _ _ _ _ _ hA hB ha hb) as hp; pose proof (tmFst _ _ _ _ hA hB hp) as hf.
  destruct (cT_sub (ex hB) (cE_sym (ex (pr (pr hf ha) (cqFstBeta _ _ _ _ _ hA hB ha hb))))) as [(_&C)].
  exact (ex (pr (pr (tmSnd _ _ _ _ hA hB hp) (tmConv _ _ _ _ _ hb C)) (cqSndBeta _ _ _ _ _ hA hB ha hb))).
- intros Γ A t u ht HT hu _; exact (conj (cE_irr (ex ht) (ex hu)) HT).
- intros Γ t A s h HT; exact (conj (cE_refl (ex h)) HT).
- intros Γ t u A B s h [H _] hc Hc; exact (conj (cE_conv H Hc) (cT_r Hc)).
- intros Γ t u A s h [H K]; exact (conj (cE_sym H) K).
- intros Γ t u v A s h [H K] h' [H' _]; exact (conj (cE_trans H H') K).
Qed.
Lemma tm_ty {Γ s t A} : [ Γ ⊢ t : A @ s ] -> ty Γ s A. Proof. exact (Datatypes.fst (Datatypes.snd (Datatypes.snd presup)) _ _ _ _). Qed.
Lemma cv_cT {Γ s A B} : [ Γ ⊢ A ≡ B @ s ] -> cT Γ s A B. Proof. exact (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd presup))) _ _ _ _). Qed.
Lemma cv_cE {Γ s t u A} : [ Γ ⊢ t ≡ u : A @ s ] -> cE Γ s A t u. Proof. intros H; exact (proj1 (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd presup))) _ _ _ _ _ H)). Qed.

