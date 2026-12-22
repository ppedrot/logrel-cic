(* Main results: normalisation, convertibility and consistency, from the fundamental lemma. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes LR Subst Valid Sem Rules Nat Empty Typing Fund.
Import Pred (cv, cv_sym, cv_trans).

(** * Normalisation and convertibility, at both sorts *)
Lemma inst_id G (r : env G) t : (forall n, et (r n) = tRel n) -> inst r t = t.
Proof. intros H; unfold inst; rewrite <- (instId'_term t) at 2; now apply ext_term. Qed.
Theorem conv_tm Γ s t u A : [ Γ ⊢ t ≡ u : A @ s ] -> cv t u.
Proof.
intros H; destruct (Datatypes.fst fundamental _ (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd wf_ctx))) _ _ _ _ _ H)) as (G&r&Hr&Hn).
pose proof (tm_cv _ _ _ _ _ (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd fundamental))) _ _ _ _ _ H) _ r r Hr (proj1 Hr)) as K; now rewrite !inst_id in K.
Qed.
Theorem conv_ty Γ s A B : [ Γ ⊢ A ≡ B @ s ] -> cv A B.
Proof.
intros H; destruct (Datatypes.fst fundamental _ (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd wf_ctx))) _ _ _ _ H)) as (G&r&Hr&Hn).
pose proof (ty_cv _ _ _ _ (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd fundamental))) _ _ _ _ H) _ r r Hr (proj1 Hr)) as K; now rewrite !inst_id in K.
Qed.
Theorem norm_tm Γ s t A : [ Γ ⊢ t : A @ s ] -> exists v, inhabited (isNf t v).
Proof. intros H; destruct (conv_tm _ _ _ _ _ (cqRefl _ _ _ _ H)) as [[v _ Hv _ _]]; now exists v. Qed.
Theorem norm_ty Γ s A : [ Γ ⊢ A @ s ] -> exists v, inhabited (isNf A v).
Proof. intros H; destruct (conv_ty _ _ _ _ (ceRefl _ _ _ H)) as [[v _ Hv _ _]]; now exists v. Qed.

(** * Consistency *)
Lemma closed_sub (t : term) : forall k σ, (forall m, closedn k (σ m)) -> closedn k t[σ].
Proof.
assert (Hup : forall k σ, (forall m, closedn k (σ m)) -> forall m, closedn (S k) (up_term_term σ m)) by (intros k σ H [|m]; [reflexivity|exact (closedn_shift _ _ (H m))]).
unfold closedn, is_true in *; induction t; intros k σ H; cbn; try reflexivity; try exact (H _); rewrite ?Bool.andb_true_iff; repeat split; auto.
Qed.
Lemma red_closed t u : [t ⤳ u] -> closed0 t -> closed0 u.
Proof.
unfold closed0, is_true; intros H; remember false as d eqn:e; induction H; try (subst; discriminate); cbn; intros Hc; rewrite ?Bool.andb_true_iff in *; try tauto.
destruct Hc as [[_ Ht] Ha]; exact (closedn_beta _ _ _ Ht Ha).
Qed.
Lemma reds_closed t u : [t ⤳* u] -> closed0 t -> closed0 u.
Proof. induction 1; [auto|intros Hc; eauto using red_closed]. Qed.
Theorem consistency_empty t s : [ ε ⊢ t : tEmpty s @ s ] -> False.
Proof.
intros H; assert (Hb : cv tNat tNat) by (apply Pred.cv_dnf; constructor).
(* an environment of closed terms *)
pose (r := (fun _ => Ent tNat (cT U_leaf ε prop) (@N0 ε)) : env ε).
assert (Hr : VE ε r) by (split; [intros n; exact (conj eq_refl (conj Hb (conj (N0_cand ε) (conj (N0_cand ε) (fun X u t t' => conj (fun k => k) (fun k => k))))))|exact I]).
destruct (empty_V2 _ _ _ _ (Datatypes.fst (Datatypes.snd (Datatypes.snd fundamental)) _ _ _ _ H) _ _ Hr) as (_&_&K).
destruct (proj1 K) as [n _ R _ W _ _]; apply (closed0_whne n); [|exact W].
refine (reds_closed _ _ R _); apply closed_sub; intros m; reflexivity.
Qed.
(* falsity, as the product of all propositions *)
Definition Fls := tProd (tSort prop) set (tRel 0).
Lemma Fls_ty : [ ε ⊢ Fls : tSort prop @ set ].
Proof.
assert (H : [ ε ⊢ tSort prop : tSort set @ set ]) by (apply tmProp; constructor); refine (tmProd _ _ _ _ prop H _).
exact (tmVar (ε ,, tSort prop @ set) 0 (tSort prop) set (cCons _ _ _ cNil (tySort _ prop cNil)) (in_here ε (tSort prop) set)).
Qed.
Theorem consistency t : [ ε ⊢ t : Fls @ prop ] -> False.
Proof.
intros H.
(* a closed argument, with the relation of neutral terms as its value *)
pose (b := tNat); assert (Hb : cv b b) by (apply Pred.cv_dnf; constructor).
assert (HT : T (cT U_leaf ε prop) (cT U_leaf ε prop) b (@N0 ε) b (@N0 ε)) by exact (conj Hb (conj (N0_cand ε) (conj (N0_cand ε) (fun X u t t' => conj (fun k => k) (fun k => k))))).
pose (r := (fun _ => Ent b (cT U_leaf ε prop) (@N0 ε)) : env ε).
assert (Hr : VE ε r) by (split; [intros n; exact (conj eq_refl HT)|exact I]).
assert (HB : LRf (ε ,, tSort prop @ set) prop (tRel 0) (tyc (univ_ty (tm_var (ε ,, tSort prop @ set) 0 _ set (in_here _ _ _))))) by (intros X x Hx; exact (proj1 (ty_ok (univ_ty _) _ _ Hx))).
pose proof (tm_ok (Datatypes.fst (Datatypes.snd (Datatypes.snd fundamental)) _ _ _ _ H) _ _ Hr) as [H1 H2].
pose proof (fn_V2 _ _ _ _ _ _ _ (fun G r H => proj1 (ty_ok (ty_sort ε prop) G r H)) HB _ Hr _ _ _ _ _ H1 H2) as F.
pose proof (proj1 (proj2 (proj1 F)) ε hid b (@N0 ε) b (@N0 ε) HT ε hid) as [K _].
assert (K' : Pred.N0r (Rh (@hid ε) (tApp (Rh (@hid ε) (inst r t)) b set)) (Rh (@hid ε) (tApp (Rh (@hid ε) (inst r t)) b set))) by exact (proj1 K); rewrite !Rh_id in K'.
destruct K' as [n _ R _ W _ _].
apply (closed0_whne n); [|exact W].
assert (Hc : closed0 (tApp (inst r t) b set)) by (assert (C : closedn 0 (inst r t)) by (apply closed_sub; intros m; reflexivity); unfold closed0, closedn, is_true in *; cbn; now rewrite C).
exact (reds_closed _ _ R Hc).
Qed.
Theorem consistency_set t : [ ε ⊢ t : tProd (tSort set) set (tRel 0) @ set ] -> False.
Proof.
intros H.
(* a closed argument, with the relation of neutral terms as its value *)
pose (b := tNat); pose (E0 := mkU (cS no_leaf ε (@N0 ε))); assert (Hb : cv b b) by (apply Pred.cv_dnf; constructor).
assert (HT : T (cL U_leaf ε tt) (cL U_leaf ε tt) b E0 b E0) by exact (conj Hb (conj (N0_cand ε) (conj (N0_cand ε) (fun X u t t' => conj (fun k => k) (fun k => k))))).
pose (r := (fun _ => Ent b (cL U_leaf ε tt) E0) : env ε).
assert (Hr : VE ε r) by (split; [intros n; exact (conj I HT)|exact I]).
assert (HB : LRf (ε ,, tSort set @ set) set (tRel 0) (tyc (univ_ty (tm_var (ε ,, tSort set @ set) 0 _ set (in_here _ _ _))))) by (intros X x Hx; exact (proj1 (ty_ok (univ_ty _) _ _ Hx))).
pose proof (tm_ok (Datatypes.fst (Datatypes.snd (Datatypes.snd fundamental)) _ _ _ _ H) _ _ Hr) as [H1 H2].
pose proof (fn_V2 _ _ _ _ _ _ _ (fun G r H => proj1 (ty_ok (ty_sort ε set) G r H)) HB _ Hr _ _ _ _ _ H1 H2) as F.
pose proof (proj1 (proj2 (proj1 F)) ε hid b E0 b E0 HT ε hid) as [K _].
assert (K' : Pred.N0r (Rh (@hid ε) (tApp (Rh (@hid ε) (inst r t)) b set)) (Rh (@hid ε) (tApp (Rh (@hid ε) (inst r t)) b set))) by exact (proj1 K); rewrite !Rh_id in K'.
destruct K' as [n _ R _ W _ _].
apply (closed0_whne n); [|exact W].
assert (Hc : closed0 (tApp (inst r t) b set)) by (assert (C : closedn 0 (inst r t)) by (apply closed_sub; intros m; reflexivity); unfold closed0, closedn, is_true in *; cbn; now rewrite C).
exact (reds_closed _ _ R Hc).
Qed.
Print Assumptions norm_tm. Print Assumptions consistency. Print Assumptions consistency_set. Print Assumptions consistency_empty.
