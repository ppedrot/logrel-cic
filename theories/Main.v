(* Main results: normalisation, convertibility, consistency and canonicity, from the fundamental lemma. *)
From Stdlib Require Import ConstructiveEpsilon.
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes AccRel IdRel LR Subst Irr Valid Sem Rules Nat Empty Id Typing Fund.
Import Pred (cv, cv_sym, cv_trans).

(** * Normalisation and convertibility, at both sorts *)
Lemma inst_id G (r : env G) t : (forall n, et (r n) = tRel n) -> inst r t = t.
Proof. intros H; unfold inst; rewrite <- (instId'_term t) at 2; now apply ext_term. Qed.
Theorem conv_tm Γ t u A : [ Γ ⊢ t ≡ u : A ] -> cv t u.
Proof.
intros H; destruct (Datatypes.fst fundamental _ (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd wf_ctx))) _ _ _ _ H)) as (Δ&e&I).
destruct (Datatypes.snd (Datatypes.snd (Datatypes.snd (Datatypes.snd fundamental))) _ _ _ _ H Δ e I) as [s eH]; destruct I as (G&r&Hr&Hn).
pose proof (tm_cv _ _ _ _ _ eH _ r r Hr (proj1 Hr)) as K; now rewrite !inst_id in K.
Qed.
Theorem conv_ty Γ A B : [ Γ ⊢ A ≡ B ] -> cv A B.
Proof.
intros H; destruct (Datatypes.fst fundamental _ (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd wf_ctx))) _ _ _ H)) as (Δ&e&I).
destruct (Datatypes.fst (Datatypes.snd (Datatypes.snd (Datatypes.snd fundamental))) _ _ _ H Δ e I) as [s eH]; destruct I as (G&r&Hr&Hn).
pose proof (ty_cv _ _ _ _ eH _ r r Hr (proj1 Hr)) as K; now rewrite !inst_id in K.
Qed.
Theorem norm_tm Γ t A : [ Γ ⊢ t : A ] -> exists v, inhabited (isNf t v).
Proof. intros H; destruct (conv_tm _ _ _ _ (cqRefl _ _ _ H)) as [[v _ Hv _ _]]; now exists v. Qed.
Theorem norm_ty Γ A : [ Γ ⊢ A ] -> exists v, inhabited (isNf A v).
Proof. intros H; destruct (conv_ty _ _ _ (ceRefl _ _ H)) as [[v _ Hv _ _]]; now exists v. Qed.

(** * Closed terms *)
(* the fundamental lemma in the empty context, when the sort [s] of the type is known *)
Definition cl_tm {t A} (H : [ ε ⊢ t : A ]) : { s & ETm nil s t t A } := Datatypes.fst (Datatypes.snd (Datatypes.snd fundamental)) _ _ _ H nil eq_refl id_nil.
Definition cl_at {s t A} (H : [ ε ⊢ t : A ]) (h : hs nil s A) : ETm nil s t t A :=
  let (s', e) := cl_tm H in eq_rect_r (fun s => ETm nil s t t A) e (hs_uniq id_nil h (hs_t e)).
Lemma cl_closed {t A} : [ ε ⊢ t : A ] -> closed0 t.
Proof. exact (Datatypes.fst (Datatypes.snd (Datatypes.snd typing_closed)) _ _ _). Qed.

(** * Consistency *)
Lemma closed_sub (t : term) : forall k σ, (forall m, closedn k (σ m)) -> closedn k t[σ].
Proof.
assert (Hup : forall k σ, (forall m, closedn k (σ m)) -> forall m, closedn (S k) (up_term_term σ m)) by (intros k σ H [|m]; [reflexivity|exact (closedn_shift _ _ (H m))]).
unfold closedn, is_true in *; induction t; intros k σ H; cbn; try reflexivity; try exact (H _); rewrite ?Bool.andb_true_iff; repeat split; auto.
Qed.
Lemma accRed_closed A R P F x f : closedn 0 A -> closedn 0 R -> closedn 2 P -> closedn 0 F -> closedn 0 x -> closedn 0 f -> closedn 0 (accRed A R P F x f).
Proof.
assert (H1 : forall t, closedn 0 t -> closedn 1 t⟨↑⟩) by (intros; now apply closedn_shift).
assert (H2 : forall t, closedn 0 t -> closedn 2 t⟨↑⟩⟨↑⟩) by (intros; now apply closedn_shift, H1).
assert (HP : forall k t, closedn (S (S k)) t -> closedn (S (S (S k))) t⟨upRen_term_term (upRen_term_term ↑)⟩).
{ intros k t; apply closedn_ren; intros [|[|m]] Hm; cbn; unfold shift; Lia.lia. }
intros HA HR HP0 HF Hx Hf; pose proof (HP 1 _ (HP 0 _ HP0)) as HP2; pose proof (H1 _ HR) as R1; pose proof (H1 _ Hx) as x1.
pose proof (H2 _ HA) as A2; pose proof (H2 _ HR) as R2; pose proof (H2 _ HF) as F2; pose proof (H2 _ Hf) as f2.
unfold closedn, is_true in *; unfold accRed, accIh; cbn; rewrite HF, Hx, Hf, HA, R1, x1, A2, R2, HP2, F2, f2; reflexivity.
Qed.
Lemma red_closed t u : [t ⤳ u] -> closed0 t -> closed0 u.
Proof.
unfold closed0, is_true; intros H; remember false as d eqn:e; induction H; try (subst; discriminate); cbn; intros Hc; rewrite ?Bool.andb_true_iff in *; try tauto.
- destruct Hc as [[_ Ht] Ha]; exact (closedn_beta _ _ _ Ht Ha).
- destruct Hc as (HA&HR&HP&HF&Hx&_&_&_&Hf); pose proof (accRed_closed A R P F x f HA HR HP HF Hx Hf) as K.
  unfold closedn, is_true in K; cbn in K; rewrite ?Bool.andb_true_iff in K; tauto.
Qed.
Lemma reds_closed t u : [t ⤳* u] -> closed0 t -> closed0 u.
Proof. induction 1; [auto|intros Hc; eauto using red_closed]. Qed.
Theorem consistency_empty t s : [ ε ⊢ t : tEmpty s ] -> False.
Proof.
intros H; assert (Hb : cv tNat tNat) by (apply Pred.cv_dnf; constructor).
(* an environment of closed terms *)
pose (r := (fun _ => Ent tNat (cT U_leaf ε prop) (@N0 ε)) : env ε).
assert (Hr : VE ε r) by (split; [intros n; exact (conj eq_refl (conj Hb (conj (N0_cand ε) (conj (N0_cand ε) (fun X u t t' => conj (fun k => k) (fun k => k))))))|exact I]).
destruct (empty_V2 _ _ _ _ (cl_at H (hs_l (ty_empty _ s))) _ _ Hr) as (_&_&K).
destruct (proj1 K) as [n _ R _ W _ _]; apply (closed0_whne n); [|exact W].
refine (reds_closed _ _ R _); apply closed_sub; intros m; reflexivity.
Qed.
(* falsity, as the product of all propositions *)
Definition Fls := tProd (tSort prop) (tRel 0).
Lemma Fls_ty : [ ε ⊢ Fls : tSort prop ].
Proof.
refine (tmProdProp _ _ _ (tySort _ prop cNil) _).
exact (tmVar _ 0 _ (cCons _ _ cNil (tySort _ prop cNil)) (ct_here ε (tSort prop))).
Qed.
Theorem consistency t : [ ε ⊢ t : Fls ] -> False.
Proof.
intros H.
(* a closed argument, with the relation of neutral terms as its value *)
pose (b := tNat); assert (Hb : cv b b) by (apply Pred.cv_dnf; constructor).
assert (HT : T (cT U_leaf ε prop) (cT U_leaf ε prop) b (@N0 ε) b (@N0 ε)) by exact (conj Hb (conj (N0_cand ε) (conj (N0_cand ε) (fun X u t t' => conj (fun k => k) (fun k => k))))).
pose (r := (fun _ => Ent b (cT U_leaf ε prop) (@N0 ε)) : env ε).
assert (Hr : VE ε r) by (split; [intros n; exact (conj eq_refl HT)|exact I]).
assert (HB : LRf (ε ,, tSort prop @ set) prop (tRel 0) (tyc (univ_ty (tm_var (ε ,, tSort prop @ set) 0 _ set (in_here _ _ _))))) by (intros X x Hx; exact (proj1 (ty_ok (univ_ty _) _ _ Hx))).
pose proof (tm_ok (cl_at H (hs_l (ty_pi (ty_sort _ prop) (univ_ty (tm_var (ε ,, tSort prop @ set) 0 _ set (in_here _ _ _)))))) _ _ Hr) as [H1 H2].
pose proof (fn_V2 (fun G r H => proj1 (ty_ok (ty_sort ε prop) G r H)) HB Hr _ _ _ _ _ H1 H2) as F.
pose proof (proj1 (proj2 (proj1 F)) ε hid b (@N0 ε) b (@N0 ε) HT ε hid (conj eq_refl HT) (conj eq_refl HT) (conj eq_refl HT) (conj eq_refl HT)) as [K _].
assert (K' : Pred.N0r (Rh (@hid ε) (tApp (Rh (@hid ε) (inst r t)) b)) (Rh (@hid ε) (tApp (Rh (@hid ε) (inst r t)) b))) by exact (proj1 K); rewrite !Rh_id in K'.
destruct K' as [n _ R _ W _ _].
apply (closed0_whne n); [|exact W].
assert (Hc : closed0 (tApp (inst r t) b)) by (assert (C : closedn 0 (inst r t)) by (apply closed_sub; intros m; reflexivity); unfold closed0, closedn, is_true in *; cbn; now rewrite C).
exact (reds_closed _ _ R Hc).
Qed.
Theorem consistency_set t : [ ε ⊢ t : tProd (tSort set) (tRel 0) ] -> False.
Proof.
intros H.
(* a closed argument, with the relation of neutral terms as its value *)
pose (b := tNat); pose (E0 := mkU (cS no_leaf ε (@N0 ε))); assert (Hb : cv b b) by (apply Pred.cv_dnf; constructor).
assert (HT : T (cL U_leaf ε tt) (cL U_leaf ε tt) b E0 b E0) by exact (conj Hb (conj (N0_cand ε) (conj (N0_cand ε) (fun X u t t' => conj (fun k => k) (fun k => k))))).
pose (r := (fun _ => Ent b (cL U_leaf ε tt) E0) : env ε).
assert (Hr : VE ε r) by (split; [intros n; exact (conj I HT)|exact I]).
assert (HB : LRf (ε ,, tSort set @ set) set (tRel 0) (tyc (univ_ty (tm_var (ε ,, tSort set @ set) 0 _ set (in_here _ _ _))))) by (intros X x Hx; exact (proj1 (ty_ok (univ_ty _) _ _ Hx))).
pose proof (tm_ok (cl_at H (hs_l (ty_pi (ty_sort _ set) (univ_ty (tm_var (ε ,, tSort set @ set) 0 _ set (in_here _ _ _)))))) _ _ Hr) as [H1 H2].
pose proof (fn_V2 (fun G r H => proj1 (ty_ok (ty_sort ε set) G r H)) HB Hr _ _ _ _ _ H1 H2) as F.
pose proof (proj1 (proj2 (proj1 F)) ε hid b E0 b E0 HT ε hid (conj I HT) (conj I HT) (conj I HT) (conj I HT)) as [K _].
assert (K' : Pred.N0r (Rh (@hid ε) (tApp (Rh (@hid ε) (inst r t)) b)) (Rh (@hid ε) (tApp (Rh (@hid ε) (inst r t)) b))) by exact (proj1 K); rewrite !Rh_id in K'.
destruct K' as [n _ R _ W _ _].
apply (closed0_whne n); [|exact W].
assert (Hc : closed0 (tApp (inst r t) b)) by (assert (C : closedn 0 (inst r t)) by (apply closed_sub; intros m; reflexivity); unfold closed0, closedn, is_true in *; cbn; now rewrite C).
exact (reds_closed _ _ R Hc).
Qed.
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
Lemma nrel_closed v : forall t, closed0 t -> nrel v t t -> inhabited ([t ⇊ qNat (to_nat v)]).
Proof.
assert (K : forall t t' u, [t ⤳* t'] -> [t' ⇊ u] -> [t ⇊ u]).
{ intros t t' u R H; destruct (isNf_exp _ _ _ R (Build_isNf _ _ (bigstep_dredalg _ _ _ H) (bigstep_dnf _ _ H))); now apply dredalg_bigstep. }
induction v as [|v IH|]; intros t Ht H; cbn [to_nat qNat].
- destruct H as [[R] _]; constructor; refine (K _ _ _ R _); constructor.
- destruct H as (m&m'&[R]&[R']&H); pose proof (Pred.wh_det _ _ _ R R' ltac:(constructor) ltac:(constructor)) as e; injection e; intros; subst m'.
  destruct (IH m (reds_closed _ _ R Ht) H) as [IH']; constructor; refine (K _ _ _ R _); now constructor.
- destruct H as [n _ R _ W _ _]; destruct (closed0_whne n (reds_closed _ _ R Ht) W).
Qed.
Theorem canonicity t : [ ε ⊢ t : tNat ] -> ∑ n : nat, [t ⇊ qNat n].
Proof.
intros H; destruct id_nil as (G&r&Hr&Hn); set (e := cl_at H (hs_l (ty_nat _))).
exists (to_nat (nv e G r Hr)); apply nf_ex; apply nrel_closed; [exact (cl_closed H)|].
destruct (nv_V2 _ _ e _ _ Hr) as (_&_&_&K); now rewrite (inst_id _ _ _ Hn) in K.
Qed.
(* a closed equality proof reduces to reflexivity, and its two sides are convertible *)
Theorem canonicity_id A x y e : [ ε ⊢ e : tId A x y ] -> isR e /\ inhabited (eqNf x y).
Proof.
intros H; destruct id_nil as (G&r&Hr&Hn).
destruct (cl_tm H) as [s e0]; destruct (tm_ok e0 _ _ Hr) as [H1 H2].
destruct (LR_inv _ _ _ _ _ _ H1) as [(o&A'&Hred&_)|(->&sA&V0&a&v&v'&HA&_&Hx&_&Hy&HQ)]; [inversion Hred|].
assert (HL : LR prop G r (tId A x y) _ (cId a (inst r x) v (inst r y) v')) by (refine (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) H1 _); apply q_sym; exact HQ).
pose proof (cS_ty _ _ _ _ _ _ _ _ _ (proj1 Hr) H1 HL H2) as (_&_&[K _]).
rewrite (inst_id _ _ e Hn) in K; pose proof (cl_closed H) as Hc.
destruct K as [[n _ R _ W _ _]|(_&K&_&HE)]; [destruct (closed0_whne n (reds_closed _ _ R Hc) W)|split; [exact K|]].
pose proof (escape _ _ _ (LR_wf _ _ _ _ _ _ HA) HE) as L; rewrite !Rh_id, !(inst_id _ _ _ Hn) in L; exact L.
Qed.
(* a closed element of a type of pairs reduces to a pair *)
Theorem canonicity_sig A B p : [ ε ⊢ p : tSig A B ] -> exists A' B' a b, inhabited ([p ⤳* tPair A' B' a b]).
Proof.
intros H; destruct id_nil as (G&r&Hr&Hn).
destruct (cl_tm H) as [s e0]; destruct (tm_ok e0 _ _ Hr) as [H1 H2].
destruct (LR_inv _ _ _ _ _ _ H1) as [(o&A'&Hred&_)|(->&sA&sB&G0&w0&Va&a&Ka&Vf&f&_&_&Hc&HQ)]; [inversion Hred|].
destruct (V2_cst _ _ _ _ _ _ _ (cSg G G0 w0 a f) _ (q_sym _ _ _ HQ) (proj1 Hr) H2) as (_&_&K).
destruct (escape _ _ _ (sg_a _ _ _ Hc) (sg_A _ _ _ _ _ _ K)) as [[v _ [R N] _ _]]; rewrite (inst_id _ _ p Hn) in R.
pose proof (cl_closed H) as Hp; pose proof (dredalg_bigstep _ _ R N) as E; inversion E; subst.
- eexists _, _, _, _; constructor; eapply bigstep_dredalg; eassumption.
- match goal with W : whne ?n, E' : bigstep false p ?n |- _ => destruct (closed0_whne n (reds_closed _ _ (bigstep_dredalg _ _ _ E') Hp) W) end.
Qed.
Print Assumptions norm_tm. Print Assumptions consistency. Print Assumptions consistency_set. Print Assumptions consistency_empty. Print Assumptions canonicity. Print Assumptions canonicity_id. Print Assumptions canonicity_sig.
