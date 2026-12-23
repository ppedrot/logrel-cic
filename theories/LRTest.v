(* Types of the new logical relation, and predicativity of U. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes AccRel LR Subst Irr.

(* PROP is an element of U *)
Theorem PROP_in_U G (r : env G) : VAL G r (tSort prop) _ (cL U_leaf G tt) (mkU (cT no_leaf G prop)) /\ STB r (tSort prop) (cL U_leaf G tt) (mkU (cT no_leaf G prop)).
Proof.
split; [constructor; apply lrProp; exact eq_refl|]; split; [exact (PROP_U G)|]; intros D w r' _; exact (PROP_U D).
Qed.

(* forall (X : PROP), X is a proposition *)
Theorem pi_PROP G (r : env G) : okenv r -> exists V (c : bcode G V), LR prop G r (tProd (tSort prop) (tRel 0)) V c.
Proof.
intros Hr; eexists _, _; refine (proj2 (lrPi_free prop set G r _ _ G hid _ (cT U_leaf G prop) (vE _) _ (fun D w b C _ => cS U_leaf D C) Hr (Kok_vK G G hid _ (cT U_leaf G prop)) _ _)).
- apply lrProp; exact eq_refl.
- intros D w b C k [_ H]; apply (lrNeP prop _ _ _ C); [constructor; split; [exact eq_refl|]|].
  + destruct H as (H1&H2&_); exact (conj H1 (conj H2 (conj H2 (fun X u t t' => conj (fun k => k) (fun k => k))))).
  + destruct H as (_&H2&_); exact (conj (cand_rst _ _ hid _ H2) (conj (cand_rst _ _ hid _ H2) (fun X u t t' => conj (fun k => k) (fun k => k)))).
Qed.
(* forall (X : U), X is a type, whose codomain has no fixed shape *)
Theorem pi_U G (r : env G) : okenv r -> LR set G r (tProd (tSort set) (tRel 0)) _ (PiUX G).
Proof.
intros Hr; refine (proj2 (lrPi_free set set G r _ _ G hid _ (cL U_leaf G tt) (vE _) _ (fun D w b (S : Uval D) _ => El (Uc S)) Hr (Kok_vK G G hid _ (cL U_leaf G tt)) _ _)).
- apply lrU; exact I.
- intros D w b S k H; apply (lrNeU _ _ _ tt S); [constructor; exact H|]; apply El_iff; exact (proj2 (proj2 H)).
Qed.
(* forall (n : N), T n, where T 0 = PROP and T (S _) = N, by large elimination *)
Definition Tt := tNatElim (tSort set) (tSort prop) (tLambda tNat (tLambda (tSort set) tNat)) (tRel 0).
Theorem pi_elim G (r : env G) : okenv r -> LR set G r (tProd tNat Tt) _ (El (PiNT G)).
Proof.
intros Hr; refine (proj2 (lrPi_free set set G r _ _ G hid _ (cN U_leaf G) (vE _) _ (fun D w b v _ => El (Uc (Tn D v))) Hr (Kok_vK G G hid _ (cN U_leaf G)) _ _)).
- apply lrNat; exact I.
- intros D w b v k Hb; set (r1 := cons _ _); assert (Hr1 : okenv r1) by (apply sim_cons; [exact Hb|now apply sim_rst]).
  assert (Hn : STB r1 (tRel 0) (cN U_leaf D) v) by exact (STB_var _ r1 0 Hr1).
  destruct v as [|v|]; cbn [Tn Uc].
  + eapply lrRed; [apply rZ; exact Hn|]; apply lrProp; exact eq_refl.
  + destruct Hb as (_&_&(m&_&[Hm]&_)); eapply lrRed; [exact (rS _ _ _ _ _ m v Hn (inhabits Hm))|]; unfold stp; cbn [ren_term].
    eapply lrRed; [eapply rApp, rBeta|]; cbn; eapply lrRed; [apply rBeta|]; apply lrNat; exact I.
  + assert (Hc : CVS r1 Tt).
    { intros X u r' H; apply Pred.N0_esc, Pred.N0_elim; [exact (proj2 (proj2 Hn X u r' H))|].
      destruct (proj2 (proj2 Hn X u r' H)) as [m m' R R' W W' [K]]; refine (Pred.cv_exp _ _ _ _ (redalg_natElim R) (redalg_natElim R') _).
      destruct (Pred.cv_dnf (tSort set) ltac:(constructor)) as [K0], (Pred.cv_dnf (tSort prop) ltac:(constructor)) as [K1],
        (Pred.cv_dnf (tLambda tNat (tLambda (tSort set) tNat)) ltac:(repeat constructor)) as [K2].
      constructor; exact (eqNf_tNatElim _ _ _ _ _ _ _ _ W W' K0 K1 K2 K). }
    apply (lrNeU _ _ _ tt (Ld U_leaf D)); [apply (neStk set _ _ _ _ _ _ _ (cL U_leaf D tt)); [exact Hn|apply lrU; exact I|exact Hc|]|].
    * split; [exact I|]; refine (neutral _ _ _ (LR_wf _ _ _ _ _ _ (lrU D r1 _ (cL U_leaf D tt) I)) _).
      pose proof (Hc D hid _ (sim_rst _ _ hid _ _ Hr1)) as K; rewrite inst_rst, Rh_id in K; exact (Pred.N0_elim _ _ _ _ _ _ _ _ (proj2 (proj1 Hn)) K).
    * pose proof (N0_cand D) as K; exact (conj (cand_rst _ _ hid _ K) (conj (cand_rst _ _ hid _ K) (fun X u t t' => conj (fun k => k) (fun k => k)))).
Qed.

(* U is predicative: a product over U is not one of its elements, unless it is a proposition *)
Theorem U_pred G (r : env G) B S : okenv r -> VAL G r (tProd (tSort set) B) _ (cL U_leaf G tt) S -> plh (El (Uc S)).
Proof.
intros Hr H; pose proof (VAL_inv _ _ _ _ _ _ H) as K; destruct S as [W c]; cbn [VALi Uc] in *.
destruct (LR_inv _ _ _ _ _ _ K) as [(o&A'&R&_)|(s0&G0&w0&Va&a&Ka&Vf&f&HF&_&_&HQ)]; [inversion R|].
destruct (LR_inv _ _ _ _ _ _ HF) as [(o&A'&R&_)|[_ HU]]; [inversion R|].
destruct c as [| | |? []|G G0' w0' Va' a' Ka' Vf' f'|]; try contradiction; [exact I|]; destruct HQ as [HQ|HQ]; [exact (proj1 (proj2 HQ))|exfalso].
pose proof (q_trans _ (cL U_leaf G tt) (rc w0 a) (rc w0' (El a')) HU (Q_i a (El a') (w := w0) (w' := w0') (proj1 HQ))) as K2; destruct a' as [| | |? []| |]; exact K2.
Qed.
(* nor is U *)
Theorem U_not_in_U G (r : env G) S : ~ VAL G r (tSort set) _ (cL U_leaf G tt) S.
Proof.
intros H; pose proof (VAL_inv _ _ _ _ _ _ H) as K; destruct S as [W c]; cbn [VALi Uc] in K.
destruct (LR_inv _ _ _ _ _ _ K) as [(o&A'&R&_)|[_ HU]]; [inversion R|]; destruct c as [| | |? []| |]; exact HU.
Qed.

Print Assumptions prop_pl. Print Assumptions PROP_in_U. Print Assumptions pi_PROP. Print Assumptions pi_U. Print Assumptions pi_elim. Print Assumptions U_pred. Print Assumptions U_not_in_U.
Print Assumptions renaming. Print Assumptions irr. Print Assumptions irr_sim. Print Assumptions lrPi_free. Print Assumptions LR_escape.
