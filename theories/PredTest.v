From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Import Pred.
Set Universe Polymorphism.
Arguments Ent {G}. Arguments cons {G}.
Definition PROP := tSort prop.

(* environment of a variable X : PROP *)
Lemma okE_X G X (C : val G (kT prop)) : cv X X -> isCand G C -> okE (Ent X (kT prop) tt C).
Proof. intros HX H; assert (T : tyv prop G X C) by (split; [exact H|discriminate]); split; [exact I|split; [exact HX|split; [exact T|split; [exact T|apply eqr_refl]]]]. Qed.
Lemma cv_var n : cv (tRel n) (tRel n). Proof. apply N0_esc, N0_var. Qed.
(* all variables are natural numbers: environments exist *)
Definition nats {G} : env G := fun n => Ent (tRel n) kS Nr tt.
Lemma nats_ok G : okenv (@nats G). Proof. intros n; split; [apply Nr_wf|apply nNe, N0_var]. Qed.

Lemma LRvar G (r : env G) n X (C : val G (kT prop)) : okE (Ent X (kT prop) tt C) -> r n = Ent X (kT prop) tt C -> LR G r (tRel n) kS C.
Proof. intros [H1 H2] Hr; eapply lrNe; [constructor; rewrite Hr; exact (eqs_refl _ (kT prop) _ _ _ H1 H2)|apply eqr_refl]. Qed.

(** 1. X : PROP |- Pi (P : X -> PROP) (x : X), P x : reducible, and it normalizes *)
Definition T : term := tProd (tProd (tRel 0) prop (tSort prop)) set (tProd (tRel 1) prop (tApp (tRel 1) (tRel 0) prop)).
Lemma pred G (r : env G) X (C : val G (kT prop)) : okenv r -> cv X X -> isCand G C ->
  exists P, LR G (cons (Ent X (kT prop) tt C) r) T kS P /\ CVS (cons (Ent X (kT prop) tt C) r) T.
Proof.
intros Hr HX HC; pose proof (okE_X _ _ _ HX HC) as HE; assert (H0 := okenv_cons _ _ _ HE Hr).
cut (exists P, LR G (cons (Ent X (kT prop) tt C) r) T kS P); [intros [P HP]; exists P; split; [exact HP|exact (LR_escape _ _ _ _ _ H0 HP)]|].
pose (d := mkSP (C : sem kS G) (fun D _ _ _ => tt) : sem (kA prop kS (kT prop)) G).
destruct (lrPi_free G _ (tRel 0) prop (tSort prop) kS (kT prop) d H0 (LRvar _ _ 0 X C HE eq_refl)) as [Hd HF].
{ intros; constructor. }
pose (s := fun D (w : D ≤ G) (b : term) (f : val D (kA prop kS (kT prop))) => mkSP (rst w C : sem kS D) (fun Y y (a : term) (_ : unit) => f Y y a tt : sem kS Y) : sem (kA prop kS kS) D).
assert (HB : forall D (w : D ≤ G) b f, Ok (rstS w d) b f ->
  LR D (cons (Ent b (kA prop kS (kT prop)) (rstS w d) f) (rste w (cons (Ent X (kT prop) tt C) r))) (tProd (tRel 1) prop (tApp (tRel 1) (tRel 0) prop)) kS (PiR (s D w b f))).
{ intros D w b f Hf.
  assert (Hen : okE (Ent b (kA prop kS (kT prop)) (rstS w d) f)) by now apply okE_ent.
  assert (H1 := okenv_cons _ _ _ Hen (okenv_rst _ _ w _ H0)).
  apply (lrPi_free D _ (tRel 1) prop (tApp (tRel 1) (tRel 0) prop) kS kS (s D w b f) H1).
  - exact (LRvar _ _ 1 _ _ (okE_rst _ _ w _ HE) eq_refl).
  - intros Y y a [] Ha.
    assert (Ha' : okE (Ent a kS (rstS y (dm (s D w b f))) tt)) by (split; [do 2 apply isCand_rst; exact HC|exact Ha]).
    assert (H2 := okenv_cons _ _ _ Ha' (okenv_rst _ _ y _ H1)).
    destruct (okE_rst _ _ y _ Hen) as [Hw1 Hf1].
    eapply lrNe; [|apply eqr_refl].
    eapply (neApp _ _ _ _ prop kS (kT prop) (rstS y (rstS w d)) (rstv y f) tt).
    + constructor; exact (eqs_refl _ _ _ _ _ Hw1 Hf1).
    + constructor.
    + exact (STB_var _ _ 0 H2).
    + cbn; rewrite idl. pose proof (proj1 Hf Y y a tt a tt Ha) as K; cbn in K.
      exact (eqs_refl _ (kT prop) _ _ _ I K). }
eexists; exact (proj2 (lrPi_free G _ _ set _ (kA prop kS (kT prop)) kS (mkSP d (fun D w b f => PiR (s D w b f)) : sem (kA set (kA prop kS (kT prop)) kS) G) H0 HF HB)).
Qed.

(** 2. arrow kinds contain lambdas: fun _ : N => N is a predicate over N *)
Lemma lam G : Ok (mkSP Nr (fun _ _ _ _ => tt) : sem (kA set kS (kT prop)) G) (tLambda tNat set tNat) (fun D _ _ _ => Nr).
Proof.
assert (H : forall D (w : D ≤ G) b, [tApp (R w (tLambda tNat set tNat)) b set ⤳* tNat]) by (intros; apply redalg_one_step; exact (BRed)).
assert (Hc : cv tNat tNat) by (apply cv_dnf; constructor).
split; [|split]; intros.
- split; [exact (cv_exp _ _ _ _ (H _ _ _) (H _ _ _) Hc)|split; [split; [apply Nr_wf|discriminate]|split; [split; [apply Nr_wf|discriminate]|apply eqr_refl]]].
- pose proof (R_red _ _ u _ _ (H _ w b)) as K; split; [exact (cv_exp _ _ _ _ K K Hc)|split; [split; [apply (Nr_wf X)|discriminate]|split; [split; [apply Nr_wf|discriminate]|apply eqr_refl]]].
- pose proof (R_red _ _ u _ _ (H _ w b)) as K; split; [exact (cv_exp _ _ _ _ K K Hc)|split; [split; [apply (Nr_wf X)|discriminate]|split; [split; [apply Nr_wf|discriminate]|apply eqr_refl]]].
Qed.

(** 3. a type by recursion: X : PROP, x : N |- tNatElim PROP X (fun _ Y => Y) x *)
Definition stp := tLambda tNat set (tLambda PROP set (tRel 0)).
Definition S0 := tNatElim set PROP (tRel 1) stp (tRel 0).
Definition envS {G} n X C (r : env G) := cons (Ent n kS Nr tt) (cons (Ent X (kT prop) tt C) r).
Lemma envS_ok G n X C (r : env G) : natr n n -> okenv r -> cv X X -> isCand G C -> okenv (envS n X C r).
Proof. intros Hn Hr HX HC; apply okenv_cons; [split; [apply Nr_wf|exact Hn]|apply okenv_cons; [now apply okE_X|exact Hr]]. Qed.
(* stuck when x is a variable: interpreted by the neutral terms *)
Lemma stuck G (r : env G) i X C : okenv r -> cv X X -> isCand G C -> LR G (envS (tRel i) X C r) S0 kS N0 /\ CVS (envS (tRel i) X C r) S0.
Proof.
intros Hr HX HC; pose proof (envS_ok G (tRel i) X C r (nNe _ _ (N0_var i)) Hr HX HC) as H0.
assert (HL : LR G (envS (tRel i) X C r) S0 kS N0); [|split; [exact HL|exact (LR_escape _ _ _ _ _ H0 HL)]].
eapply lrNe; [|apply eqr_refl].
apply (neStk _ _ _ _ _ _ (tRel i) (kT prop) (tt : sem (kT prop) G)); [exact (STB_var _ _ 0 H0)|reflexivity|exact whne_tRel|exact (lrSort _ _ prop _)| |exact (eqs_dv G (kT prop) tt tt I I I)].
apply CVS_i; [exact H0|]; intros D w r' H.
pose proof (eqp_E _ _ _ _ _ _ _ _ _ (H 0)) as Hx; pose proof (eqp_E _ _ _ _ _ _ _ _ _ (H 1)) as [HX' _].
destruct (natr_N _ _ (tRel (wk_to_ren (wk w) i)) Hx ltac:(reflexivity) ltac:(constructor)) as [m m' R1 R2 W1 W2 Hm].
eapply (cv_exp _ (tNatElim set PROP (R w X) stp m) _ (tNatElim set PROP (et (r' 1)) stp m')).
- exact (redalg_natElim R1).
- exact (redalg_natElim R2).
- assert (D0 : dnf PROP) by constructor; assert (D1 : dnf stp) by (unfold stp; repeat constructor).
  destruct (cv_dnf _ D0) as [K0], (cv_dnf _ D1) as [K1], HX' as [K2], Hm as [K3]; constructor; now apply eqNf_tNatElim.
Qed.
(* and it computes when x is a numeral: same type, relation of X *)
Lemma computes G (r : env G) X C : okenv r -> cv X X -> isCand G C -> LR G (envS (tSucc tZero) X C r) S0 kS C.
Proof.
intros Hr HX HC.
assert (Z0 : natr tZero tZero) by (apply nZ; reflexivity).
assert (Z1 : natr (tSucc tZero) (tSucc tZero)) by (eapply nS; [reflexivity|reflexivity|exact Z0]).
pose proof (envS_ok G _ X C r Z1 Hr HX HC) as H0; pose proof (okenv_cons _ _ _ (okE_num G _ Z0) H0) as H1.
eapply lrRed; [apply (rS _ _ _ _ _ tZero); [exact (STB_var _ _ 0 H0)|change ([tSucc tZero ⤳* tSucc tZero]); reflexivity]|].
eapply lrRed; [apply rApp, rBeta|]; eapply lrRed; [apply rBeta|].
eapply lrRed; [apply rZ; [exact (STB_var _ _ 0 H1)|change ([tZero ⤳* tZero]); reflexivity]|].
exact (LRvar _ _ 2 X C (okE_X _ _ _ HX HC) eq_refl).
Qed.
(* hence, by irrelevance, any other derivation gives the same relation *)
Lemma computes_u G (r : env G) X C k s : okenv r -> cv X X -> isCand G C -> LR G (envS (tSucc tZero) X C r) S0 k s -> eqI (C : sem kS G) k s.
Proof.
intros Hr HX HC H; eapply (proj1 irr); [exact (computes G r X C Hr HX HC)| |exact H].
apply envS_ok; auto; eapply nS; [reflexivity|reflexivity|apply nZ; reflexivity].
Qed.

(** 4. impredicativity: Pi (X : PROP), X -> X and Pi (X : PROP), X *)
Definition sB {G} (B : forall D, D ≤ G -> val D (kT prop) -> sem kS D) : sem (kA set (kT prop) kS) G := mkSP (tt : sem (kT prop) G) (fun D w _ C => B D w C).
Lemma bot G (r : env G) : okenv r -> wf (sB (G := G) (fun D _ C => C)) /\ LR G r (tProd PROP set (tRel 0)) kS (PiR (sB (G := G) (fun D _ C => C))).
Proof.
intros Hr; apply (lrPi_free G r PROP set (tRel 0) (kT prop) kS (sB (fun D _ C => C)) Hr); [constructor|].
intros D w b C Hb; exact (LRvar _ _ 0 b C (conj I Hb) eq_refl).
Qed.
(* two related inhabitants of Pi (X : PROP), X are stuck as soon as they are applied *)
Lemma bot_stuck G (r : env G) k s t t' : okenv r -> LR G r (tProd PROP set (tRel 0)) k s -> eqI (PiR (sB (G := G) (fun D _ C => C))) k s /\
  (PiR (sB (G := G) (fun D _ C => C)) G idw t t' -> N0r (tApp t tNat set) (tApp t' tNat set)).
Proof.
intros Hr H; destruct (bot G r Hr) as [Hw Hb]; split; [exact (proj1 irr _ _ _ _ _ Hb _ _ Hr H)|]; intros Ht.
assert (HN : Ok (rstS (idw @@ idw) (dm (sB (G := G) (fun D _ C => C)))) tNat (N0 : val G (kT prop))) by (split; [apply cv_dnf; constructor|split; [split; [apply N0_cand|discriminate]|split; [split; [apply N0_cand|discriminate]|apply eqr_refl]]]).
pose proof (proj1 (PiR_spec _ _ _ _ Hw G idw t t') Ht G idw tNat N0 tNat N0 HN) as K; rewrite !R_id in K; exact K.
Qed.
Definition sI {G} : sem (kA set (kT prop) kS) G := sB (fun D _ C => PiR (mkSP (C : sem kS D) (fun Y y _ (_ : unit) => rst y C : sem kS Y) : sem (kA prop kS kS) D)).
Definition idt := tLambda PROP set (tLambda (tRel 0) prop (tRel 0)).
Lemma idty G (r : env G) : okenv r -> wf (sI (G := G)) /\ LR G r (tProd PROP set (tProd (tRel 0) prop (tRel 1))) kS (PiR sI) /\ PiR (sI (G := G)) G idw idt idt.
Proof.
intros Hr.
assert (H : wf (sI (G := G)) /\ LR G r (tProd PROP set (tProd (tRel 0) prop (tRel 1))) kS (PiR sI)).
{ apply (lrPi_free G r PROP set _ (kT prop) kS sI Hr); [constructor|].
  intros D w b C Hb; pose proof (conj I Hb : okE (Ent b (kT prop) (tt : sem (kT prop) D) C)) as He.
  refine (proj2 (lrPi_free D _ (tRel 0) prop (tRel 1) kS kS (mkSP (C : sem kS D) (fun Y y _ (_ : unit) => rst y C : sem kS Y)) (okenv_cons _ _ _ He (okenv_rst _ _ w _ Hr)) (LRvar _ _ 0 b C He eq_refl) _)).
  intros Y y a v Ha; exact (LRvar _ _ 1 _ _ (okE_rst _ _ y _ He) eq_refl). }
split; [exact (proj1 H)|split; [exact (proj2 H)|]].
apply (PiR_spec _ _ _ _ (proj1 H)); intros X u b C b' C' Hb.
pose proof (proj1 (proj1 (proj2 Hb))) as HC.
assert (Hw : wf (mkSP (C : sem kS X) (fun Y y _ (_ : unit) => rst y C : sem kS Y) : sem (kA prop kS kS) X)).
{ split; [exact HC|split; [|split]]; intros; [now apply isCand_rst|apply eqr_refl|]; intros Z z a a'; cbn; unfold rst; now rewrite assoc. }
assert (Q : forall b0 : term, [tApp (R u idt) b0 set ⤳* tLambda b0 prop (tRel 0)]) by (intros; apply redalg_one_step; exact BRed).
apply (c_exp (PiR_wf _ _ _ _ Hw) _ (Q b) (Q b')).
apply (PiR_spec _ _ _ _ Hw); intros Y y a [] a' [] Ha; cbn in Ha |- *; unfold rst in *; rewrite ?idl, ?idr in *.
eapply (c_exp HC); [apply redalg_one_step; exact BRed|apply redalg_one_step; exact BRed|exact Ha].
Qed.

(** 5. U *)
(* A : U |- A -> PROP, and the family [fun _ => A] over a type of U *)
Lemma okE_U G A (C : val G (kT set)) : cv A A -> isCand G C -> small G A C -> okE (Ent A (kT set) tt C).
Proof. intros HX H Hs; assert (T : tyv set G A C) by now split. split; [exact I|split; [exact HX|split; [exact T|split; [exact T|apply eqr_refl]]]]. Qed.
Lemma LRvarU G (r : env G) n A (C : val G (kT set)) : okE (Ent A (kT set) tt C) -> r n = Ent A (kT set) tt C -> LR G r (tRel n) kS C.
Proof. intros [H1 H2] Hr; eapply lrNe; [constructor; rewrite Hr; exact (eqs_refl _ (kT set) _ _ _ H1 H2)|apply eqr_refl]. Qed.
Definition sIU {G} : sem (kA set (kT set) kS) G := mkSP (tt : sem (kT set) G)
  (fun D w _ (C : val D (kT set)) => PiR (mkSP (C : sem kS D) (fun Y y (_ : term) (_ : unit) => rst y C : sem kS Y) : sem (kA set kS kS) D)).
(* Pi (A : U), A -> A is reducible, with the expected relation, and normalizes *)
Lemma polyU G (r : env G) : okenv r -> LR G r (tProd U set (tProd (tRel 0) set (tRel 1))) kS (PiR sIU) /\ CVS r (tProd U set (tProd (tRel 0) set (tRel 1))).
Proof.
intros Hr.
assert (H : LR G r (tProd U set (tProd (tRel 0) set (tRel 1))) kS (PiR sIU)); [|split; [exact H|exact (LR_escape _ _ _ _ _ Hr H)]].
refine (proj2 (lrPi_free G r U set _ (kT set) kS sIU Hr (lrSort _ _ _ _) _)).
intros D w b C Hb; pose proof (conj I Hb : okE (Ent b (kT set) (tt : sem (kT set) D) C)) as He.
refine (proj2 (lrPi_free D _ (tRel 0) set (tRel 1) kS kS (mkSP (C : sem kS D) (fun Y y (_ : term) (_ : unit) => rst y C : sem kS Y)) (okenv_cons _ _ _ He (okenv_rst _ _ w _ Hr)) (LRvarU _ _ 0 b C He eq_refl) _)).
intros Y y a v Ha; exact (LRvarU _ _ 1 _ _ (okE_rst _ _ y _ He) eq_refl).
Qed.
(* its instance at N, by substitution: N -> N *)
Lemma polyU_N G (r : env G) : okenv r -> exists P, LR G r (tProd tNat set tNat) kS P.
Proof.
intros Hr; destruct (univ_nat G r Hr) as [HV HS].
pose proof (conj I (proj1 HS) : okE (Ent (inst r tNat) (kT set) (tt : sem (kT set) G) Nr)) as He.
eexists; refine (substitution G r (tProd (tRel 0) set (tRel 1)) tNat (kT set) tt Nr kS _ Hr I HV HS _).
refine (proj2 (lrPi_free G _ (tRel 0) set (tRel 1) kS kS (mkSP (Nr : sem kS G) (fun Y y (_ : term) (_ : unit) => rst y Nr : sem kS Y)) (okenv_cons _ _ _ He Hr) (LRvarU _ _ 0 _ _ He eq_refl) _)).
intros Y y a v Ha; exact (LRvarU _ _ 1 _ _ (okE_rst _ _ y _ He) eq_refl).
Qed.
(* large elimination into U: x : N |- tNatElim U N (fun _ Y => N -> Y) x, at x := 1 it is N -> N *)
Definition stU := tLambda tNat set (tLambda U set (tProd tNat set (tRel 1))).
Definition SU := tNatElim set U tNat stU (tRel 0).
Definition envN {G} n (r : env G) := cons (Ent n kS Nr tt) r.
Lemma elimU G (r : env G) : okenv r -> exists P, LR G (envN (tSucc tZero) r) SU kS P /\ LR G r (tProd tNat set tNat) kS P.
Proof.
intros Hr.
assert (Z0 : natr tZero tZero) by (apply nZ; reflexivity).
assert (Z1 : natr (tSucc tZero) (tSucc tZero)) by (eapply nS; [reflexivity|reflexivity|exact Z0]).
pose proof (okenv_cons _ _ _ (okE_num G _ Z1) Hr) as H0; pose proof (okenv_cons _ _ _ (okE_num G _ Z0) H0) as H1.
pose (s := mkSP (Nr : sem kS G) (fun Y y (_ : term) (_ : unit) => Nr : sem kS Y) : sem (kA set kS kS) G).
exists (PiR s); split.
- eapply lrRed; [apply (rS _ _ _ _ _ tZero); [exact (STB_var _ _ 0 H0)|change ([tSucc tZero ⤳* tSucc tZero]); reflexivity]|].
  eapply lrRed; [apply rApp, rBeta|]; eapply lrRed; [apply rBeta|].
  refine (proj2 (lrPi_free G _ tNat set _ kS kS s H1 (lrNat _ _ _ (eqr_refl _ _)) _)); intros D w b [] Hb.
  assert (H2 := okenv_cons _ (Ent b kS (rstS w (dm s)) tt) _ (okE_ent _ _ w _ _ _ _ (Nr_wf G : wf (Nr : sem kS G)) Hb) (okenv_rst _ _ w _ H1)).
  eapply lrRed; [apply rZ; [exact (STB_var _ _ 1 H2)|change ([tZero ⤳* tZero]); reflexivity]|].
  constructor; apply eqr_refl.
- refine (proj2 (lrPi_free G r tNat set tNat kS kS s Hr (lrNat _ _ _ (eqr_refl _ _)) _)); intros; constructor; apply eqr_refl.
Qed.
(* the universes are not elements of a universe *)
Lemma no_type_in_type G (r : env G) so st C : okenv r -> ~ VAL G r (tSort so) (kT st) tt C.
Proof.
intros Hr H; pose proof (eqI_kind _ _ _ _ _ (proj1 irr _ _ _ _ _ (lrSort G r so tt) _ _ Hr (VAL_inv _ _ _ _ _ _ H))) as e; discriminate e.
Qed.
Print Assumptions polyU. Print Assumptions polyU_N. Print Assumptions elimU. Print Assumptions no_type_in_type. Print Assumptions univ_nat.
Print Assumptions computes_u. Print Assumptions pred. Print Assumptions stuck. Print Assumptions bot_stuck. Print Assumptions idty. Print Assumptions lam.
Print Assumptions univ_sub. Print Assumptions substitution_iff.

(* a neutral A : U, and N -> A : U *)
Lemma arrU G (r : env G) : okenv r -> exists P, VAL G r (tProd tNat set tNat) (kT set) tt P /\ STB r (tProd tNat set tNat) (tt : sem (kT set) G) P.
Proof.
intros Hr; destruct (univ_nat G r Hr) as [H1 H2].
eexists; refine (set_pi G r tNat set tNat (mkSP (Nr : sem kS G) (fun Y y (_ : term) (_ : unit) => Nr : sem kS Y)) Hr H1 H2 _).
intros D w b v Hv; apply univ_nat, okenv_cons, okenv_rst, Hr; exact (okE_ent _ _ w _ _ _ _ (Nr_wf G : wf (Nr : sem kS G)) Hv).
Qed.
Print Assumptions arrU. Print Assumptions set_pi. Print Assumptions prop_pi. Print Assumptions set_iff. Print Assumptions prop_iff. Print Assumptions set_pred. Print Assumptions set_no_sort. Print Assumptions set_inv.
Print Assumptions irr_sim. Print Assumptions LR_escape. Print Assumptions lrPi_free.
