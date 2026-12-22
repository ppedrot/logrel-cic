(* The substitution lemma at work. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes AccRel LR LRTest Subst Irr.

(* x : forall (X : U), X |- x PROP : PROP; its value is a candidate *)
Theorem app_PROP G (r : env G) t g : okenv r -> VAL G r t _ (PiUX G) g -> STB r t (PiUX G) g ->
  exists C : rel G, VAL G r (tApp t (tSort prop) set) _ (cT U_leaf G prop) C /\ STB r (tApp t (tSort prop) set) (cT U_leaf G prop) C.
Proof.
intros Hr Ht Hs; destruct (PROP_in_U G r) as [H1 H2]; eexists.
exact (application G r t (tSort prop) set G hid _ (cL U_leaf G tt) (vK _) _ (fun D w b (S : Uval D) _ => El (Uc S)) g (mkU (cT no_leaf G prop)) Hr (PiUX_ok G) Ht Hs H1 H2 (PROP_U G)).
Qed.
(* hence x PROP is a type of sort PROP *)
Corollary app_PROP_ty G (r : env G) t g : okenv r -> VAL G r t _ (PiUX G) g -> STB r t (PiUX G) g -> exists C, LR prop G r (tApp t (tSort prop) set) _ (cS U_leaf G C).
Proof. intros Hr Ht Hs; destruct (app_PROP G r t g Hr Ht Hs) as (C&H&_); exists C; exact (VAL_inv _ _ _ _ _ _ H). Qed.

(* instances of a family defined by large elimination: T 0 is PROP *)
Theorem elim_zero G (r : env G) : okenv r -> LR set G r Tt[tZero..] _ (cT U_leaf G prop).
Proof.
intros Hr; assert (Z : forall D (w : D ⊑ G), [Rh w tZero ⤳* tZero]) by (intros; reflexivity).
assert (Hs : STB r tZero (cN U_leaf G) vZ).
{ split; [exact (conj eq_refl (conj (inhabits (Z G hid)) (inhabits (Z G hid))))|]; intros D w r' _; exact (conj eq_refl (conj (inhabits (Z D w)) (inhabits (Z D w)))). }
apply (substitution set G r Tt tZero _ (cN U_leaf G) vZ _ (cT U_leaf G prop) Hr I (vlN _ _ _ _) Hs).
set (r1 := cons _ _); assert (Hr1 : okenv r1) by (apply sim_cons; [exact (conj I (proj1 Hs))|exact Hr]).
eapply lrRed; [apply rZ; exact (STB_var _ r1 0 Hr1)|]; apply lrProp; exact eq_refl.
Qed.
Print Assumptions app_PROP. Print Assumptions app_PROP_ty. Print Assumptions elim_zero.
