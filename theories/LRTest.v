(* PROP is an element of U, and U is predicative. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Import LR Subst Irr Valid Sem Rules.

(* PROP is an element of U *)
Theorem PROP_in_U G (r : env G) : VAL G r (tSort prop) _ (cL U_leaf G tt) (mkU (cT no_leaf G)) /\ STB r (tSort prop) (cL U_leaf G tt) (mkU (cT no_leaf G)).
Proof.
split; [constructor; apply lrProp; exact I|]; split; [exact (PROP_U G)|]; intros D w r' _; exact (PROP_U D).
Qed.
Lemma El_not_U G so V (c : scode so G V) : Q (cL U_leaf G tt) (El c) -> False.
Proof. destruct c as [| | | |? []| |]; exact (fun H => H). Qed.
Lemma El_pi G G0 (w0 : G ⊑ G0) so Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) s V (c : scode s G V) :
  Q (cL U_leaf G tt) (rc w0 a) -> Q (cPi G G0 w0 so a f) (El c) -> False.
Proof.
intros HU HQ; destruct c as [| | | |? []|G G0' w0' so' Va' a' Ka' Vf' f'|]; try contradiction.
change (Q (cPi G G0 w0 so a f) (cPi G G0' w0' so' (El a') (fun D w b v k => El (f' D w b v k)))) in HQ.
destruct (pi_dom _ _ _ _ _ _ _ _ HQ) as [<- Hd]; pose proof (Hd G hid) as Hd'; apply (El_not_U G _ _ (rc w0' a')); rewrite El_rc.
refine (q_trans (c1 := cL U_leaf G tt) (c2 := rc w0 a) (c3 := rc w0' (El a')) _ Hd'); exact HU.
Qed.
(* U is predicative: a product over U is not one of its elements *)
Theorem U_pred G (r : env G) so B S : okenv r -> ~ VAL G r (tProd (tSort set) so B) _ (cL U_leaf G tt) S.
Proof.
intros Hr H; pose proof (VAL_inv H) as K.
destruct (LR_inv K) as [(o&A'&R&_)|(G0&w0&Va&a&Ka&Vf&f&HF&_&_&HQ)]; [inversion R|].
destruct (LR_inv HF) as [(o&A'&R&_)|[_ HU]]; [inversion R|exact (El_pi _ _ _ _ _ _ _ _ _ _ _ _ HU HQ)].
Qed.
(* nor is U *)
Theorem U_not_in_U G (r : env G) S : ~ VAL G r (tSort set) _ (cL U_leaf G tt) S.
Proof.
intros H; pose proof (VAL_inv H) as K; destruct (LR_inv K) as [(o&A'&R&_)|[_ HU]]; [inversion R|exact (El_not_U _ _ _ _ HU)].
Qed.
Print Assumptions PROP_in_U. Print Assumptions U_pred. Print Assumptions U_not_in_U.
