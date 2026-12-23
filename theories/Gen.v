(* The generic interface of typing over which the logical relation is defined, and the notions derived from it:
   well-formed contexts, presheaves of types, neutral terms, and numerals. It follows LogRel.GenericTyping, with two differences.
   - Judgements are propositions, as the logical relation is.
   - Conversions include the typing of both sides. The rules thus have as premises those conversions between instances which
     a syntactic proof would obtain by substitution: the model provides them, and instances need no substitution lemma. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
Set Universe Polymorphism.
Set Primitive Projections.

Notation shf t := (ren_term shift t).
(* the types that are not subject to eta *)
Definition pos A : Prop := inhabited (isPosType A).

Monomorphic Class GenTyping := {
  wfc : context -> Prop;                              (* well-formed contexts *)
  Tcv : context -> term -> term -> Prop;              (* convertible types *)
  ttm : context -> term -> term -> Prop;              (* [ttm G A t]: well-typed terms *)
  tcv : context -> term -> term -> term -> Prop;      (* [tcv G A t u]: convertible terms *)
  ncv : context -> term -> term -> term -> Prop;      (* [ncv G A n m]: convertible neutral terms *)
  trd : context -> term -> term -> term -> Prop;      (* [trd G A t u]: typed weak-head reduction *)
  (* contexts and weakenings *)
  wfc_nil : wfc ε;
  wfc_ext G A : Tcv G A A -> wfc (G ,, A @ set);
  Tcv_wk D G (w : D ≤ G) A B : wfc D -> Tcv G A B -> Tcv D (Pred.R w A) (Pred.R w B);
  ttm_wk D G (w : D ≤ G) A t : wfc D -> ttm G A t -> ttm D (Pred.R w A) (Pred.R w t);
  tcv_wk D G (w : D ≤ G) A t u : wfc D -> tcv G A t u -> tcv D (Pred.R w A) (Pred.R w t) (Pred.R w u);
  ncv_wk D G (w : D ≤ G) A t u : wfc D -> ncv G A t u -> ncv D (Pred.R w A) (Pred.R w t) (Pred.R w u);
  trd_wk D G (w : D ≤ G) A t u : wfc D -> trd G A t u -> trd D (Pred.R w A) (Pred.R w t) (Pred.R w u);
  (* structure *)
  Tcv_sym G A B : Tcv G A B -> Tcv G B A;
  Tcv_trans G A B C : Tcv G A B -> Tcv G B C -> Tcv G A C;
  ttm_conv G A B t : ttm G A t -> Tcv G A B -> ttm G B t;
  tcv_l G A t u : tcv G A t u -> ttm G A t;
  tcv_sym G A t u : tcv G A t u -> tcv G A u t;
  tcv_trans G A t u v : tcv G A t u -> tcv G A u v -> tcv G A t v;
  tcv_conv G A B t u : tcv G A t u -> Tcv G A B -> tcv G B t u;
  ncv_l G A t u : ncv G A t u -> ttm G A t;
  ncv_sym G A t u : ncv G A t u -> ncv G A u t;
  ncv_trans G A t u v : ncv G A t u -> ncv G A u v -> ncv G A t v;
  ncv_conv G A B t u : ncv G A t u -> Tcv G A B -> ncv G B t u;
  ncv_whne G A t u : ncv G A t u -> inhabited (whne t);
  ncv_tcv G A t u : pos A -> ncv G A t u -> tcv G A t u;
  trd_red G A t u : trd G A t u -> inhabited ([t ⤳* u]);
  trd_l G A t u : trd G A t u -> ttm G A t;
  trd_r G A t u : trd G A t u -> ttm G A u;
  trd_refl G A t : ttm G A t -> trd G A t t;
  trd_trans G A t u v : trd G A t u -> trd G A u v -> trd G A t v;
  trd_conv G A B t u : trd G A t u -> Tcv G A B -> trd G B t u;
  tcv_exp G A t t' u u' : trd G A t t' -> trd G A u u' -> tcv G A t' u' -> tcv G A t u;
  (* variables *)
  ncv_var G n A s : wfc G -> in_ctx G n A s -> ncv G A (tRel n) (tRel n);
  (* universes and base types *)
  Tcv_sort G s : wfc G -> Tcv G (tSort s) (tSort s);
  Tcv_tm G A B s : tcv G (tSort s) A B -> Tcv G A B;
  tcv_cum G A B : tcv G (tSort prop) A B -> tcv G (tSort set) A B;   (* cumulativity *)
  tcv_prop G : wfc G -> tcv G (tSort set) (tSort prop) (tSort prop);
  tcv_nat G : wfc G -> tcv G (tSort set) tNat tNat;
  tcv_zero G : wfc G -> tcv G tNat tZero tZero;
  tcv_succ G t u : tcv G tNat t u -> tcv G tNat (tSucc t) (tSucc u);
  tcv_empty G s : wfc G -> tcv G (tSort s) (tEmpty s) (tEmpty s);
  (* products *)
  Tcv_prod G A A' B B' : Tcv G A A' -> Tcv (G ,, A @ set) B B' -> Tcv (G ,, A' @ set) B' B' -> Tcv G (tProd A B) (tProd A' B');
  tcv_prodU G A A' sA B B' : tcv G (tSort sA) A A' -> tcv (G ,, A @ set) (tSort set) B B' -> tcv (G ,, A' @ set) (tSort set) B' B' ->
    tcv G (tSort set) (tProd A B) (tProd A' B');
  tcv_prodP G A A' B B' : Tcv G A A' -> tcv (G ,, A @ set) (tSort prop) B B' -> tcv (G ,, A' @ set) (tSort prop) B' B' ->
    tcv G (tSort prop) (tProd A B) (tProd A' B');
  ttm_lam G A B t : Tcv G A A -> Tcv (G ,, A @ set) B B -> ttm (G ,, A @ set) B t -> ttm G (tProd A B) (tLambda A t);
  ttm_app G A B f a : Tcv G A A -> Tcv (G ,, A @ set) B B -> ttm G (tProd A B) f -> ttm G A a -> ttm G (B[a..]) (tApp f a);
  tcv_eta G A B f g : Tcv G A A -> Tcv (G ,, A @ set) B B -> ttm G (tProd A B) f -> ttm G (tProd A B) g ->
    tcv (G ,, A @ set) B (tApp (shf f) (tRel 0)) (tApp (shf g) (tRel 0)) -> tcv G (tProd A B) f g;
  ncv_app G A B f g a b : Tcv G A A -> Tcv (G ,, A @ set) B B -> ncv G (tProd A B) f g -> tcv G A a b -> Tcv G (B[a..]) (B[b..]) ->
    ncv G (B[a..]) (tApp f a) (tApp g b);
  trd_app G A B f g a : Tcv G A A -> Tcv (G ,, A @ set) B B -> trd G (tProd A B) f g -> ttm G A a -> trd G (B[a..]) (tApp f a) (tApp g a);
  trd_beta G A B t a : Tcv G A A -> Tcv (G ,, A @ set) B B -> ttm (G ,, A @ set) B t -> ttm G A a -> ttm G (B[a..]) (t[a..]) ->
    trd G (B[a..]) (tApp (tLambda A t) a) (t[a..]);
  (* pairs *)
  Tcv_sig G A A' B B' : Tcv G A A' -> Tcv (G ,, A @ set) B B' -> Tcv (G ,, A' @ set) B' B' -> Tcv G (tSig A B) (tSig A' B');
  tcv_sig G A A' sA B B' sB : tcv G (tSort sA) A A' -> tcv (G ,, A @ set) (tSort sB) B B' -> tcv (G ,, A' @ set) (tSort sB) B' B' ->
    tcv G (tSort set) (tSig A B) (tSig A' B');
  ttm_pair G A B a b : Tcv G A A -> Tcv (G ,, A @ set) B B -> ttm G A a -> ttm G (B[a..]) b -> ttm G (tSig A B) (tPair A B a b);
  ttm_fst G A B p : Tcv G A A -> Tcv (G ,, A @ set) B B -> ttm G (tSig A B) p -> ttm G A (tFst p);
  ttm_snd G A B p : Tcv G A A -> Tcv (G ,, A @ set) B B -> ttm G (tSig A B) p -> ttm G (B[(tFst p)..]) (tSnd p);
  tcv_etaS G A B p q : Tcv G A A -> Tcv (G ,, A @ set) B B -> ttm G (tSig A B) p -> ttm G (tSig A B) q ->
    tcv G A (tFst p) (tFst q) -> tcv G (B[(tFst p)..]) (tSnd p) (tSnd q) -> tcv G (tSig A B) p q;
  ncv_fst G A B p q : Tcv G A A -> Tcv (G ,, A @ set) B B -> ncv G (tSig A B) p q -> ncv G A (tFst p) (tFst q);
  ncv_snd G A B p q : Tcv G A A -> Tcv (G ,, A @ set) B B -> ncv G (tSig A B) p q -> Tcv G (B[(tFst p)..]) (B[(tFst q)..]) ->
    ncv G (B[(tFst p)..]) (tSnd p) (tSnd q);
  trd_fst G A B p q : Tcv G A A -> Tcv (G ,, A @ set) B B -> trd G (tSig A B) p q -> trd G A (tFst p) (tFst q);
  trd_snd G A B p q : Tcv G A A -> Tcv (G ,, A @ set) B B -> trd G (tSig A B) p q -> Tcv G (B[(tFst p)..]) (B[(tFst q)..]) ->
    trd G (B[(tFst p)..]) (tSnd p) (tSnd q);
  trd_fstb G A B a b : Tcv G A A -> Tcv (G ,, A @ set) B B -> ttm G A a -> ttm G (B[a..]) b -> trd G A (tFst (tPair A B a b)) a;
  trd_sndb G A B a b : Tcv G A A -> Tcv (G ,, A @ set) B B -> ttm G A a -> ttm G (B[a..]) b -> Tcv G (B[a..]) (B[(tFst (tPair A B a b))..]) ->
    trd G (B[(tFst (tPair A B a b))..]) (tSnd (tPair A B a b)) b;
  (* elimination of natural numbers *)
  ncv_natElim G P P' a a' b b' n n' : Tcv (G ,, tNat @ set) P P' -> Tcv G (P[tZero..]) (P'[tZero..]) -> Tcv G (elimSuccHypTy P) (elimSuccHypTy P') ->
    tcv G (P[tZero..]) a a' -> tcv G (elimSuccHypTy P) b b' -> ncv G tNat n n' -> Tcv G (P[n..]) (P'[n'..]) ->
    ncv G (P[n..]) (tNatElim P a b n) (tNatElim P' a' b' n');
  trd_natElim G P a b n n' : Tcv (G ,, tNat @ set) P P -> ttm G (P[tZero..]) a -> ttm G (elimSuccHypTy P) b -> trd G tNat n n' ->
    Tcv G (P[n..]) (P[n'..]) -> trd G (P[n..]) (tNatElim P a b n) (tNatElim P a b n');
  trd_natElimZ G P a b : Tcv (G ,, tNat @ set) P P -> ttm G (P[tZero..]) a -> ttm G (elimSuccHypTy P) b -> trd G (P[tZero..]) (tNatElim P a b tZero) a;
  trd_natElimS G P a b n : Tcv (G ,, tNat @ set) P P -> ttm G (P[tZero..]) a -> ttm G (elimSuccHypTy P) b -> ttm G tNat n ->
    ttm G (P[(tSucc n)..]) (tApp (tApp b n) (tNatElim P a b n)) -> trd G (P[(tSucc n)..]) (tNatElim P a b (tSucc n)) (tApp (tApp b n) (tNatElim P a b n));
  (* elimination of the empty types *)
  ncv_emptyElim G s P P' e e' : Tcv (G ,, tEmpty s @ set) P P' -> ncv G (tEmpty s) e e' -> Tcv G (P[e..]) (P'[e'..]) -> ncv G (P[e..]) (tEmptyElim P e) (tEmptyElim P' e');
  trd_emptyElim G s P e e' : Tcv (G ,, tEmpty s @ set) P P -> trd G (tEmpty s) e e' -> Tcv G (P[e..]) (P[e'..]) -> trd G (P[e..]) (tEmptyElim P e) (tEmptyElim P e');
  (* accessibility; in the last rule, the annotations of the introduction differ from those of the eliminator *)
  tcv_acc G A A' R R' x x' : Tcv G A A' -> tcv G (accRelTy A) R R' -> tcv G A x x' -> tcv G (tSort prop) (tAcc A R x) (tAcc A' R' x');
  tcv_accIntro G A A' R R' x x' f f' : Tcv G A A' -> tcv G (accRelTy A) R R' -> tcv G A x x' -> Tcv G (accInvTy A R x) (accInvTy A' R' x') ->
    tcv G (accInvTy A R x) f f' -> tcv G (tAcc A R x) (tAccIntro A R x f) (tAccIntro A' R' x' f');
  ncv_accElim G A A' R R' P P' F F' x x' p p' : Tcv G A A' -> tcv G (accRelTy A) R R' ->
    Tcv (G ,, A @ set ,, accMotTy A R @ set) P P' -> Tcv (G ,, A' @ set ,, accMotTy A' R' @ set) P' P' ->
    Tcv G (elimAccHypTy A R P) (elimAccHypTy A' R' P') -> tcv G (elimAccHypTy A R P) F F' -> tcv G A x x' -> ncv G (tAcc A R x) p p' ->
    Tcv G (P[p .: x..]) (P'[p' .: x'..]) -> ncv G (P[p .: x..]) (tAccElim A R P F x p) (tAccElim A' R' P' F' x' p');
  trd_accElim G A R P F x p p' : Tcv G A A -> ttm G (accRelTy A) R -> Tcv (G ,, A @ set ,, accMotTy A R @ set) P P -> ttm G (elimAccHypTy A R P) F ->
    ttm G A x -> trd G (tAcc A R x) p p' -> Tcv G (P[p .: x..]) (P[p' .: x..]) -> trd G (P[p .: x..]) (tAccElim A R P F x p) (tAccElim A R P F x p');
  trd_accBeta G A R P F x A1 R1 x1 f : Tcv G A A1 -> tcv G (accRelTy A) R R1 -> tcv G A x x1 -> Tcv (G ,, A @ set ,, accMotTy A R @ set) P P ->
    ttm G (elimAccHypTy A R P) F -> ttm G (accInvTy A R x) f -> Tcv G (accInvTy A R x) (accInvTy A1 R1 x1) ->
    Tcv G (P[(tAccIntro A R x f) .: x..]) (P[(tAccIntro A1 R1 x1 f) .: x..]) -> ttm G (P[(tAccIntro A R x f) .: x..]) (accRed A R P F x f) ->
    trd G (P[(tAccIntro A1 R1 x1 f) .: x..]) (tAccElim A R P F x (tAccIntro A1 R1 x1 f)) (accRed A R P F x f);
  (* equality; likewise for the annotations of reflexivity *)
  tcv_id G A A' x x' y y' : Tcv G A A' -> tcv G A x x' -> tcv G A y y' -> tcv G (tSort prop) (tId A x y) (tId A' x' y');
  tcv_rfl G A A' x x' : Tcv G A A' -> tcv G A x x' -> tcv G (tId A x x) (tRefl A x) (tRefl A' x');
  ncv_idElim G A A' x x' P P' h h' y y' e e' : Tcv G A A' -> tcv G A x x' ->
    Tcv (G ,, A @ set ,, idMotTy A x @ set) P P' -> Tcv (G ,, A' @ set ,, idMotTy A' x' @ set) P' P' ->
    Tcv G (P[(tRefl A x) .: x..]) (P'[(tRefl A' x') .: x'..]) -> tcv G (P[(tRefl A x) .: x..]) h h' -> tcv G A y y' -> ncv G (tId A x y) e e' ->
    Tcv G (P[e .: y..]) (P'[e' .: y'..]) -> ncv G (P[e .: y..]) (tIdElim A x P h y e) (tIdElim A' x' P' h' y' e');
  trd_idElim G A x P h y e e' : Tcv G A A -> ttm G A x -> Tcv (G ,, A @ set ,, idMotTy A x @ set) P P -> ttm G (P[(tRefl A x) .: x..]) h ->
    ttm G A y -> trd G (tId A x y) e e' -> Tcv G (P[e .: y..]) (P[e' .: y..]) -> trd G (P[e .: y..]) (tIdElim A x P h y e) (tIdElim A x P h y e');
  trd_idBeta G A x P h y A1 z : Tcv G A A1 -> tcv G A x z -> tcv G A x y -> Tcv (G ,, A @ set ,, idMotTy A x @ set) P P ->
    ttm G (P[(tRefl A x) .: x..]) h -> Tcv G (P[(tRefl A x) .: x..]) (P[(tRefl A1 z) .: y..]) ->
    trd G (P[(tRefl A1 z) .: y..]) (tIdElim A x P h y (tRefl A1 z)) h;
}.

Section Derived.
Context {GT : GenTyping}.
Lemma Tcv_l G A B : Tcv G A B -> Tcv G A A. Proof. intros H; exact (Tcv_trans _ _ _ _ H (Tcv_sym _ _ _ H)). Qed.
Lemma Tcv_r G A B : Tcv G A B -> Tcv G B B. Proof. intros H; exact (Tcv_l _ _ _ (Tcv_sym _ _ _ H)). Qed.
Lemma tcv_refl G A t u : tcv G A t u -> tcv G A t t. Proof. intros H; exact (tcv_trans _ _ _ _ _ H (tcv_sym _ _ _ _ H)). Qed.
Lemma tcv_r G A t u : tcv G A t u -> ttm G A u. Proof. intros H; exact (tcv_l _ _ _ _ (tcv_sym _ _ _ _ H)). Qed.
Lemma ncv_r G A t u : ncv G A t u -> ttm G A u. Proof. intros H; exact (ncv_l _ _ _ _ (ncv_sym _ _ _ _ H)). Qed.
Lemma ncv_whne_r G A t u : ncv G A t u -> inhabited (whne u). Proof. intros H; exact (ncv_whne _ _ _ _ (ncv_sym _ _ _ _ H)). Qed.
(* a term is convertible to its reducts *)
Lemma trd_cv G A t u : trd G A t u -> tcv G A u u -> tcv G A t u.
Proof. intros H K; exact (tcv_exp _ _ _ _ _ _ H (trd_refl _ _ _ (trd_r _ _ _ _ H)) K). Qed.
Lemma trd_cv2 G A t t' u u' : trd G A t t' -> trd G A u u' -> tcv G A t u -> tcv G A t' t' -> tcv G A u' u' -> tcv G A t' u'.
Proof. intros H H' K L L'; exact (tcv_trans _ _ _ _ _ (tcv_sym _ _ _ _ (trd_cv _ _ _ _ H L)) (tcv_trans _ _ _ _ _ K (trd_cv _ _ _ _ H' L'))). Qed.

(** * Terms that reduce to neutral ones *)
Inductive N0r G A t t' : Prop := N0i n n' : trd G A t n -> trd G A t' n' -> ncv G A n n' -> N0r G A t t'.
Lemma N0_sym G A t t' : N0r G A t t' -> N0r G A t' t.
Proof. intros [n n' H H' K]; exact (N0i _ _ _ _ n' n H' H (ncv_sym _ _ _ _ K)). Qed.
Lemma N0_trans G A t t' t'' : N0r G A t t' -> N0r G A t' t'' -> N0r G A t t''.
Proof.
intros [n n' H H' K] [m m' L L' M]; pose proof (trd_red _ _ _ _ H') as [R]; pose proof (trd_red _ _ _ _ L) as [R'].
pose proof (ncv_whne_r _ _ _ _ K) as [W]; pose proof (ncv_whne _ _ _ _ M) as [W'].
pose proof (Pred.wh_det _ _ _ R R' (whnf_whne W) (whnf_whne W')); subst; exact (N0i _ _ _ _ n m' H L' (ncv_trans _ _ _ _ _ K M)).
Qed.
Lemma N0_exp G A t t1 t' t1' : trd G A t t1 -> trd G A t' t1' -> N0r G A t1 t1' -> N0r G A t t'.
Proof. intros H H' [n n' L L' K]; exact (N0i _ _ _ _ n n' (trd_trans _ _ _ _ _ H L) (trd_trans _ _ _ _ _ H' L') K). Qed.
Lemma N0_conv G A B t t' : N0r G A t t' -> Tcv G A B -> N0r G B t t'.
Proof. intros [n n' H H' K] E; exact (N0i _ _ _ _ n n' (trd_conv _ _ _ _ _ H E) (trd_conv _ _ _ _ _ H' E) (ncv_conv _ _ _ _ _ K E)). Qed.
Lemma N0_ne G A t t' : ncv G A t t' -> N0r G A t t'.
Proof. intros H; exact (N0i _ _ _ _ t t' (trd_refl _ _ _ (ncv_l _ _ _ _ H)) (trd_refl _ _ _ (ncv_r _ _ _ _ H)) H). Qed.
Lemma N0_l G A t t' : N0r G A t t' -> ttm G A t. Proof. intros [n n' H _ _]; exact (trd_l _ _ _ _ H). Qed.
Lemma N0_whd G A t t' : N0r G A t t' -> exists n n', inhabited ([t ⤳* n]) /\ inhabited ([t' ⤳* n']) /\ inhabited (whne n) /\ inhabited (whne n').
Proof.
intros [n n' H H' K]; exists n, n'; split; [exact (trd_red _ _ _ _ H)|split; [exact (trd_red _ _ _ _ H')|split; [exact (ncv_whne _ _ _ _ K)|exact (ncv_whne_r _ _ _ _ K)]]].
Qed.
(* they are convertible at types without eta *)
Lemma N0_esc G A P t t' : Tcv G A P -> pos P -> N0r G A t t' -> tcv G A t t'.
Proof.
intros E HP [n n' H H' K]; exact (tcv_exp _ _ _ _ _ _ H H' (tcv_conv _ _ _ _ _ (ncv_tcv _ _ _ _ HP (ncv_conv _ _ _ _ _ K E)) (Tcv_sym _ _ _ E))).
Qed.
Lemma N0_wk D G (w : D ≤ G) A t t' : wfc D -> N0r G A t t' -> N0r D (Pred.R w A) (Pred.R w t) (Pred.R w t').
Proof. intros HD [n n' H H' K]; exists (Pred.R w n) (Pred.R w n'); [now apply trd_wk|now apply trd_wk|now apply ncv_wk]. Qed.
(* a type which is a neutral term of a universe *)
Lemma N0_pos G s t t' : N0r G (tSort s) t t' -> exists P, pos P /\ Tcv G t P.
Proof.
intros [n n' H H' K]; pose proof (ncv_whne _ _ _ _ K) as [W]; exists n; split; [constructor; now constructor|].
assert (L : tcv G (tSort s) n n) by (refine (tcv_refl _ _ _ _ (ncv_tcv _ _ _ _ _ K)); constructor; constructor).
exact (Tcv_tm _ _ _ _ (trd_cv _ _ _ _ H L)).
Qed.

(** * Numerals carry a value, on which families of codes can be computed *)
End Derived.
Inductive num := vZ | vS (n : num) | vN.
Section Num.
Context {GT : GenTyping}.
Fixpoint nrel G (v : num) (t t' : term) : Prop := match v with
| vZ => trd G tNat t tZero /\ trd G tNat t' tZero
| vS v => exists m m', trd G tNat t (tSucc m) /\ trd G tNat t' (tSucc m') /\ nrel G v m m'
| vN => N0r G tNat t t' end.
Lemma nrel_sym G v : forall t t', nrel G v t t' -> nrel G v t' t.
Proof.
induction v as [|v IH|]; cbn; intros t t'; [intros [H H']; now split|intros (m&m'&H&H'&K); exists m', m; auto|apply N0_sym].
Qed.
Lemma nrel_trans G v : forall t t' t'', nrel G v t t' -> nrel G v t' t'' -> nrel G v t t''.
Proof.
induction v as [|v IH|]; cbn; intros t t' t''; [intros [H _] [_ H']; now split| |apply N0_trans].
intros (m&m'&H&H'&K) (n&n'&L&L'&M); exists m, n'; split; [exact H|split; [exact L'|]].
apply trd_red in H', L; destruct H' as [H'], L as [L].
pose proof (Pred.wh_det _ _ _ H' L ltac:(constructor) ltac:(constructor)) as e; injection e; intros; subst; now apply (IH _ n).
Qed.
Lemma nrel_exp G v t t1 t' t1' : trd G tNat t t1 -> trd G tNat t' t1' -> nrel G v t1 t1' -> nrel G v t t'.
Proof.
intros H H'; destruct v; cbn; [intros [K K']|intros (m&m'&K&K'&L); exists m, m'|now apply N0_exp].
- split; eapply trd_trans; eassumption.
- split; [eapply trd_trans; eassumption|split; [eapply trd_trans; eassumption|exact L]].
Qed.
Lemma nrel_esc G v : wfc G -> forall t t', nrel G v t t' -> tcv G tNat t t'.
Proof.
intros HG; induction v as [|v IH|]; cbn; intros t t'.
- intros [H H']; exact (tcv_exp _ _ _ _ _ _ H H' (tcv_zero _ HG)).
- intros (m&m'&H&H'&K); exact (tcv_exp _ _ _ _ _ _ H H' (tcv_succ _ _ _ (IH _ _ K))).
- apply (N0_esc G tNat tNat); [exact (Tcv_tm _ _ _ _ (tcv_nat _ HG))|constructor; constructor].
Qed.
Lemma nrel_wk D G (w : D ≤ G) v : wfc D -> forall t t', nrel G v t t' -> nrel D v (Pred.R w t) (Pred.R w t').
Proof.
intros HD; induction v as [|v IH|]; cbn; intros t t'; [intros [H H']|intros (m&m'&H&H'&K); exists (Pred.R w m), (Pred.R w m')|].
- split; [exact (trd_wk _ _ w _ _ _ HD H)|exact (trd_wk _ _ w _ _ _ HD H')].
- split; [exact (trd_wk _ _ w _ _ _ HD H)|split; [exact (trd_wk _ _ w _ _ _ HD H')|exact (IH _ _ K)]].
- exact (N0_wk _ _ w tNat _ _ HD).
Qed.
End Num.
