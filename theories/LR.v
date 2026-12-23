(* The logical relation over dependent codes: transport and irrelevance. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Export Env.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, sc, bot, bot_dec).
Set Universe Polymorphism.
Set Primitive Projections.
Unset Universe Polymorphism.

(** * Terms with related normal forms in all related environments *)
Definition CVS {G} (r : env G) t := forall D (w : D ⊑ G) r', sim (rste w r) r' -> cv D (Rh w (inst r t)) (inst r' t).
Lemma CVS_i G (r : env G) t : okenv r -> CVS r t -> cv G (inst r t) (inst r t).
Proof. intros Hr H; pose proof (H G hid _ (sim_rst _ _ hid _ _ Hr)) as K; rewrite inst_rst, Rh_id in K; exact K. Qed.
Lemma CVS_ren D G (w : D ⊑ G) x (r : env G) r' t : okenv r -> REN w x r r' -> CVS r t -> CVS r' (ren_term x t).
Proof.
intros Hr H Ht X u r1 Hu.
pose proof (Ht D w _ H) as K1; pose proof (Ht X (u ∘ w) _ (REN_step _ _ _ u w x r r' r1 Hr H Hu)) as K2.
rewrite !inst_x; rewrite <- Rh_comp in K2; exact (cv_trans _ _ _ (cv_sym _ _ (cv_Rh _ _ u _ _ K1)) K2).
Qed.
Lemma STB_CVS G (r : env G) t V (c : bcode set G V) v : wf c -> STB r t c v -> CVS r t.
Proof. intros Hc [_ H] D w r' Hr; exact (escape _ _ _ (Q_rst _ _ _ _ _ _ w Hc) (H D w r' Hr)). Qed.
(* terms with scoped instances: this is not implied by the fact that they reduce to scoped terms *)
Definition SC {G} (r : env G) t := forall D (w : D ⊑ G) r', sim (rste w r) r' -> sc D (inst r' t).
Lemma SC_i G (r : env G) t : okenv r -> SC r t -> sc G (inst r t).
Proof. intros Hr H; pose proof (H G hid _ (sim_rst _ _ hid _ _ Hr)) as K; rewrite inst_rst, Rh_id in K; exact K. Qed.
Lemma SC_ren D G (w : D ⊑ G) x (r : env G) r' t : okenv r -> REN w x r r' -> SC r t -> SC r' (ren_term x t).
Proof. intros Hr H Ht X u r1 Hu; rewrite inst_x; exact (Ht X (u ∘ w) _ (REN_step _ _ _ u w x r r' r1 Hr H Hu)). Qed.
Lemma CVS_SC G (r : env G) t : CVS r t -> SC r t.
Proof. intros H D w r' Hr; exact (proj1 (proj2 (H D w r' Hr))). Qed.
(* whether the endpoints of an equality are convertible, which decides whether its eliminator computes, does not depend on the environment *)
Definition CID {G} (r : env G) x y := CVS r x /\ CVS r y /\ cv G (inst r x) (inst r y).
Definition NID {G} (r : env G) x y := CVS r x /\ CVS r y /\ ~ cv G (inst r x) (inst r y).
Lemma cid_iff D G (w : D ⊑ G) (r : env G) r' x y : sim (rste w r) r' -> okenv r -> CVS r x -> CVS r y -> (cv G (inst r x) (inst r y) <-> cv D (inst r' x) (inst r' y)).
Proof.
intros H Hr Hx Hy; pose proof (Hx D w r' H) as Kx; pose proof (Hy D w r' H) as Ky; split; intros K.
- exact (cv_trans _ _ _ (cv_sym _ _ Kx) (cv_trans _ _ _ (cv_Rh _ _ w _ _ K) Ky)).
- refine (Basics.cv_ren_rev _ _ _ (CVS_i _ _ _ Hr Hx) (CVS_i _ _ _ Hr Hy) (cv_trans _ _ _ Kx (cv_trans _ _ _ K (cv_sym _ _ Ky)))).
Qed.
Lemma CID_ren D G (w : D ⊑ G) z (r : env G) r' x y : okenv r -> REN w z r r' -> CID r x y -> CID r' (ren_term z x) (ren_term z y).
Proof.
intros Hr H (Hx&Hy&K); split; [exact (CVS_ren _ _ w z r r' _ Hr H Hx)|split; [exact (CVS_ren _ _ w z r r' _ Hr H Hy)|]].
rewrite !inst_x; exact (proj1 (cid_iff _ _ w r (fun n => r' (z n)) x y H Hr Hx Hy) K).
Qed.
Lemma NID_ren D G (w : D ⊑ G) z (r : env G) r' x y : okenv r -> REN w z r r' -> NID r x y -> NID r' (ren_term z x) (ren_term z y).
Proof.
intros Hr H (Hx&Hy&K); split; [exact (CVS_ren _ _ w z r r' _ Hr H Hx)|split; [exact (CVS_ren _ _ w z r r' _ Hr H Hy)|]].
rewrite !inst_x; intros K'; exact (K (proj2 (cid_iff _ _ w r (fun n => r' (z n)) x y H Hr Hx Hy) K')).
Qed.

(** * Reduction of closures; the arguments of constructors come with their values *)
Notation shf := (ren_term shift).
Notation NRS r n v := (STB r n (cN U_leaf _) v).
Definition numE {G} (p : term × num) : ent G := Ent (fst p) (cN U_leaf G) (snd p).
Definition ext {G} (o : option (ent G)) (r : env G) : env G := match o with None => r | Some e => cons e r end.
Definition oko {G} (o : option (ent G)) := match o with None => True | Some e => okE e end.
Definition sh {G} (o : option (ent G)) (t : term) := match o with None => t | Some _ => shf t end.
Definition stp s P a b := tApp (tApp (shf b) (tRel 0) set) (tNatElim s (ren_term (upRen_term_term shift) P) (shf a) (shf b) (tRel 0)) s.
(* the eliminator of equality never looks at the proof, it compares the endpoints *)
Inductive red {G} (r : env G) : term -> option (ent G) -> term -> Prop :=
| rBeta A s t a : red r (tApp (tLambda A s t) a s) None (t[a..])
| rApp f o f' u s : red r f o f' -> red r (tApp f u s) o (tApp f' (sh o u) s)
| rZ s P a b n : NRS r n vZ -> red r (tNatElim s P a b n) None a
| rS s P a b n m v : NRS r n (vS v) -> inhabited ([inst r n ⤳* tSucc m]) -> red r (tNatElim s P a b n) (Some (numE (m, v))) (stp s P a b)
| rR A x P hr y e : CID r x y -> red r (tIdElim A x P hr y e) None hr
| rF A B a b : red r (tFst (tPair A B a b)) None a
| rG A B a b : red r (tSnd (tPair A B a b)) None b
| rFc p o p' : red r p o p' -> red r (tFst p) o (tFst p')
| rGc p o p' : red r p o p' -> red r (tSnd p) o (tSnd p').
Lemma NRS_uniq G (r : env G) n v v' : NRS r n v -> NRS r n v' -> v = v'.
Proof. intros [[_ H] _] [[_ H'] _]; exact (nrel_uniq _ _ _ _ _ _ H H'). Qed.
(* reduction is deterministic *)
Lemma red_det G (r : env G) A o A' : red r A o A' -> forall o' A'', red r A o' A'' -> o = o' /\ A' = A''.
Proof.
induction 1 as [| | | | | | | |]; intros o' A'' H'; inversion H'; subst; try (split; reflexivity).
all: try match goal with H : red _ (tLambda _ _ _) _ _ |- _ => solve [inversion H] | H : red _ (tPair _ _ _ _) _ _ |- _ => solve [inversion H] end.
1: match goal with K : red _ f _ _ |- _ => destruct (IHred _ _ K) as [-> ->]; split; reflexivity end.
all: try match goal with K : NRS _ ?n ?a, K' : NRS _ ?n ?b |- _ => assert_fails (constr_eq a b); pose proof (NRS_uniq _ _ _ _ _ K K') as e; try discriminate e; injection e; intros; subst end.
- match goal with K : inhabited ([inst _ _ ⤳* ?a]), K' : inhabited ([inst _ _ ⤳* ?b]) |- _ => assert_fails (constr_eq a b); destruct K as [K], K' as [K'];
  pose proof (Basics.wh_det _ _ _ K K' ltac:(constructor) ltac:(constructor)) as e'; injection e'; intros; subst; split; reflexivity end.
- match goal with K : red _ _ ?o1 ?q |- _ = ?o1 /\ _ = tFst ?q => destruct (IHred _ _ K) as [-> ->]; split; reflexivity end.
- match goal with K : red _ _ ?o1 ?q |- _ = ?o1 /\ _ = tSnd ?q => destruct (IHred _ _ K) as [-> ->]; split; reflexivity end.
Qed.
Lemma nrel_S G v t t' m m' : nrel G (vS v) t t' -> [t ⤳* tSucc m] -> [t' ⤳* tSucc m'] -> nrel G v m m'.
Proof.
intros (_&_&n&n'&[H]&[H']&K) L L'; pose proof (Basics.wh_det _ _ _ H L ltac:(constructor) ltac:(constructor)) as e; pose proof (Basics.wh_det _ _ _ H' L' ltac:(constructor) ltac:(constructor)) as e'.
injection e; injection e'; intros; now subst.
Qed.
Lemma red_ok G (r : env G) A o A' : red r A o A' -> oko o.
Proof. induction 1 as [| | |s P a b n m v [[_ H] _] [K]| | | | |]; cbn; auto; exact (conj I (conj eq_refl (nrel_S _ _ _ _ _ _ H K K))). Qed.
Lemma sim_ext G o (r : env G) : oko o -> okenv r -> okenv (ext o r).
Proof. intros Ho H; destruct o; [apply sim_cons; [exact Ho|exact H]|exact H]. Qed.
Definition shr {G} (o : option (ent G)) x := match o with None => x | Some _ => upRen_term_term x end.
Inductive orel {D G} (w : D ⊑ G) : option (ent G) -> option (ent D) -> Prop :=
| oN : orel w None None | oS e e' : eqE (rstE w e) e' -> orel w (Some e) (Some e').
Lemma REN_cons D G (w : D ⊑ G) x r r' e e' : REN w x r r' -> eqE (rstE w e) e' -> REN w (upRen_term_term x) (cons e r) (cons e' r').
Proof. intros H He [|n]; [exact He|exact (H n)]. Qed.
Lemma REN_ext D G (w : D ⊑ G) x r r' o o' : REN w x r r' -> orel w o o' -> REN w (shr o x) (ext o r) (ext o' r').
Proof. intros H [|e e' He]; [exact H|]; now apply REN_cons. Qed.
Lemma STB_rel D G (w : D ⊑ G) x r r' t v : REN w x r r' -> NRS r t v -> nrel D v (Rh w (inst r t)) (inst r' (ren_term x t)).
Proof. intros H [_ Ht]; rewrite inst_x; exact (proj2 (Ht D w (fun n => r' (x n)) H)). Qed.
Lemma NRS_ren D G (w : D ⊑ G) x r r' t v : okenv r -> okenv r' -> REN w x r r' -> NRS r t v -> NRS r' (ren_term x t) v.
Proof.
intros Hr Hr' H Ht; apply (STB_ren _ _ w x r r' t _ (cN U_leaf G) v _ (cN U_leaf D) v Hr Hr' I H Ht).
exact (conj I (conj eq_refl (nrel_mono _ _ _ w _ _ (proj2 (proj1 Ht))))).
Qed.
Lemma red_ren D G (w : D ⊑ G) x r r' A o A' : okenv r -> okenv r' -> REN w x r r' -> red r A o A' ->
  exists o', orel w o o' /\ red r' (ren_term x A) o' (ren_term (shr o x) A').
Proof.
intros Hr Hr' H; induction 1 as [A s t a|f o f' u s Hf (o'&IH1&IH2)|s P a b n Hn|s P a b n m v Hn K|A y P hr z e He|A B a b|A B a b|p o p' Hf (o'&IH1&IH2)|p o p' Hf (o'&IH1&IH2)].
- exists None; split; [constructor|]; cbn [shr].
  replace (ren_term x t[a..]) with ((ren_term (upRen_term_term x) t)[(ren_term x a)..]) by now asimpl.
  constructor.
- exists o'; split; [exact IH1|].
  replace (ren_term (shr o x) (tApp f' (sh o u) s)) with (tApp (ren_term (shr o x) f') (sh o' (ren_term x u)) s); [now constructor|].
  destruct IH1; cbn; now rewrite ?Basics.shf_ren.
- exists None; split; [constructor|]; constructor; now apply (NRS_ren _ _ w x r).
- pose proof (STB_rel _ _ w x r r' n _ H Hn) as Hv; destruct K as [K]; pose proof Hv as (_&_&_&m'&_&[K']&_).
  exists (Some (numE (m', v))); split; [constructor; exact (conj I (conj eq_refl (nrel_S _ _ _ _ _ _ Hv (Rh_red _ _ w _ (tSucc m) K) K')))|]; cbn [shr].
  replace (ren_term (upRen_term_term x) (stp s P a b)) with (stp s (ren_term (upRen_term_term x) P) (ren_term x a) (ren_term x b)).
  + constructor; [now apply (NRS_ren _ _ w x r)|now constructor].
  + unfold stp; cbn; now rewrite !Basics.shf_ren, Basics.shf_up_ren.
- exists None; split; [constructor|]; constructor; exact (CID_ren _ _ w x r r' _ _ Hr H He).
- exists None; split; [constructor|]; exact (rF r' _ _ _ _).
- exists None; split; [constructor|]; exact (rG r' _ _ _ _).
- exists o'; split; [exact IH1|exact (rFc r' _ _ _ IH2)].
- exists o'; split; [exact IH1|exact (rGc r' _ _ _ IH2)].
Qed.
(* instances of closures reduce *)
Lemma red_inst G (r : env G) A o A' : red r A o A' -> inhabited ([inst r A ⤳* inst (ext o r) A']).
Proof.
induction 1 as [A s t a|f o f' u s H [IH]|s P a b n [[_ (_&_&[Hn]&_)] _]|s P a b n m v Hn [Hm]|A x P hr y e (_&_&_&_&[[x0 y0 [Hx Nx] [Hy Ny] He]])|A B a b|A B a b|p o p' H [IH]|p o p' H [IH]]; constructor.
- replace (inst (ext None r) t[a..]) with ((subst_term (up_term_term (sub r)) t)[(inst r a)..]) by (unfold inst; now asimpl).
  apply redalg_one_step; constructor.
- replace (inst (ext o r) (tApp f' (sh o u) s)) with (tApp (inst (ext o r) f') (inst r u) s); [now apply (redalg_app (s := s) (u := inst r u))|].
  destruct o; [|reflexivity]; cbn; f_equal; unfold inst; rewrite renSubst_term; now apply ext_term.
- etransitivity; [exact (redalg_natElim Hn)|]; apply redalg_one_step; constructor.
- etransitivity; [exact (redalg_natElim Hm)|].
  replace (inst (ext (Some (numE (m, v))) r) _) with (tApp (tApp (inst r b) m set) (tNatElim s (subst_term (up_term_term (sub r)) P) (inst r a) (inst r b) m) s).
  + apply redalg_one_step; constructor.
  + unfold inst, stp; cbn; rewrite !renSubst_term; f_equal; f_equal; apply ext_term; intros [|q]; reflexivity.
- exact (redalg_idElim_eval Hx Nx Hy Ny He).
- apply redalg_one_step; constructor.
- apply redalg_one_step; constructor.
- exact (redalg_fst IH).
- exact (redalg_snd IH).
Qed.

(** * Truth values of the propositional type formers *)
(* the code of the empty type of each sort *)
Definition cE0 s G : bcode s G (fun _ _ => unit) := match s with set => cE U_leaf G | prop => cS U_leaf G pbot end.
Notation ERS s r e := (STB r e (cE0 s _) tt).
Lemma wfE s G : wf (cE0 s G). Proof. destruct s; [exact I|split; [apply pbot_tv|split; [apply pbot_tv|apply eqp_refl]]]. Qed.
Lemma cE0_rc s G D (w : D ⊑ G) : Q (rc w (cE0 s G)) (cE0 s D). Proof. destruct s; [exact (wfE set D)|exact (wfE prop D)]. Qed.
(* impredicative products: a proof for each argument *)
Definition PiP {G G0} (w0 : G ⊑ G0) {Va} {Ka : KT Va} (p : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), prp D) : prp G :=
  fun D w => forall X (u : X ⊑ D) b v (k : Ka X (u ∘ w ∘ w0) b v), p X (u ∘ w ∘ w0) b v k X hid.
Notation cPP G w0 p := (cS U_leaf G (PiP w0 p)).
Lemma PiP_tv G G0 (w0 : G ⊑ G0) Va (Ka : KT Va) (p : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), prp D) :
  (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), tv (p D (w ∘ w0) b v k)) -> tv (PiP w0 p).
Proof.
intros Hp; constructor; intros D w.
- intros X u H Y y b v k; exact (H Y (y ∘ u) b v k).
- intros B X u b v k; exact (p_bot _ (Hp X (u ∘ w) b v k) X hid (act_ne _ _ u B)).
Qed.
Lemma wfS G (P : prp G) : wf (cS U_leaf G P) <-> tv P.
Proof. split; [intros [H _]; exact H|intros H; split; [exact H|split; [exact H|apply eqp_refl]]]. Qed.
Lemma cS_Q G (P P' : prp G) : tv P -> tv P' -> eqp P P' -> Q (cS U_leaf G P) (cS U_leaf G P').
Proof. intros H H' K; exact (conj H (conj H' K)). Qed.
(* equality: the endpoints are related; in open worlds, any proof will do *)
Definition IdP {G V} (a : bcode set G V) x v y v' : prp G := fun D w => bot D \/ E (rl U_leaf a _ _ a) D w w (Rh w x) (rv U_leaf a G hid D w v) (Rh w y) (rv U_leaf a G hid D w v').
Notation cId a x v y v' := (cS U_leaf _ (IdP a x v y v')).
Lemma IdP_tv G V (a : bcode set G V) x v y v' : wf a -> tv (IdP a x v y v').
Proof.
intros Ha; constructor; intros D w.
- intros X u [H|H]; [left; exact (act_ne _ _ u H)|right].
  pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ w Ha) H) as K; rewrite !Rh_comp in K.
  assert (R : forall v, rv U_leaf a G hid X (u ∘ w) v = rv U_leaf a D w X u (rv U_leaf a G hid D w v)) by (intros v0; symmetry; etransitivity; [symmetry; exact (rv_rc _ _ a _ w _ hid _ u _)|exact (res_comp _ _ a D w X u v0)]).
  rewrite !R; exact K.
- intros B; now left.
Qed.

(** * The logical relation, indexed by the sort of the type *)
Inductive LR : forall s G, env G -> term -> forall V, bcode s G V -> Prop :=
| lrRed so G r A o A' V (c : bcode so G V) : red r A o A' -> SC r A -> LR so G (ext o r) A' V c -> LR so G r A V c
| lrProp G r V (c : bcode set G V) : Q (cT U_leaf G) c -> LR set G r (tSort prop) V c
| lrU G r V (c : bcode set G V) : Q (cL U_leaf G tt) c -> LR set G r (tSort set) V c
| lrNat G r V (c : bcode set G V) : Q (cN U_leaf G) c -> LR set G r tNat V c
| lrEmp s G r V (c : bcode s G V) : Q (cE0 s G) c -> LR s G r (tEmpty s) V c
| lrPi G r F so B G0 (w0 : G ⊑ G0) Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) V (c : bcode set G V) :
    LR so G r F _ (rc w0 a) ->
    (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR set D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) ->
    wf (cPi G G0 w0 so a f) -> Q (cPi G G0 w0 so a f) c -> LR set G r (tProd F so B) V c
| lrPiP G r F so B G0 (w0 : G ⊑ G0) Va (a : bcode so G0 Va) (Ka : KT Va) (p : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), prp D) V (c : bcode prop G V) :
    LR so G r F _ (rc w0 a) ->
    (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR prop D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (cS U_leaf D (p D (w ∘ w0) b v k))) ->
    Kok w0 a Ka -> Q (cPP G w0 p) c -> LR prop G r (tProd F so B) V c
| lrSig G r A B G0 (w0 : G ⊑ G0) Va (a : bcode set G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) V (c : bcode set G V) :
    LR set G r A _ (rc w0 a) ->
    (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR set D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) ->
    wf (cSg G G0 w0 a f) -> Q (cSg G G0 w0 a f) c -> LR set G r (tSig A B) V c
| lrId G r A x y V (a : bcode set G V) v v' V' (c : bcode prop G V') : LR set G r A _ a -> VAL G r x set _ a v -> STB r x a v -> VAL G r y set _ a v' -> STB r y a v' ->
    Q (cId a (inst r x) v (inst r y) v') c -> LR prop G r (tId A x y) V' c
| lrNeP G r A C V (c : bcode prop G V) : NE G r A _ (cT U_leaf G) C -> Q (cS U_leaf G C) c -> LR prop G r A V c
| lrNeU G r A l S V (c : bcode set G V) : NE G r A _ (cL U_leaf G l) S -> Q (El (Uc S)) c -> LR set G r A V c
(* neutral terms, and their types: there is nothing to say about proofs *)
with NE : forall G, env G -> term -> forall V, bcode set G V -> V G hid -> Prop :=
| neVar G r n V (c : bcode set G V) v : EQ (et (r n)) (ec (r n)) (ev (r n)) c v -> NE G r (tRel n) V c v
| neApp G r n u so G0 (w0 : G ⊑ G0) Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g v (k : Ka G w0 (inst r u) v) V (c : bcode set G V) v' :
    NE G r n _ (cPi G G0 w0 so a f) g -> VAL G r u so _ (rc w0 a) v -> STB r u (rc w0 a) v ->
    EQ (inst r (tApp n u so)) (f G w0 (inst r u) v k) (g G hid (inst r u) v k) c v' -> NE G r (tApp n u so) V c v'
| neStk s G r P a b n V0 (c0 : bcode set G V0) V (c : bcode set G V) v : NRS r n vN -> LR set G r P[n..] V0 c0 -> CVS r (tNatElim s P a b n) ->
    EQ (inst r (tNatElim s P a b n)) c0 (dv0 c0) c v -> NE G r (tNatElim s P a b n) V c v
| neEmp s G r P e V0 (c0 : bcode set G V0) V (c : bcode set G V) v : ERS s r e -> LR set G r P[e..] V0 c0 -> CVS r (tEmptyElim s P e) ->
    EQ (inst r (tEmptyElim s P e)) c0 (dv0 c0) c v -> NE G r (tEmptyElim s P e) V c v
| neId G r A x P hr y e V0 (c0 : bcode set G V0) V (c : bcode set G V) v : bot G -> NID r x y -> LR set G r P[e .: y..] V0 c0 -> CVS r (tIdElim A x P hr y e) ->
    EQ (inst r (tIdElim A x P hr y e)) c0 (dv0 c0) c v -> NE G r (tIdElim A x P hr y e) V c v
| neFst G r n G0 (w0 : G ⊑ G0) Va (a : bcode set G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g V (c : bcode set G V) v :
    NE G r n _ (cSg G G0 w0 a f) g -> EQ (inst r (tFst n)) (rc w0 a) (g1 g G hid) c v -> NE G r (tFst n) V c v
| neSnd G r n G0 (w0 : G ⊑ G0) Va (a : bcode set G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g (k : Ka G w0 (inst r (tFst n)) (g1 g G hid)) (q : gR g G hid (inst r (tFst n))) V (c : bcode set G V) v :
    NE G r n _ (cSg G G0 w0 a f) g -> EQ (inst r (tSnd n)) (f G w0 (inst r (tFst n)) (g1 g G hid) k) (g2 g G hid (inst r (tFst n)) k q) c v -> NE G r (tSnd n) V c v
with VAL : forall G, env G -> term -> forall s V, bcode s G V -> V G hid -> Prop :=
| vlS G r u P v : VAL G r u _ _ (cS U_leaf G P) v
| vlE G r u v : VAL G r u _ _ (cE U_leaf G) v
| vlN G r u v : VAL G r u _ _ (cN U_leaf G) v
| vlT G r u C : LR prop G r u _ (cS U_leaf G C) -> VAL G r u _ _ (cT U_leaf G) C
| vlU G r u l S : LR set G r u _ (El (Uc S)) -> VAL G r u _ _ (cL U_leaf G l) S
| vlA G r u G0 (w0 : G ⊑ G0) so Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g :
    (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) ->
       VAL D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) (tApp (shf u) (tRel 0) so) _ _ (f D (w ∘ w0) b v k) (g D w b v k)) ->
    VAL G r u _ _ (cPi G G0 w0 so a f) g
| vlG G r u G0 (w0 : G ⊑ G0) Va (a : bcode set G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g : wf (cSg G G0 w0 a f) -> STB r u (cSg G G0 w0 a f) g -> VAL G r (tFst u) _ _ (rc w0 a) (g1 g G hid) ->
    (forall (k : Ka G w0 (inst r (tFst u)) (g1 g G hid)) (q : gR g G hid (inst r (tFst u))), VAL G r (tSnd u) _ _ (f G w0 (inst r (tFst u)) (g1 g G hid) k) (g2 g G hid (inst r (tFst u)) k q)) ->
    VAL G r u _ _ (cSg G G0 w0 a f) g.
Scheme LR_i := Induction for LR Sort Prop with NE_i := Induction for NE Sort Prop with VAL_i := Induction for VAL Sort Prop.
Combined Scheme LR_mut from LR_i, NE_i, VAL_i.

(** * Well-formedness, and stability of neutrals *)
Lemma STB_var G (r : env G) n : okenv r -> STB r (tRel n) (ec (r n)) (ev (r n)).
Proof.
intros Hr; split; [exact (proj2 (Hr n))|]; intros D w r' H; destruct (H n) as [K K'].
exact (mix2 K K').
Qed.
Lemma STB_app G (r : env G) n u so G0 (w0 : G ⊑ G0) Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g v :
  wf (cPi G G0 w0 so a f) -> STB r n (cPi G G0 w0 so a f) g -> STB r u (rc w0 a) v -> forall k, STB r (tApp n u so) (f G w0 (inst r u) v k) (g G hid (inst r u) v k).
Proof.
intros Hc [Hn1 Hn2] [Hu1 Hu2] k; split; [exact (app_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hn1 Hu1 k k)|]; intros D w r' Hr.
pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ Hc) G hid) as Ha; pose proof (Q_rst _ _ _ _ _ _ w Hc) as Hcw.
assert (Hb : T (rc (w ∘ w0) a) (rc (w ∘ w0) a) (Rh w (inst r u)) (res (rc w0 a) w v) (inst r' u) (res (rc w0 a) w v)).
{ pose proof (EQ_rcc _ _ a _ w0 _ w _ _ Ha Hu1) as He; exact (EQ_T _ _ _ _ _ _ _ _ He (Hu2 D w r' Hr)). }
pose proof (proj2 (pi_K (w ∘ w0) so a f Hcw D hid _ _) (conj (proj2 (pi_dom _ _ _ _ _ _ _ _ Hcw) D hid) (e_l (proj2 (pi_dom _ _ _ _ _ _ _ _ Hcw) D hid) Hb))) as k1.
pose proof (proj2 (pi_K (w ∘ w0) so a f Hcw D hid _ _) (conj (proj2 (pi_dom _ _ _ _ _ _ _ _ Hcw) D hid) (e_r (proj2 (pi_dom _ _ _ _ _ _ _ _ Hcw) D hid) Hb))) as k2.
pose proof (app_T (w ∘ w0) so a f (w ∘ w0) so a f _ _ _ _ _ _ _ _ (Hn2 D w r' Hr) Hb k1 k2) as K.
pose proof (app_Q (w ∘ w0) so a f (w ∘ w0) so a f _ _ _ _ Hcw Hb k1 k2) as KQ.
destruct (app_nat w0 so a f _ _ _ _ D w Hc Hn1 (conj Ha Hu1) k k1) as [M1 M2].
exact (mix2 (q_trans M1 KQ) (e_trans M1 KQ M2 K)).
Qed.
Lemma STB_fst G (r : env G) n G0 (w0 : G ⊑ G0) Va (a : bcode set G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g :
  wf (cSg G G0 w0 a f) -> STB r n (cSg G G0 w0 a f) g -> STB r (tFst n) (rc w0 a) (g1 g G hid).
Proof.
intros Hc [Hn1 Hn2]; split; [exact (sg_A _ _ _ _ _ _ Hn1)|]; intros D w r' Hr.
exact (EQ_T _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ (sg_N1 _ _ _ Hc Hn1 D w)) (sg_A (w ∘ w0) a f (w ∘ w0) a f (Hn2 D w r' Hr))).
Qed.
Lemma STB_snd G (r : env G) n G0 (w0 : G ⊑ G0) Va (a : bcode set G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g :
  wf (cSg G G0 w0 a f) -> STB r n (cSg G G0 w0 a f) g -> forall k q, STB r (tSnd n) (f G w0 (inst r (tFst n)) (g1 g G hid) k) (g2 g G hid (inst r (tFst n)) k q).
Proof.
intros Hc [Hn1 Hn2] k q; pose proof (sg_A _ _ _ _ _ _ Hn1) as HA; split; [exact (proj2 (sg_B _ _ _ _ _ _ Hc Hn1 HA HA k q k q))|]; intros D w r' Hr.
pose proof (Hn2 D w r' Hr) as Hw; pose proof (Q_rst _ _ _ _ _ _ w Hc) as Hcw; change (wf (cSg D G0 (w ∘ w0) a f)) in Hcw; pose proof (sg_A (w ∘ w0) a f (w ∘ w0) a f Hw) as HB.
pose proof (e_l Hcw Hw) as Hl; pose proof (e_r Hcw Hw) as Hr1; pose proof (sg_A (w ∘ w0) a f (w ∘ w0) a f Hl) as HBl; pose proof (sg_A (w ∘ w0) a f (w ∘ w0) a f Hr1) as HBr.
pose proof (sg_k (w ∘ w0) a f Hcw Hl) as k1; pose proof (sg_k (w ∘ w0) a f Hcw Hr1) as k2.
pose proof (sg_q (w ∘ w0) a f (w ∘ w0) a f Hl HBl) as q1; pose proof (sg_q (w ∘ w0) a f (w ∘ w0) a f Hr1 HBr) as q2.
destruct (sg_B (w ∘ w0) a f (w ∘ w0) a f Hcw Hw HB HB k1 q1 k2 q2) as [KQ K], (sg_N2 _ _ _ Hc Hn1 k q D w k1 q1) as [M1 M2].
exact (mix2 (q_trans M1 KQ) (e_trans M1 KQ M2 K)).
Qed.
Lemma STB_neu G (r : env G) t V (c : bcode set G V) : wf c -> Basics.N0r G (inst r t) (inst r t) ->
  (forall D (w : D ⊑ G) r', sim (rste w r) r' -> Basics.N0r D (Rh w (inst r t)) (inst r' t)) -> STB r t c (dv0 c).
Proof.
intros Hc H H'; split; [exact (neutral _ _ _ Hc (Basics.N0_bot _ _ _ H) (fun _ => H))|]; intros D w r' Hr; apply T_iff; unfold res; rewrite rv_dv.
exact (neutral _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ w Hc) (Basics.N0_bot _ _ _ (H' D w r' Hr)) (fun _ => H' D w r' Hr)).
Qed.
Lemma STB_stk G (r : env G) s P a b n V (c : bcode set G V) : okenv r -> wf c -> NRS r n vN -> CVS r (tNatElim s P a b n) -> STB r (tNatElim s P a b n) c (dv0 c).
Proof.
intros Hr Hc [Hn1 Hn2] Hv; apply STB_neu; [exact Hc| |].
- exact (Basics.N0_elim _ _ _ _ _ _ _ _ _ _ (proj2 Hn1) (CVS_i _ _ _ Hr Hv)).
- intros D w r' H; exact (Basics.N0_elim _ _ _ _ _ _ _ _ _ _ (proj2 (Hn2 D w r' H)) (Hv D w r' H)).
Qed.
Lemma N0_empty G s P n P' n' : T (cE0 s G) (cE0 s G) n tt n' tt -> cv G (tEmptyElim s P n) (tEmptyElim s P' n') -> Basics.N0r G (tEmptyElim s P n) (tEmptyElim s P' n').
Proof.
destruct s; cbn.
- intros [m m' B _ H H' K K'] Hc; apply (Basics.N0i _ _ _ (tEmptyElim set P m) (tEmptyElim set P' m')); auto; [now apply redalg_natEmpty|now apply redalg_natEmpty|now constructor|now constructor].
- intros [B _] Hc; apply Basics.N0_whne; [exact B|constructor|constructor|exact Hc].
Qed.
Lemma STB_emp G (r : env G) s P e V (c : bcode set G V) : okenv r -> wf c -> ERS s r e -> CVS r (tEmptyElim s P e) -> STB r (tEmptyElim s P e) c (dv0 c).
Proof.
intros Hr Hc [Hn1 Hn2] Hv; apply STB_neu; [exact Hc| |].
- exact (N0_empty _ _ _ _ _ _ Hn1 (CVS_i _ _ _ Hr Hv)).
- intros D w r' H; refine (N0_empty _ _ _ _ _ _ _ (Hv D w r' H)); pose proof (Hn2 D w r' H) as K; destruct s; exact K.
Qed.
(* the eliminator of an equality between distinct normal forms is neutral *)
Lemma N0_id G A x P hr y n A' x' P' hr' y' n' : bot G -> cv G x x -> cv G y y -> ~ cv G x y -> cv G x' x' -> cv G y' y' -> ~ cv G x' y' ->
  cv G (tIdElim A x P hr y n) (tIdElim A' x' P' hr' y' n') -> Basics.N0r G (tIdElim A x P hr y n) (tIdElim A' x' P' hr' y' n').
Proof.
assert (R : forall A x P hr y n, cv G x x -> cv G y y -> ~ cv G x y -> exists m, inhabited ([tIdElim A x P hr y n ⤳* m]) /\ inhabited (whne m)).
{ intros B z Q h z' m (S1&_&[[a a' [Ha Na] _ _]]) (S2&_&[[b b' [Hb Nb] _ _]]) Hn; exists (tIdElim B a Q h b m); split; constructor; [now apply redalg_idElim|].
  apply (whne_tIdElim Na Nb); intros e; apply Hn, Basics.cv_i; [exact S1|exact S2|]. exists a b; [split; [exact Ha|exact Na]|split; [exact Hb|exact Nb]|exact e]. }
intros B H1 H2 H3 H1' H2' H3' Hc; destruct (R A x P hr y n H1 H2 H3) as (m&[M]&[W]), (R A' x' P' hr' y' n' H1' H2' H3') as (m'&[M']&[W']).
exact (Basics.N0i _ _ _ m m' B Hc M M' W W').
Qed.
Lemma STB_id G (r : env G) A x P hr y e V (c : bcode set G V) : okenv r -> wf c -> bot G -> NID r x y -> CVS r (tIdElim A x P hr y e) -> STB r (tIdElim A x P hr y e) c (dv0 c).
Proof.
intros Hr Hc B (Hx&Hy&Hn) Hv; pose proof (CVS_i _ _ _ Hr Hx) as Kx; pose proof (CVS_i _ _ _ Hr Hy) as Ky; apply STB_neu; [exact Hc| |].
- exact (N0_id _ _ _ _ _ _ _ _ _ _ _ _ _ B Kx Ky Hn Kx Ky Hn (CVS_i _ _ _ Hr Hv)).
- intros D w r' H; pose proof (Hx D w r' H) as Lx; pose proof (Hy D w r' H) as Ly; refine (N0_id _ _ _ _ _ _ _ _ _ _ _ _ _ (act_ne _ _ w B) (cv_l _ _ Lx) (cv_l _ _ Ly) _ (cv_r _ _ Lx) (cv_r _ _ Ly) _ (Hv D w r' H)).
  + intros K; exact (Hn (Basics.cv_ren_rev _ _ _ Kx Ky K)).
  + intros K; exact (Hn (proj2 (cid_iff _ _ w r r' x y H Hr Hx Hy) K)).
Qed.
(* propositional codes *)
Lemma rc_S {G V} (c : bcode prop G V) : exists P : prp G, forall D (w : D ⊑ G), Q (rc w c) (rc w c) <-> tv (rst w P).
Proof.
assert (A : forall s (c : bcode s G V), s = prop -> exists P : prp G, forall D (w : D ⊑ G), Q (rc w c) (rc w c) <-> tv (rst w P)); [|exact (A _ c eq_refl)].
intros s d e; destruct d; try discriminate e; exists P; intros D w; exact (wfS _ (rst w P)).
Qed.
Lemma id_Eq G V (a : bcode set G V) x v y v' G' V' (a' : bcode set G' V') x1 v1 y1 v1' D (w : D ⊑ G) (w' : D ⊑ G') : wf a -> wf a' -> Eq (rl U_leaf a _ _ a') D w w' ->
  E (rl U_leaf a _ _ a') D w w' (Rh w x) (rv U_leaf a G hid D w v) (Rh w' x1) (rv U_leaf a' G' hid D w' v1) ->
  E (rl U_leaf a _ _ a') D w w' (Rh w y) (rv U_leaf a G hid D w v') (Rh w' y1) (rv U_leaf a' G' hid D w' v1') ->
  Eq (rl U_leaf (cId a x v y v') _ _ (cId a' x1 v1 y1 v1')) D w w'.
Proof.
intros H H' Ha Hx Hy; split; [exact (tv_rst _ _ w _ (IdP_tv _ _ _ _ _ _ _ H))|split; [exact (tv_rst _ _ w' _ (IdP_tv _ _ _ _ _ _ _ H'))|]].
intros X u; unfold rst, IdP; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u Ha) as Hu.
assert (R : forall G V (a : bcode set G V) (w : D ⊑ G) v, rv U_leaf a G hid X (u ∘ w) v = rv U_leaf a D w X u (rv U_leaf a G hid D w v)).
{ intros G1 V1 b z v0; symmetry; etransitivity; [symmetry; exact (rv_rc _ _ b _ z _ hid _ u _)|exact (res_comp _ _ b D z X u v0)]. }
rewrite !(R _ _ a w), !(R _ _ a' w'), <- !Rh_comp; pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ Ha Hx) as Kx; pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ Ha Hy) as Ky.
split; (intros [B|K]; [now left|right]).
- exact (e_trans (q_sym Hu) Hu (e_sym Hu Kx) (e_trans (q_l Hu) Hu K Ky)).
- exact (e_trans Hu (q_sym Hu) Kx (e_trans (q_r Hu) (q_sym Hu) K (e_sym Hu Ky))).
Qed.
Lemma id_Q G V (a : bcode set G V) x v y v' V' (a' : bcode set G V') x1 v1 y1 v1' : wf a -> wf a' -> Q a a' -> T a a' x v x1 v1 -> T a a' y v' y1 v1' ->
  Q (cId a x v y v') (cId a' x1 v1 y1 v1').
Proof.
intros H H' Ha Hx Hy; pose proof (fun v => res_id _ _ a v) as e; pose proof (fun v => res_id _ _ a' v) as e'; unfold res in e, e'.
refine (id_Eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ G hid hid H H' Ha _ _); rewrite !Rh_id, e, e'; assumption.
Qed.
Lemma ERS_ren s D G (w : D ⊑ G) x r r' e : okenv r -> okenv r' -> REN w x r r' -> ERS s r e -> ERS s r' (ren_term x e).
Proof.
intros Hr Hr' H He; refine (STB_ren _ _ w x r r' e _ (cE0 s G) tt _ (cE0 s D) tt Hr Hr' (wfE s G) H He _).
pose proof (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ (wfE s G) (proj1 He))) as K; destruct s; exact K.
Qed.
Lemma LR_wf so G r A V (c : bcode so G V) : LR so G r A V c -> wf c.
Proof. induction 1; try assumption; eapply q_r; eassumption. Qed.
Lemma NE_ok G r t V (c : bcode set G V) v : NE G r t V c v -> okenv r -> wf c /\ STB r t c v.
Proof.
induction 1 as [G r n V c v H|G r n u so G0 w0 Va a Ka Vf f g v k V c v' _ IH _ Hu H|s G r P a b n V0 c0 V c v Hn HL Hc H|s G r P e V0 c0 V c v Hn HL Hc H|G r A x P hr y e V0 c0 V c v B Hn HL Hc H|G r n G0 w0 Va a Ka Vf f g V c v _ IH H|G r n G0 w0 Va a Ka Vf f g k q V c v _ IH H]; intros Hr; (split; [exact (q_r (proj1 H))|]).
- exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_var _ _ _ Hr) H).
- destruct (IH Hr) as [H1 H2]; exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 Hu _) H).
- exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_stk _ _ _ _ _ _ _ _ _ Hr (LR_wf _ _ _ _ _ _ HL) Hn Hc) H).
- exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_emp _ _ _ _ _ _ _ Hr (LR_wf _ _ _ _ _ _ HL) Hn Hc) H).
- exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_id _ _ _ _ _ _ _ _ _ _ Hr (LR_wf _ _ _ _ _ _ HL) B Hn Hc) H).
- destruct (IH Hr) as [H1 H2]; exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_fst _ _ _ _ _ _ _ _ _ _ _ H1 H2) H).
- destruct (IH Hr) as [H1 H2]; exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_snd _ _ _ _ _ _ _ _ _ _ _ H1 H2 k q) H).
Qed.

(** * Transport: renaming, restriction, equivalence of codes, and passing to a related environment, all at once *)
Lemma REN_under D G (w : D ⊑ G) x (r : env G) r' X (u : X ⊑ D) e e' : okenv r -> REN w x r r' -> eqE e e' ->
  REN hid (upRen_term_term x) (cons e (rste (u ∘ w) r)) (cons e' (rste u r')).
Proof.
intros Hr H He; apply REN_cons.
- intros n; eapply eqE_trans; [apply rstE_id, eqE_rst, Hr|].
  eapply eqE_trans; [apply eqE_sym, rstE_comp, Hr|apply eqE_rst, H].
- exact (eqE_trans _ _ _ _ (rstE_id _ _ (eqE_l _ _ _ He)) He).
Qed.
Lemma inst_eta X G (w : X ⊑ G) (r : env G) e t so : inst (cons e (rste w r)) (tApp (shf t) (tRel 0) so) = tApp (Rh w (inst r t)) (et e) so.
Proof. rewrite <- inst_rst; unfold inst; cbn [subst_term]; f_equal; rewrite renSubst_term; now apply ext_term. Qed.
Lemma res_dv {σ} G V (c : bcode σ G V) D (w : D ⊑ G) : res c w (dv0 c) = dv0 (rc w c).
Proof. unfold res; rewrite rv_dv; symmetry; exact (dv_rc _ _ c _ w _ hid). Qed.

Theorem renaming :
  (forall so G r A V (c : bcode so G V), LR so G r A V c -> forall D (w : D ⊑ G) x r' V' (c' : bcode so D V'), okenv r -> okenv r' -> REN w x r r' ->
     Q (rc w c) c' -> LR so D r' (ren_term x A) V' c') /\
  (forall G r t V (c : bcode set G V) v, NE G r t V c v -> forall D (w : D ⊑ G) x r' V' (c' : bcode set D V') v', okenv r -> okenv r' -> REN w x r r' ->
     EQ (Rh w (inst r t)) (rc w c) (res c w v) c' v' -> NE D r' (ren_term x t) V' c' v') /\
  (forall G r t s V (c : bcode s G V) v, VAL G r t s V c v -> forall D (w : D ⊑ G) x r' s' V' (c' : bcode s' D V') v', okenv r -> okenv r' -> REN w x r r' ->
     EQ (Rh w (inst r t)) (rc w c) (res c w v) c' v' -> VAL D r' (ren_term x t) s' V' c' v').
Proof.
apply LR_mut.
- intros so G r A o A' V c Hred HS _ IH D w x r' V' c' Hr Hr' H Hc.
  destruct (red_ren _ _ w x r r' _ _ _ Hr Hr' H Hred) as (o'&Ho&Hred').
  eapply lrRed; [exact Hred'|exact (SC_ren _ _ w x r r' _ Hr H HS)|].
  apply (IH _ w); [exact (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr)|exact (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred') Hr')|now apply REN_ext|exact Hc].
- intros G r V c H D w x r' V' c' _ _ _ Hc; apply lrProp; exact (q_trans (Q_rst _ _ _ _ _ _ w H) Hc).
- intros G r V c H D w x r' V' c' _ _ _ Hc; apply lrU; exact (q_trans (Q_rst _ _ _ _ _ _ w H) Hc).
- intros G r V c H D w x r' V' c' _ _ _ Hc; apply lrNat; exact (q_trans (Q_rst _ _ _ _ _ _ w H) Hc).
- intros s G r V c H D w x r' V' c' _ _ _ Hc; apply lrEmp; exact (q_trans (q_sym (cE0_rc s G D w)) (q_trans (Q_rst _ _ _ _ _ _ w H) Hc)).
- intros G r F so B G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs He D w x r' V' c' Hr Hr' H Hc.
  apply (lrPi D r' _ so _ G0 (w ∘ w0) _ a _ _ f).
  + apply (IHF _ w); auto; exact (Q_rcc _ _ a _ w0 _ w (LR_wf _ _ _ _ _ _ HF)).
  + intros X u b v k Hb; apply (IHB X (u ∘ w) b v k Hb _ hid).
    * apply sim_cons; [exact Hb|now apply sim_rst].
    * apply sim_cons; [exact Hb|now apply sim_rst].
    * now apply REN_under.
    * exact (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HB X (u ∘ w) b v k Hb))).
  + exact (Q_rst _ _ _ _ _ _ w Hs).
  + exact (q_trans (Q_rst _ _ _ _ _ _ w He) Hc).
- intros G r F so B G0 w0 Va a Ka p V c HF IHF HB IHB Hs He D w x r' V' c' Hr Hr' H Hc.
  apply (lrPiP D r' _ so _ G0 (w ∘ w0) _ a _ p).
  + apply (IHF _ w); auto; exact (Q_rcc _ _ a _ w0 _ w (LR_wf _ _ _ _ _ _ HF)).
  + intros X u b v k Hb; apply (IHB X (u ∘ w) b v k Hb _ hid).
    * apply sim_cons; [exact Hb|now apply sim_rst].
    * apply sim_cons; [exact Hb|now apply sim_rst].
    * now apply REN_under.
    * exact (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HB X (u ∘ w) b v k Hb))).
  + intros X u; exact (Hs X (u ∘ w)).
  + exact (q_trans (Q_rst _ _ _ _ _ _ w He) Hc).
- intros G r A B G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs He D w x r' V' c' Hr Hr' H Hc.
  apply (lrSig D r' _ _ G0 (w ∘ w0) _ a _ _ f).
  + apply (IHF _ w); auto; exact (Q_rcc _ _ a _ w0 _ w (LR_wf _ _ _ _ _ _ HF)).
  + intros X u b v k Hb; apply (IHB X (u ∘ w) b v k Hb _ hid).
    * apply sim_cons; [exact Hb|now apply sim_rst].
    * apply sim_cons; [exact Hb|now apply sim_rst].
    * now apply REN_under.
    * exact (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HB X (u ∘ w) b v k Hb))).
  + exact (Q_rst _ _ _ _ _ _ w Hs).
  + exact (q_trans (Q_rst _ _ _ _ _ _ w He) Hc).
- intros G r A y z V a v v' V' c HA IHA _ IHy Hy _ IHz Hz He D w x r' W c' Hr Hr' H Hc.
  pose proof (LR_wf _ _ _ _ _ _ HA) as Ha; pose proof (Q_rst _ _ _ _ _ _ w Ha) as Haw.
  pose proof (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Ha (proj1 Hy))) as Ey; pose proof (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Ha (proj1 Hz))) as Ez.
  assert (HaE : Eq (rl U_leaf a _ _ (rc w a)) D w hid) by exact (proj1 (Q_l_iff _ _ a _ _ (rc w a) w) Haw).
  apply (lrId D r' _ _ _ _ (rc w a) (res a w v) (res a w v')); [now apply (IHA _ w)|now apply (IHy _ w)|exact (STB_ren _ _ w x r r' y _ _ _ _ _ _ Hr Hr' Ha H Hy Ey)|
    now apply (IHz _ w)|exact (STB_ren _ _ w x r r' z _ _ _ _ _ _ Hr Hr' Ha H Hz Ez)|].
  refine (q_trans (q_sym _) (q_trans (Q_rst _ _ _ _ _ _ w He) Hc)).
  assert (S : forall t v, STB r t a v -> E (rl U_leaf a _ _ (rc w a)) D w hid (Rh w (inst r t)) (rv U_leaf a G hid D w v) (Rh (@hid D) (inst r' (ren_term x t))) (rv U_leaf (rc w a) D hid D hid (res a w v))).
  { intros t v0 Ht; rewrite Rh_id; pose proof (res_id _ _ (rc w a) (res a w v0)) as e; unfold res in e at 1; rewrite e.
    rewrite inst_x; exact (proj1 (T_l_iff _ _ a _ _ (rc w a) w _ _ _ _) (proj2 Ht D w (fun n => r' (x n)) H)). }
  exact (id_Eq _ _ a (inst r y) v (inst r z) v' _ _ (rc w a) _ (res a w v) _ (res a w v') D w hid Ha Haw HaE (S _ _ Hy) (S _ _ Hz)).
- intros G r A C V c HN IH H D w x r' V' c' Hr Hr' HR Hc; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [H1 [H2 _]].
  apply (lrNeP _ _ _ (rst w C)); [|exact (q_trans (Q_rst _ _ _ _ _ _ w H) Hc)].
  apply (IH _ w); auto; exact (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ H1 H2)).
- intros G r A l S V c HN IH H D w x r' V' c' Hr Hr' HR Hc; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [H1 [H2 _]].
  apply (lrNeU _ _ _ l (res (cL U_leaf G l) w S)).
  + apply (IH _ w); auto; exact (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ H1 H2)).
  + change (Q (El (rc w (Uc S))) c'); rewrite El_rc; exact (q_trans (Q_rst _ _ _ _ _ _ w H) Hc).
- intros G r n V c v Hv D w x r' V' c' v' Hr Hr' H Hv'; cbn; constructor; destruct (H n) as [K1 K2].
  exact (EQ_tm _ _ _ _ _ _ _ _ _ _ _ (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w Hv) Hv') K1 K2).
- intros G r n u so G0 w0 Va a Ka Vf f g v k V c v0 Hn IHn _ IHu Hu He D w x r' V' c' v' Hr Hr' H Hv'; cbn [ren_term].
  destruct (NE_ok _ _ _ _ _ _ Hn Hr) as [Hs [Hg Hg']].
  pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ Hs) G hid) as Ha; change (wf (rc w0 a)) in Ha.
  pose proof (EQ_rcc _ _ a _ w0 _ w _ _ Ha (proj1 Hu)) as Hvv.
  pose proof (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Hs Hg)) as Hgg.
  assert (Hu' : STB r' (ren_term x u) (rc (w ∘ w0) a) (res (rc w0 a) w v)) by exact (STB_ren _ _ w x r r' u _ _ _ _ _ _ Hr Hr' Ha H Hu Hvv).
  assert (Hk : Kok (w ∘ w0) a Ka) by exact (pi_K (w ∘ w0) so a f (Q_rst _ _ _ _ _ _ w Hs)).
  assert (Hb : T (rc (w ∘ w0) a) (rc (w ∘ w0) a) (Rh w (inst r u)) (res (rc w0 a) w v) (inst r' (ren_term x u)) (res (rc w0 a) w v)).
  { rewrite inst_x; exact (EQ_T _ _ _ _ _ _ _ _ Hvv (proj2 Hu D w (fun n => r' (x n)) H)). }
  pose proof (q_r (proj1 Hvv)) as Hw.
  pose proof (proj2 (Hk D hid _ _) (conj Hw (e_l Hw Hb))) as k1; pose proof (proj2 (Hk D hid _ _) (conj Hw (e_r Hw Hb))) as k2.
  apply (neApp D r' _ _ so G0 (w ∘ w0) _ a _ _ f (res (cPi G G0 w0 so a f) w g) (res (rc w0 a) w v) k2); [|now apply (IHu _ w)|exact Hu'|].
  + apply (IHn _ w); auto.
  + pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w He) Hv') as E1.
    pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ (app_nat w0 so a f _ _ _ _ D w Hs Hg (conj Ha (proj1 Hu)) k k1)) E1) as E2.
    assert (Hn' : T (cPi D G0 (w ∘ w0) so a f) (cPi D G0 (w ∘ w0) so a f) (Rh w (inst r n)) (res (cPi G G0 w0 so a f) w g) (inst r' (ren_term x n)) (res (cPi G G0 w0 so a f) w g)).
    { rewrite inst_x; exact (Hg' D w (fun n => r' (x n)) H). }
    exact (EQ_tm _ _ _ _ _ _ _ _ _ _ _ E2 (app_Q (w ∘ w0) so a f (w ∘ w0) so a f _ _ _ _ (proj1 Hgg) Hb k1 k2)
      (app_T (w ∘ w0) so a f (w ∘ w0) so a f _ _ _ _ _ _ _ _ Hn' Hb k1 k2)).
- intros s G r P a b n V0 c0 V c v Hn HL IH Hc He D w x r' V' c' v' Hr Hr' H Hv'; cbn [ren_term].
  pose proof (LR_wf _ _ _ _ _ _ HL) as Hs; pose proof (Q_rst _ _ _ _ _ _ w Hs) as Hsw.
  pose proof (CVS_ren _ _ w x r r' _ Hr H Hc) as Hc'.
  apply (neStk _ _ _ _ _ _ _ _ (rc w c0)); [now apply (NRS_ren _ _ w x r)| |exact Hc'|].
  + replace (ren_term (upRen_term_term x) P)[(ren_term x n)..] with (ren_term x P[n..]) by now asimpl.
    now apply (IH _ w).
  + pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w He) Hv') as E1.
    apply (eq_ind _ (fun z : V0 D w => EQ (Rh w (inst r (tNatElim s P a b n))) (rc w c0) z c' v')) with (2 := res_dv _ _ c0 _ w) in E1; cbn beta in E1.
    refine (EQ_tm _ _ _ _ _ _ _ _ _ _ _ E1 Hsw _).
    pose proof (proj2 (STB_stk _ _ _ _ _ _ _ _ _ Hr Hs Hn Hc) D w (fun n => r' (x n)) H) as K.
    apply (eq_ind _ (fun z : V0 D w => T (rc w c0) (rc w c0) (Rh w (inst r (tNatElim s P a b n))) z (inst (fun n0 => r' (x n0)) (tNatElim s P a b n)) z)) with (2 := res_dv _ _ c0 _ w) in K; cbn beta in K.
    change (tNatElim s (ren_term (upRen_term_term x) P) (ren_term x a) (ren_term x b) (ren_term x n)) with (ren_term x (tNatElim s P a b n)); rewrite inst_x; exact K.
- intros s G r P n V0 c0 V c v Hn HL IH Hc He D w x r' V' c' v' Hr Hr' H Hv'; cbn [ren_term].
  pose proof (LR_wf _ _ _ _ _ _ HL) as Hs; pose proof (Q_rst _ _ _ _ _ _ w Hs) as Hsw.
  pose proof (CVS_ren _ _ w x r r' _ Hr H Hc) as Hc'.
  apply (neEmp _ _ _ _ _ _ (rc w c0)); [now apply (ERS_ren _ _ _ w x r)| |exact Hc'|].
  + replace (ren_term (upRen_term_term x) P)[(ren_term x n)..] with (ren_term x P[n..]) by now asimpl.
    now apply (IH _ w).
  + pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w He) Hv') as E1.
    apply (eq_ind _ (fun z : V0 D w => EQ (Rh w (inst r (tEmptyElim s P n))) (rc w c0) z c' v')) with (2 := res_dv _ _ c0 _ w) in E1; cbn beta in E1.
    refine (EQ_tm _ _ _ _ _ _ _ _ _ _ _ E1 Hsw _).
    pose proof (proj2 (STB_emp _ _ _ _ _ _ _ Hr Hs Hn Hc) D w (fun n => r' (x n)) H) as K.
    apply (eq_ind _ (fun z : V0 D w => T (rc w c0) (rc w c0) (Rh w (inst r (tEmptyElim s P n))) z (inst (fun n0 => r' (x n0)) (tEmptyElim s P n)) z)) with (2 := res_dv _ _ c0 _ w) in K; cbn beta in K.
    change (tEmptyElim s (ren_term (upRen_term_term x) P) (ren_term x n)) with (ren_term x (tEmptyElim s P n)); rewrite inst_x; exact K.
- intros G r A y P hr z n V0 c0 V c v B Hn HL IH Hc He D w x r' V' c' v' Hr Hr' H Hv'; cbn [ren_term].
  pose proof (LR_wf _ _ _ _ _ _ HL) as Hs; pose proof (Q_rst _ _ _ _ _ _ w Hs) as Hsw.
  pose proof (CVS_ren _ _ w x r r' _ Hr H Hc) as Hc'.
  apply (neId _ _ _ _ _ _ _ _ _ (rc w c0)); [exact (act_ne _ _ w B)|now apply (NID_ren _ _ w x r)| |exact Hc'|].
  + replace (ren_term (upRen_term_term (upRen_term_term x)) P)[(ren_term x n) .: (ren_term x z)..] with (ren_term x P[n .: z..]) by now asimpl.
    now apply (IH _ w).
  + pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w He) Hv') as E1.
    apply (eq_ind _ (fun z0 : V0 D w => EQ (Rh w (inst r (tIdElim A y P hr z n))) (rc w c0) z0 c' v')) with (2 := res_dv _ _ c0 _ w) in E1; cbn beta in E1.
    refine (EQ_tm _ _ _ _ _ _ _ _ _ _ _ E1 Hsw _).
    pose proof (proj2 (STB_id _ _ _ _ _ _ _ _ _ _ Hr Hs B Hn Hc) D w (fun n => r' (x n)) H) as K.
    apply (eq_ind _ (fun z0 : V0 D w => T (rc w c0) (rc w c0) (Rh w (inst r (tIdElim A y P hr z n))) z0 (inst (fun n0 => r' (x n0)) (tIdElim A y P hr z n)) z0)) with (2 := res_dv _ _ c0 _ w) in K; cbn beta in K.
    change (tIdElim (ren_term x A) (ren_term x y) (ren_term (upRen_term_term (upRen_term_term x)) P) (ren_term x hr) (ren_term x z) (ren_term x n)) with (ren_term x (tIdElim A y P hr z n)); rewrite inst_x; exact K.
- intros G r n G0 w0 Va a Ka Vf f g V c v Hn IHn He D w x r' V' c' v' Hr Hr' H Hv'; cbn [ren_term].
  destruct (NE_ok _ _ _ _ _ _ Hn Hr) as [Hs [Hg Hg']].
  pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w He) Hv') as E1.
  pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ (sg_N1 _ _ _ Hs Hg D w)) E1) as E2.
  apply (neFst D r' _ G0 (w ∘ w0) _ a _ _ f (res (cSg G G0 w0 a f) w g)).
  + apply (IHn _ w); auto; exact (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Hs Hg)).
  + assert (Hn' : T (cSg D G0 (w ∘ w0) a f) (cSg D G0 (w ∘ w0) a f) (Rh w (inst r n)) (res (cSg G G0 w0 a f) w g) (inst r' (ren_term x n)) (res (cSg G G0 w0 a f) w g)).
    { rewrite inst_x; exact (Hg' D w (fun n => r' (x n)) H). }
    exact (EQ_tm _ _ _ _ _ _ _ _ _ _ _ E2 (sg_a (w ∘ w0) a f (Q_rst _ _ _ _ _ _ w Hs)) (sg_A (w ∘ w0) a f (w ∘ w0) a f Hn')).
- intros G r n G0 w0 Va a Ka Vf f g k q V c v Hn IHn He D w x r' V' c' v' Hr Hr' H Hv'; cbn [ren_term].
  destruct (NE_ok _ _ _ _ _ _ Hn Hr) as [Hs [Hg Hg']]; pose proof (Q_rst _ _ _ _ _ _ w Hs) as Hsw; change (wf (cSg D G0 (w ∘ w0) a f)) in Hsw.
  assert (Hn' : T (cSg D G0 (w ∘ w0) a f) (cSg D G0 (w ∘ w0) a f) (Rh w (inst r n)) (res (cSg G G0 w0 a f) w g) (inst r' (ren_term x n)) (res (cSg G G0 w0 a f) w g)).
  { rewrite inst_x; exact (Hg' D w (fun n => r' (x n)) H). }
  pose proof (e_l Hsw Hn') as Hl; pose proof (e_r Hsw Hn') as Hrr; pose proof (sg_A (w ∘ w0) a f (w ∘ w0) a f Hn') as HA.
  pose proof (sg_k (w ∘ w0) a f Hsw Hl) as k1; pose proof (sg_k (w ∘ w0) a f Hsw Hrr) as k2.
  pose proof (sg_q (w ∘ w0) a f (w ∘ w0) a f Hl (sg_A (w ∘ w0) a f (w ∘ w0) a f Hl)) as q1; pose proof (sg_q (w ∘ w0) a f (w ∘ w0) a f Hrr (sg_A (w ∘ w0) a f (w ∘ w0) a f Hrr)) as q2.
  pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w He) Hv') as E1.
  pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ (sg_N2 _ _ _ Hs Hg k q D w k1 q1)) E1) as E2.
  destruct (sg_B (w ∘ w0) a f (w ∘ w0) a f Hsw Hn' HA HA k1 q1 k2 q2) as [B1 B2].
  apply (neSnd D r' _ G0 (w ∘ w0) _ a _ _ f (res (cSg G G0 w0 a f) w g) k2 q2).
  + apply (IHn _ w); auto; exact (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Hs Hg)).
  + exact (EQ_tm _ _ _ _ _ _ _ _ _ _ _ E2 B1 B2).
- intros G r u P v D w x r' s' V' c' v' _ _ _ [HQ _]; destruct c'; try contradiction; constructor.
- intros G r u v D w x r' s' V' c' v' _ _ _ [HQ _]; destruct c'; try contradiction; constructor.
- intros G r u v D w x r' s' V' c' v' _ _ _ [HQ _]; destruct c'; try contradiction; constructor.
- intros G r u C HC IH D w x r' s' V' c' v' Hr Hr' H [HQ HT]; destruct c'; try contradiction.
  destruct HT as (_&H1&H2&H3); constructor; apply (IH _ w); auto.
  exact (cS_Q _ _ _ H1 H2 H3).
- intros G r u l S HC IH D w x r' s' V' c' v' Hr Hr' H [HQ HT]; destruct c'; try contradiction.
  destruct HT as (_&H1&_); apply vlU; apply (IH _ w); auto; rewrite <- El_rc; apply El_iff; exact H1.
- intros G r u G0 w0 so Va a Ka Vf f g _ IH D w x r' s' V' c' v' Hr Hr' H He; destruct c' as [| | | | |D G0' w0' so' Va' a' Ka' Vf' f'|]; try (destruct (proj1 He)).
  destruct (pi_dom (w ∘ w0) so a f w0' so' a' f' (proj1 He)) as [e Ha]; subst so'.
  constructor; intros X y b v1 k1 Hb.
  destruct (e_from (Ha X y) (proj2 Hb)) as [v Hv].
  assert (He' : eqE (Ent b (rc (y ∘ (w ∘ w0)) a) v) (Ent b (rc (y ∘ w0') a') v1)) by exact (conj (Ha X y) Hv).
  pose proof (eqE_l _ _ _ He') as Hb'; pose proof (proj2 (pi_K (w ∘ w0) so a f (q_l (proj1 He)) X y _ _) Hb') as k.
  assert (Eq : ren_term (upRen_term_term x) (tApp (shf u) (tRel 0) so) = tApp (shf (ren_term x u)) (tRel 0) so) by (cbn; now rewrite Basics.shf_ren).
  refine (eq_ind _ (fun t => VAL X _ t _ _ _ _) _ _ Eq).
  apply (IH X (y ∘ w) b v k Hb' _ hid); [apply sim_cons; [exact Hb'|now apply sim_rst]|apply sim_cons; [exact Hb|now apply sim_rst]|now apply REN_under|].
  refine (EQ_hidl X _ _ (f X (y ∘ w ∘ w0) b v k) (g X (y ∘ w) b v k) _ (f' X (y ∘ w0') b v1 k1) (v' X y b v1 k1) _); rewrite inst_eta; cbn [et].
  pose proof (pi_Q (w ∘ w0) so a f w0' so a' f' X y _ _ _ _ (proj1 He) Hv k k1) as K1.
  pose proof (pi_T (w ∘ w0) so a f w0' so a' f' _ _ _ _ X y _ _ _ _ (proj2 He) Hv k k1) as K2; rewrite Rh_comp in K2; exact (conj K1 K2).
- intros G r u G0 w0 Va a Ka Vf f g Hs Hu _ IH1 _ IH2 D w x r' s' V' c' g' Hr Hr' H He.
  pose proof (STB_ren _ _ w x r r' u _ (cSg G G0 w0 a f) g _ c' g' Hr Hr' Hs H Hu He) as Hu'; destruct c' as [| | | | | |D G0' w0' Va' a' Ka' Vf' f']; try (destruct (proj1 He)).
  destruct He as [HQ HT]; pose proof (proj1 Hu) as Ht; pose proof (sg_A (w ∘ w0) a f w0' a' f' HT) as HA.
  assert (HT' : T (cSg D G0 (w ∘ w0) a f) (cSg D G0' w0' a' f') (Rh w (inst r u)) (res (cSg G G0 w0 a f) w g) (inst r' (ren_term x u)) g').
  { refine (e_trans HQ (q_r HQ) HT (EQ_T _ _ _ _ _ _ _ _ (conj HQ HT) _)); rewrite inst_x; exact (proj2 Hu D w (fun n => r' (x n)) H). }
  constructor; [exact (q_r HQ)|exact Hu'| |].
  + refine (IH1 _ w x r' _ _ _ _ Hr Hr' H _); exact (EQ_trans _ _ _ _ _ _ _ _ _ _ (sg_N1 _ _ _ Hs Ht D w) (conj (proj2 (pi_dom _ _ _ _ _ _ _ _ (sg_P HQ)) D hid) HA)).
  + intros k' q'; pose proof (e_l HQ HT) as Tl; pose proof (sg_k (w ∘ w0) a f (q_l HQ) Tl) as k1; pose proof (sg_q (w ∘ w0) a f (w ∘ w0) a f Tl (sg_A (w ∘ w0) a f (w ∘ w0) a f Tl)) as q1.
    pose proof (sg_k _ _ _ Hs Ht) as k0; pose proof (sg_q _ _ _ _ _ _ Ht (sg_A _ _ _ _ _ _ Ht)) as q0.
    refine (IH2 k0 q0 _ w x r' _ _ _ _ Hr Hr' H _); refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (sg_N2 _ _ _ Hs Ht k0 q0 D w k1 q1) _).
    exact (sg_B (w ∘ w0) a f w0' a' f' HQ HT HA (sg_A (w ∘ w0) a f w0' a' f' HT') k1 q1 k' q').
Qed.

Lemma LR_Q so G r A V (c : bcode so G V) V' (c' : bcode so G V') : okenv r -> LR so G r A V c -> Q c c' -> LR so G r A V' c'.
Proof.
intros Hr H Hc; rewrite <- (rinstId'_term A); refine (proj1 renaming _ _ _ _ _ _ H _ hid id _ _ _ Hr Hr (sim_REN _ _ _ Hr Hr) _).
exact (q_trans (Q_hid _ _ _ (q_l Hc)) Hc).
Qed.
(** reducibility only depends on the environment up to relatedness *)
Theorem LR_sim so G (r r' : env G) A V (c : bcode so G V) : sim r r' -> LR so G r A V c -> LR so G r' A V c.
Proof.
intros H HA; pose proof (sim_r _ _ _ (sim_sym _ _ _ H)) as Hr; rewrite <- (rinstId'_term A).
exact (proj1 renaming _ _ _ _ _ _ HA _ hid id _ _ _ Hr (sim_r _ _ _ H) (sim_REN _ _ _ Hr H) (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ HA))).
Qed.
Lemma VAL_sim G (r r' : env G) t {σ} V (c : bcode σ G V) v {σ'} V' (c' : bcode σ' G V') v' : sim r r' -> EQ (inst r t) c v c' v' -> VAL G r t _ V c v -> VAL G r' t _ V' c' v'.
Proof.
intros H He Ht; pose proof (sim_r _ _ _ (sim_sym _ _ _ H)) as Hr; rewrite <- (rinstId'_term t).
exact (proj2 (proj2 renaming) _ _ _ _ _ _ _ Ht _ hid id _ _ _ _ _ Hr (sim_r _ _ _ H) (sim_REN _ _ _ Hr H) (EQ_hidl _ _ _ _ _ _ _ _ He)).
Qed.

(** * Inversions *)
Lemma NE_inv G r t V (c : bcode set G V) v : NE G r t V c v -> match t with
| tRel n => EQ (et (r n)) (ec (r n)) (ev (r n)) c v
| tApp n u so => exists G0 (w0 : G ⊑ G0) Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g v0 (k : Ka G w0 (inst r u) v0),
    NE G r n _ (cPi G G0 w0 so a f) g /\ VAL G r u _ _ (rc w0 a) v0 /\ STB r u (rc w0 a) v0 /\
    EQ (inst r (tApp n u so)) (f G w0 (inst r u) v0 k) (g G hid (inst r u) v0 k) c v
| tNatElim s P a b n => exists V0 (c0 : bcode set G V0), NRS r n vN /\ LR set G r P[n..] V0 c0 /\ EQ (inst r (tNatElim s P a b n)) c0 (dv0 c0) c v
| tEmptyElim s P e => exists V0 (c0 : bcode set G V0), ERS s r e /\ LR set G r P[e..] V0 c0 /\ EQ (inst r (tEmptyElim s P e)) c0 (dv0 c0) c v
| tIdElim A x P hr y e => exists V0 (c0 : bcode set G V0), bot G /\ NID r x y /\ LR set G r P[e .: y..] V0 c0 /\ EQ (inst r (tIdElim A x P hr y e)) c0 (dv0 c0) c v
| tFst n => exists G0 (w0 : G ⊑ G0) Va (a : bcode set G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g, NE G r n _ (cSg G G0 w0 a f) g /\ EQ (inst r (tFst n)) (rc w0 a) (g1 g G hid) c v
| tSnd n => exists G0 (w0 : G ⊑ G0) Va (a : bcode set G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g (k : Ka G w0 (inst r (tFst n)) (g1 g G hid)) (q : gR g G hid (inst r (tFst n))),
    NE G r n _ (cSg G G0 w0 a f) g /\ EQ (inst r (tSnd n)) (f G w0 (inst r (tFst n)) (g1 g G hid) k) (g2 g G hid (inst r (tFst n)) k q) c v
| _ => False end.
Proof. destruct 1; [assumption|exists G0, w0, Va, a, Ka, Vf, f, g, v, k; auto|exists V0, c0; auto|exists V0, c0; auto|exists V0, c0; auto|exists G0, w0, Va, a, Ka, Vf, f, g; auto|exists G0, w0, Va, a, Ka, Vf, f, g, k, q; auto]. Qed.
Definition VALi {G} (r : env G) t {s V} (c : bcode s G V) : V G hid -> Prop := match c in code _ s G V return env G -> term -> V G hid -> Prop with
| cS _ _ _ => fun _ _ _ => True
| cE _ _ => fun _ _ _ => True
| cN _ _ => fun _ _ _ => True
| cT _ G => fun r t C => LR prop G r t _ (cS U_leaf G C)
| cL _ G l => fun r t S => LR set G r t _ (El (Uc S))
| cP _ G G0 w0 so Va a Ka Vf f => fun r t g => forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) ->
   VAL D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) (tApp (shf t) (tRel 0) so) _ _ (f D (w ∘ w0) b v k) (g D w b v k)
| cG _ G G0 w0 Va a Ka Vf f => fun r t g => VAL G r (tFst t) _ _ (rc w0 a) (g1 g G hid) /\
   forall (k : Ka G w0 (inst r (tFst t)) (g1 g G hid)) (q : gR g G hid (inst r (tFst t))), VAL G r (tSnd t) _ _ (f G w0 (inst r (tFst t)) (g1 g G hid) k) (g2 g G hid (inst r (tFst t)) k q) end r t.
Lemma VAL_inv G r t s V (c : bcode s G V) v : VAL G r t s V c v -> VALi r t c v.
Proof. destruct 1; try exact I; try assumption; now split. Qed.
Lemma NE_nored G r t V (c : bcode set G V) v : NE G r t V c v -> forall o t', red r t o t' -> False.
Proof.
induction 1 as [| |s G r P a b n V0 c0 V c v Hn| |G r A x P hr y e V0 c0 V c v B Hn| |]; intros o t' Hred; inversion Hred; subst; eauto.
- match goal with H : NE _ _ (tLambda _ _ _) _ _ _ |- _ => exact (NE_inv _ _ _ _ _ _ H) end.
- match goal with K : NRS _ _ vZ |- _ => discriminate (NRS_uniq _ _ _ _ _ Hn K) end.
- match goal with K : NRS _ _ (vS _) |- _ => discriminate (NRS_uniq _ _ _ _ _ Hn K) end.
- match goal with K : CID _ _ _ |- _ => exact (proj2 (proj2 Hn) (proj2 (proj2 K))) end.
- match goal with H : NE _ _ (tPair _ _ _ _) _ _ _ |- _ => exact (NE_inv _ _ _ _ _ _ H) end.
- match goal with H : NE _ _ (tPair _ _ _ _) _ _ _ |- _ => exact (NE_inv _ _ _ _ _ _ H) end.
Qed.
(* neutral types, at both sorts *)
Definition NEi s G (r : env G) A V : bcode s G V -> Prop := match s return bcode s G V -> Prop with
| prop => fun c => exists C, NE G r A _ (cT U_leaf G) C /\ Q (cS U_leaf G C) c
| set => fun c => exists l S, NE G r A _ (cL U_leaf G l) S /\ Q (El (Uc S)) c end.
Definition PIi s G (r : env G) F so B V : bcode s G V -> Prop := match s return bcode s G V -> Prop with
| set => fun c => exists G0 (w0 : G ⊑ G0) Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)),
      LR so G r F _ (rc w0 a) /\
      (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR set D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) /\
      wf (cPi G G0 w0 so a f) /\ Q (cPi G G0 w0 so a f) c
| prop => fun c => exists G0 (w0 : G ⊑ G0) Va (a : bcode so G0 Va) (Ka : KT Va) (p : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), prp D),
      LR so G r F _ (rc w0 a) /\
      (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR prop D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (cS U_leaf D (p D (w ∘ w0) b v k))) /\
      Kok w0 a Ka /\ Q (cPP G w0 p) c end.
Lemma LR_inv so G r A V (c : bcode so G V) : LR so G r A V c -> (exists o A', red r A o A' /\ SC r A /\ LR so G (ext o r) A' V c) \/
  match A with
  | tSort prop => so = set /\ Q (cT U_leaf G) c
  | tSort set => so = set /\ Q (cL U_leaf G tt) c
  | tNat => so = set /\ Q (cN U_leaf G) c
  | tEmpty s => so = s /\ Q (cE0 s G) c
  | tProd F s B => PIi so G r F s B V c
  | tSig F B => so = set /\ exists G0 (w0 : G ⊑ G0) Va (a : bcode set G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)),
      LR set G r F _ (rc w0 a) /\
      (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR set D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) /\
      wf (cSg G G0 w0 a f) /\ Q (cSg G G0 w0 a f) c
  | tId A x y => so = prop /\ exists V0 (a : bcode set G V0) v v', LR set G r A _ a /\ VAL G r x _ _ a v /\ STB r x a v /\ VAL G r y _ _ a v' /\ STB r y a v' /\
      Q (cId a (inst r x) v (inst r y) v') c
  | _ => NEi so G r A V c end.
Proof.
destruct 1 as [so G r A o A' V c H HS H'|G r V c H|G r V c H|G r V c H|s G r V c H|G r F so B G0 w0 Va a Ka Vf f V c HF HB Hs He|G r F so B G0 w0 Va a Ka p V c HF HB Hs He|G r A B G0 w0 Va a Ka Vf f V c HF HB Hs He|G r A x y V a v v' V' c HA H1 H2 H3 H4 H|G r A C V c HN H|G r A l S V c HN H];
  [left; now exists o, A'|right..]; auto.
- exists G0, w0, Va, a, Ka, Vf, f; auto.
- exists G0, w0, Va, a, Ka, p; auto.
- split; [reflexivity|exists G0, w0, Va, a, Ka, Vf, f; auto].
- split; [reflexivity|exists V, a, v, v'; auto 10].
- pose proof (NE_inv _ _ _ _ _ _ HN) as K; destruct A; try (now destruct K); exists C; auto.
- pose proof (NE_inv _ _ _ _ _ _ HN) as K; destruct A; try (now destruct K); exists l, S; auto.
Qed.
Lemma LR_ne_inv so G r A V0 (c0 : bcode set G V0) v0 V (c : bcode so G V) : NE G r A V0 c0 v0 -> LR so G r A V c -> NEi so G r A V c.
Proof.
intros HN H; destruct (LR_inv _ _ _ _ _ _ H) as [(o&A'&K&_)|K]; [destruct (NE_nored _ _ _ _ _ _ HN _ _ K)|].
pose proof (NE_inv _ _ _ _ _ _ HN) as K'; destruct A; try (now destruct K'); exact K.
Qed.

(** * Escape: reducible types normalize, and related environments give convertible types *)
(* a fresh variable, of either sort *)
Lemma okE_var D so G0 (w : (D ,, tNat @ so) ⊑ G0) V (a : bcode so G0 V) : wf (rc w a) -> okE (Ent (tRel 0) (rc w a) (dv0 (rc w a))).
Proof.
intros Ha; split; [exact Ha|]; apply (neutral _ _ _ Ha); [apply Basics.bot_cons|]; intros ->; apply (Basics.N0_var _ (tNat⟨↑⟩)); constructor.
Qed.
Section EscB.
Context {G : context} (r : env G) (B : term) (so : sort) {G0 : context} (w0 : G ⊑ G0) {Va} (a : bcode so G0 Va) (Ka : KT Va).
Context (Hr : okenv r) (Hk : Kok w0 a Ka) (Ha : wf (rc w0 a)).
Context (HB : forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) -> okenv (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) -> CVS (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B).
Lemma esc_binder D (w : D ⊑ G) r' : sim (rste w r) r' ->
  cv (D ,, tNat @ so) (subst_term (up_term_term (sub (rste w r))) B) (subst_term (up_term_term (sub r')) B).
Proof.
intros H; set (u := of_wk (Basics.nxt so D)).
pose proof (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ (u ∘ w) (Q_e a a Ha))) as Ha'.
pose proof (okE_var D so G0 (u ∘ w ∘ w0) Va a Ha') as Hv; set (e := Ent (tRel 0) (rc (u ∘ w ∘ w0) a) (dv0 (rc (u ∘ w ∘ w0) a))) in Hv.
assert (Ho : okenv (cons e (rste (u ∘ w) r))) by (apply sim_cons; [exact Hv|now apply sim_rst]).
pose proof (HB _ (u ∘ w) _ _ (proj2 (Hk _ (u ∘ w) _ _) Hv) Hv Ho _ hid (cons e (rste u r'))) as K.
assert (K' : cv (D ,, tNat @ so) (inst (cons e (rste (u ∘ w) r)) B) (inst (cons e (rste u r')) B)).
{ refine (eq_ind _ (fun t => cv _ t _) (K _) _ (Rh_id _ _)); intros [|n].
  - exact (rstE_id _ _ (Ho 0)).
  - eapply eqE_trans; [exact (rstE_id _ _ (Ho (S n)))|]; eapply eqE_trans; [apply eqE_sym, rstE_comp, Hr|apply eqE_rst, H]. }
assert (U1 : subst_term (up_term_term (sub (rste w r))) B = inst (cons e (rste (u ∘ w) r)) B).
{ unfold inst; apply ext_term; intros [|n]; [reflexivity|]; symmetry; unfold sub; cbn [cons rste rstE et].
  now rewrite <- Rh_comp, (Rh_nxt so D). }
assert (U2 : subst_term (up_term_term (sub r')) B = inst (cons e (rste u r')) B).
{ unfold inst; apply ext_term; intros [|n]; [reflexivity|]; symmetry; exact (Rh_nxt so D _). }
rewrite U1, U2; exact K'.
Qed.
End EscB.
Lemma cv_tProd D F F' so B B' : cv D F F' -> cv (D ,, tNat @ so) B B' -> cv D (tProd F so B) (tProd F' so B').
Proof. intros (S1&S2&[N]) (S1'&S2'&[N']); split; [exact (conj S1 S1')|split; [exact (conj S2 S2')|constructor; now apply eqNf_tProd]]. Qed.
Lemma cv_tSig D F F' B B' : cv D F F' -> cv (D ,, tNat @ set) B B' -> cv D (tSig F B) (tSig F' B').
Proof. intros (S1&S2&[N]) (S1'&S2'&[N']); split; [exact (conj S1 S1')|split; [exact (conj S2 S2')|constructor; now apply eqNf_tSig]]. Qed.
Lemma cv_tId D A A' x x' y y' : cv D A A' -> cv D x x' -> cv D y y' -> cv D (tId A x y) (tId A' x' y').
Proof. intros (S1&S2&[N]) (T1&T2&[M]) (U1&U2&[K]); split; [exact (conj S1 (conj T1 U1))|split; [exact (conj S2 (conj T2 U2))|constructor; now apply eqNf_tId]]. Qed.
Lemma escS G (r : env G) t V (c : bcode set G V) v D (w : D ⊑ G) r' : wf c -> STB r t c v -> sim (rste w r) r' -> cv D (Rh w (inst r t)) (inst r' t).
Proof. intros Hc H Hr; exact (STB_CVS _ _ _ _ _ _ Hc H D w r' Hr). Qed.
Theorem LR_escape so G r A V (c : bcode so G V) : LR so G r A V c -> okenv r -> CVS r A.
Proof.
induction 1 as [so G r A o A' V c Hred HS _ IH|G r V c _|G r V c _|G r V c _|s G r V c _|G r F so B G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs _|G r F so B G0 w0 Va a Ka p V c HF IHF HB IHB Hk _|G r F B G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs _|G r A x y V a v v' V' c HA IHA _ Hx _ Hy _|G r A C V c HN _|G r A l S V c HN _]; intros Hr.
- pose proof (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) as Hr2; intros D w r' H; pose proof (IH Hr2) as IH2.
  destruct (red_ren _ _ w id r r' _ _ _ Hr (sim_r _ _ _ H) H Hred) as (o'&Ho&Hred'); rewrite !rinstId'_term in Hred'.
  pose proof (REN_ext _ _ w id r r' o o' H Ho) as H2.
  destruct (red_inst _ _ _ _ _ Hred) as [R1], (red_inst _ _ _ _ _ Hred') as [R2].
  assert (E0 : inst (ext o' r') (ren_term (shr o id) A') = inst (ext o' r') A') by (destruct o; cbn [shr]; [|now rewrite rinstId'_term]; rewrite inst_x; unfold inst; apply ext_term; now intros [|]).
  refine (Basics.cv_exp _ _ _ _ (sc_Rh _ _ w _ (SC_i _ _ _ Hr HS)) (HS D w r' H) (Rh_red _ _ w _ _ R1) R2 _); rewrite <- ?E0, ?inst_x.
  exact (IH2 D w (fun n => ext o' r' (shr o id n)) H2).
- intros D w r' _; apply Basics.cv_dnf; [exact I|constructor].
- intros D w r' _; apply Basics.cv_dnf; [exact I|constructor].
- intros D w r' _; apply Basics.cv_dnf; [exact I|constructor].
- intros D w r' _; apply Basics.cv_dnf; [exact I|constructor].
- intros D w r' H; pose proof (IHF Hr D w r' H) as Q1; rewrite <- inst_rst in *.
  exact (cv_tProd _ _ _ _ _ _ Q1 (esc_binder r B so w0 a Ka Hr (pi_K _ _ _ _ Hs) (LR_wf _ _ _ _ _ _ HF) (fun D w b v k Hv Ho => IHB D w b v k Hv Ho) D w r' H)).
- intros D w r' H; pose proof (IHF Hr D w r' H) as Q1; rewrite <- inst_rst in *.
  exact (cv_tProd _ _ _ _ _ _ Q1 (esc_binder r B so w0 a Ka Hr Hk (LR_wf _ _ _ _ _ _ HF) (fun D w b v k Hv Ho => IHB D w b v k Hv Ho) D w r' H)).
- intros D w r' H; pose proof (IHF Hr D w r' H) as Q1; rewrite <- inst_rst in *.
  exact (cv_tSig _ _ _ _ _ Q1 (esc_binder r B set w0 a Ka Hr (pi_K _ _ _ _ (sg_P Hs)) (LR_wf _ _ _ _ _ _ HF) (fun D w b v k Hv Ho => IHB D w b v k Hv Ho) D w r' H)).
- intros D w r' H; pose proof (LR_wf _ _ _ _ _ _ HA) as Ha.
  exact (cv_tId _ _ _ _ _ _ _ (IHA Hr D w r' H) (escS _ _ _ _ _ _ D w r' Ha Hx H) (escS _ _ _ _ _ _ D w r' Ha Hy H)).
- intros D w r' H; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [_ [_ K]]; exact (proj1 (K D w r' H)).
- intros D w r' H; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [_ [_ K]]; exact (proj1 (K D w r' H)).
Qed.

Arguments VAL G _ _ {s} _ _ _.
Arguments VAL_inv {G r t s V c v}.
Arguments NE_inv {G r t V c v}.
Arguments LR_inv {so G r A V c}.
