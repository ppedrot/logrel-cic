(* The logical relation over dependent codes: transport and irrelevance. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes AccRel IdRel.
Import Pred (cv, cv_sym, cv_trans).
Set Universe Polymorphism.
Set Primitive Projections.

(** * Codes over a context, at the identity *)
Notation Q c c' := (Eq (rl U_leaf c _ _ c') _ hid hid).
Notation T c c' := (E (rl U_leaf c _ _ c') _ hid hid).
Infix "≃" := (fun c c' => Q c c') (at level 70, only parsing).
Notation wf c := (Q c c).
(* structural equivalence of products; [Q] is weaker, as it also relates all products of propositions with the same relation *)
Notation Sq c c' := (Eq (srl U_leaf c _ _ c') _ hid hid).
(* relations on the arguments of a product; they are validity, see [Kok] *)
Notation KT Va := (forall D (w : D ⊑ _), term -> Va D w -> term -> Va D w -> Prop).
(* restriction of codes and values *)
Definition res {G V} (c : bcode G V) {D} (w : D ⊑ G) (v : V G hid) : V D w := rv U_leaf c G hid D w v.
Lemma rc_id G V (c : bcode G V) : rc hid c = c. Proof. destruct c; reflexivity. Qed.
Lemma rc_comp G V (c : bcode G V) D (w : D ⊑ G) X (u : X ⊑ D) : rc u (rc w c) = rc (u ∘ w) c. Proof. destruct c; reflexivity. Qed.
Lemma res_id G V (c : bcode G V) v : res c hid v = v. Proof. destruct c; try reflexivity; apply (Lr_id U_leaf). Qed.
Lemma res_comp G V (c : bcode G V) D (w : D ⊑ G) X (u : X ⊑ D) v : res (rc w c) u (res c w v) = res c (u ∘ w) v.
Proof. destruct c; try reflexivity; apply (Lr_comp U_leaf). Qed.
Lemma rv_rc G V (c : bcode G V) D (w : D ⊑ G) X (x : X ⊑ D) Y (y : Y ⊑ X) v : rv U_leaf (rc w c) X x Y y v = rv U_leaf c X (x ∘ w) Y y v.
Proof. destruct c; reflexivity. Qed.
Lemma dv_rc G V (c : bcode G V) D (w : D ⊑ G) X (x : X ⊑ D) : dv U_leaf (rc w c) X x = dv U_leaf c X (x ∘ w).
Proof. destruct c; reflexivity. Qed.
Lemma El_rc G V (c : scode G V) D (w : D ⊑ G) : El (rc w c) = rc w (El c). Proof. destruct c as [| | |? []| |]; reflexivity. Qed.
Lemma Q_iff G V (c : bcode G V) G' V' (c' : bcode G' V') X (w : X ⊑ G) (w' : X ⊑ G') : Q (rc w c) (rc w' c') <-> Eq (rl U_leaf c _ _ c') X w w'.
Proof. destruct c, c'; reflexivity. Qed.
Lemma T_iff G V (c : bcode G V) G' V' (c' : bcode G' V') X (w : X ⊑ G) (w' : X ⊑ G') t v t' v' :
  T (rc w c) (rc w' c') t v t' v' <-> E (rl U_leaf c _ _ c') X w w' t v t' v'.
Proof. destruct c, c'; reflexivity. Qed.
Lemma Q_rst G V (c : bcode G V) V' (c' : bcode G V') D (w : D ⊑ G) : Q c c' -> Q (rc w c) (rc w c').
Proof. intros H; apply Q_iff; exact (Eq_rst _ _ _ _ _ _ _ _ _ w H). Qed.
Lemma T_rst G V (c : bcode G V) V' (c' : bcode G V') D (w : D ⊑ G) t v t' v' : Q c c' -> T c c' t v t' v' ->
  T (rc w c) (rc w c') (Rh w t) (res c w v) (Rh w t') (res c' w v').
Proof. intros H K; apply T_iff; exact (E_rst _ _ _ _ _ _ _ _ _ w _ _ _ _ H K). Qed.

(** two values of a term, at equivalent codes *)
Definition EQ {G} (t : term) {V} (c : bcode G V) (v : V G hid) {V'} (c' : bcode G V') (v' : V' G hid) : Prop := Q c c' /\ T c c' t v t v'.
Section EQ.
Context {G : context}.
Lemma EQ_refl t V (c : bcode G V) v : wf c -> T c c t v t v -> EQ t c v c v. Proof. now split. Qed.
Lemma EQ_sym t V (c : bcode G V) v V' (c' : bcode G V') v' : EQ t c v c' v' -> EQ t c' v' c v.
Proof. intros [H K]; split; [exact (q_sym _ _ _ H)|exact (e_sym _ _ _ H K)]. Qed.
Lemma EQ_trans t V (c : bcode G V) v V' (c' : bcode G V') v' V'' (c'' : bcode G V'') v'' : EQ t c v c' v' -> EQ t c' v' c'' v'' -> EQ t c v c'' v''.
Proof. intros [H K] [H' K']; split; [exact (q_trans _ _ _ _ H H')|exact (e_trans _ _ _ _ H H' K K')]. Qed.
Lemma EQ_rst t V (c : bcode G V) v V' (c' : bcode G V') v' D (w : D ⊑ G) : EQ t c v c' v' -> EQ (Rh w t) (rc w c) (res c w v) (rc w c') (res c' w v').
Proof. intros [H K]; split; [now apply Q_rst|now apply T_rst]. Qed.
(* changing the term *)
Lemma EQ_tm t t' V1 (c1 : bcode G V1) v1 V2 (c2 : bcode G V2) v2 V3 (c3 : bcode G V3) v3 :
  EQ t c1 v1 c2 v2 -> Q c1 c3 -> T c1 c3 t v1 t' v3 -> EQ t' c3 v3 c2 v2.
Proof.
intros [H K] H' K'; pose proof (q_sym _ _ _ H') as Hs; split; [exact (q_trans _ _ _ _ Hs H)|].
pose proof (mix2 _ _ H' K') as M; pose proof (mix _ _ H K M) as M'; pose proof (e_r _ _ _ (q_l _ _ _ H) M) as M2.
refine (e_trans _ _ _ _ Hs H _ M').
exact (e_trans _ _ _ _ Hs (q_l _ _ _ H) (e_sym _ _ _ H' K') M).
Qed.
Lemma EQ_T t t' V (c : bcode G V) v V' (c' : bcode G V') v' : EQ t c v c' v' -> T c c t v t' v -> T c' c' t v' t' v'.
Proof.
intros [H K] M; pose proof (mix _ _ H K M) as M'; pose proof (q_sym _ _ _ H) as Hs.
exact (e_trans _ _ _ _ Hs H (e_sym _ _ _ H K) (e_trans _ _ _ _ (q_l _ _ _ H) H M M')).
Qed.
Lemma EQ_l t V (c : bcode G V) v V' (c' : bcode G V') v' : EQ t c v c' v' -> EQ t c v c v.
Proof. intros H; exact (EQ_trans _ _ _ _ _ _ _ _ _ _ H (EQ_sym _ _ _ _ _ _ _ H)). Qed.
Lemma EQ_r t V (c : bcode G V) v V' (c' : bcode G V') v' : EQ t c v c' v' -> EQ t c' v' c' v'.
Proof. intros H; exact (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ H) H). Qed.
Lemma EQ_hid t V (c : bcode G V) v : wf c -> T c c t v t v -> EQ t (rc hid c) (res c hid v) c v.
Proof. intros H K; unfold EQ; rewrite (res_id _ _ c v); destruct c; exact (conj H K). Qed.
End EQ.
Lemma EQ_comp t G V (c : bcode G V) v D (w : D ⊑ G) X (u : X ⊑ D) : wf c -> T c c t v t v ->
  EQ (Rh (u ∘ w) t) (rc u (rc w c)) (res (rc w c) u (res c w v)) (rc (u ∘ w) c) (res c (u ∘ w) v).
Proof.
intros H K; pose proof (Q_rst _ _ _ _ _ _ (u ∘ w) H) as H'; pose proof (T_rst _ _ _ _ _ _ (u ∘ w) _ _ _ _ H K) as K'.
unfold EQ; rewrite (res_comp _ _ c _ w _ u v); destruct c; exact (conj H' K').
Qed.

(** * Environments *)
Unset Universe Polymorphism.
Record ent (G : context) := Ent { et : term; eV : forall D, D ⊑ G -> Type; ec : bcode G eV; ev : eV G hid }.
Arguments Ent {G} _ {eV}. Arguments et {G}. Arguments eV {G}. Arguments ec {G}. Arguments ev {G}.
Definition eqE {G} (e e' : ent G) := Q (ec e) (ec e') /\ T (ec e) (ec e') (et e) (ev e) (et e') (ev e').
Notation okE e := (eqE e e).
Definition rstE {D G} (w : D ⊑ G) (e : ent G) : ent D := Ent (Rh w (et e)) (rc w (ec e)) (res (ec e) w (ev e)).
Definition env G := nat -> ent G.
Definition cons {G} (e : ent G) (r : env G) : env G := fun n => match n with 0 => e | S n => r n end.
Definition rste {D G} (w : D ⊑ G) (r : env G) : env D := fun n => rstE w (r n).
Definition sub {G} (r : env G) : nat -> term := fun n => et (r n).
Definition inst {G} (r : env G) (t : term) := subst_term (sub r) t.
Definition sim {G} (r r' : env G) := forall n, eqE (r n) (r' n).
Notation okenv r := (sim r r).
Definition REN {D G} (w : D ⊑ G) (x : nat -> nat) (r : env G) (r' : env D) := forall n, eqE (rstE w (r n)) (r' (x n)).
Lemma eqE_sym G (e e' : ent G) : eqE e e' -> eqE e' e. Proof. intros [H K]; split; [exact (q_sym _ _ _ H)|exact (e_sym _ _ _ H K)]. Qed.
Lemma eqE_trans G (e e' e'' : ent G) : eqE e e' -> eqE e' e'' -> eqE e e''.
Proof. intros [H K] [H' K']; split; [exact (q_trans _ _ _ _ H H')|exact (e_trans _ _ _ _ H H' K K')]. Qed.
Lemma eqE_r G (e e' : ent G) : eqE e e' -> okE e'. Proof. intros H; exact (eqE_trans _ _ _ _ (eqE_sym _ _ _ H) H). Qed.
Lemma eqE_l G (e e' : ent G) : eqE e e' -> okE e. Proof. intros H; exact (eqE_trans _ _ _ _ H (eqE_sym _ _ _ H)). Qed.
Lemma eqE_rst D G (w : D ⊑ G) (e e' : ent G) : eqE e e' -> eqE (rstE w e) (rstE w e').
Proof. intros [H K]; split; [now apply Q_rst|now apply T_rst]. Qed.
Lemma rstE_comp X D G (u : X ⊑ D) (w : D ⊑ G) (e : ent G) : okE e -> eqE (rstE u (rstE w e)) (rstE (u ∘ w) e).
Proof. intros [H K]; unfold eqE; cbn [rstE et eV ec ev]; rewrite Rh_comp; exact (EQ_comp _ _ _ _ _ _ w _ u H K). Qed.
Lemma rstE_id G (e : ent G) : okE e -> eqE (rstE hid e) e.
Proof. intros [H K]; unfold eqE; cbn [rstE et eV ec ev]; rewrite Rh_id; exact (EQ_hid _ _ _ _ H K). Qed.
Lemma sim_sym G (r r' : env G) : sim r r' -> sim r' r. Proof. intros H n; apply eqE_sym, H. Qed.
Lemma sim_r G (r r' : env G) : sim r r' -> okenv r'. Proof. intros H n; exact (eqE_r _ _ _ (H n)). Qed.
Lemma sim_rst D G (w : D ⊑ G) (r r' : env G) : sim r r' -> sim (rste w r) (rste w r'). Proof. intros H n; apply eqE_rst, H. Qed.
Lemma sim_cons G e e' (r r' : env G) : eqE e e' -> sim r r' -> sim (cons e r) (cons e' r'). Proof. intros H H' [|n]; [exact H|apply H']. Qed.
Lemma sim_REN G (r r' : env G) : okenv r -> sim r r' -> REN hid id r r'. Proof. intros H H' n; exact (eqE_trans _ _ _ _ (rstE_id _ _ (H n)) (H' n)). Qed.
Lemma inst_x D x (r' : env D) t : inst r' (ren_term x t) = inst (fun n => r' (x n)) t.
Proof. unfold inst; rewrite renSubst_term; now apply ext_term. Qed.
Lemma inst_rst D G (w : D ⊑ G) (r : env G) t : inst (rste w r) t = Rh w (inst r t).
Proof. unfold inst, Rh, Pred.R; rewrite substRen_term; now apply ext_term. Qed.

(** a term whose instances are related in all related environments *)
Definition STB {G} (r : env G) t {V} (c : bcode G V) (v : V G hid) := T c c (inst r t) v (inst r t) v /\
  forall D (w : D ⊑ G) r', sim (rste w r) r' -> T (rc w c) (rc w c) (Rh w (inst r t)) (res c w v) (inst r' t) (res c w v).
Lemma STB_eq G (r : env G) t V (c : bcode G V) v V' (c' : bcode G V') v' : STB r t c v -> EQ (inst r t) c v c' v' -> STB r t c' v'.
Proof.
intros [H1 H2] He; split; [exact (EQ_T _ _ _ _ _ _ _ _ He H1)|]; intros D w r' Hr.
exact (EQ_T _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w He) (H2 _ _ _ Hr)).
Qed.
Lemma REN_step X D G (u : X ⊑ D) (w : D ⊑ G) x (r : env G) r' r1 : okenv r -> REN w x r r' -> sim (rste u r') r1 -> sim (rste (u ∘ w) r) (fun n => r1 (x n)).
Proof. intros Hr H H1 n; exact (eqE_trans _ _ _ _ (eqE_sym _ _ _ (rstE_comp _ _ _ u w _ (Hr n))) (eqE_trans _ _ _ _ (eqE_rst _ _ u _ _ (H n)) (H1 (x n)))). Qed.
Lemma STB_gen D G (w : D ⊑ G) r r' t t' V (c : bcode G V) v : wf c -> STB r t c v ->
  (forall X (u : X ⊑ D) r1, sim (rste u r') r1 -> exists r2, sim (rste (u ∘ w) r) r2 /\ inst r1 t' = inst r2 t) -> okenv r' ->
  STB r' t' (rc w c) (res c w v).
Proof.
intros Hc [H1 H2] Hm Hr'; pose proof (Q_rst _ _ _ _ _ _ w Hc) as Hcw.
assert (B : forall X (u : X ⊑ D) r1, sim (rste u r') r1 -> T (rc u (rc w c)) (rc u (rc w c)) (Rh u (Rh w (inst r t))) (res (rc w c) u (res c w v)) (inst r1 t') (res (rc w c) u (res c w v))).
{ intros X u r1 Hu; destruct (Hm X u r1 Hu) as (r2&K1&K2); rewrite K2, Rh_comp.
  exact (EQ_T _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ (EQ_comp _ _ _ _ _ _ w _ u Hc H1)) (H2 _ _ _ K1)). }
assert (A : T (rc w c) (rc w c) (Rh w (inst r t)) (res c w v) (inst r' t') (res c w v)).
{ pose proof (B D hid (rste hid r') (sim_rst _ _ hid _ _ Hr')) as K; rewrite Rh_id, inst_rst, Rh_id in K.
  exact (EQ_T _ _ _ _ _ _ _ _ (EQ_hid _ _ _ _ Hcw (T_rst _ _ _ _ _ _ w _ _ _ _ Hc H1)) K). }
split; [exact (e_r _ _ _ Hcw A)|]; intros X u r1 Hu; pose proof (Q_rst _ _ _ _ _ _ u Hcw) as Hcu.
exact (e_trans _ _ _ _ Hcu Hcu (e_sym _ _ _ Hcu (T_rst _ _ _ _ _ _ u _ _ _ _ Hcw A)) (B X u r1 Hu)).
Qed.
Lemma STB_ren D G (w : D ⊑ G) x r r' t V (c : bcode G V) v V' (c' : bcode D V') v' : okenv r -> okenv r' -> wf c -> REN w x r r' -> STB r t c v ->
  EQ (Rh w (inst r t)) (rc w c) (res c w v) c' v' -> STB r' (ren_term x t) c' v'.
Proof.
intros Hr Hr' Hc H Ht He; refine (STB_eq _ _ _ _ _ _ _ _ _ (STB_gen _ _ w r _ t _ _ _ _ Hc Ht _ Hr') _).
- intros X u r1 Hu; exists (fun n => r1 (x n)); split; [now apply (REN_step _ _ _ u w x r r')|apply inst_x].
- pose proof (Q_rst _ _ _ _ _ _ w Hc) as Hcw; refine (EQ_tm _ _ _ _ _ _ _ _ _ _ _ He Hcw _).
  rewrite inst_x; exact (proj2 Ht D w (fun n => r' (x n)) H).
Qed.

(** * Numerals: a term determines its value *)
Lemma nrel_uniq v : forall v' t t' t'', nrel v t t' -> nrel v' t t'' -> v = v'.
Proof.
assert (Z : forall t a b, [t ⤳* a] -> [t ⤳* b] -> whnf a -> whnf b -> a = b) by (intros; now apply (Pred.wh_det t)).
induction v as [|v IH|]; intros v' t t' t''; destruct v' as [|v'|]; cbn; try reflexivity.
- intros [[H] _] (m&_&[K]&_); discriminate (Z _ _ _ H K ltac:(constructor) ltac:(constructor)).
- intros [[H] _] [m m' K _ W _ _]; pose proof (Z _ _ _ H K ltac:(constructor) ltac:(now constructor)); subst; inversion W.
- intros (m&_&[H]&_) [[K] _]; discriminate (Z _ _ _ H K ltac:(constructor) ltac:(constructor)).
- intros (m&m'&[H]&_&L) (n&n'&[K]&_&L'); pose proof (Z _ _ _ H K ltac:(constructor) ltac:(constructor)) as e; injection e; intros; subst; f_equal; now apply (IH _ n m' n').
- intros (n&_&[H]&_) [m m' K _ W _ _]; pose proof (Z _ _ _ H K ltac:(constructor) ltac:(now constructor)); subst; inversion W.
- intros [m m' K _ W _ _] [[H] _]; pose proof (Z _ _ _ H K ltac:(constructor) ltac:(now constructor)); subst; inversion W.
- intros [m m' K _ W _ _] (n&_&[H]&_); pose proof (Z _ _ _ H K ltac:(constructor) ltac:(now constructor)); subst; inversion W.
Qed.

(** * Reduction of closures; the arguments of constructors come with their values *)
Notation shf := (ren_term shift).
Notation NRS r n v := (STB r n (cN U_leaf _) v).
Definition numE {G} (p : term × num) : ent G := Ent (fst p) (cN U_leaf G) (snd p).
(* the argument of an introduction of accessibility comes with some candidate which contains it *)
Definition accE {G} (f : term) (C : rel G) : ent G := Ent f (cS U_leaf G C) tt.
Definition ext {G} (o : option (ent G)) (r : env G) : env G := match o with None => r | Some e => cons e r end.
Definition oko {G} (o : option (ent G)) := match o with None => True | Some e => okE e end.
Definition sh {G} (o : option (ent G)) (t : term) := match o with None => t | Some _ => shf t end.
Definition IRS {G} (r : env G) p f (C : rel G) : Prop := cand C /\ C G hid f f /\ toI (inst r p) f /\
  forall D (w : D ⊑ G) r', sim (rste w r) r' -> exists f', toI (inst r' p) f' /\ C D w (Rh w f) f'.
(* the proof of an equality reduces to reflexivity, in all related environments *)
Definition RFS {G} (r : env G) p : Prop := isR (inst r p) /\ forall D (w : D ⊑ G) r', sim (rste w r) r' -> isR (inst r' p).
Definition stp P a b := tApp (tApp (shf b) (tRel 0)) (tNatElim (ren_term (upRen_term_term shift) P) (shf a) (shf b) (tRel 0)).
Inductive red {G} (r : env G) : term -> option (ent G) -> term -> Prop :=
| rBeta A t a : red r (tApp (tLambda A t) a) None (t[a..])
| rApp f o f' u : red r f o f' -> red r (tApp f u) o (tApp f' (sh o u))
| rZ P a b n : NRS r n vZ -> red r (tNatElim P a b n) None a
| rS P a b n m v : NRS r n (vS v) -> inhabited ([inst r n ⤳* tSucc m]) -> red r (tNatElim P a b n) (Some (numE (m, v))) (stp P a b)
| rI A R P F b p f C : IRS r p f C -> red r (tAccElim A R P F b p) (Some (accE f C)) (accRed (shf A) (shf R) (ren_term (upRen_term_term (upRen_term_term shift)) P) (shf F) (shf b) (tRel 0))
| rR A x P hr y e : RFS r e -> red r (tIdElim A x P hr y e) None hr
| rF A B a b : red r (tFst (tPair A B a b)) None a
| rG A B a b : red r (tSnd (tPair A B a b)) None b
| rFc p o p' : red r p o p' -> red r (tFst p) o (tFst p')
| rGc p o p' : red r p o p' -> red r (tSnd p) o (tSnd p').
Lemma NRS_uniq G (r : env G) n v v' : NRS r n v -> NRS r n v' -> v = v'.
Proof. intros [[_ H] _] [[_ H'] _]; exact (nrel_uniq _ _ _ _ _ H H'). Qed.
(* reduction is deterministic, up to the choice of candidates *)
Definition cmpo {G} (o o' : option (ent G)) := o = o' \/ exists f C C', o = Some (accE f C) /\ o' = Some (accE f C').
Lemma sh_cmpo G (o o' : option (ent G)) t : cmpo o o' -> sh o t = sh o' t. Proof. intros [->|(f&C&C'&->&->)]; reflexivity. Qed.
Lemma red_det G (r : env G) A o A' : red r A o A' -> forall o' A'', red r A o' A'' -> cmpo o o' /\ A' = A''.
Proof.
induction 1 as [| | | |A R P F b p f C H| | | | |]; intros o' A'' H'; inversion H'; subst; try (split; [now left|reflexivity]).
all: try match goal with H : red _ (tLambda _ _) _ _ |- _ => solve [inversion H] | H : red _ (tPair _ _ _ _) _ _ |- _ => solve [inversion H] end.
1: match goal with K : red _ f _ _ |- _ => destruct (IHred _ _ K) as [Ko ->]; now rewrite (sh_cmpo _ _ _ u Ko) end.
all: try match goal with K : NRS _ ?n ?a, K' : NRS _ ?n ?b |- _ => assert_fails (constr_eq a b); pose proof (NRS_uniq _ _ _ _ _ K K') as e; try discriminate e; injection e; intros; subst end.
- match goal with K : inhabited ([inst _ _ ⤳* ?a]), K' : inhabited ([inst _ _ ⤳* ?b]) |- _ => assert_fails (constr_eq a b); destruct K as [K], K' as [K'];
  pose proof (Pred.wh_det _ _ _ K K' ltac:(constructor) ltac:(constructor)) as e'; injection e'; intros; subst; split; [now left|reflexivity] end.
- match goal with K : IRS _ _ ?a ?c |- cmpo (Some (accE f _)) (Some (accE ?a ?c)) /\ _ => pose proof (toI_det _ _ _ (proj1 (proj2 (proj2 H))) (proj1 (proj2 (proj2 K)))); subst a;
  split; [right; exists f, C, c; auto|reflexivity] end.
- match goal with K : red _ _ ?o1 ?q |- cmpo _ ?o1 /\ _ = tFst ?q => destruct (IHred _ _ K) as [Ko ->]; exact (conj Ko eq_refl) end.
- match goal with K : red _ _ ?o1 ?q |- cmpo _ ?o1 /\ _ = tSnd ?q => destruct (IHred _ _ K) as [Ko ->]; exact (conj Ko eq_refl) end.
Qed.
Lemma nrel_S v t t' m m' : nrel (vS v) t t' -> [t ⤳* tSucc m] -> [t' ⤳* tSucc m'] -> nrel v m m'.
Proof.
intros (n&n'&[H]&[H']&K) L L'; pose proof (Pred.wh_det _ _ _ H L ltac:(constructor) ltac:(constructor)) as e; pose proof (Pred.wh_det _ _ _ H' L' ltac:(constructor) ltac:(constructor)) as e'.
injection e; injection e'; intros; now subst.
Qed.
Lemma accE_eq G f f' (C : rel G) : cand C -> C G hid f f' -> eqE (accE f C) (accE f' C).
Proof. intros H K; exact (conj (conj (cand_rst _ _ hid _ H) (conj (cand_rst _ _ hid _ H) (fun X u t t' => conj (fun k => k) (fun k => k)))) (conj K K)). Qed.
Lemma red_ok G (r : env G) A o A' : red r A o A' -> oko o.
Proof.
induction 1 as [| | |P a b n m v [[_ H] _] [K]|A R P F b p f C (H1&H2&_)| | | | |]; cbn; auto; [exact (conj I (conj eq_refl (nrel_S _ _ _ _ _ H K K)))|exact (accE_eq _ _ _ _ H1 H2)].
Qed.
Lemma sim_ext G o (r : env G) : oko o -> okenv r -> okenv (ext o r).
Proof. intros Ho H; destruct o; [apply sim_cons; [exact Ho|exact H]|exact H]. Qed.
Definition shr {G} (o : option (ent G)) x := match o with None => x | Some _ => upRen_term_term x end.
Inductive orel {D G} (w : D ⊑ G) : option (ent G) -> option (ent D) -> Prop :=
| oN : orel w None None | oS e e' : eqE (rstE w e) e' -> orel w (Some e) (Some e').
Lemma REN_cons D G (w : D ⊑ G) x r r' e e' : REN w x r r' -> eqE (rstE w e) e' -> REN w (upRen_term_term x) (cons e r) (cons e' r').
Proof. intros H He [|n]; [exact He|exact (H n)]. Qed.
Lemma REN_ext D G (w : D ⊑ G) x r r' o o' : REN w x r r' -> orel w o o' -> REN w (shr o x) (ext o r) (ext o' r').
Proof. intros H [|e e' He]; [exact H|]; now apply REN_cons. Qed.
Lemma STB_rel D G (w : D ⊑ G) x r r' t v : REN w x r r' -> NRS r t v -> nrel v (Rh w (inst r t)) (inst r' (ren_term x t)).
Proof. intros H [_ Ht]; rewrite inst_x; exact (proj2 (Ht D w (fun n => r' (x n)) H)). Qed.
Lemma NRS_ren D G (w : D ⊑ G) x r r' t v : okenv r -> okenv r' -> REN w x r r' -> NRS r t v -> NRS r' (ren_term x t) v.
Proof.
intros Hr Hr' H Ht; apply (STB_ren _ _ w x r r' t _ (cN U_leaf G) v _ (cN U_leaf D) v Hr Hr' I H Ht).
exact (conj I (conj eq_refl (nrel_mono _ _ _ w _ _ (proj2 (proj1 Ht))))).
Qed.
Lemma IRS_ren D G (w : D ⊑ G) x r r' p f C : okenv r -> REN w x r r' -> IRS r p f C ->
  exists f', eqE (rstE w (accE f C)) (accE f' (rst w C)) /\ IRS r' (ren_term x p) f' (rst w C).
Proof.
intros Hr HR (H1&H2&H3&H4); destruct (H4 D w (fun n => r' (x n)) HR) as (f'&K1&K2); exists f'.
split; [exact (accE_eq _ (Rh w f) f' (rst w C) (cand_rst _ _ w _ H1) K2)|].
split; [exact (cand_rst _ _ w _ H1)|split; [exact (c_trans _ H1 D w _ _ _ (c_sym _ H1 D w _ _ K2) K2)|split; [now rewrite inst_x|]]].
intros X u r1 Hu; destruct (H4 X (u ∘ w) (fun n => r1 (x n)) (REN_step _ _ _ u w x r r' r1 Hr HR Hu)) as (f1&L1&L2); exists f1; split; [now rewrite inst_x|].
pose proof (c_mono _ H1 D w X u _ _ K2) as L; rewrite Rh_comp in L; exact (c_trans _ H1 X (u ∘ w) _ _ _ (c_sym _ H1 X (u ∘ w) _ _ L) L2).
Qed.
Lemma RFS_ren D G (w : D ⊑ G) x (r : env G) r' p : okenv r -> REN w x r r' -> RFS r p -> RFS r' (ren_term x p).
Proof.
intros Hr HR [_ H]; split; [rewrite inst_x; exact (H D w _ HR)|]; intros X u r1 Hu; rewrite inst_x.
exact (H X (u ∘ w) _ (REN_step _ _ _ u w x r r' r1 Hr HR Hu)).
Qed.
Lemma red_ren D G (w : D ⊑ G) x r r' A o A' : okenv r -> okenv r' -> REN w x r r' -> red r A o A' ->
  exists o', orel w o o' /\ red r' (ren_term x A) o' (ren_term (shr o x) A').
Proof.
intros Hr Hr' H; induction 1 as [A t a|f o f' u Hf (o'&IH1&IH2)|P a b n Hn|P a b n m v Hn K|A R P F b p f C Hp|A y P hr z e He|A B a b|A B a b|p o p' Hf (o'&IH1&IH2)|p o p' Hf (o'&IH1&IH2)].
- exists None; split; [constructor|]; cbn [shr].
  replace (ren_term x t[a..]) with ((ren_term (upRen_term_term x) t)[(ren_term x a)..]) by now asimpl.
  constructor.
- exists o'; split; [exact IH1|].
  replace (ren_term (shr o x) (tApp f' (sh o u))) with (tApp (ren_term (shr o x) f') (sh o' (ren_term x u))); [now constructor|].
  destruct IH1; cbn; now rewrite ?Pred.shf_ren.
- exists None; split; [constructor|]; constructor; now apply (NRS_ren _ _ w x r).
- pose proof (STB_rel _ _ w x r r' n _ H Hn) as Hv; destruct K as [K]; pose proof Hv as (_&m'&_&[K']&_).
  exists (Some (numE (m', v))); split; [constructor; exact (conj I (conj eq_refl (nrel_S _ _ _ _ _ Hv (Rh_red _ _ w _ (tSucc m) K) K')))|]; cbn [shr].
  replace (ren_term (upRen_term_term x) (stp P a b)) with (stp (ren_term (upRen_term_term x) P) (ren_term x a) (ren_term x b)).
  + constructor; [now apply (NRS_ren _ _ w x r)|now constructor].
  + unfold stp; cbn; now rewrite !Pred.shf_ren, Pred.shf_up_ren.
- destruct (IRS_ren _ _ w x r r' _ _ _ Hr H Hp) as (f'&K1&K2); exists (Some (accE f' (rst w C))); split; [now constructor|]; cbn [shr].
  change (red r' (tAccElim (ren_term x A) (ren_term x R) (ren_term (upRen_term_term (upRen_term_term x)) P) (ren_term x F) (ren_term x b) (ren_term x p)) (Some (accE f' (rst w C)))
    ((accRed (shf A) (shf R) (ren_term (upRen_term_term (upRen_term_term shift)) P) (shf F) (shf b) (tRel 0))⟨upRen_term_term x⟩)).
  rewrite accRed_ren; change (@ren1 _ _ _ Ren_term) with ren_term; rewrite !Pred.shf_ren, Pred.shf_up2_ren; now constructor.
- exists None; split; [constructor|]; constructor; exact (RFS_ren _ _ w x r r' _ Hr H He).
- exists None; split; [constructor|]; exact (rF r' _ _ _ _).
- exists None; split; [constructor|]; exact (rG r' _ _ _ _).
- exists o'; split; [exact IH1|exact (rFc r' _ _ _ IH2)].
- exists o'; split; [exact IH1|exact (rGc r' _ _ _ IH2)].
Qed.
(* instances of closures reduce *)
Lemma accRed_inst G e (r : env G) A R P F b : inst (cons e r) (accRed (shf A) (shf R) (ren_term (upRen_term_term (upRen_term_term shift)) P) (shf F) (shf b) (tRel 0)) =
  accRed (inst r A) (inst r R) (subst_term (up_term_term (up_term_term (sub r))) P) (inst r F) (inst r b) (et e).
Proof.
unfold accRed, accIh, inst; cbn.
assert (E : forall t, subst_term (sub (cons e r)) (shf t) = subst_term (sub r) t) by (intros t; rewrite renSubst_term; now apply ext_term).
assert (E1 : forall t, subst_term (up_term_term (sub (cons e r))) (shf (shf t)) = shf (subst_term (sub r) t)) by (intros t; now rewrite Pred.shf_sub, E).
assert (E2 : forall t, subst_term (up_term_term (up_term_term (sub (cons e r)))) (shf (shf (shf t))) = shf (shf (subst_term (sub r) t))) by (intros t; now rewrite Pred.shf_sub, E1).
rewrite !E, !E1, !E2; repeat f_equal.
rewrite !renRen_term, renSubst_term, substRen_term; apply ext_term; intros [|[|n]]; [reflexivity|reflexivity|]; cbn; unfold funcomp; cbn; now rewrite !renRen_term.
Qed.
Lemma red_inst G (r : env G) A o A' : red r A o A' -> inhabited ([inst r A ⤳* inst (ext o r) A']).
Proof.
induction 1 as [A t a|f o f' u H [IH]|P a b n [[_ [[Hn] _]] _]|P a b n m v Hn [Hm]|A R P F b p f C (_&_&(A1&R1&b1&[Hp])&_)|A x P hr y e [(A1&x1&[He]) _]|A B a b|A B a b|p o p' H [IH]|p o p' H [IH]]; constructor.
- replace (inst (ext None r) t[a..]) with ((subst_term (up_term_term (sub r)) t)[(inst r a)..]) by (unfold inst; now asimpl).
  apply redalg_one_step; constructor.
- replace (inst (ext o r) (tApp f' (sh o u))) with (tApp (inst (ext o r) f') (inst r u)); [now apply (redalg_app (u := inst r u))|].
  destruct o; [|reflexivity]; cbn; f_equal; unfold inst; rewrite renSubst_term; now apply ext_term.
- etransitivity; [exact (redalg_natElim Hn)|]; apply redalg_one_step; constructor.
- etransitivity; [exact (redalg_natElim Hm)|].
  replace (inst (ext (Some (numE (m, v))) r) _) with (tApp (tApp (inst r b) m) (tNatElim (subst_term (up_term_term (sub r)) P) (inst r a) (inst r b) m)).
  + apply redalg_one_step; constructor.
  + unfold inst, stp; cbn; rewrite !renSubst_term; f_equal; f_equal; apply ext_term; intros [|q]; reflexivity.
- etransitivity; [exact (redalg_accElim Hp)|]; cbn [ext]; rewrite accRed_inst; apply redalg_one_step; constructor.
- etransitivity; [exact (redalg_idElim He)|]; apply redalg_one_step; constructor.
- apply redalg_one_step; constructor.
- apply redalg_one_step; constructor.
- exact (redalg_fst IH).
- exact (redalg_snd IH).
Qed.

(** * Propositions: every type of sort [prop] has a code without values *)
Definition sqr {G V} (c : bcode G V) : rel G := fun D w t t' => E (rl U_leaf c _ _ c) D w w t (dv U_leaf c D w) t' (dv U_leaf c D w).
Definition pV (so : sort) {G} (V : forall D, D ⊑ G -> Type) : forall D, D ⊑ G -> Type := match so with set => V | prop => fun _ _ => unit end.
Definition pc (so : sort) {G V} (c : bcode G V) : bcode G (pV so V) := match so return bcode G (pV so V) with set => c | prop => cS U_leaf G (sqr c) end.
Lemma sqr_cand G V (c : bcode G V) : wf c -> cand (sqr c).
Proof.
intros H; assert (Hw : forall D (w : D ⊑ G), Eq (rl U_leaf c _ _ c) D w w) by (intros D w; exact (Eq_rst _ _ _ _ _ _ _ _ _ w H)).
constructor; unfold sqr; intros D w.
- intros t t'; exact (e_sym _ _ _ (Hw D w)).
- intros t t' t''; exact (e_trans _ _ _ _ (Hw D w) (Hw D w)).
- intros X u t t' K; pose proof (E_rst _ _ _ _ _ _ _ _ _ u _ _ _ _ (Hw D w) K) as K'; rewrite rv_dv in K'; exact K'.
- intros t t' W W' Hc; apply (neutral _ _ _ (Hw D w)); now apply Pred.N0_whne.
- intros t t1 t' t1' R R'; exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Hw D w) R R').
- intros t t'; exact (escape _ _ _ (Hw D w)).
Qed.
Lemma sqr_eq G V (c : bcode G V) V' (c' : bcode G V') : Q c c' -> eqr (sqr c) (sqr c').
Proof.
assert (A : forall V (c : bcode G V) V' (c' : bcode G V'), Q c c' -> forall D w t t', sqr c D w t t' -> sqr c' D w t t').
{ intros W d W' d' H D w t t' K; unfold sqr in *; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ w H) as Hw; change (Eq (rl U_leaf d _ _ d') D w w) in Hw.
  pose proof (E_dv _ _ Hw K) as K1; pose proof (E_dv _ _ Hw (e_l _ _ _ (q_l _ _ _ Hw) K)) as K2.
  exact (e_trans _ _ _ _ (q_sym _ _ _ Hw) Hw (e_sym _ _ _ Hw K2) K1). }
intros H D w t t'; split; apply A; [exact H|exact (q_sym _ _ _ H)].
Qed.
Lemma pc_eq so G V (c : bcode G V) V' (c' : bcode G V') : Q c c' -> Q (pc so c) (pc so c').
Proof.
intros H; destruct so; try exact H; split; [exact (cand_rst _ _ hid _ (sqr_cand _ _ _ (q_l _ _ _ H)))|split; [exact (cand_rst _ _ hid _ (sqr_cand _ _ _ (q_r _ _ _ H)))|]].
exact (eqr_rst _ _ hid _ _ (sqr_eq _ _ _ _ _ H)).
Qed.
Lemma pc_rc so G V (c : bcode G V) D (w : D ⊑ G) : wf c -> Q (rc w (pc so c)) (pc so (rc w c)).
Proof.
intros H; pose proof (Q_rst _ _ _ _ _ _ w H) as Hw; destruct so; try exact Hw.
split; [exact (cand_rst _ _ w _ (sqr_cand _ _ _ H))|split; [exact (cand_rst _ _ hid _ (sqr_cand _ _ _ Hw))|]].
intros X u t t'; destruct c; reflexivity.
Qed.

(* codes of propositions *)
Notation plh c := (pl U_leaf c _ hid).
Lemma pl_Q G V (c : bcode G V) V' (c' : bcode G V') : Q c c' -> plh c -> plh c'.
Proof. intros H; exact (proj1 (proj1 (HT_T _ _ (l_ht U_leaf c (laws U_leaf c)) _ _ _ _ _ _ H))). Qed.
Lemma pl_sqr G V (c : bcode G V) : wf c -> plh c -> Q c (cS U_leaf G (sqr c)).
Proof.
intros H P; refine (q_trans _ _ _ _ (pl_cS U_leaf c G hid H P) _); pose proof (pl_cand U_leaf c G hid H P) as C.
assert (E : eqr (Sv U_leaf c) (sqr c)).
{ intros D w t t'; pose proof (pl_rst U_leaf c G hid D w P) as Pw; split; [intros K; exact (pl_E U_leaf c c D w w _ _ _ _ Pw Pw K K)|apply E_Sl]. }
split; [exact C|split; [exact (cand_rst _ _ hid _ (sqr_cand _ _ _ H))|exact (eqr_rst _ _ hid _ _ E)]].
Qed.

(** * The logical relation, indexed by the sort of the type *)
(* the code of the empty type, at both sorts: the relation of neutral terms, without values *)
Notation cE G := (cS U_leaf G (@N0 G)).
Notation ERS r e := (STB r e (cE _) tt).
Lemma wfE G : wf (cE G). Proof. split; [apply N0_cand|split; [apply N0_cand|split; auto]]. Qed.
Notation cPi G G0 w0 a f := (cP U_leaf G G0 w0 _ a _ _ f).
Notation cSg G G0 w0 a f := (cG U_leaf G G0 w0 _ a _ _ f).
Definition CVS {G} (r : env G) t := forall D (w : D ⊑ G) r', sim (rste w r) r' -> cv (Rh w (inst r t)) (inst r' t).
(* the code of orders, and accessibility: at fixed universes *)
Definition cRB {G V} (a : bcode G V) : bcode G _ := cRel U_leaf a.
Definition AccB {G V} (a : bcode G V) vR b (v : V G hid) : rel G := AccRel U_leaf a (ord U_leaf a vR) b v.
Lemma cRB_Eq G V (a : bcode G V) G' V' (a' : bcode G' V') D (w : D ⊑ G) (w' : D ⊑ G') : Eq (rl U_leaf a _ _ a') D w w' -> Eq (rl U_leaf (cRB a) _ _ (cRB a')) D w w'.
Proof. exact (cRel_Eq U_leaf a a' D w w'). Qed.
Notation dv0 c := (dv U_leaf c _ hid).
Notation cAcc a vR b v := (cS U_leaf _ (AccB a vR b v)).
Definition IdB {G V} (a : bcode G V) x v y v' : rel G := IdRel U_leaf a x v y v'.
Notation cId a x v y v' := (cS U_leaf _ (IdB a x v y v')).
Inductive LR : sort -> forall G, env G -> term -> forall V, bcode G V -> Prop :=
| lrRed so G r A o A' V (c : bcode G V) : red r A o A' -> LR so G (ext o r) A' V c -> LR so G r A V c
| lrProp G r V (c : bcode G V) : Q (cT U_leaf G prop) c -> LR set G r (tSort prop) V c
| lrU G r V (c : bcode G V) : Q (cL U_leaf G tt) c -> LR set G r (tSort set) V c
| lrNat G r V (c : bcode G V) : Q (cN U_leaf G) c -> LR set G r tNat V c
| lrEmp s G r V (c : bcode G V) : Q (cE G) c -> LR s G r (tEmpty s) V c
| lrPi s' so G r F B G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) V (c : bcode G V) :
    LR so G r F _ (rc w0 a) ->
    (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR s' D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) ->
    Sq (cPi G G0 w0 a f) (cPi G G0 w0 a f) -> Q (pc s' (cPi G G0 w0 a f)) c -> LR s' G r (tProd F B) V c
| lrSig sA sB G r A B G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) V (c : bcode G V) :
    LR sA G r A _ (rc w0 a) ->
    (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR sB D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) ->
    wf (cSg G G0 w0 a f) -> Q (cSg G G0 w0 a f) c -> LR set G r (tSig A B) V c
| lrAcc sA G r A R b V (a : bcode G V) vR v V' (c : bcode G V') : LR sA G r A _ a -> VAL G r R _ (cRB a) vR -> STB r R (cRB a) vR ->
    VAL G r b _ a v -> STB r b a v -> Q (cAcc a vR (inst r b) v) c -> LR prop G r (tAcc A R b) V' c
| lrId sA G r A x y V (a : bcode G V) v v' V' (c : bcode G V') : LR sA G r A _ a -> VAL G r x _ a v -> STB r x a v -> VAL G r y _ a v' -> STB r y a v' ->
    Q (cId a (inst r x) v (inst r y) v') c -> LR prop G r (tId A x y) V' c
| lrNeP so G r A C V (c : bcode G V) : NE G r A _ (cT U_leaf G so) C -> Q (cS U_leaf G C) c -> LR so G r A V c
(* cumulativity: the code does not change *)
| lrCum G r A V (c : bcode G V) : LR prop G r A V c -> LR set G r A V c
| lrNeU G r A l S V (c : bcode G V) : NE G r A _ (cL U_leaf G l) S -> Q (El (Uc S)) c -> LR set G r A V c
with NE : forall G, env G -> term -> forall V, bcode G V -> V G hid -> Prop :=
| neVar G r n V (c : bcode G V) v : EQ (et (r n)) (ec (r n)) (ev (r n)) c v -> NE G r (tRel n) V c v
| neApp G r n u G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g v (k : Ka G w0 (inst r u) v (inst r u) v) V (c : bcode G V) v' :
    Sq (cPi G G0 w0 a f) (cPi G G0 w0 a f) -> NE G r n _ (cPi G G0 w0 a f) g -> VAL G r u _ (rc w0 a) v -> STB r u (rc w0 a) v ->
    EQ (inst r (tApp n u)) (f G w0 (inst r u) v k) (g G hid (inst r u) v k) c v' -> NE G r (tApp n u) V c v'
| neStk s' G r P a b n V0 (c0 : bcode G V0) V (c : bcode G V) v : NRS r n vN -> LR s' G r P[n..] V0 c0 -> CVS r (tNatElim P a b n) ->
    EQ (inst r (tNatElim P a b n)) c0 (dv0 c0) c v -> NE G r (tNatElim P a b n) V c v
| neEmp s' G r P e V0 (c0 : bcode G V0) V (c : bcode G V) v : ERS r e -> LR s' G r P[e..] V0 c0 -> CVS r (tEmptyElim P e) ->
    EQ (inst r (tEmptyElim P e)) c0 (dv0 c0) c v -> NE G r (tEmptyElim P e) V c v
| neAcc s' G r A R P F b p V0 (c0 : bcode G V0) V (c : bcode G V) v : ERS r p -> LR s' G r P[p .: b..] V0 c0 -> CVS r (tAccElim A R P F b p) ->
    EQ (inst r (tAccElim A R P F b p)) c0 (dv0 c0) c v -> NE G r (tAccElim A R P F b p) V c v
| neId s' G r A x P hr y e V0 (c0 : bcode G V0) V (c : bcode G V) v : ERS r e -> LR s' G r P[e .: y..] V0 c0 -> CVS r (tIdElim A x P hr y e) ->
    EQ (inst r (tIdElim A x P hr y e)) c0 (dv0 c0) c v -> NE G r (tIdElim A x P hr y e) V c v
| neFst G r n G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g V (c : bcode G V) v :
    NE G r n _ (cSg G G0 w0 a f) g -> EQ (inst r (tFst n)) (rc w0 a) (g1 g G hid) c v -> NE G r (tFst n) V c v
| neSnd G r n G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g (k : Ka G w0 (inst r (tFst n)) (g1 g G hid) (inst r (tFst n)) (g1 g G hid)) (q : gR g G hid (inst r (tFst n))) V (c : bcode G V) v :
    NE G r n _ (cSg G G0 w0 a f) g -> EQ (inst r (tSnd n)) (f G w0 (inst r (tFst n)) (g1 g G hid) k) (g2 g G hid (inst r (tFst n)) k q) c v -> NE G r (tSnd n) V c v
with VAL : forall G, env G -> term -> forall V, bcode G V -> V G hid -> Prop :=
| vlS G r u P v : VAL G r u _ (cS U_leaf G P) v
| vlN G r u v : VAL G r u _ (cN U_leaf G) v
| vlT G r u so C : LR so G r u _ (cS U_leaf G C) -> VAL G r u _ (cT U_leaf G so) C
| vlU G r u l S : LR set G r u _ (El (Uc S)) -> VAL G r u _ (cL U_leaf G l) S
| vlA G r u G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g :
    (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v b v), okE (Ent b (rc (w ∘ w0) a) v) ->
       VAL D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) (tApp (shf u) (tRel 0)) _ (f D (w ∘ w0) b v k) (g D w b v k)) ->
    VAL G r u _ (cPi G G0 w0 a f) g
| vlG G r u G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g : wf (cSg G G0 w0 a f) -> STB r u (cSg G G0 w0 a f) g -> VAL G r (tFst u) _ (rc w0 a) (g1 g G hid) ->
    (forall (k : Ka G w0 (inst r (tFst u)) (g1 g G hid) (inst r (tFst u)) (g1 g G hid)) (q : gR g G hid (inst r (tFst u))), VAL G r (tSnd u) _ (f G w0 (inst r (tFst u)) (g1 g G hid) k) (g2 g G hid (inst r (tFst u)) k q)) ->
    VAL G r u _ (cSg G G0 w0 a f) g.
Scheme LR_i := Induction for LR Sort Prop with NE_i := Induction for NE Sort Prop with VAL_i := Induction for VAL Sort Prop.
Combined Scheme LR_mut from LR_i, NE_i, VAL_i.

(** * Products *)
Lemma Q_l_iff G V (c : bcode G V) X V' (c' : bcode X V') (w : X ⊑ G) : Q (rc w c) c' <-> Eq (rl U_leaf c _ _ c') X w hid.
Proof. destruct c, c'; reflexivity. Qed.
Lemma T_l_iff G V (c : bcode G V) X V' (c' : bcode X V') (w : X ⊑ G) t v t' v' : T (rc w c) c' t v t' v' <-> E (rl U_leaf c _ _ c') X w hid t v t' v'.
Proof. destruct c, c'; reflexivity. Qed.
Lemma EQ_rcc G V (c : bcode G V) D (w : D ⊑ G) X (u : X ⊑ D) t v : wf (rc w c) -> T (rc w c) (rc w c) t v t v ->
  EQ (Rh u t) (rc u (rc w c)) (res (rc w c) u v) (rc (u ∘ w) c) (res (rc w c) u v).
Proof.
intros H K; pose proof (Q_rst _ _ _ _ _ _ u H) as H'; pose proof (T_rst _ _ _ _ _ _ u _ _ _ _ H K) as K'.
unfold EQ; destruct c; exact (conj H' K').
Qed.
Lemma Q_rcc G V (c : bcode G V) D (w : D ⊑ G) X (u : X ⊑ D) : wf (rc w c) -> Q (rc u (rc w c)) (rc (u ∘ w) c).
Proof. intros H; pose proof (Q_rst _ _ _ _ _ _ u H) as H'; destruct c; exact H'. Qed.
Lemma Q_hid G V (c : bcode G V) : wf c -> Q (rc hid c) c. Proof. intros H; destruct c; exact H. Qed.
Lemma EQ_hidl G t V (c : bcode G V) v V' (c' : bcode G V') v' : EQ t c v c' v' -> EQ (Rh (@hid G) t) (rc hid c) (res c hid v) c' v'.
Proof.
intros H; rewrite Rh_id; refine (EQ_trans _ _ _ _ _ _ _ _ _ _ _ H); destruct (EQ_l _ _ _ _ _ _ _ H) as [H1 H2]; now apply EQ_hid.
Qed.

Lemma T_e {G V} (c : bcode G V) {G' V'} (c' : bcode G' V') {X} {w : X ⊑ G} {w' : X ⊑ G'} {t v t' v'} :
  T (rc w c) (rc w' c') t v t' v' -> E (rl U_leaf c _ _ c') X w w' t v t' v'.
Proof. apply T_iff. Qed.

Lemma Q_e {G V} (c : bcode G V) {G' V'} (c' : bcode G' V') {X} {w : X ⊑ G} {w' : X ⊑ G'} : Q (rc w c) (rc w' c') -> Eq (rl U_leaf c _ _ c') X w w'.
Proof. apply Q_iff. Qed.
Lemma Q_i {G V} (c : bcode G V) {G' V'} (c' : bcode G' V') {X} {w : X ⊑ G} {w' : X ⊑ G'} : Eq (rl U_leaf c _ _ c') X w w' -> Q (rc w c) (rc w' c').
Proof. apply Q_iff. Qed.
Lemma T_i {G V} (c : bcode G V) {G' V'} (c' : bcode G' V') {X} {w : X ⊑ G} {w' : X ⊑ G'} {t v t' v'} :
  E (rl U_leaf c _ _ c') X w w' t v t' v' -> T (rc w c) (rc w' c') t v t' v'.
Proof. apply T_iff. Qed.

(* the validity proof given to a function does not matter: all the lemmas below are for arbitrary ones *)
Lemma K_hid {G0 Va} (a : bcode G0 Va) (Ka : KT Va) X (w : X ⊑ G0) b v : Ka X w b v b v -> Ka X (hid ∘ w) (Rh (@hid X) b) (rv U_leaf a X w X hid v) (Rh (@hid X) b) (rv U_leaf a X w X hid v).
Proof.
intros k; rewrite Rh_id; refine (eq_ind _ (fun z : Va X w => Ka X w b z b z) k _ _); destruct a; try reflexivity; symmetry; apply (Lr_id U_leaf).
Qed.
(* structural equivalence *)
Section Sq.
Context {G G0 : context} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)).
Context {V'} (c' : bcode G V').
Notation P := (cPi G G0 w0 a f).
Let La := laws U_leaf a. Let Lf := (fun D w b v k => laws U_leaf (f D w b v k)).
Lemma Sl_ : Sq P c' -> Sq P P. Proof. exact (P_rf U_leaf w0 a Ka f La Lf). Qed.
Lemma Ss_ : Sq P c' -> Sq c' P. Proof. intros H; exact (P_eq U_leaf w0 a Ka f La Lf _ _ _ _ _ _ _ _ _ _ H (Sl_ H)). Qed.
Lemma Sr_ : Sq P c' -> Sq c' c'. Proof. intros H; exact (P_eq U_leaf w0 a Ka f La Lf _ _ _ _ _ _ _ _ _ _ H H). Qed.
End Sq.
Section Pi.
Context {G G0 : context} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)).
Context {G0' : context} (w0' : G ⊑ G0') {Va'} (a' : bcode G0' Va') {Ka' : KT Va'} {Vf' : forall D (w : D ⊑ G0') (b : term) (v : Va' D w) (k : Ka' D w b v b v) X, X ⊑ D -> Type}
  (f' : forall D (w : D ⊑ G0') b (v : Va' D w) (k : Ka' D w b v b v), bcode D (Vf' D w b v k)).
Notation P := (cPi G G0 w0 a f). Notation P' := (cPi G G0' w0' a' f').
Lemma S_l : Sq P P' -> Sq P P. Proof. exact (Sl_ w0 a f P'). Qed.
Lemma S_sym : Sq P P' -> Sq P' P. Proof. exact (Ss_ w0 a f P'). Qed.
Lemma S_r : Sq P P' -> Sq P' P'. Proof. exact (Sr_ w0 a f P'). Qed.
Lemma S_Q : Sq P P' -> Q P P'. Proof. intros H; right; exact H. Qed.
Lemma pi_dom : Sq P P' -> forall X (u : X ⊑ G), Q (rc (u ∘ w0) a) (rc (u ∘ w0') a').
Proof. intros (H&_) X u; apply (Q_i a a'); exact (Eq_rst _ _ _ _ _ _ _ _ _ u H). Qed.
Lemma pi_Q X (u : X ⊑ G) b v b' v' : Sq P P' -> T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k', Q (f X (u ∘ w0) b v k) (f' X (u ∘ w0') b' v' k').
Proof. intros (_&_&H) Hb k k'; apply (T_e a a') in Hb; exact (proj1 (H X u _ _ _ _ Hb X hid k (K_hid a Ka _ _ _ _ k) k' (K_hid a' Ka' _ _ _ _ k'))). Qed.
Lemma pi_T (HQ : Sq P P') t g t' g' X (u : X ⊑ G) b v b' v' : T P P' t g t' g' -> T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k',
  T (f X (u ∘ w0) b v k) (f' X (u ∘ w0') b' v' k') (tApp (Rh u t) b) (g X u b v k) (tApp (Rh u t') b') (g' X u b' v' k').
Proof.
intros H Hb k k'; apply (Se U_leaf P P' _ _ _ HQ) in H; apply (T_e a a') in Hb; destruct (H X u _ _ _ _ Hb X hid k (K_hid a Ka _ _ _ _ k) k' (K_hid a' Ka' _ _ _ _ k')) as (K&_); apply E_hid in K; exact K.
Qed.
Lemma app_Q b v b' v' : Sq P P' -> T (rc w0 a) (rc w0' a') b v b' v' -> forall k k', Q (f G w0 b v k) (f' G w0' b' v' k').
Proof. exact (pi_Q G hid b v b' v'). Qed.
Lemma app_T (HQ : Sq P P') t g t' g' b v b' v' : T P P' t g t' g' -> T (rc w0 a) (rc w0' a') b v b' v' -> forall k k',
  T (f G w0 b v k) (f' G w0' b' v' k') (tApp t b) (g G hid b v k) (tApp t' b') (g' G hid b' v' k').
Proof. intros H Hb k k'; pose proof (pi_T HQ _ _ _ _ G hid _ _ _ _ H Hb k k') as K; rewrite !Rh_id in K; exact K. Qed.
Lemma S_rst D (w : D ⊑ G) : Sq P P' -> Sq (cPi D G0 (w ∘ w0) a f) (cPi D G0' (w ∘ w0') a' f').
Proof.
intros (Ha&(S1&S2)&H); split; [exact (Eq_rst _ _ _ _ _ _ _ _ _ w Ha)|split; [split; [exact (fun X u => S1 X (u ∘ w))|exact (fun X u => S2 X (u ∘ w))]|exact (fun X u => H X (u ∘ w))]].
Qed.
End Pi.

Section Pi2.
Context {G G0 : context} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)).
Notation P := (cPi G G0 w0 a f).
(* the domain of the codomain is validity *)
Definition Kok := Kv U_leaf a Ka G w0.
Lemma pi_Kv : Sq P P -> Kok.
Proof. intros (Ha&S&_); exact (Kl U_leaf a Ka (laws U_leaf a) Ha S). Qed.
Lemma pi_K : Sq P P -> forall X (u : X ⊑ G) b v, Ka X (u ∘ w0) b v b v <-> okE (Ent b (rc (u ∘ w0) a) v).
Proof.
intros (Ha&S&_) X u b v; pose proof (Kl U_leaf a Ka (laws U_leaf a) Ha S X u b v b v) as H; split; intros K.
- split; [exact (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ u Ha))|exact (T_i a a (proj1 H K))].
- exact (proj2 H (T_e a a (proj2 K))).
Qed.
Definition fnat := forall X (u : X ⊑ G) b v, okE (Ent b (rc (u ∘ w0) a) v) -> forall Y (y : Y ⊑ X) k k1,
  Eq (rl U_leaf (f X (u ∘ w0) b v k) _ _ (f Y (y ∘ u ∘ w0) (Rh y b) (rv U_leaf a X (u ∘ w0) Y y v) k1)) Y y hid.
Lemma pi_fnat : Sq P P -> fnat.
Proof. intros (_&_&H) X u b v [_ Hb] Y y k k1; apply (T_e a a) in Hb; exact (proj1 (proj2 (H X u _ _ _ _ Hb Y y k k1 k k1))). Qed.
Lemma pi_gnat (HQ : Sq P P) t g X (u : X ⊑ G) b v Y (y : Y ⊑ X) : T P P t g t g -> okE (Ent b (rc (u ∘ w0) a) v) -> forall k k1,
  E (rl U_leaf (f X (u ∘ w0) b v k) _ _ (f Y (y ∘ u ∘ w0) (Rh y b) (rv U_leaf a X (u ∘ w0) Y y v) k1)) Y y hid
    (Rh y (tApp (Rh u t) b)) (rv U_leaf (f X (u ∘ w0) b v k) X hid Y y (g X u b v k)) (Rh y (tApp (Rh u t) b)) (g Y (y ∘ u) (Rh y b) (rv U_leaf a X (u ∘ w0) Y y v) k1).
Proof. intros H [_ Hb] k k1; apply (Se U_leaf P P _ _ _ HQ) in H; apply (T_e a a) in Hb; exact (proj1 (proj2 (H X u _ _ _ _ Hb Y y k k1 k k1))). Qed.
Lemma app_nat t g b v D (w : D ⊑ G) : Sq P P -> T P P t g t g -> okE (Ent b (rc w0 a) v) -> forall k k1,
  EQ (Rh w (tApp t b)) (rc w (f G w0 b v k)) (res (f G w0 b v k) w (g G hid b v k))
    (f D (w ∘ w0) (Rh w b) (res (rc w0 a) w v) k1) (g D w (Rh w b) (res (rc w0 a) w v) k1).
Proof.
intros H K Hb k; pose proof (pi_fnat H G hid b v Hb D w k) as A; pose proof (pi_gnat H t g G hid b v D w K Hb k) as B; rewrite Rh_id in B.
assert (R : forall x : Va D (w ∘ w0), x = rv U_leaf a G w0 D w v -> forall k1, EQ (Rh w (tApp t b)) (rc w (f G w0 b v k)) (res (f G w0 b v k) w (g G hid b v k)) (f D (w ∘ w0) (Rh w b) x k1) (g D w (Rh w b) x k1)).
{ intros x -> k1; split; [exact (proj2 (Q_l_iff _ _ (f G w0 b v k) _ _ _ w) (A k1))|exact (proj2 (T_l_iff _ _ (f G w0 b v k) _ _ _ w _ _ _ _) (B k1))]. }
exact (R _ (rv_rc _ _ a _ w0 _ hid _ w v)).
Qed.
End Pi2.
Arguments Kok {G G0} w0 {Va} a Ka.

Lemma Kok_vK G G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) : Kok w0 a (vE a).
Proof. intros X u b v b' v'; exact (iff_refl _). Qed.

Section Pi3.
Context {G G0 : context} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)).
Context {G0' : context} (w0' : G ⊑ G0') {Va'} (a' : bcode G0' Va') {Ka' : KT Va'} {Vf' : forall D (w : D ⊑ G0') (b : term) (v : Va' D w) (k : Ka' D w b v b v) X, X ⊑ D -> Type}
  (f' : forall D (w : D ⊑ G0') b (v : Va' D w) (k : Ka' D w b v b v), bcode D (Vf' D w b v k)).
Notation P := (cPi G G0 w0 a f). Notation P' := (cPi G G0' w0' a' f').
(* it is enough to compare codomains, and functions, at the identity *)
Lemma pi_Q_intro : Q (rc w0 a) (rc w0' a') -> Kok w0 a Ka -> Kok w0' a' Ka' -> fnat w0 a f -> fnat w0' a' f' ->
  (forall X (u : X ⊑ G) b v b' v', T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k', Q (f X (u ∘ w0) b v k) (f' X (u ∘ w0') b' v' k')) -> Sq P P'.
Proof.
intros Ha Hk Hk' Hf Hf' H; apply (Q_e a a') in Ha; pose proof (q_l _ _ _ Ha) as Hal; pose proof (q_r _ _ _ Ha) as Har; split; [exact Ha|split].
{ exact (Ks_of U_leaf a (laws U_leaf a) Hal Ha Hk Hk'). }
intros X u b v b' v' Hb Y y k k1 k' k1'; cbv zeta.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u Ha) as Hu.
assert (O : okE (Ent b (rc (u ∘ w0) a) v)) by (split; [apply (Q_i a a); exact (q_l _ _ _ Hu)|apply (T_i a a); exact (e_l _ _ _ Hu Hb)]).
assert (O' : okE (Ent b' (rc (u ∘ w0') a') v')) by (split; [apply (Q_i a' a'); exact (q_r _ _ _ Hu)|apply (T_i a' a'); exact (e_r _ _ _ Hu Hb)]).
pose proof (Hf _ _ _ _ O Y y k k1) as N; pose proof (Hf' _ _ _ _ O' Y y k' k1') as N'; pose proof (T_i a a' (w := u ∘ w0) (w' := u ∘ w0') Hb) as Hb'.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y (H X u _ _ _ _ Hb' k k')) as M.
split; [exact M|split; [exact (q_trans _ _ _ _ M N')|split; [exact (q_trans _ _ _ _ (q_sym _ _ _ N) M)|exact (q_trans _ _ _ _ (q_sym _ _ _ N) (q_trans _ _ _ _ M N'))]]].
Qed.
Lemma pi_T_intro t g t' g' : Sq P P' -> T P P t g t g -> T P' P' t' g' t' g' ->
  (forall X (u : X ⊑ G) b v b' v', T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k',
     T (f X (u ∘ w0) b v k) (f' X (u ∘ w0') b' v' k') (tApp (Rh u t) b) (g X u b v k) (tApp (Rh u t') b') (g' X u b' v' k')) -> T P P' t g t' g'.
Proof.
intros HQ Hg Hg' H; apply (Se U_leaf P P' _ _ _ HQ); intros X u b v b' v' Hb Y y k k1 k' k1'; cbv zeta.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u (proj1 HQ)) as Hu.
assert (O : okE (Ent b (rc (u ∘ w0) a) v)) by (split; [apply (Q_i a a); exact (q_l _ _ _ Hu)|apply (T_i a a); exact (e_l _ _ _ Hu Hb)]).
assert (O' : okE (Ent b' (rc (u ∘ w0') a') v')) by (split; [apply (Q_i a' a'); exact (q_r _ _ _ Hu)|apply (T_i a' a'); exact (e_r _ _ _ Hu Hb)]).
pose proof (pi_fnat _ _ _ (S_l w0 a f w0' a' f' HQ) _ _ _ _ O Y y k k1) as N; pose proof (pi_fnat _ _ _ (S_r w0 a f w0' a' f' HQ) _ _ _ _ O' Y y k' k1') as N'.
pose proof (pi_gnat _ _ _ (S_l w0 a f w0' a' f' HQ) _ _ _ _ _ _ _ y Hg O k k1) as K; pose proof (pi_gnat _ _ _ (S_r w0 a f w0' a' f' HQ) _ _ _ _ _ _ _ y Hg' O' k' k1') as K'; pose proof (T_i a a' (w := u ∘ w0) (w' := u ∘ w0') Hb) as Hb'.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y (pi_Q _ _ _ _ _ _ _ _ _ _ _ _ HQ Hb' k k')) as M.
pose proof (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ (pi_Q _ _ _ _ _ _ _ _ _ _ _ _ HQ Hb' k k') (H X u _ _ _ _ Hb' k k')) as L.
split; [exact L|split; [exact (e_trans _ _ _ _ M N' L K')|split; [exact (e_trans _ _ _ _ (q_sym _ _ _ N) M (e_sym _ _ _ N K) L)|]]].
exact (e_trans _ _ _ _ (q_sym _ _ _ N) (q_trans _ _ _ _ M N') (e_sym _ _ _ N K) (e_trans _ _ _ _ M N' L K')).
Qed.
End Pi3.

(** * Pairs *)
Lemma sg_P {G G0} {w0 : G ⊑ G0} {Va} {a : bcode G0 Va} {Ka : KT Va} {Vf} {f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)}
  {G0'} {w0' : G ⊑ G0'} {Va'} {a' : bcode G0' Va'} {Ka' : KT Va'} {Vf'} {f' : forall D (w : D ⊑ G0') b (v : Va' D w) (k : Ka' D w b v b v), bcode D (Vf' D w b v k)} :
  Q (cSg G G0 w0 a f) (cSg G G0' w0' a' f') -> Sq (cPi G G0 w0 a f) (cPi G G0' w0' a' f').
Proof. exact (fun H => H). Qed.
Section Sg.
Context {G G0 : context} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)).
Context {G0' : context} (w0' : G ⊑ G0') {Va'} (a' : bcode G0' Va') {Ka' : KT Va'} {Vf' : forall D (w : D ⊑ G0') (b : term) (v : Va' D w) (k : Ka' D w b v b v) X, X ⊑ D -> Type}
  (f' : forall D (w : D ⊑ G0') b (v : Va' D w) (k : Ka' D w b v b v), bcode D (Vf' D w b v k)).
Notation P := (cSg G G0 w0 a f). Notation P' := (cSg G G0' w0' a' f').
Lemma sg_A {t g t' g'} : T P P' t g t' g' -> T (rc w0 a) (rc w0' a') (tFst t) (g1 g G hid) (tFst t') (g1 g' G hid).
Proof. intros [A _]; apply (T_i a a'); pose proof (proj2 (proj2 (proj2 (A G hid G hid)))) as M; cbv zeta in M; change (@hid G ∘ hid) with (@hid G) in M; rewrite !Rh_id in M; exact M. Qed.
Lemma sg_q {t g t' g' b} : T P P' t g t' g' -> T (rc w0 a) (rc w0' a') b (g1 g G hid) (tFst t') (g1 g' G hid) -> gR g G hid b.
Proof. intros (_&B&_) Hb; apply (B G hid b); rewrite Rh_id; exact (T_e a a' Hb). Qed.
Lemma sg_q' {t g t' g' b'} : T P P' t g t' g' -> T (rc w0 a) (rc w0' a') (tFst t) (g1 g G hid) b' (g1 g' G hid) -> gR g' G hid b'.
Proof. intros (_&_&B&_) Hb; apply (B G hid b'); rewrite Rh_id; exact (T_e a a' Hb). Qed.
Lemma sg_B {t g t' g' b b'} : Q P P' -> T P P' t g t' g' -> T (rc w0 a) (rc w0' a') b (g1 g G hid) (tFst t') (g1 g' G hid) -> T (rc w0 a) (rc w0' a') (tFst t) (g1 g G hid) b' (g1 g' G hid) ->
  forall k q k' q', Q (f G w0 b (g1 g G hid) k) (f' G w0' b' (g1 g' G hid) k') /\ T (f G w0 b (g1 g G hid) k) (f' G w0' b' (g1 g' G hid) k') (tSnd t) (g2 g G hid b k q) (tSnd t') (g2 g' G hid b' k' q').
Proof.
intros HQ HT Hb Hb' k q k' q'; apply (T_e a a') in Hb, Hb'.
assert (Hc : E (rl U_leaf a _ _ a') G (hid ∘ hid ∘ w0) (hid ∘ hid ∘ w0') b (g1 g G hid) (tFst (Rh (@hid G) t')) (g1 g' G hid)) by (rewrite Rh_id; exact Hb).
assert (Hc' : E (rl U_leaf a _ _ a') G (hid ∘ hid ∘ w0) (hid ∘ hid ∘ w0') (tFst (Rh (@hid G) t)) (g1 g G hid) b' (g1 g' G hid)) by (rewrite Rh_id; exact Hb').
assert (k1 : Ka G (hid ∘ hid ∘ w0) (Rh (@hid G) b) (g1 g G (hid ∘ hid)) (Rh (@hid G) b) (g1 g G (hid ∘ hid))) by (rewrite Rh_id; exact k); assert (k1' : Ka' G (hid ∘ hid ∘ w0') (Rh (@hid G) b') (g1 g' G (hid ∘ hid)) (Rh (@hid G) b') (g1 g' G (hid ∘ hid))) by (rewrite Rh_id; exact k').
assert (q1 : gR g G (hid ∘ hid) (Rh (@hid G) b)) by (rewrite Rh_id; exact q); assert (q1' : gR g' G (hid ∘ hid) (Rh (@hid G) b')) by (rewrite Rh_id; exact q').
split; [exact (proj1 (G_E4 U_leaf w0 a Ka f (laws _ a) (fun D w b v k => laws _ (f D w b v k)) G hid _ _ w0' _ a' _ _ f' hid HQ _ _ _ _ HT G hid b b' Hc Hc' G hid k k1 k' k1'))|].
pose proof (proj1 (proj2 (proj2 (proj2 HT)) G hid b b' Hc Hc' G hid k k1 k' k1' q q1 q' q1')) as M; cbv zeta in M; change (@hid G ∘ hid) with (@hid G) in M; rewrite !Rh_id in M; exact (E_hidv _ _ _ _ _ _ _ M).
Qed.
End Sg.
Section Sg2.
Context {G G0 : context} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)).
Notation P := (cSg G G0 w0 a f).
Lemma sg_a : wf P -> wf (rc w0 a). Proof. intros H; exact ((pi_dom _ _ _ _ _ _ (sg_P H)) G hid). Qed.
Lemma sg_kb {b v} : wf P -> T (rc w0 a) (rc w0 a) b v b v -> Ka G w0 b v b v.
Proof. intros H K; exact (proj2 (pi_K _ _ _ (sg_P H) G hid _ _) (conj (sg_a H) K)). Qed.
Lemma sg_k {t g} : wf P -> T P P t g t g -> Ka G w0 (tFst t) (g1 g G hid) (tFst t) (g1 g G hid). Proof. intros H K; exact (sg_kb H (sg_A _ _ _ _ _ _ K)). Qed.
Lemma sg_N1 {t g} : wf P -> T P P t g t g -> forall D (w : D ⊑ G), EQ (Rh w (tFst t)) (rc w (rc w0 a)) (res (rc w0 a) w (g1 g G hid)) (rc (w ∘ w0) a) (g1 g D w).
Proof.
intros H HT D w; pose proof (EQ_rcc _ _ a _ w0 _ w _ _ (sg_a H) (sg_A _ _ _ _ _ _ HT)) as M1.
assert (M2 : T (rc (w ∘ w0) a) (rc (w ∘ w0) a) (Rh w (tFst t)) (rv U_leaf a G w0 D w (g1 g G hid)) (Rh w (tFst t)) (g1 g D w)) by exact (T_i a a (proj1 (proj2 (proj1 HT G hid D w)))).
pose proof (eq_ind_r (fun x : Va D (w ∘ w0) => T (rc (w ∘ w0) a) (rc (w ∘ w0) a) (Rh w (tFst t)) x (Rh w (tFst t)) (g1 g D w)) M2 (rv_rc _ _ a _ w0 _ hid _ w (g1 g G hid))) as M3.
exact (EQ_trans _ _ _ _ _ _ _ _ _ _ M1 (conj (proj1 (EQ_r _ _ _ _ _ _ _ M1)) M3)).
Qed.
Lemma sg_N2 {t g} : wf P -> T P P t g t g -> forall k q D (w : D ⊑ G) k1 q1, EQ (Rh w (tSnd t)) (rc w (f G w0 (tFst t) (g1 g G hid) k)) (res (f G w0 (tFst t) (g1 g G hid) k) w (g2 g G hid (tFst t) k q))
  (f D (w ∘ w0) (Rh w (tFst t)) (g1 g D w) k1) (g2 g D w (Rh w (tFst t)) k1 q1).
Proof.
intros H HT k q D w k1 q1; pose proof (T_e a a (sg_A _ _ _ _ _ _ HT)) as M.
assert (Hc : E (rl U_leaf a _ _ a) G (hid ∘ hid ∘ w0) (hid ∘ hid ∘ w0) (tFst t) (g1 g G hid) (tFst (Rh (@hid G) t)) (g1 g G hid)) by (rewrite Rh_id; exact M).
assert (Hc' : E (rl U_leaf a _ _ a) G (hid ∘ hid ∘ w0) (hid ∘ hid ∘ w0) (tFst (Rh (@hid G) t)) (g1 g G hid) (tFst t) (g1 g G hid)) by (rewrite Rh_id; exact M).
split; [apply Q_l_iff; exact (proj1 (proj2 (G_E4 U_leaf w0 a Ka f (laws _ a) (fun D w b v k => laws _ (f D w b v k)) G hid _ _ w0 _ a _ _ f hid H _ _ _ _ HT G hid _ _ Hc Hc' D w k k1 k k1)))|].
apply T_l_iff; exact (proj1 (proj2 (proj2 (proj2 (proj2 HT)) G hid _ _ Hc Hc' D w k k1 k k1 q q1 q q1))).
Qed.
End Sg2.
Section Sg3.
Context {G G0 : context} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)).
Context {G0' : context} (w0' : G ⊑ G0') {Va'} (a' : bcode G0' Va') {Ka' : KT Va'} {Vf' : forall D (w : D ⊑ G0') (b : term) (v : Va' D w) (k : Ka' D w b v b v) X, X ⊑ D -> Type}
  (f' : forall D (w : D ⊑ G0') b (v : Va' D w) (k : Ka' D w b v b v), bcode D (Vf' D w b v k)).
Notation P := (cSg G G0 w0 a f). Notation P' := (cSg G G0' w0' a' f').
Let La := laws U_leaf a. Let Lf := (fun D w b v k => laws U_leaf (f D w b v k)).
Let La' := laws U_leaf a'. Let Lf' := (fun D w b v k => laws U_leaf (f' D w b v k)).
(* it is enough to compare the projections, at the identity *)
Lemma sg_T_intro t g t' g' : Q P P' -> T P P t g t g -> T P' P' t' g' t' g' -> T (rc w0 a) (rc w0' a') (tFst t) (g1 g G hid) (tFst t') (g1 g' G hid) ->
  (forall k q k' q', T (f G w0 (tFst t) (g1 g G hid) k) (f' G w0' (tFst t') (g1 g' G hid) k') (tSnd t) (g2 g G hid (tFst t) k q) (tSnd t') (g2 g' G hid (tFst t') k' q')) -> T P P' t g t' g'.
Proof.
intros HQ Hg Hg' M0 H; assert (Hl : wf P) by exact (q_l U_leaf P P' HQ); assert (Hr : wf P') by exact (q_r U_leaf P P' HQ).
assert (Qa : forall X (u : X ⊑ G), Eq (rl U_leaf a _ _ a') X (u ∘ w0) (u ∘ w0')) by (intros X u; exact (Eq_rst _ _ _ _ _ _ _ _ _ u (proj1 HQ))).
assert (M : forall X (u : X ⊑ G), E (rl U_leaf a _ _ a') X (u ∘ w0) (u ∘ w0') (tFst (Rh u t)) (g1 g X u) (tFst (Rh u t')) (g1 g' X u)).
{ intros X u; destruct (sg_N1 _ _ _ Hl Hg X u) as [R1 R2], (sg_N1 _ _ _ Hr Hg' X u) as [R1' R2'].
  pose proof (Q_rst _ _ _ _ _ _ u (Q_i a a' (proj1 HQ))) as Z; pose proof (T_rst _ _ _ _ _ _ u _ _ _ _ (Q_i a a' (proj1 HQ)) M0) as Z'.
  exact (T_e a a' (e_trans _ _ _ _ (q_sym _ _ _ R1) (q_trans _ _ _ _ Z R1') (e_sym _ _ _ R1 R2) (e_trans _ _ _ _ Z R1' Z' R2'))). }
assert (k0 := sg_k _ _ _ Hl Hg); assert (q0 := sg_q _ _ _ _ _ _ Hg (sg_A _ _ _ _ _ _ Hg)); assert (k0' := sg_k _ _ _ Hr Hg'); assert (q0' := sg_q _ _ _ _ _ _ Hg' (sg_A _ _ _ _ _ _ Hg')).
assert (QF : forall X (u : X ⊑ G) k k', Q (f X (u ∘ w0) (tFst (Rh u t)) (g1 g X u) k) (f' X (u ∘ w0') (tFst (Rh u t')) (g1 g' X u) k')).
{ intros X u; exact (pi_Q w0 a f w0' a' f' X u _ _ _ _ (sg_P HQ) (T_i a a' (M X u))). }
assert (N : forall X (u : X ⊑ G) k q k' q', T (f X (u ∘ w0) (tFst (Rh u t)) (g1 g X u) k) (f' X (u ∘ w0') (tFst (Rh u t')) (g1 g' X u) k')
   (tSnd (Rh u t)) (g2 g X u (tFst (Rh u t)) k q) (tSnd (Rh u t')) (g2 g' X u (tFst (Rh u t')) k' q')).
{ intros X u k q k' q'; destruct (sg_N2 _ _ _ Hl Hg k0 q0 X u k q) as [R1 R2], (sg_N2 _ _ _ Hr Hg' k0' q0' X u k' q') as [R1' R2'].
  pose proof (QF G hid) as QG; change (@hid G ∘ w0) with w0 in QG; change (@hid G ∘ w0') with w0' in QG; rewrite !Rh_id in QG; specialize (QG k0 k0').
  pose proof (Q_rst _ _ _ _ _ _ u QG) as Z; pose proof (T_rst _ _ _ _ _ _ u _ _ _ _ QG (H k0 q0 k0' q0')) as Z'.
  exact (e_trans _ _ _ _ (q_sym _ _ _ R1) (q_trans _ _ _ _ Z R1') (e_sym _ _ _ R1 R2) (e_trans _ _ _ _ Z R1' Z' R2')). }
pose proof Hg as (A&B&B'&C); pose proof Hg' as (A'&D&D'&C').
split; [|split; [|split]].
- intros X u Y y; pose proof (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ (Qa X u) (M X u)) as M1; pose proof (M Y (y ∘ u)) as M4; cbv zeta; rewrite !(FR y u) in *.
  destruct (A X u Y y) as (_&A2&_), (A' X u Y y) as (_&_&A3&_); cbv zeta in *; rewrite !(FR y u) in *; pose proof (Qa Y (y ∘ u)) as q.
  split; [exact M1|split; [exact (e_trans _ _ _ _ (q_l _ _ _ q) q A2 M4)|split; [exact (e_trans _ _ _ _ q (q_r _ _ _ q) M4 A3)|exact M4]]].
- intros X u b Hb; apply (B X u b); exact (e_trans _ _ _ _ (Qa X u) (q_sym _ _ _ (Qa X u)) Hb (e_sym _ _ _ (Qa X u) (M X u))).
- intros X u b Hb; apply (D' X u b); exact (e_trans _ _ _ _ (q_sym _ _ _ (Qa X u)) (Qa X u) (e_sym _ _ _ (Qa X u) (M X u)) Hb).
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; pose proof (Qa X u) as qa; pose proof (M X u) as MX.
  pose proof (e_trans _ _ _ _ qa (q_sym _ _ _ qa) Hb (e_sym _ _ _ qa MX)) as Nb; pose proof (e_trans _ _ _ _ (q_sym _ _ _ qa) qa (e_sym _ _ _ qa MX) Hb') as Nb'.
  pose proof (e_l _ _ _ qa MX) as Nt; pose proof (e_r _ _ _ qa MX) as Nt'; pose proof (M Y (y ∘ u)) as MY; rewrite !(FR y u) in MY.
  assert (kt : Ka X (u ∘ w0) (tFst (Rh u t)) (g1 g X u) (tFst (Rh u t)) (g1 g X u)) by (apply (pi_K _ _ _ (sg_P Hl)); exact (conj (Q_i a a (q_l _ _ _ qa)) (T_i a a Nt))).
  assert (kt' : Ka' X (u ∘ w0') (tFst (Rh u t')) (g1 g' X u) (tFst (Rh u t')) (g1 g' X u)) by (apply (pi_K _ _ _ (sg_P Hr)); exact (conj (Q_i a' a' (q_r _ _ _ qa)) (T_i a' a' Nt'))).
  assert (kty : Ka Y (y ∘ u ∘ w0) (Rh y (tFst (Rh u t))) (g1 g Y (y ∘ u)) (Rh y (tFst (Rh u t))) (g1 g Y (y ∘ u))) by (apply (pi_K _ _ _ (sg_P Hl) Y (y ∘ u)); exact (conj (Q_i a a (q_l _ _ _ (Qa Y (y ∘ u)))) (T_i a a (e_l _ _ _ (Qa Y (y ∘ u)) MY)))).
  assert (kty' : Ka' Y (y ∘ u ∘ w0') (Rh y (tFst (Rh u t'))) (g1 g' Y (y ∘ u)) (Rh y (tFst (Rh u t'))) (g1 g' Y (y ∘ u))) by (apply (pi_K _ _ _ (sg_P Hr) Y (y ∘ u)); exact (conj (Q_i a' a' (q_r _ _ _ (Qa Y (y ∘ u)))) (T_i a' a' (e_r _ _ _ (Qa Y (y ∘ u)) MY)))).
  pose proof (B X u _ Nt) as qt; pose proof (D X u _ Nt') as qt'.
  assert (qty : gR g Y (y ∘ u) (Rh y (tFst (Rh u t)))) by (rewrite <- FR; exact (B Y (y ∘ u) _ (e_l _ _ _ (Qa Y (y ∘ u)) (M Y (y ∘ u))))).
  assert (qty' : gR g' Y (y ∘ u) (Rh y (tFst (Rh u t')))) by (rewrite <- FR; exact (D Y (y ∘ u) _ (e_r _ _ _ (Qa Y (y ∘ u)) (M Y (y ∘ u))))).
  destruct (C X u b _ Nb Nt Y y k k1 kt kty q q1 qt qty) as (C1&_&C3&_), (G_E4 U_leaf w0 a Ka f La Lf G hid _ _ w0 _ a _ _ f hid Hl _ _ _ _ Hg X u _ _ Nb Nt Y y k k1 kt kty) as (F1&_&F3&_).
  destruct (C' X u _ b' Nt' Nb' Y y kt' kty' k' k1' qt' qty' q' q1') as (O1&O2&_), (G_E4 U_leaf w0' a' Ka' f' La' Lf' G hid _ _ w0' _ a' _ _ f' hid Hr _ _ _ _ Hg' X u _ _ Nt' Nb' Y y kt' kty' k' k1') as (H1&H2&_).
  pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y (QF X u kt kt')) as Fm; pose proof (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ (QF X u kt kt') (N X u kt qt kt' qt')) as Cm; rewrite <- !SR in Cm; cbv zeta in *.
  split; [exact (e_trans _ _ _ _ F1 (q_trans _ _ _ _ Fm H1) C1 (e_trans _ _ _ _ Fm H1 Cm O1))|split; [exact (e_trans _ _ _ _ F1 (q_trans _ _ _ _ Fm H2) C1 (e_trans _ _ _ _ Fm H2 Cm O2))|split;
    [exact (e_trans _ _ _ _ F3 (q_trans _ _ _ _ Fm H1) C3 (e_trans _ _ _ _ Fm H1 Cm O1))|exact (e_trans _ _ _ _ F3 (q_trans _ _ _ _ Fm H2) C3 (e_trans _ _ _ _ Fm H2 Cm O2))]]].
Qed.
End Sg3.

(** * Well-formedness, and stability of neutrals *)
Lemma STB_var G (r : env G) n : okenv r -> STB r (tRel n) (ec (r n)) (ev (r n)).
Proof.
intros Hr; split; [exact (proj2 (Hr n))|]; intros D w r' H; destruct (H n) as [K K'].
exact (mix2 _ _ K K').
Qed.
Lemma STB_app G (r : env G) n u G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g v :
  Sq (cPi G G0 w0 a f) (cPi G G0 w0 a f) -> STB r n (cPi G G0 w0 a f) g -> STB r u (rc w0 a) v -> forall k, STB r (tApp n u) (f G w0 (inst r u) v k) (g G hid (inst r u) v k).
Proof.
intros Hc [Hn1 Hn2] [Hu1 Hu2] k; split; [exact (app_T _ _ _ _ _ _ Hc _ _ _ _ _ _ _ _ Hn1 Hu1 k k)|]; intros D w r' Hr.
pose proof ((pi_dom _ _ _ _ _ _ Hc) G hid) as Ha; pose proof (S_rst _ _ _ _ _ _ _ w Hc) as Hcw.
assert (Hb : T (rc (w ∘ w0) a) (rc (w ∘ w0) a) (Rh w (inst r u)) (res (rc w0 a) w v) (inst r' u) (res (rc w0 a) w v)).
{ pose proof (EQ_rcc _ _ a _ w0 _ w _ _ Ha Hu1) as He; exact (EQ_T _ _ _ _ _ _ _ _ He (Hu2 D w r' Hr)). }
pose proof (proj2 (pi_K (w ∘ w0) a f Hcw D hid _ _) (conj ((pi_dom _ _ _ _ _ _ Hcw) D hid) (e_l _ _ _ ((pi_dom _ _ _ _ _ _ Hcw) D hid) Hb))) as k1.
pose proof (proj2 (pi_K (w ∘ w0) a f Hcw D hid _ _) (conj ((pi_dom _ _ _ _ _ _ Hcw) D hid) (e_r _ _ _ ((pi_dom _ _ _ _ _ _ Hcw) D hid) Hb))) as k2.
pose proof (app_T (w ∘ w0) a f (w ∘ w0) a f Hcw _ _ _ _ _ _ _ _ (Hn2 D w r' Hr) Hb k1 k2) as K.
pose proof (app_Q (w ∘ w0) a f (w ∘ w0) a f _ _ _ _ Hcw Hb k1 k2) as KQ.
destruct (app_nat w0 a f _ _ _ _ D w Hc Hn1 (conj Ha Hu1) k k1) as [M1 M2].
exact (mix2 _ _ (q_trans _ _ _ _ M1 KQ) (e_trans _ _ _ _ M1 KQ M2 K)).
Qed.
Lemma STB_fst G (r : env G) n G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g :
  wf (cSg G G0 w0 a f) -> STB r n (cSg G G0 w0 a f) g -> STB r (tFst n) (rc w0 a) (g1 g G hid).
Proof.
intros Hc [Hn1 Hn2]; split; [exact (sg_A _ _ _ _ _ _ Hn1)|]; intros D w r' Hr.
exact (EQ_T _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ (sg_N1 _ _ _ Hc Hn1 D w)) (sg_A (w ∘ w0) a f (w ∘ w0) a f (Hn2 D w r' Hr))).
Qed.
Lemma STB_snd G (r : env G) n G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g :
  wf (cSg G G0 w0 a f) -> STB r n (cSg G G0 w0 a f) g -> forall k q, STB r (tSnd n) (f G w0 (inst r (tFst n)) (g1 g G hid) k) (g2 g G hid (inst r (tFst n)) k q).
Proof.
intros Hc [Hn1 Hn2] k q; pose proof (sg_A _ _ _ _ _ _ Hn1) as HA; split; [exact (proj2 (sg_B _ _ _ _ _ _ Hc Hn1 HA HA k q k q))|]; intros D w r' Hr.
pose proof (Hn2 D w r' Hr) as Hw; pose proof (Q_rst _ _ _ _ _ _ w Hc) as Hcw; change (wf (cSg D G0 (w ∘ w0) a f)) in Hcw; pose proof (sg_A (w ∘ w0) a f (w ∘ w0) a f Hw) as HB.
pose proof (e_l _ _ _ Hcw Hw) as Hl; pose proof (e_r _ _ _ Hcw Hw) as Hr1; pose proof (sg_A (w ∘ w0) a f (w ∘ w0) a f Hl) as HBl; pose proof (sg_A (w ∘ w0) a f (w ∘ w0) a f Hr1) as HBr.
pose proof (sg_k (w ∘ w0) a f Hcw Hl) as k1; pose proof (sg_k (w ∘ w0) a f Hcw Hr1) as k2.
pose proof (sg_q (w ∘ w0) a f (w ∘ w0) a f Hl HBl) as q1; pose proof (sg_q (w ∘ w0) a f (w ∘ w0) a f Hr1 HBr) as q2.
destruct (sg_B (w ∘ w0) a f (w ∘ w0) a f Hcw Hw HB HB k1 q1 k2 q2) as [KQ K], (sg_N2 _ _ _ Hc Hn1 k q D w k1 q1) as [M1 M2].
exact (mix2 _ _ (q_trans _ _ _ _ M1 KQ) (e_trans _ _ _ _ M1 KQ M2 K)).
Qed.
Lemma CVS_i G (r : env G) t : okenv r -> CVS r t -> cv (inst r t) (inst r t).
Proof. intros Hr H; pose proof (H G hid _ (sim_rst _ _ hid _ _ Hr)) as K; rewrite inst_rst, Rh_id in K; exact K. Qed.
Lemma STB_neu G (r : env G) t V (c : bcode G V) : wf c -> Pred.N0r (inst r t) (inst r t) ->
  (forall D (w : D ⊑ G) r', sim (rste w r) r' -> Pred.N0r (Rh w (inst r t)) (inst r' t)) -> STB r t c (dv0 c).
Proof.
intros Hc H H'; split; [exact (neutral _ _ _ Hc H)|]; intros D w r' Hr; apply T_iff; unfold res; rewrite rv_dv.
exact (neutral _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ w Hc) (H' D w r' Hr)).
Qed.
Lemma STB_stk G (r : env G) P a b n V (c : bcode G V) : okenv r -> wf c -> NRS r n vN -> CVS r (tNatElim P a b n) -> STB r (tNatElim P a b n) c (dv0 c).
Proof.
intros Hr Hc [Hn1 Hn2] Hv; apply STB_neu; [exact Hc| |].
- exact (Pred.N0_elim _ _ _ _ _ _ _ _ (proj2 Hn1) (CVS_i _ _ _ Hr Hv)).
- intros D w r' H; exact (Pred.N0_elim _ _ _ _ _ _ _ _ (proj2 (Hn2 D w r' H)) (Hv D w r' H)).
Qed.
Lemma N0_empty P n P' n' : Pred.N0r n n' -> cv (tEmptyElim P n) (tEmptyElim P' n') -> Pred.N0r (tEmptyElim P n) (tEmptyElim P' n').
Proof.
intros [m m' H H' K K' _] Hc; exists (tEmptyElim P m) (tEmptyElim P' m'); [now apply redalg_natEmpty|now apply redalg_natEmpty|now constructor|now constructor|].
exact (Pred.cv_red _ _ _ _ (redalg_natEmpty H) (redalg_natEmpty H') Hc).
Qed.
Lemma STB_emp G (r : env G) P e V (c : bcode G V) : okenv r -> wf c -> ERS r e -> CVS r (tEmptyElim P e) -> STB r (tEmptyElim P e) c (dv0 c).
Proof.
intros Hr Hc [Hn1 Hn2] Hv; apply STB_neu; [exact Hc| |].
- exact (N0_empty _ _ _ _ (proj1 Hn1) (CVS_i _ _ _ Hr Hv)).
- intros D w r' H; exact (N0_empty _ _ _ _ (proj1 (Hn2 D w r' H)) (Hv D w r' H)).
Qed.
Lemma N0_acc A R P F b n A' R' P' F' b' n' : Pred.N0r n n' -> cv (tAccElim A R P F b n) (tAccElim A' R' P' F' b' n') ->
  Pred.N0r (tAccElim A R P F b n) (tAccElim A' R' P' F' b' n').
Proof.
intros [m m' H H' K K' _] Hc; exists (tAccElim A R P F b m) (tAccElim A' R' P' F' b' m'); [now apply redalg_accElim|now apply redalg_accElim|now constructor|now constructor|].
exact (Pred.cv_red _ _ _ _ (redalg_accElim H) (redalg_accElim H') Hc).
Qed.
Lemma STB_acc G (r : env G) A R P F b p V (c : bcode G V) : okenv r -> wf c -> ERS r p -> CVS r (tAccElim A R P F b p) -> STB r (tAccElim A R P F b p) c (dv0 c).
Proof.
intros Hr Hc [Hn1 Hn2] Hv; apply STB_neu; [exact Hc| |].
- exact (N0_acc _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Hn1) (CVS_i _ _ _ Hr Hv)).
- intros D w r' H; exact (N0_acc _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (Hn2 D w r' H)) (Hv D w r' H)).
Qed.
(* the code of accessibility, in terms of valid arguments *)
Definition okA {G V} (a : bcode G V) vR b v : Prop := wf a /\ (exists t, T (cRB a) (cRB a) t vR t vR) /\ T a a b v b v.
Lemma okA_i G (r : env G) V (a : bcode G V) vR R b v : wf a -> STB r R (cRB a) vR -> STB r b a v -> okA a vR (inst r b) v.
Proof. intros Ha HR Hb; split; [exact Ha|split; [exists (inst r R); exact (proj1 HR)|exact (proj1 Hb)]]. Qed.
Lemma okA_cand G V (a : bcode G V) vR b v : okA a vR b v -> cand (AccB a vR b v).
Proof. intros (H1&[t H2]&H3); apply AccRel_cand; [exact (ord_oeq U_leaf a vR a vR G hid hid t t H1 H2)|exact H3]. Qed.
Lemma acc_Eq G V (a : bcode G V) vR b v G' V' (a' : bcode G' V') vR' b' v' D (w : D ⊑ G) (w' : D ⊑ G') t t' : okA a vR b v -> okA a' vR' b' v' ->
  Eq (rl U_leaf a _ _ a') D w w' -> E (rl U_leaf (cRB a) _ _ (cRB a')) D w w' t (rv U_leaf (cRB a) G hid D w vR) t' (rv U_leaf (cRB a') G' hid D w' vR') ->
  E (rl U_leaf a _ _ a') D w w' (Rh w b) (rv U_leaf a G hid D w v) (Rh w' b') (rv U_leaf a' G' hid D w' v') ->
  Eq (rl U_leaf (cAcc a vR b v) _ _ (cAcc a' vR' b' v')) D w w'.
Proof.
intros H H' Ha HR Hb; split; [exact (cand_rst _ _ w _ (okA_cand _ _ _ _ _ _ H))|split; [exact (cand_rst _ _ w' _ (okA_cand _ _ _ _ _ _ H'))|]].
exact (AccRel_eq U_leaf a _ a' _ b v b' v' D w w' (ord_oeq U_leaf a vR a' vR' D w w' t t' Ha HR) Hb).
Qed.
Lemma acc_Q G V (a : bcode G V) vR b v V' (a' : bcode G V') vR' b' v' t t' : okA a vR b v -> okA a' vR' b' v' ->
  Q a a' -> T (cRB a) (cRB a') t vR t' vR' -> T a a' b v b' v' -> Q (cAcc a vR b v) (cAcc a' vR' b' v').
Proof.
intros H H' Ha HR Hb; refine (acc_Eq _ _ _ _ _ _ _ _ _ _ _ _ G hid hid t t' H H' Ha HR _); rewrite !Rh_id.
pose proof (res_id _ _ a v) as e; pose proof (res_id _ _ a' v') as e'; unfold res in e, e'; rewrite e, e'; exact Hb.
Qed.
Lemma N0_id A x P hr y n A' x' P' hr' y' n' : Pred.N0r n n' -> cv (tIdElim A x P hr y n) (tIdElim A' x' P' hr' y' n') ->
  Pred.N0r (tIdElim A x P hr y n) (tIdElim A' x' P' hr' y' n').
Proof.
intros [m m' H H' K K' _] Hc; exists (tIdElim A x P hr y m) (tIdElim A' x' P' hr' y' m'); [now apply redalg_idElim|now apply redalg_idElim|now constructor|now constructor|].
exact (Pred.cv_red _ _ _ _ (redalg_idElim H) (redalg_idElim H') Hc).
Qed.
Lemma STB_id G (r : env G) A x P hr y e V (c : bcode G V) : okenv r -> wf c -> ERS r e -> CVS r (tIdElim A x P hr y e) -> STB r (tIdElim A x P hr y e) c (dv0 c).
Proof.
intros Hr Hc [Hn1 Hn2] Hv; apply STB_neu; [exact Hc| |].
- exact (N0_id _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Hn1) (CVS_i _ _ _ Hr Hv)).
- intros D w r' H; exact (N0_id _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (Hn2 D w r' H)) (Hv D w r' H)).
Qed.
(* the code of equality *)
Lemma id_cand G V (a : bcode G V) x v y v' : wf a -> cand (IdB a x v y v').
Proof. exact (IdRel_cand U_leaf a x v y v'). Qed.
Lemma id_Eq G V (a : bcode G V) x v y v' G' V' (a' : bcode G' V') x1 v1 y1 v1' D (w : D ⊑ G) (w' : D ⊑ G') : wf a -> wf a' -> Eq (rl U_leaf a _ _ a') D w w' ->
  E (rl U_leaf a _ _ a') D w w' (Rh w x) (rv U_leaf a G hid D w v) (Rh w' x1) (rv U_leaf a' G' hid D w' v1) ->
  E (rl U_leaf a _ _ a') D w w' (Rh w y) (rv U_leaf a G hid D w v') (Rh w' y1) (rv U_leaf a' G' hid D w' v1') ->
  Eq (rl U_leaf (cId a x v y v') _ _ (cId a' x1 v1 y1 v1')) D w w'.
Proof.
intros H H' Ha Hx Hy; split; [exact (cand_rst _ _ w _ (id_cand _ _ _ _ _ _ _ H))|split; [exact (cand_rst _ _ w' _ (id_cand _ _ _ _ _ _ _ H'))|]].
exact (IdRel_eq U_leaf a x v y v' a' x1 v1 y1 v1' D w w' Ha Hx Hy).
Qed.
Lemma id_Q G V (a : bcode G V) x v y v' V' (a' : bcode G V') x1 v1 y1 v1' : wf a -> wf a' -> Q a a' -> T a a' x v x1 v1 -> T a a' y v' y1 v1' ->
  Q (cId a x v y v') (cId a' x1 v1 y1 v1').
Proof.
intros H H' Ha Hx Hy; pose proof (fun v => res_id _ _ a v) as e; pose proof (fun v => res_id _ _ a' v) as e'; unfold res in e, e'.
refine (id_Eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ G hid hid H H' Ha _ _); rewrite !Rh_id, e, e'; assumption.
Qed.
Lemma ERS_ren D G (w : D ⊑ G) x r r' e : okenv r -> okenv r' -> REN w x r r' -> ERS r e -> ERS r' (ren_term x e).
Proof.
intros Hr Hr' H He; exact (STB_ren _ _ w x r r' e _ (cE G) tt _ (cE D) tt Hr Hr' (wfE G) H He (EQ_rst _ _ (cE G) tt _ (cE G) tt D w (conj (wfE G) (proj1 He)))).
Qed.
Lemma LR_wf so G r A V (c : bcode G V) : LR so G r A V c -> wf c.
Proof. induction 1; try assumption; eapply q_r; eassumption. Qed.
Lemma NE_ok G r t V (c : bcode G V) v : NE G r t V c v -> okenv r -> wf c /\ STB r t c v.
Proof.
induction 1 as [G r n V c v H|G r n u G0 w0 Va a Ka Vf f g v k V c v' HS _ IH _ Hu H|s G r P a b n V0 c0 V c v Hn HL Hc H|s' G r P e V0 c0 V c v Hn HL Hc H|s G r A R P F b p V0 c0 V c v Hn HL Hc H|s' G r A x P hr y e V0 c0 V c v Hn HL Hc H|G r n G0 w0 Va a Ka Vf f g V c v _ IH H|G r n G0 w0 Va a Ka Vf f g k q V c v _ IH H]; intros Hr; (split; [exact (q_r _ _ _ (proj1 H))|]).
- exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_var _ _ _ Hr) H).
- destruct (IH Hr) as [_ H2]; exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_app _ _ _ _ _ _ _ _ _ _ _ _ _ HS H2 Hu _) H).
- exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_stk _ _ _ _ _ _ _ _ Hr (LR_wf _ _ _ _ _ _ HL) Hn Hc) H).
- exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_emp _ _ _ _ _ _ Hr (LR_wf _ _ _ _ _ _ HL) Hn Hc) H).
- exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_acc _ _ _ _ _ _ _ _ _ _ Hr (LR_wf _ _ _ _ _ _ HL) Hn Hc) H).
- exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_id _ _ _ _ _ _ _ _ _ _ Hr (LR_wf _ _ _ _ _ _ HL) Hn Hc) H).
- destruct (IH Hr) as [H1 H2]; exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_fst _ _ _ _ _ _ _ _ _ _ _ H1 H2) H).
- destruct (IH Hr) as [H1 H2]; exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_snd _ _ _ _ _ _ _ _ _ _ _ H1 H2 k q) H).
Qed.

(** * Cumulativity: the elements of a proposition are all valid, whatever its code *)
Lemma VAL_pl G V (c : bcode G V) : plh c -> forall (r : env G) t v, VAL G r t V c v.
Proof.
induction c as [G P|G|G so|G l|G G0 w0 Va a IHa Ka Vf f IHf|G G0 w0 Va a IHa Ka Vf f IHf]; intros H r t v; try (destruct H; fail); constructor.
intros D w b x k _; exact (IHf D (w ∘ w0) b x k (H D w b x k) _ _ _).
Qed.
Lemma prop_pl G r A V (c : bcode G V) : LR prop G r A V c -> plh c.
Proof. intros H; remember prop as so; induction H; try discriminate; subst; auto; eapply pl_Q; try eassumption; exact I. Qed.

(** * Transport: renaming, restriction, equivalence of codes, and passing to a related environment, all at once *)
Lemma REN_under D G (w : D ⊑ G) x (r : env G) r' X (u : X ⊑ D) e e' : okenv r -> REN w x r r' -> eqE e e' ->
  REN hid (upRen_term_term x) (cons e (rste (u ∘ w) r)) (cons e' (rste u r')).
Proof.
intros Hr H He; apply REN_cons.
- intros n; eapply eqE_trans; [apply rstE_id, eqE_rst, Hr|].
  eapply eqE_trans; [apply eqE_sym, rstE_comp, Hr|apply eqE_rst, H].
- exact (eqE_trans _ _ _ _ (rstE_id _ _ (eqE_l _ _ _ He)) He).
Qed.
Lemma CVS_ren D G (w : D ⊑ G) x (r : env G) r' t : okenv r -> REN w x r r' -> CVS r t -> CVS r' (ren_term x t).
Proof.
intros Hr H Ht X u r1 Hu.
pose proof (Ht D w _ H) as K1; pose proof (Ht X (u ∘ w) _ (REN_step _ _ _ u w x r r' r1 Hr H Hu)) as K2.
rewrite !inst_x; rewrite <- Rh_comp in K2; exact (cv_trans _ _ _ (cv_sym _ _ (cv_Rh _ _ u _ _ K1)) K2).
Qed.
Lemma inst_eta X G (w : X ⊑ G) (r : env G) e t : inst (cons e (rste w r)) (tApp (shf t) (tRel 0)) = tApp (Rh w (inst r t)) (et e).
Proof. rewrite <- inst_rst; unfold inst; cbn [subst_term]; f_equal; rewrite renSubst_term; now apply ext_term. Qed.
Lemma res_dv G V (c : bcode G V) D (w : D ⊑ G) : res c w (dv0 c) = dv0 (rc w c).
Proof. unfold res; rewrite rv_dv; symmetry; exact (dv_rc _ _ c _ w _ hid). Qed.

Theorem renaming :
  (forall so G r A V (c : bcode G V), LR so G r A V c -> forall D (w : D ⊑ G) x r' V' (c' : bcode D V'), okenv r -> okenv r' -> REN w x r r' ->
     Q (rc w c) c' -> LR so D r' (ren_term x A) V' c') /\
  (forall G r t V (c : bcode G V) v, NE G r t V c v -> forall D (w : D ⊑ G) x r' V' (c' : bcode D V') v', okenv r -> okenv r' -> REN w x r r' ->
     EQ (Rh w (inst r t)) (rc w c) (res c w v) c' v' -> NE D r' (ren_term x t) V' c' v') /\
  (forall G r t V (c : bcode G V) v, VAL G r t V c v -> forall D (w : D ⊑ G) x r' V' (c' : bcode D V') v', okenv r -> okenv r' -> REN w x r r' ->
     EQ (Rh w (inst r t)) (rc w c) (res c w v) c' v' -> VAL D r' (ren_term x t) V' c' v').
Proof.
apply LR_mut.
- intros so G r A o A' V c Hred _ IH D w x r' V' c' Hr Hr' H Hc.
  destruct (red_ren _ _ w x r r' _ _ _ Hr Hr' H Hred) as (o'&Ho&Hred').
  eapply lrRed; [exact Hred'|].
  apply (IH _ w); [exact (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr)|exact (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred') Hr')|now apply REN_ext|exact Hc].
- intros G r V c H D w x r' V' c' _ _ _ Hc; apply lrProp; exact (q_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w H) Hc).
- intros G r V c H D w x r' V' c' _ _ _ Hc; apply lrU; exact (q_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w H) Hc).
- intros G r V c H D w x r' V' c' _ _ _ Hc; apply lrNat; exact (q_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w H) Hc).
- intros s G r V c H D w x r' V' c' _ _ _ Hc; apply lrEmp; exact (q_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w H) Hc).
- intros s' so G r F B G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs He D w x r' V' c' Hr Hr' H Hc.
  apply (lrPi s' so D r' _ _ G0 (w ∘ w0) _ a _ _ f).
  + apply (IHF _ w); auto; exact (Q_rcc _ _ a _ w0 _ w (LR_wf _ _ _ _ _ _ HF)).
  + intros X u b v k Hb; apply (IHB X (u ∘ w) b v k Hb _ hid).
    * apply sim_cons; [exact Hb|now apply sim_rst].
    * apply sim_cons; [exact Hb|now apply sim_rst].
    * now apply REN_under.
    * exact (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HB X (u ∘ w) b v k Hb))).
  + exact (S_rst _ _ _ _ _ _ _ w Hs).
  + refine (q_trans _ _ _ _ (q_sym _ _ _ (pc_rc s' G _ (cPi G G0 w0 a f) D w (S_Q _ _ _ _ _ _ Hs))) (q_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w He) Hc)).
- intros sA sB G r A B G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs He D w x r' V' c' Hr Hr' H Hc.
  apply (lrSig sA sB D r' _ _ G0 (w ∘ w0) _ a _ _ f).
  + apply (IHF _ w); auto; exact (Q_rcc _ _ a _ w0 _ w (LR_wf _ _ _ _ _ _ HF)).
  + intros X u b v k Hb; apply (IHB X (u ∘ w) b v k Hb _ hid).
    * apply sim_cons; [exact Hb|now apply sim_rst].
    * apply sim_cons; [exact Hb|now apply sim_rst].
    * now apply REN_under.
    * exact (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HB X (u ∘ w) b v k Hb))).
  + exact (Q_rst _ _ _ _ _ _ w Hs).
  + exact (q_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w He) Hc).
- intros sA G r A R b V a vR v V' c HA IHA HVR IHR HR _ IHb Hb He D w x r' W c' Hr Hr' H Hc.
  pose proof (LR_wf _ _ _ _ _ _ HA) as Ha; pose proof (Q_rst _ _ _ _ _ _ w Ha) as Haw; pose proof (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Ha (proj1 Hb))) as Eb.
  assert (HaE : Eq (rl U_leaf a _ _ (rc w a)) D w hid) by exact (proj1 (Q_l_iff _ _ a _ _ (rc w a) w) Haw).
  pose proof (cRB_Eq _ _ a _ _ (rc w a) D w hid HaE) as HRE.
  destruct (e_to _ _ _ HRE (E_rst _ _ _ _ _ _ _ _ _ w _ _ _ _ (cRB_Eq _ _ a _ _ a G hid hid Ha) (proj1 HR))) as [vR' HvR].
  assert (ER : EQ (Rh w (inst r R)) (rc w (cRB a)) (res (cRB a) w vR) (cRB (rc w a)) vR') by exact (conj HRE HvR).
  pose proof (STB_ren _ _ w x r r' R _ _ _ _ _ _ Hr Hr' (cRB_Eq _ _ a _ _ a G hid hid Ha) H HR ER) as HR'; pose proof (STB_ren _ _ w x r r' b _ _ _ _ _ _ Hr Hr' Ha H Hb Eb) as Hb'.
  apply (lrAcc sA D r' _ _ _ _ (rc w a) vR' (res a w v)); [now apply (IHA _ w)|now apply (IHR _ w)|exact HR'|now apply (IHb _ w)|exact Hb'|].
  refine (q_trans _ _ _ _ (q_sym _ _ _ _) (q_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w He) Hc)).
  refine (acc_Eq _ _ a vR (inst r b) v _ _ (rc w a) vR' _ (res a w v) D w hid _ _ (okA_i _ _ _ _ _ _ _ _ Ha HR Hb) (okA_i _ _ _ _ _ _ _ _ Haw HR' Hb') HaE HvR _).
  rewrite Rh_id; pose proof (res_id _ _ (rc w a) (res a w v)) as e; unfold res in e at 1; rewrite e.
  rewrite inst_x; exact (proj1 (T_l_iff _ _ a _ _ (rc w a) w _ _ _ _) (proj2 Hb D w (fun n => r' (x n)) H)).
- intros sA G r A y z V a v v' V' c HA IHA _ IHy Hy _ IHz Hz He D w x r' W c' Hr Hr' H Hc.
  pose proof (LR_wf _ _ _ _ _ _ HA) as Ha; pose proof (Q_rst _ _ _ _ _ _ w Ha) as Haw.
  pose proof (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Ha (proj1 Hy))) as Ey; pose proof (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Ha (proj1 Hz))) as Ez.
  assert (HaE : Eq (rl U_leaf a _ _ (rc w a)) D w hid) by exact (proj1 (Q_l_iff _ _ a _ _ (rc w a) w) Haw).
  apply (lrId sA D r' _ _ _ _ (rc w a) (res a w v) (res a w v')); [now apply (IHA _ w)|now apply (IHy _ w)|exact (STB_ren _ _ w x r r' y _ _ _ _ _ _ Hr Hr' Ha H Hy Ey)|
    now apply (IHz _ w)|exact (STB_ren _ _ w x r r' z _ _ _ _ _ _ Hr Hr' Ha H Hz Ez)|].
  refine (q_trans _ _ _ _ (q_sym _ _ _ _) (q_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w He) Hc)).
  assert (S : forall t v, STB r t a v -> E (rl U_leaf a _ _ (rc w a)) D w hid (Rh w (inst r t)) (rv U_leaf a G hid D w v) (Rh (@hid D) (inst r' (ren_term x t))) (rv U_leaf (rc w a) D hid D hid (res a w v))).
  { intros t v0 Ht; rewrite Rh_id; pose proof (res_id _ _ (rc w a) (res a w v0)) as e; unfold res in e at 1; rewrite e.
    rewrite inst_x; exact (proj1 (T_l_iff _ _ a _ _ (rc w a) w _ _ _ _) (proj2 Ht D w (fun n => r' (x n)) H)). }
  exact (id_Eq _ _ a (inst r y) v (inst r z) v' _ _ (rc w a) _ (res a w v) _ (res a w v') D w hid Ha Haw HaE (S _ _ Hy) (S _ _ Hz)).
- intros so G r A C V c HN IH H D w x r' V' c' Hr Hr' HR Hc; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [H1 [H2 _]].
  apply (lrNeP so _ _ _ (rst w C)); [|exact (q_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w H) Hc)].
  apply (IH _ w); auto; exact (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ H1 H2)).
- intros G r A V c _ IH D w x r' V' c' Hr Hr' H Hc; apply lrCum; exact (IH _ w _ _ _ _ Hr Hr' H Hc).
- intros G r A l S V c HN IH H D w x r' V' c' Hr Hr' HR Hc; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [H1 [H2 _]].
  apply (lrNeU _ _ _ l (res (cL U_leaf G l) w S)).
  + apply (IH _ w); auto; exact (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ H1 H2)).
  + change (Q (El (rc w (Uc S))) c'); rewrite El_rc; exact (q_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w H) Hc).
- intros G r n V c v Hv D w x r' V' c' v' Hr Hr' H Hv'; cbn; constructor; destruct (H n) as [K1 K2].
  exact (EQ_tm _ _ _ _ _ _ _ _ _ _ _ (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w Hv) Hv') K1 K2).
- intros G r n u G0 w0 Va a Ka Vf f g v k V c v0 Hs Hn IHn _ IHu Hu He D w x r' V' c' v' Hr Hr' H Hv'; cbn [ren_term].
  destruct (NE_ok _ _ _ _ _ _ Hn Hr) as [Hsq [Hg Hg']]; pose proof (S_rst _ _ _ _ _ _ _ w Hs) as Hsw.
  pose proof ((pi_dom _ _ _ _ _ _ Hs) G hid) as Ha; change (wf (rc w0 a)) in Ha.
  pose proof (EQ_rcc _ _ a _ w0 _ w _ _ Ha (proj1 Hu)) as Hvv.
  pose proof (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Hsq Hg)) as Hgg.
  assert (Hu' : STB r' (ren_term x u) (rc (w ∘ w0) a) (res (rc w0 a) w v)) by exact (STB_ren _ _ w x r r' u _ _ _ _ _ _ Hr Hr' Ha H Hu Hvv).
  pose proof (pi_K (w ∘ w0) a f Hsw) as Hk.
  assert (Hb : T (rc (w ∘ w0) a) (rc (w ∘ w0) a) (Rh w (inst r u)) (res (rc w0 a) w v) (inst r' (ren_term x u)) (res (rc w0 a) w v)).
  { rewrite inst_x; exact (EQ_T _ _ _ _ _ _ _ _ Hvv (proj2 Hu D w (fun n => r' (x n)) H)). }
  pose proof (q_r _ _ _ (proj1 Hvv)) as Hw.
  pose proof (proj2 (Hk D hid _ _) (conj Hw (e_l _ _ _ Hw Hb))) as k1; pose proof (proj2 (Hk D hid _ _) (conj Hw (e_r _ _ _ Hw Hb))) as k2.
  apply (neApp D r' _ _ G0 (w ∘ w0) _ a _ _ f (res (cPi G G0 w0 a f) w g) (res (rc w0 a) w v) k2); [exact Hsw| |now apply (IHu _ w)|exact Hu'|].
  + apply (IHn _ w); auto.
  + pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w He) Hv') as E1.
    pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ (app_nat w0 a f _ _ _ _ D w Hs Hg (conj Ha (proj1 Hu)) k k1)) E1) as E2.
    assert (Hn' : T (cPi D G0 (w ∘ w0) a f) (cPi D G0 (w ∘ w0) a f) (Rh w (inst r n)) (res (cPi G G0 w0 a f) w g) (inst r' (ren_term x n)) (res (cPi G G0 w0 a f) w g)).
    { rewrite inst_x; exact (Hg' D w (fun n => r' (x n)) H). }
    exact (EQ_tm _ _ _ _ _ _ _ _ _ _ _ E2 (app_Q (w ∘ w0) a f (w ∘ w0) a f _ _ _ _ Hsw Hb k1 k2)
      (app_T (w ∘ w0) a f (w ∘ w0) a f Hsw _ _ _ _ _ _ _ _ Hn' Hb k1 k2)).
- intros s G r P a b n V0 c0 V c v Hn HL IH Hc He D w x r' V' c' v' Hr Hr' H Hv'; cbn [ren_term].
  pose proof (LR_wf _ _ _ _ _ _ HL) as Hs; pose proof (Q_rst _ _ _ _ _ _ w Hs) as Hsw.
  pose proof (CVS_ren _ _ w x r r' _ Hr H Hc) as Hc'.
  apply (neStk s _ _ _ _ _ _ _ (rc w c0)); [now apply (NRS_ren _ _ w x r)| |exact Hc'|].
  + replace (ren_term (upRen_term_term x) P)[(ren_term x n)..] with (ren_term x P[n..]) by now asimpl.
    now apply (IH _ w).
  + pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w He) Hv') as E1.
    apply (eq_ind _ (fun z : V0 D w => EQ (Rh w (inst r (tNatElim P a b n))) (rc w c0) z c' v')) with (2 := res_dv _ _ c0 _ w) in E1; cbn beta in E1.
    refine (EQ_tm _ _ _ _ _ _ _ _ _ _ _ E1 Hsw _).
    pose proof (proj2 (STB_stk _ _ _ _ _ _ _ _ Hr Hs Hn Hc) D w (fun n => r' (x n)) H) as K.
    apply (eq_ind _ (fun z : V0 D w => T (rc w c0) (rc w c0) (Rh w (inst r (tNatElim P a b n))) z (inst (fun n0 => r' (x n0)) (tNatElim P a b n)) z)) with (2 := res_dv _ _ c0 _ w) in K; cbn beta in K.
    change (tNatElim (ren_term (upRen_term_term x) P) (ren_term x a) (ren_term x b) (ren_term x n)) with (ren_term x (tNatElim P a b n)); rewrite inst_x; exact K.
- intros s' G r P n V0 c0 V c v Hn HL IH Hc He D w x r' V' c' v' Hr Hr' H Hv'; cbn [ren_term].
  pose proof (LR_wf _ _ _ _ _ _ HL) as Hs; pose proof (Q_rst _ _ _ _ _ _ w Hs) as Hsw.
  pose proof (CVS_ren _ _ w x r r' _ Hr H Hc) as Hc'.
  apply (neEmp s' _ _ _ _ _ (rc w c0)); [now apply (ERS_ren _ _ w x r)| |exact Hc'|].
  + replace (ren_term (upRen_term_term x) P)[(ren_term x n)..] with (ren_term x P[n..]) by now asimpl.
    now apply (IH _ w).
  + pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w He) Hv') as E1.
    apply (eq_ind _ (fun z : V0 D w => EQ (Rh w (inst r (tEmptyElim P n))) (rc w c0) z c' v')) with (2 := res_dv _ _ c0 _ w) in E1; cbn beta in E1.
    refine (EQ_tm _ _ _ _ _ _ _ _ _ _ _ E1 Hsw _).
    pose proof (proj2 (STB_emp _ _ _ _ _ _ Hr Hs Hn Hc) D w (fun n => r' (x n)) H) as K.
    apply (eq_ind _ (fun z : V0 D w => T (rc w c0) (rc w c0) (Rh w (inst r (tEmptyElim P n))) z (inst (fun n0 => r' (x n0)) (tEmptyElim P n)) z)) with (2 := res_dv _ _ c0 _ w) in K; cbn beta in K.
    change (tEmptyElim (ren_term (upRen_term_term x) P) (ren_term x n)) with (ren_term x (tEmptyElim P n)); rewrite inst_x; exact K.
- intros s' G r A R P F b n V0 c0 V c v Hn HL IH Hc He D w x r' V' c' v' Hr Hr' H Hv'; cbn [ren_term].
  pose proof (LR_wf _ _ _ _ _ _ HL) as Hs; pose proof (Q_rst _ _ _ _ _ _ w Hs) as Hsw.
  pose proof (CVS_ren _ _ w x r r' _ Hr H Hc) as Hc'.
  apply (neAcc s' _ _ _ _ _ _ _ _ _ (rc w c0)); [now apply (ERS_ren _ _ w x r)| |exact Hc'|].
  + replace (ren_term (upRen_term_term (upRen_term_term x)) P)[(ren_term x n) .: (ren_term x b)..] with (ren_term x P[n .: b..]) by now asimpl.
    now apply (IH _ w).
  + pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w He) Hv') as E1.
    apply (eq_ind _ (fun z : V0 D w => EQ (Rh w (inst r (tAccElim A R P F b n))) (rc w c0) z c' v')) with (2 := res_dv _ _ c0 _ w) in E1; cbn beta in E1.
    refine (EQ_tm _ _ _ _ _ _ _ _ _ _ _ E1 Hsw _).
    pose proof (proj2 (STB_acc _ _ _ _ _ _ _ _ _ _ Hr Hs Hn Hc) D w (fun n => r' (x n)) H) as K.
    apply (eq_ind _ (fun z : V0 D w => T (rc w c0) (rc w c0) (Rh w (inst r (tAccElim A R P F b n))) z (inst (fun n0 => r' (x n0)) (tAccElim A R P F b n)) z)) with (2 := res_dv _ _ c0 _ w) in K; cbn beta in K.
    change (tAccElim (ren_term x A) (ren_term x R) (ren_term (upRen_term_term (upRen_term_term x)) P) (ren_term x F) (ren_term x b) (ren_term x n)) with (ren_term x (tAccElim A R P F b n)); rewrite inst_x; exact K.
- intros s' G r A y P hr z n V0 c0 V c v Hn HL IH Hc He D w x r' V' c' v' Hr Hr' H Hv'; cbn [ren_term].
  pose proof (LR_wf _ _ _ _ _ _ HL) as Hs; pose proof (Q_rst _ _ _ _ _ _ w Hs) as Hsw.
  pose proof (CVS_ren _ _ w x r r' _ Hr H Hc) as Hc'.
  apply (neId s' _ _ _ _ _ _ _ _ _ (rc w c0)); [now apply (ERS_ren _ _ w x r)| |exact Hc'|].
  + replace (ren_term (upRen_term_term (upRen_term_term x)) P)[(ren_term x n) .: (ren_term x z)..] with (ren_term x P[n .: z..]) by now asimpl.
    now apply (IH _ w).
  + pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w He) Hv') as E1.
    apply (eq_ind _ (fun z0 : V0 D w => EQ (Rh w (inst r (tIdElim A y P hr z n))) (rc w c0) z0 c' v')) with (2 := res_dv _ _ c0 _ w) in E1; cbn beta in E1.
    refine (EQ_tm _ _ _ _ _ _ _ _ _ _ _ E1 Hsw _).
    pose proof (proj2 (STB_id _ _ _ _ _ _ _ _ _ _ Hr Hs Hn Hc) D w (fun n => r' (x n)) H) as K.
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
  pose proof (e_l _ _ _ Hsw Hn') as Hl; pose proof (e_r _ _ _ Hsw Hn') as Hrr; pose proof (sg_A (w ∘ w0) a f (w ∘ w0) a f Hn') as HA.
  pose proof (sg_k (w ∘ w0) a f Hsw Hl) as k1; pose proof (sg_k (w ∘ w0) a f Hsw Hrr) as k2.
  pose proof (sg_q (w ∘ w0) a f (w ∘ w0) a f Hl (sg_A (w ∘ w0) a f (w ∘ w0) a f Hl)) as q1; pose proof (sg_q (w ∘ w0) a f (w ∘ w0) a f Hrr (sg_A (w ∘ w0) a f (w ∘ w0) a f Hrr)) as q2.
  pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w He) Hv') as E1.
  pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ (sg_N2 _ _ _ Hs Hg k q D w k1 q1)) E1) as E2.
  destruct (sg_B (w ∘ w0) a f (w ∘ w0) a f Hsw Hn' HA HA k1 q1 k2 q2) as [B1 B2].
  apply (neSnd D r' _ G0 (w ∘ w0) _ a _ _ f (res (cSg G G0 w0 a f) w g) k2 q2).
  + apply (IHn _ w); auto; exact (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Hs Hg)).
  + exact (EQ_tm _ _ _ _ _ _ _ _ _ _ _ E2 B1 B2).
- intros G r u P v D w x r' V' c' v' _ _ _ [HQ _]; apply VAL_pl; exact (pl_Q _ _ _ _ _ HQ I).
- intros G r u v D w x r' V' c' v' _ _ _ [HQ _]; destruct c'; try contradiction; constructor.
- intros G r u so C HC IH D w x r' V' c' v' Hr Hr' H [HQ HT]; destruct c'; try contradiction; cbn in HQ; subst.
  destruct HT as (_&H1&H2&H3); constructor; apply (IH _ w); auto.
  exact (conj (cand_rst _ _ hid _ H1) (conj (cand_rst _ _ hid _ H2) (eqr_rst _ _ hid _ _ H3))).
- intros G r u l S HC IH D w x r' V' c' v' Hr Hr' H [HQ HT]; destruct c'; try contradiction.
  destruct HT as (_&H1); constructor; apply (IH _ w); auto; rewrite <- El_rc; apply El_iff; exact H1.
- intros G r u G0 w0 Va a Ka Vf f g _ IH D w x r' V' c' v' Hr Hr' H He; pose proof He as [HQ HT]; destruct c' as [| | | |D G0' w0' Va' a' Ka' Vf' f'|]; try (now destruct HQ).
  { constructor. }
  destruct HQ as [HQ|HQ]; [exact (VAL_pl _ _ _ (proj1 (proj2 HQ)) _ _ _)|change (Sq (cPi D G0 (w ∘ w0) a f) (cPi D G0' w0' a' f')) in HQ].
  pose proof (pi_dom (w ∘ w0) a f w0' a' f' HQ) as Ha.
  constructor; intros X y b v1 k1 Hb.
  destruct (e_from _ _ _ (Ha X y) (proj2 Hb)) as [v Hv].
  assert (He' : eqE (Ent b (rc (y ∘ (w ∘ w0)) a) v) (Ent b (rc (y ∘ w0') a') v1)) by exact (conj (Ha X y) Hv).
  pose proof (eqE_l _ _ _ He') as Hb'; pose proof (proj2 (pi_K (w ∘ w0) a f (S_l _ _ _ _ _ _ HQ) X y _ _) Hb') as k.
  assert (Eq : ren_term (upRen_term_term x) (tApp (shf u) (tRel 0)) = tApp (shf (ren_term x u)) (tRel 0)) by (cbn; now rewrite Pred.shf_ren).
  refine (eq_ind _ (fun t => VAL X _ t _ _ _) _ _ Eq).
  apply (IH X (y ∘ w) b v k Hb' _ hid); [apply sim_cons; [exact Hb'|now apply sim_rst]|apply sim_cons; [exact Hb|now apply sim_rst]|now apply REN_under|].
  refine (EQ_hidl X _ _ (f X (y ∘ w ∘ w0) b v k) (g X (y ∘ w) b v k) _ (f' X (y ∘ w0') b v1 k1) (v' X y b v1 k1) _); rewrite inst_eta; cbn [et].
  pose proof (pi_Q (w ∘ w0) a f w0' a' f' X y _ _ _ _ HQ Hv k k1) as K1.
  pose proof (pi_T (w ∘ w0) a f w0' a' f' HQ _ _ _ _ X y _ _ _ _ HT Hv k k1) as K2; rewrite Rh_comp in K2; exact (conj K1 K2).
- intros G r u G0 w0 Va a Ka Vf f g Hs Hu _ IH1 _ IH2 D w x r' V' c' g' Hr Hr' H He.
  pose proof (STB_ren _ _ w x r r' u _ (cSg G G0 w0 a f) g _ c' g' Hr Hr' Hs H Hu He) as Hu'; destruct c' as [| | | | |D G0' w0' Va' a' Ka' Vf' f']; try (destruct (proj1 He)).
  destruct He as [HQ HT]; pose proof (proj1 Hu) as Ht; pose proof (sg_A (w ∘ w0) a f w0' a' f' HT) as HA.
  assert (HT' : T (cSg D G0 (w ∘ w0) a f) (cSg D G0' w0' a' f') (Rh w (inst r u)) (res (cSg G G0 w0 a f) w g) (inst r' (ren_term x u)) g').
  { refine (e_trans _ _ _ _ HQ (q_r _ _ _ HQ) HT (EQ_T _ _ _ _ _ _ _ _ (conj HQ HT) _)); rewrite inst_x; exact (proj2 Hu D w (fun n => r' (x n)) H). }
  constructor; [exact (q_r _ _ _ HQ)|exact Hu'| |].
  + refine (IH1 _ w x r' _ _ _ Hr Hr' H _); exact (EQ_trans _ _ _ _ _ _ _ _ _ _ (sg_N1 _ _ _ Hs Ht D w) (conj ((pi_dom _ _ _ _ _ _ (sg_P HQ)) D hid) HA)).
  + intros k' q'; pose proof (e_l _ _ _ HQ HT) as Tl; pose proof (sg_k (w ∘ w0) a f (q_l _ _ _ HQ) Tl) as k1; pose proof (sg_q (w ∘ w0) a f (w ∘ w0) a f Tl (sg_A (w ∘ w0) a f (w ∘ w0) a f Tl)) as q1.
    pose proof (sg_k _ _ _ Hs Ht) as k0; pose proof (sg_q _ _ _ _ _ _ Ht (sg_A _ _ _ _ _ _ Ht)) as q0.
    refine (IH2 k0 q0 _ w x r' _ _ _ Hr Hr' H _); refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (sg_N2 _ _ _ Hs Ht k0 q0 D w k1 q1) _).
    exact (sg_B (w ∘ w0) a f w0' a' f' HQ HT HA (sg_A (w ∘ w0) a f w0' a' f' HT') k1 q1 k' q').
Qed.

Lemma LR_Q so G r A V (c : bcode G V) V' (c' : bcode G V') : okenv r -> LR so G r A V c -> Q c c' -> LR so G r A V' c'.
Proof.
intros Hr H Hc; rewrite <- (rinstId'_term A); refine (proj1 renaming _ _ _ _ _ _ H _ hid id _ _ _ Hr Hr (sim_REN _ _ _ Hr Hr) _).
exact (q_trans _ _ _ _ (Q_hid _ _ _ (q_l _ _ _ Hc)) Hc).
Qed.
(** reducibility only depends on the environment up to relatedness *)
Theorem LR_sim so G (r r' : env G) A V (c : bcode G V) : sim r r' -> LR so G r A V c -> LR so G r' A V c.
Proof.
intros H HA; pose proof (sim_r _ _ _ (sim_sym _ _ _ H)) as Hr; rewrite <- (rinstId'_term A).
exact (proj1 renaming _ _ _ _ _ _ HA _ hid id _ _ _ Hr (sim_r _ _ _ H) (sim_REN _ _ _ Hr H) (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ HA))).
Qed.
Lemma VAL_sim G (r r' : env G) t V (c : bcode G V) v V' (c' : bcode G V') v' : sim r r' -> EQ (inst r t) c v c' v' -> VAL G r t V c v -> VAL G r' t V' c' v'.
Proof.
intros H He Ht; pose proof (sim_r _ _ _ (sim_sym _ _ _ H)) as Hr; rewrite <- (rinstId'_term t).
exact (proj2 (proj2 renaming) _ _ _ _ _ _ Ht _ hid id _ _ _ _ Hr (sim_r _ _ _ H) (sim_REN _ _ _ Hr H) (EQ_hidl _ _ _ _ _ _ _ _ He)).
Qed.

(** * Inversions *)
Lemma NE_inv G r t V (c : bcode G V) v : NE G r t V c v -> match t with
| tRel n => EQ (et (r n)) (ec (r n)) (ev (r n)) c v
| tApp n u => exists G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g v0 (k : Ka G w0 (inst r u) v0 (inst r u) v0),
    Sq (cPi G G0 w0 a f) (cPi G G0 w0 a f) /\ NE G r n _ (cPi G G0 w0 a f) g /\ VAL G r u _ (rc w0 a) v0 /\ STB r u (rc w0 a) v0 /\
    EQ (inst r (tApp n u)) (f G w0 (inst r u) v0 k) (g G hid (inst r u) v0 k) c v
| tNatElim P a b n => exists s' V0 (c0 : bcode G V0), NRS r n vN /\ LR s' G r P[n..] V0 c0 /\ EQ (inst r (tNatElim P a b n)) c0 (dv0 c0) c v
| tEmptyElim P e => exists s' V0 (c0 : bcode G V0), ERS r e /\ LR s' G r P[e..] V0 c0 /\ EQ (inst r (tEmptyElim P e)) c0 (dv0 c0) c v
| tAccElim A R P F b p => exists s' V0 (c0 : bcode G V0), ERS r p /\ LR s' G r P[p .: b..] V0 c0 /\ EQ (inst r (tAccElim A R P F b p)) c0 (dv0 c0) c v
| tIdElim A x P hr y e => exists s' V0 (c0 : bcode G V0), ERS r e /\ LR s' G r P[e .: y..] V0 c0 /\ EQ (inst r (tIdElim A x P hr y e)) c0 (dv0 c0) c v
| tFst n => exists G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g, NE G r n _ (cSg G G0 w0 a f) g /\ EQ (inst r (tFst n)) (rc w0 a) (g1 g G hid) c v
| tSnd n => exists G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g (k : Ka G w0 (inst r (tFst n)) (g1 g G hid) (inst r (tFst n)) (g1 g G hid)) (q : gR g G hid (inst r (tFst n))),
    NE G r n _ (cSg G G0 w0 a f) g /\ EQ (inst r (tSnd n)) (f G w0 (inst r (tFst n)) (g1 g G hid) k) (g2 g G hid (inst r (tFst n)) k q) c v
| _ => False end.
Proof. destruct 1; [assumption|exists G0, w0, Va, a, Ka, Vf, f, g, v, k; auto|exists s', V0, c0; auto|exists s', V0, c0; auto|exists s', V0, c0; auto|exists s', V0, c0; auto|exists G0, w0, Va, a, Ka, Vf, f, g; auto|exists G0, w0, Va, a, Ka, Vf, f, g, k, q; auto]. Qed.
Definition VALi {G} (r : env G) t {V} (c : bcode G V) : V G hid -> Prop := match c in code _ G V return env G -> term -> V G hid -> Prop with
| cS _ _ _ => fun _ _ _ => True
| cN _ _ => fun _ _ _ => True
| cT _ G so => fun r t C => LR so G r t _ (cS U_leaf G C)
| cL _ G l => fun r t S => LR set G r t _ (El (Uc S))
| cP _ G G0 w0 Va a Ka Vf f => fun r t g => forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v b v), okE (Ent b (rc (w ∘ w0) a) v) ->
   VAL D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) (tApp (shf t) (tRel 0)) _ (f D (w ∘ w0) b v k) (g D w b v k)
| cG _ G G0 w0 Va a Ka Vf f => fun r t g => VAL G r (tFst t) _ (rc w0 a) (g1 g G hid) /\
   forall (k : Ka G w0 (inst r (tFst t)) (g1 g G hid) (inst r (tFst t)) (g1 g G hid)) (q : gR g G hid (inst r (tFst t))), VAL G r (tSnd t) _ (f G w0 (inst r (tFst t)) (g1 g G hid) k) (g2 g G hid (inst r (tFst t)) k q) end r t.
Lemma VAL_inv G r t V (c : bcode G V) v : VAL G r t V c v -> VALi r t c v.
Proof. destruct 1; try exact I; try assumption; now split. Qed.
Lemma NE_nored G r t V (c : bcode G V) v : NE G r t V c v -> forall o t', red r t o t' -> False.
Proof.
induction 1 as [| |s G r P a b n V0 c0 V c v Hn| |s' G r A R P F b p V0 c0 V c v Hn|s' G r A x P hr y e V0 c0 V c v Hn| |]; intros o t' Hred; inversion Hred; subst; eauto.
- match goal with H : NE _ _ (tLambda _ _) _ _ _ |- _ => exact (NE_inv _ _ _ _ _ _ H) end.
- match goal with K : NRS _ _ vZ |- _ => discriminate (NRS_uniq _ _ _ _ _ Hn K) end.
- match goal with K : NRS _ _ (vS _) |- _ => discriminate (NRS_uniq _ _ _ _ _ Hn K) end.
- match goal with K : IRS _ _ _ _ |- _ => exact (toI_ne _ _ _ (proj1 (proj1 Hn)) (proj1 (proj2 (proj2 K)))) end.
- match goal with K : RFS _ _ |- _ => exact (isR_ne _ _ (proj1 (proj1 Hn)) (proj1 K)) end.
- match goal with H : NE _ _ (tPair _ _ _ _) _ _ _ |- _ => exact (NE_inv _ _ _ _ _ _ H) end.
- match goal with H : NE _ _ (tPair _ _ _ _) _ _ _ |- _ => exact (NE_inv _ _ _ _ _ _ H) end.
Qed.
(* the sort does not matter, except for universes: a proposition is also a type *)
Lemma LR_inv so G r A V (c : bcode G V) : LR so G r A V c -> (exists o A', red r A o A' /\ LR so G (ext o r) A' V c) \/
  match A with
  | tSort prop => so = set /\ Q (cT U_leaf G prop) c
  | tSort set => so = set /\ Q (cL U_leaf G tt) c
  | tNat => so = set /\ Q (cN U_leaf G) c
  | tEmpty s => Q (cE G) c
  | tProd F B => exists s G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)),
      LR s G r F _ (rc w0 a) /\
      (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR so D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) /\
      Sq (cPi G G0 w0 a f) (cPi G G0 w0 a f) /\ Q (cPi G G0 w0 a f) c
  | tSig F B => so = set /\ exists sA sB G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)),
      LR sA G r F _ (rc w0 a) /\
      (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR sB D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) /\
      wf (cSg G G0 w0 a f) /\ Q (cSg G G0 w0 a f) c
  | tAcc A R b => exists sA V0 (a : bcode G V0) vR v, LR sA G r A _ a /\ VAL G r R _ (cRB a) vR /\ STB r R (cRB a) vR /\
      VAL G r b _ a v /\ STB r b a v /\ Q (cAcc a vR (inst r b) v) c
  | tId A x y => exists sA V0 (a : bcode G V0) v v', LR sA G r A _ a /\ VAL G r x _ a v /\ STB r x a v /\ VAL G r y _ a v' /\ STB r y a v' /\
      Q (cId a (inst r x) v (inst r y) v') c
  | _ => (exists s C, NE G r A _ (cT U_leaf G s) C /\ Q (cS U_leaf G C) c) \/ (so = set /\ exists l S, NE G r A _ (cL U_leaf G l) S /\ Q (El (Uc S)) c) end.
Proof.
induction 1 as [so G r A o A' V c H H' _|G r V c H|G r V c H|G r V c H|s G r V c H|s' s0 G r F B G0 w0 Va a Ka Vf f V c HF _ HB _ Hs He|sA sB G r A B G0 w0 Va a Ka Vf f V c HF _ HB _ Hs He|sA G r A R b V a vR v V' c HA _ H1 H2 H3 H4 H|sA G r A x y V a v v' V' c HA _ H1 H2 H3 H4 H|so G r A C V c HN H|G r A V c _ IH|G r A l S V c HN H];
  [left; now exists o, A'|try (right; auto; fail)..].
- right; exists s0, G0, w0, Va, a, Ka, Vf, f; split; [exact HF|split; [exact HB|split; [exact Hs|]]].
  destruct s'; [exact He|refine (q_trans _ _ _ _ (pl_sqr _ _ _ (S_Q _ _ _ _ _ _ Hs) _) He)].
  intros X u b v k; exact (prop_pl _ _ _ _ _ (HB X u b v k (proj1 (pi_K _ _ _ Hs X u b v) k))).
- right; split; [reflexivity|exists sA, sB, G0, w0, Va, a, Ka, Vf, f; auto].
- right; exists sA, V, a, vR, v; auto 10.
- right; exists sA, V, a, v, v'; auto 10.
- right; pose proof (NE_inv _ _ _ _ _ _ HN) as K; destruct A; try (now destruct K); left; exists so, C; auto.
- destruct IH as [(o&A'&H1&H2)|IH]; [left; exists o, A'; split; [exact H1|now apply lrCum]|right].
  destruct A; try match goal with s : sort |- _ => destruct s end; try (destruct IH as [IH|[IH _]]; [now left|discriminate IH]); try (destruct IH as [IH _]; discriminate IH); try exact IH.
  destruct IH as (s&G0&w0&Va&a&Ka&Vf&f&HF&HB&Hs&He); exists s, G0, w0, Va, a, Ka, Vf, f; split; [exact HF|split; [intros D w b v k Hb; apply lrCum; exact (HB D w b v k Hb)|exact (conj Hs He)]].
- right; pose proof (NE_inv _ _ _ _ _ _ HN) as K; destruct A; try (now destruct K); right; split; auto; exists l, S; auto.
Qed.
Lemma LR_ne_inv so G r A V0 (c0 : bcode G V0) v0 V (c : bcode G V) : NE G r A V0 c0 v0 -> LR so G r A V c ->
  (exists s C, NE G r A _ (cT U_leaf G s) C /\ Q (cS U_leaf G C) c) \/ (so = set /\ exists l S, NE G r A _ (cL U_leaf G l) S /\ Q (El (Uc S)) c).
Proof.
intros HN H; destruct (LR_inv _ _ _ _ _ _ H) as [(o&A'&K&_)|K]; [destruct (NE_nored _ _ _ _ _ _ HN _ _ K)|].
pose proof (NE_inv _ _ _ _ _ _ HN) as K'; destruct A; try (now destruct K'); exact K.
Qed.

(** * Escape: reducible types normalize, and related environments give convertible types *)
Theorem LR_escape so G r A V (c : bcode G V) : LR so G r A V c -> okenv r -> CVS r A.
Proof.
induction 1 as [so G r A o A' V c Hred _ IH|G r V c _|G r V c _|G r V c _|s G r V c _|s' s0 G r F B G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs _|sA sB G r F B G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs _|sA G r A R b V a vR v V' c HA IHA _ HR _ Hb _|sA G r A x y V a v v' V' c HA IHA _ Hx _ Hy _|so G r A C V c HN _|G r A V c _ IH|G r A l S V c HN _]; intros Hr; [| | | | | | | | | |exact (IH Hr)|].
- pose proof (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) as Hr2; intros D w r' H; pose proof (IH Hr2) as IH2.
  destruct (red_ren _ _ w id r r' _ _ _ Hr (sim_r _ _ _ H) H Hred) as (o'&Ho&Hred'); rewrite !rinstId'_term in Hred'.
  pose proof (REN_ext _ _ w id r r' o o' H Ho) as H2.
  destruct (red_inst _ _ _ _ _ Hred) as [R1], (red_inst _ _ _ _ _ Hred') as [R2].
  assert (E0 : inst (ext o' r') (ren_term (shr o id) A') = inst (ext o' r') A') by (destruct o; cbn [shr]; [|now rewrite rinstId'_term]; rewrite inst_x; unfold inst; apply ext_term; now intros [|]).
  refine (Pred.cv_exp _ _ _ _ (Rh_red _ _ w _ _ R1) R2 _); rewrite <- ?E0, ?inst_x.
  exact (IH2 D w (fun n => ext o' r' (shr o id n)) H2).
- intros D w r' _; apply Pred.cv_dnf; constructor.
- intros D w r' _; apply Pred.cv_dnf; constructor.
- intros D w r' _; apply Pred.cv_dnf; constructor.
- intros D w r' _; apply Pred.cv_dnf; constructor.
- intros D w r' H; destruct (IHF Hr D w r' H) as [Q1].
  set (u := of_wk (Pred.nxt D)); pose proof ((pi_dom _ _ _ _ _ _ Hs) _ (u ∘ w)) as Ha.
  assert (Hv : okE (Ent (tRel 0) (rc (u ∘ w ∘ w0) a) (dv0 (rc (u ∘ w ∘ w0) a)))) by (split; [exact Ha|exact (neutral _ _ _ Ha (Pred.N0_var 0))]).
  set (e := Ent (tRel 0) (rc (u ∘ w ∘ w0) a) (dv0 (rc (u ∘ w ∘ w0) a))) in Hv.
  assert (Ho : okenv (cons e (rste (u ∘ w) r))) by (apply sim_cons; [exact Hv|now apply sim_rst]).
  pose proof (IHB _ (u ∘ w) _ _ (proj2 (pi_K _ _ _ Hs _ (u ∘ w) _ _) Hv) Hv Ho _ hid (cons e (rste u r'))) as K.
  assert (K' : cv (inst (cons e (rste (u ∘ w) r)) B) (inst (cons e (rste u r')) B)).
  { refine (eq_ind _ (fun t => cv t _) (K _) _ (Rh_id _ _)); intros [|n].
    - exact (rstE_id _ _ (Ho 0)).
    - eapply eqE_trans; [exact (rstE_id _ _ (Ho (S n)))|]; eapply eqE_trans; [apply eqE_sym, rstE_comp, Hr|apply eqE_rst, H]. }
  destruct K' as [Q2]; constructor.
  assert (U1 : Rh w (inst r (tProd F B)) = tProd (Rh w (inst r F)) (inst (cons e (rste (u ∘ w) r)) B)).
  { rewrite <- !inst_rst; unfold inst; cbn; f_equal; apply ext_term; intros [|n]; [reflexivity|]; symmetry; unfold sub; cbn [cons rste rstE et].
    now rewrite <- Rh_comp, (Rh_nxt D). }
  assert (U2 : inst r' (tProd F B) = tProd (inst r' F) (inst (cons e (rste u r')) B)).
  { unfold inst; cbn; f_equal; apply ext_term; intros [|n]; [reflexivity|]; symmetry; exact (Rh_nxt D _). }
  rewrite U1, U2; now apply eqNf_tProd.
- intros D w r' H; destruct (IHF Hr D w r' H) as [Q1].
  set (u := of_wk (Pred.nxt D)); pose proof ((pi_dom _ _ _ _ _ _ (sg_P Hs)) _ (u ∘ w)) as Ha.
  assert (Hv : okE (Ent (tRel 0) (rc (u ∘ w ∘ w0) a) (dv0 (rc (u ∘ w ∘ w0) a)))) by (split; [exact Ha|exact (neutral _ _ _ Ha (Pred.N0_var 0))]).
  set (e := Ent (tRel 0) (rc (u ∘ w ∘ w0) a) (dv0 (rc (u ∘ w ∘ w0) a))) in Hv.
  assert (Ho : okenv (cons e (rste (u ∘ w) r))) by (apply sim_cons; [exact Hv|now apply sim_rst]).
  pose proof (IHB _ (u ∘ w) _ _ (proj2 (pi_K _ _ _ (sg_P Hs) _ (u ∘ w) _ _) Hv) Hv Ho _ hid (cons e (rste u r'))) as K.
  assert (K' : cv (inst (cons e (rste (u ∘ w) r)) B) (inst (cons e (rste u r')) B)).
  { refine (eq_ind _ (fun t => cv t _) (K _) _ (Rh_id _ _)); intros [|n].
    - exact (rstE_id _ _ (Ho 0)).
    - eapply eqE_trans; [exact (rstE_id _ _ (Ho (S n)))|]; eapply eqE_trans; [apply eqE_sym, rstE_comp, Hr|apply eqE_rst, H]. }
  destruct K' as [Q2]; constructor.
  assert (U1 : Rh w (inst r (tSig F B)) = tSig (Rh w (inst r F)) (inst (cons e (rste (u ∘ w) r)) B)).
  { rewrite <- !inst_rst; unfold inst; cbn; f_equal; apply ext_term; intros [|n]; [reflexivity|]; symmetry; unfold sub; cbn [cons rste rstE et].
    now rewrite <- Rh_comp, (Rh_nxt D). }
  assert (U2 : inst r' (tSig F B) = tSig (inst r' F) (inst (cons e (rste u r')) B)).
  { unfold inst; cbn; f_equal; apply ext_term; intros [|n]; [reflexivity|]; symmetry; exact (Rh_nxt D _). }
  rewrite U1, U2; now apply eqNf_tSig.
- intros D w r' H; pose proof (LR_wf _ _ _ _ _ _ HA) as Ha; destruct (IHA Hr D w r' H) as [Q1].
  destruct (escape _ _ _ (Q_rst _ _ _ _ _ _ w (cRB_Eq _ _ a _ _ a G hid hid Ha)) (proj2 HR D w r' H)) as [Q2], (escape _ _ _ (Q_rst _ _ _ _ _ _ w Ha) (proj2 Hb D w r' H)) as [Q3].
  constructor; exact (eqNf_tAcc _ _ _ _ _ _ Q1 Q2 Q3).
- intros D w r' H; pose proof (LR_wf _ _ _ _ _ _ HA) as Ha; destruct (IHA Hr D w r' H) as [Q1].
  destruct (escape _ _ _ (Q_rst _ _ _ _ _ _ w Ha) (proj2 Hx D w r' H)) as [Q2], (escape _ _ _ (Q_rst _ _ _ _ _ _ w Ha) (proj2 Hy D w r' H)) as [Q3].
  constructor; exact (eqNf_tId _ _ _ _ _ _ Q1 Q2 Q3).
- intros D w r' H; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [_ [_ K]]; exact (proj1 (K D w r' H)).
- intros D w r' H; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [_ [_ K]]; exact (proj1 (K D w r' H)).
Qed.
