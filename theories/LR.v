(* The logical relation over dependent codes: transport and irrelevance. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes.
Import Pred (cv, cv_sym, cv_trans).
Set Universe Polymorphism.
Set Primitive Projections.

(** * Codes over a context, at the identity *)
Notation Q c c' := (Eq (rl U_leaf c _ _ c') _ hid hid).
Notation T c c' := (E (rl U_leaf c _ _ c') _ hid hid).
Infix "≃" := (fun c c' => Q c c') (at level 70, only parsing).
Notation wf c := (Q c c).
(* predicates on the arguments of a product; they are validity, see [Kok] *)
Notation KT Va := (forall D (w : D ⊑ _), term -> Va D w -> Prop).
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
Lemma El_rc G V (c : scode G V) D (w : D ⊑ G) : El (rc w c) = rc w (El c). Proof. destruct c as [| | |? []|]; reflexivity. Qed.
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

(** * Reduction of closures; the predecessor comes with its value *)
Notation shf := (ren_term shift).
Notation NRS r n v := (STB r n (cN U_leaf _) v).
Definition numE {G} (p : term × num) : ent G := Ent (fst p) (cN U_leaf G) (snd p).
Definition ext {G} (o : option (term × num)) (r : env G) : env G := match o with None => r | Some p => cons (numE p) r end.
Definition oko (o : option (term × num)) := match o with None => True | Some p => nrel (snd p) (fst p) (fst p) end.
Definition sh (o : option (term × num)) (t : term) := match o with None => t | Some _ => shf t end.
Definition stp s P a b := tApp (tApp (shf b) (tRel 0) set) (tNatElim s (ren_term (upRen_term_term shift) P) (shf a) (shf b) (tRel 0)) s.
Inductive red {G} (r : env G) : term -> option (term × num) -> term -> Prop :=
| rBeta A s t a : red r (tApp (tLambda A s t) a s) None (t[a..])
| rApp f o f' u s : red r f o f' -> red r (tApp f u s) o (tApp f' (sh o u) s)
| rZ s P a b n : NRS r n vZ -> red r (tNatElim s P a b n) None a
| rS s P a b n m v : NRS r n (vS v) -> inhabited ([inst r n ⤳* tSucc m]) -> red r (tNatElim s P a b n) (Some (m, v)) (stp s P a b).
Lemma NRS_uniq G (r : env G) n v v' : NRS r n v -> NRS r n v' -> v = v'.
Proof. intros [[_ H] _] [[_ H'] _]; exact (nrel_uniq _ _ _ _ _ H H'). Qed.
Lemma red_det G (r : env G) A o A' : red r A o A' -> forall o' A'', red r A o' A'' -> o = o' /\ A' = A''.
Proof.
induction 1; intros o' A'' H'; inversion H'; subst; try (split; reflexivity).
all: try match goal with H : red _ (tLambda _ _ _) _ _ |- _ => solve [inversion H] end.
1: match goal with K : red _ f _ _ |- _ => destruct (IHred _ _ K); now subst end.
all: match goal with K : NRS _ ?n ?a, K' : NRS _ ?n ?b |- _ => assert_fails (constr_eq a b); pose proof (NRS_uniq _ _ _ _ _ K K') as e; try discriminate e; injection e; intros; subst end.
match goal with K : inhabited ([inst _ _ ⤳* ?a]), K' : inhabited ([inst _ _ ⤳* ?b]) |- _ => assert_fails (constr_eq a b); destruct K as [K], K' as [K'];
  pose proof (Pred.wh_det _ _ _ K K' ltac:(constructor) ltac:(constructor)) as e'; injection e'; intros; subst; now split end.
Qed.
Lemma nrel_S v t t' m m' : nrel (vS v) t t' -> [t ⤳* tSucc m] -> [t' ⤳* tSucc m'] -> nrel v m m'.
Proof.
intros (n&n'&[H]&[H']&K) L L'; pose proof (Pred.wh_det _ _ _ H L ltac:(constructor) ltac:(constructor)) as e; pose proof (Pred.wh_det _ _ _ H' L' ltac:(constructor) ltac:(constructor)) as e'.
injection e; injection e'; intros; now subst.
Qed.
Lemma red_ok G (r : env G) A o A' : red r A o A' -> oko o.
Proof. induction 1 as [| | |s P a b n m v [[_ H] _] [K]]; cbn; auto; exact (nrel_S _ _ _ _ _ H K K). Qed.
Lemma sim_ext G o (r : env G) : oko o -> okenv r -> okenv (ext o r).
Proof. intros Ho H; destruct o; [apply sim_cons; [exact (conj I (conj eq_refl Ho))|exact H]|exact H]. Qed.
Definition shr (o : option (term × num)) x := match o with None => x | Some _ => upRen_term_term x end.
Inductive orel {D G} (w : D ⊑ G) : option (term × num) -> option (term × num) -> Prop :=
| oN : orel w None None | oS m m' v : nrel v (Rh w m) m' -> orel w (Some (m, v)) (Some (m', v)).
Lemma REN_cons D G (w : D ⊑ G) x r r' e e' : REN w x r r' -> eqE (rstE w e) e' -> REN w (upRen_term_term x) (cons e r) (cons e' r').
Proof. intros H He [|n]; [exact He|exact (H n)]. Qed.
Lemma REN_ext D G (w : D ⊑ G) x r r' o o' : REN w x r r' -> orel w o o' -> REN w (shr o x) (ext o r) (ext o' r').
Proof. intros H [|m m' v Hm]; [exact H|]; apply REN_cons; [exact H|exact (conj I (conj eq_refl Hm))]. Qed.
Lemma STB_rel D G (w : D ⊑ G) x r r' t v : REN w x r r' -> NRS r t v -> nrel v (Rh w (inst r t)) (inst r' (ren_term x t)).
Proof. intros H [_ Ht]; rewrite inst_x; exact (proj2 (Ht D w (fun n => r' (x n)) H)). Qed.
Lemma NRS_ren D G (w : D ⊑ G) x r r' t v : okenv r -> okenv r' -> REN w x r r' -> NRS r t v -> NRS r' (ren_term x t) v.
Proof.
intros Hr Hr' H Ht; apply (STB_ren _ _ w x r r' t _ (cN U_leaf G) v _ (cN U_leaf D) v Hr Hr' I H Ht).
exact (conj I (conj eq_refl (nrel_mono _ _ _ w _ _ (proj2 (proj1 Ht))))).
Qed.
Lemma red_ren D G (w : D ⊑ G) x r r' A o A' : okenv r -> okenv r' -> REN w x r r' -> red r A o A' ->
  exists o', orel w o o' /\ red r' (ren_term x A) o' (ren_term (shr o x) A').
Proof.
intros Hr Hr' H; induction 1 as [A s t a|f o f' u s Hf (o'&IH1&IH2)|s P a b n Hn|s P a b n m v Hn K].
- exists None; split; [constructor|]; cbn [shr].
  replace (ren_term x t[a..]) with ((ren_term (upRen_term_term x) t)[(ren_term x a)..]) by now asimpl.
  constructor.
- exists o'; split; [exact IH1|].
  replace (ren_term (shr o x) (tApp f' (sh o u) s)) with (tApp (ren_term (shr o x) f') (sh o' (ren_term x u)) s); [now constructor|].
  destruct IH1; cbn; now rewrite ?Pred.shf_ren.
- exists None; split; [constructor|]; constructor; now apply (NRS_ren _ _ w x r).
- pose proof (STB_rel _ _ w x r r' n _ H Hn) as Hv; destruct K as [K]; pose proof Hv as (_&m'&_&[K']&_).
  exists (Some (m', v)); split; [constructor; exact (nrel_S _ _ _ _ _ Hv (Rh_red _ _ w _ (tSucc m) K) K')|]; cbn [shr].
  replace (ren_term (upRen_term_term x) (stp s P a b)) with (stp s (ren_term (upRen_term_term x) P) (ren_term x a) (ren_term x b)).
  + constructor; [now apply (NRS_ren _ _ w x r)|now constructor].
  + unfold stp; cbn; now rewrite !Pred.shf_ren, Pred.shf_up_ren.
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

(** * The logical relation, indexed by the sort of the type *)
(* the code of the empty type, at both sorts: the relation of neutral terms, without values *)
Notation cE G := (cS U_leaf G (@N0 G)).
Notation ERS r e := (STB r e (cE _) tt).
Lemma wfE G : wf (cE G). Proof. split; [apply N0_cand|split; [apply N0_cand|split; auto]]. Qed.
Notation cPi G G0 w0 so a f := (cP U_leaf G G0 w0 so _ a _ _ f).
Definition CVS {G} (r : env G) t := forall D (w : D ⊑ G) r', sim (rste w r) r' -> cv (Rh w (inst r t)) (inst r' t).
Notation dv0 c := (dv U_leaf c _ hid).
Inductive LR : sort -> forall G, env G -> term -> forall V, bcode G V -> Prop :=
| lrRed so G r A o A' V (c : bcode G V) : red r A o A' -> LR so G (ext o r) A' V c -> LR so G r A V c
| lrProp G r V (c : bcode G V) : Q (cT U_leaf G prop) c -> LR set G r (tSort prop) V c
| lrU G r V (c : bcode G V) : Q (cL U_leaf G tt) c -> LR set G r (tSort set) V c
| lrNat G r V (c : bcode G V) : Q (cN U_leaf G) c -> LR set G r tNat V c
| lrEmp s G r V (c : bcode G V) : Q (cE G) c -> LR s G r (tEmpty s) V c
| lrPi s' G r F so B G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) V (c : bcode G V) :
    LR so G r F _ (rc w0 a) ->
    (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR s' D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) ->
    wf (cPi G G0 w0 so a f) -> Q (pc s' (cPi G G0 w0 so a f)) c -> LR s' G r (tProd F so B) V c
| lrNeP so G r A C V (c : bcode G V) : NE G r A _ (cT U_leaf G so) C -> Q (cS U_leaf G C) c -> LR so G r A V c
| lrNeU G r A l S V (c : bcode G V) : NE G r A _ (cL U_leaf G l) S -> Q (El (Uc S)) c -> LR set G r A V c
with NE : forall G, env G -> term -> forall V, bcode G V -> V G hid -> Prop :=
| neVar G r n V (c : bcode G V) v : EQ (et (r n)) (ec (r n)) (ev (r n)) c v -> NE G r (tRel n) V c v
| neApp G r n u so G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) g v (k : Ka G w0 (inst r u) v) V (c : bcode G V) v' :
    NE G r n _ (cPi G G0 w0 so a f) g -> VAL G r u _ (rc w0 a) v -> STB r u (rc w0 a) v ->
    EQ (inst r (tApp n u so)) (f G w0 (inst r u) v k) (g G hid (inst r u) v k) c v' -> NE G r (tApp n u so) V c v'
| neStk s G r P a b n V0 (c0 : bcode G V0) V (c : bcode G V) v : NRS r n vN -> LR s G r P[n..] V0 c0 -> CVS r (tNatElim s P a b n) ->
    EQ (inst r (tNatElim s P a b n)) c0 (dv0 c0) c v -> NE G r (tNatElim s P a b n) V c v
(* the sort [s'] of the motive is not determined by the term: see [irr_sort] *)
| neEmp s' s G r P e V0 (c0 : bcode G V0) V (c : bcode G V) v : ERS r e -> LR s' G r P[e..] V0 c0 -> CVS r (tEmptyElim s P e) ->
    EQ (inst r (tEmptyElim s P e)) c0 (dv0 c0) c v -> NE G r (tEmptyElim s P e) V c v
with VAL : forall G, env G -> term -> forall V, bcode G V -> V G hid -> Prop :=
| vlS G r u P v : VAL G r u _ (cS U_leaf G P) v
| vlN G r u v : VAL G r u _ (cN U_leaf G) v
| vlT G r u so C : LR so G r u _ (cS U_leaf G C) -> VAL G r u _ (cT U_leaf G so) C
| vlU G r u l S : LR set G r u _ (El (Uc S)) -> VAL G r u _ (cL U_leaf G l) S
| vlA G r u G0 (w0 : G ⊑ G0) so Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) g :
    (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) ->
       VAL D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) (tApp (shf u) (tRel 0) so) _ (f D (w ∘ w0) b v k) (g D w b v k)) ->
    VAL G r u _ (cPi G G0 w0 so a f) g.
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
Lemma K_hid {G0 Va} (a : bcode G0 Va) (Ka : KT Va) X (w : X ⊑ G0) b v : Ka X w b v -> Ka X (hid ∘ w) (Rh (@hid X) b) (rv U_leaf a X w X hid v).
Proof.
intros k; rewrite Rh_id; refine (eq_ind _ (fun z : Va X w => Ka X w b z) k _ _); destruct a; try reflexivity; symmetry; apply (Lr_id U_leaf).
Qed.
Section Pi.
Context {G G0 : context} (w0 : G ⊑ G0) (so : sort) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)).
Context {G0' : context} (w0' : G ⊑ G0') (so' : sort) {Va'} (a' : bcode G0' Va') {Ka' : KT Va'} {Vf' : forall D (w : D ⊑ G0') (b : term) (v : Va' D w) (k : Ka' D w b v) X, X ⊑ D -> Type}
  (f' : forall D (w : D ⊑ G0') b (v : Va' D w) (k : Ka' D w b v), bcode D (Vf' D w b v k)).
Notation P := (cPi G G0 w0 so a f). Notation P' := (cPi G G0' w0' so' a' f').
Lemma pi_dom : Q P P' -> so = so' /\ forall X (u : X ⊑ G), Q (rc (u ∘ w0) a) (rc (u ∘ w0') a').
Proof. intros (e&H&_); split; [exact e|]; intros X u; apply (Q_i a a'); exact (Eq_rst _ _ _ _ _ _ _ _ _ u H). Qed.
Lemma pi_Q X (u : X ⊑ G) b v b' v' : Q P P' -> T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k', Q (f X (u ∘ w0) b v k) (f' X (u ∘ w0') b' v' k').
Proof. intros (_&_&_&H) Hb k k'; apply (T_e a a') in Hb; exact (proj1 (H X u _ _ _ _ Hb X hid k (K_hid a Ka _ _ _ _ k) k' (K_hid a' Ka' _ _ _ _ k'))). Qed.
Lemma pi_T t g t' g' X (u : X ⊑ G) b v b' v' : T P P' t g t' g' -> T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k',
  T (f X (u ∘ w0) b v k) (f' X (u ∘ w0') b' v' k') (tApp (Rh u t) b so) (g X u b v k) (tApp (Rh u t') b' so') (g' X u b' v' k').
Proof.
intros H Hb k k'; apply (T_e a a') in Hb; destruct (H X u _ _ _ _ Hb X hid k (K_hid a Ka _ _ _ _ k) k' (K_hid a' Ka' _ _ _ _ k')) as (K&_); apply E_hid in K; exact K.
Qed.
Lemma app_Q b v b' v' : Q P P' -> T (rc w0 a) (rc w0' a') b v b' v' -> forall k k', Q (f G w0 b v k) (f' G w0' b' v' k').
Proof. exact (pi_Q G hid b v b' v'). Qed.
Lemma app_T t g t' g' b v b' v' : T P P' t g t' g' -> T (rc w0 a) (rc w0' a') b v b' v' -> forall k k',
  T (f G w0 b v k) (f' G w0' b' v' k') (tApp t b so) (g G hid b v k) (tApp t' b' so') (g' G hid b' v' k').
Proof. intros H Hb k k'; pose proof (pi_T _ _ _ _ G hid _ _ _ _ H Hb k k') as K; rewrite !Rh_id in K; exact K. Qed.
End Pi.

Section Pi2.
Context {G G0 : context} (w0 : G ⊑ G0) (so : sort) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)).
Notation P := (cPi G G0 w0 so a f).
(* the domain of the codomain is validity *)
Definition Kok := forall X (u : X ⊑ G) b v, Ka X (u ∘ w0) b v <-> okE (Ent b (rc (u ∘ w0) a) v).
Lemma pi_K : wf P -> Kok.
Proof.
intros (_&Ha&S&_) X u b v; pose proof (Kl U_leaf a Ka (laws U_leaf a) Ha S X u b v) as H; split; intros K.
- split; [exact (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ u Ha))|exact (T_i a a (proj1 H K))].
- exact (proj2 H (T_e a a (proj2 K))).
Qed.
Lemma Kok_E : Eq (rl U_leaf a _ _ a) G w0 w0 -> Kok -> forall X (u : X ⊑ G) b v, Ka X (u ∘ w0) b v <-> E (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0) b v b v.
Proof.
intros Ha H X u b v; split; intros K; [exact (T_e a a (proj2 (proj1 (H _ _ _ _) K)))|apply H].
split; [exact (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ u Ha))|exact (T_i a a K)].
Qed.
Definition fnat := forall X (u : X ⊑ G) b v, okE (Ent b (rc (u ∘ w0) a) v) -> forall Y (y : Y ⊑ X) k k1,
  Eq (rl U_leaf (f X (u ∘ w0) b v k) _ _ (f Y (y ∘ u ∘ w0) (Rh y b) (rv U_leaf a X (u ∘ w0) Y y v) k1)) Y y hid.
Lemma pi_fnat : wf P -> fnat.
Proof. intros (_&_&_&H) X u b v [_ Hb] Y y k k1; apply (T_e a a) in Hb; exact (proj1 (proj2 (H X u _ _ _ _ Hb Y y k k1 k k1))). Qed.
Lemma pi_gnat t g X (u : X ⊑ G) b v Y (y : Y ⊑ X) : T P P t g t g -> okE (Ent b (rc (u ∘ w0) a) v) -> forall k k1,
  E (rl U_leaf (f X (u ∘ w0) b v k) _ _ (f Y (y ∘ u ∘ w0) (Rh y b) (rv U_leaf a X (u ∘ w0) Y y v) k1)) Y y hid
    (Rh y (tApp (Rh u t) b so)) (rv U_leaf (f X (u ∘ w0) b v k) X hid Y y (g X u b v k)) (Rh y (tApp (Rh u t) b so)) (g Y (y ∘ u) (Rh y b) (rv U_leaf a X (u ∘ w0) Y y v) k1).
Proof. intros H [_ Hb] k k1; apply (T_e a a) in Hb; exact (proj1 (proj2 (H X u _ _ _ _ Hb Y y k k1 k k1))). Qed.
Lemma app_nat t g b v D (w : D ⊑ G) : wf P -> T P P t g t g -> okE (Ent b (rc w0 a) v) -> forall k k1,
  EQ (Rh w (tApp t b so)) (rc w (f G w0 b v k)) (res (f G w0 b v k) w (g G hid b v k))
    (f D (w ∘ w0) (Rh w b) (res (rc w0 a) w v) k1) (g D w (Rh w b) (res (rc w0 a) w v) k1).
Proof.
intros H K Hb k; pose proof (pi_fnat H G hid b v Hb D w k) as A; pose proof (pi_gnat t g G hid b v D w K Hb k) as B; rewrite Rh_id in B.
assert (R : forall x : Va D (w ∘ w0), x = rv U_leaf a G w0 D w v -> forall k1, EQ (Rh w (tApp t b so)) (rc w (f G w0 b v k)) (res (f G w0 b v k) w (g G hid b v k)) (f D (w ∘ w0) (Rh w b) x k1) (g D w (Rh w b) x k1)).
{ intros x -> k1; split; [exact (proj2 (Q_l_iff _ _ (f G w0 b v k) _ _ _ w) (A k1))|exact (proj2 (T_l_iff _ _ (f G w0 b v k) _ _ _ w _ _ _ _) (B k1))]. }
exact (R _ (rv_rc _ _ a _ w0 _ hid _ w v)).
Qed.
End Pi2.
Arguments Kok {G G0} w0 {Va} a Ka.

Lemma Kok_vK G G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) : Eq (rl U_leaf a _ _ a) G w0 w0 -> Kok w0 a (vK a).
Proof.
intros Ha X u b v; split; intros K; [split; [exact (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ u Ha))|exact (T_i a a K)]|exact (T_e a a (proj2 K))].
Qed.

Section Pi3.
Context {G G0 : context} (w0 : G ⊑ G0) (so : sort) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)).
Context {G0' : context} (w0' : G ⊑ G0') {Va'} (a' : bcode G0' Va') {Ka' : KT Va'} {Vf' : forall D (w : D ⊑ G0') (b : term) (v : Va' D w) (k : Ka' D w b v) X, X ⊑ D -> Type}
  (f' : forall D (w : D ⊑ G0') b (v : Va' D w) (k : Ka' D w b v), bcode D (Vf' D w b v k)).
Notation P := (cPi G G0 w0 so a f). Notation P' := (cPi G G0' w0' so a' f').
(* it is enough to compare codomains, and functions, at the identity *)
Lemma pi_Q_intro : Q (rc w0 a) (rc w0' a') -> Kok w0 a Ka -> Kok w0' a' Ka' -> fnat w0 a f -> fnat w0' a' f' ->
  (forall X (u : X ⊑ G) b v b' v', T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k', Q (f X (u ∘ w0) b v k) (f' X (u ∘ w0') b' v' k')) -> Q P P'.
Proof.
intros Ha Hk Hk' Hf Hf' H; apply (Q_e a a') in Ha; pose proof (q_l _ _ _ Ha) as Hal; pose proof (q_r _ _ _ Ha) as Har; split; [reflexivity|split; [exact Ha|split]].
{ exact (Ks_of U_leaf a (laws U_leaf a) Hal Ha (Kok_E _ _ Hal Hk) (Kok_E _ _ Har Hk')). }
intros X u b v b' v' Hb Y y k k1 k' k1'; cbv zeta.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u Ha) as Hu.
assert (O : okE (Ent b (rc (u ∘ w0) a) v)) by (split; [apply (Q_i a a); exact (q_l _ _ _ Hu)|apply (T_i a a); exact (e_l _ _ _ Hu Hb)]).
assert (O' : okE (Ent b' (rc (u ∘ w0') a') v')) by (split; [apply (Q_i a' a'); exact (q_r _ _ _ Hu)|apply (T_i a' a'); exact (e_r _ _ _ Hu Hb)]).
pose proof (Hf _ _ _ _ O Y y k k1) as N; pose proof (Hf' _ _ _ _ O' Y y k' k1') as N'; pose proof (T_i a a' (w := u ∘ w0) (w' := u ∘ w0') Hb) as Hb'.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y (H X u _ _ _ _ Hb' k k')) as M.
split; [exact M|split; [exact (q_trans _ _ _ _ M N')|split; [exact (q_trans _ _ _ _ (q_sym _ _ _ N) M)|exact (q_trans _ _ _ _ (q_sym _ _ _ N) (q_trans _ _ _ _ M N'))]]].
Qed.
Lemma pi_T_intro t g t' g' : Q P P' -> T P P t g t g -> T P' P' t' g' t' g' ->
  (forall X (u : X ⊑ G) b v b' v', T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k',
     T (f X (u ∘ w0) b v k) (f' X (u ∘ w0') b' v' k') (tApp (Rh u t) b so) (g X u b v k) (tApp (Rh u t') b' so) (g' X u b' v' k')) -> T P P' t g t' g'.
Proof.
intros HQ Hg Hg' H X u b v b' v' Hb Y y k k1 k' k1'; cbv zeta.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u (proj1 (proj2 HQ))) as Hu.
assert (O : okE (Ent b (rc (u ∘ w0) a) v)) by (split; [apply (Q_i a a); exact (q_l _ _ _ Hu)|apply (T_i a a); exact (e_l _ _ _ Hu Hb)]).
assert (O' : okE (Ent b' (rc (u ∘ w0') a') v')) by (split; [apply (Q_i a' a'); exact (q_r _ _ _ Hu)|apply (T_i a' a'); exact (e_r _ _ _ Hu Hb)]).
pose proof (pi_fnat _ _ _ _ (q_l _ _ _ HQ) _ _ _ _ O Y y k k1) as N; pose proof (pi_fnat _ _ _ _ (q_r _ _ _ HQ) _ _ _ _ O' Y y k' k1') as N'.
pose proof (pi_gnat _ _ _ _ _ _ _ _ _ _ _ y Hg O k k1) as K; pose proof (pi_gnat _ _ _ _ _ _ _ _ _ _ _ y Hg' O' k' k1') as K'; pose proof (T_i a a' (w := u ∘ w0) (w' := u ∘ w0') Hb) as Hb'.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y (pi_Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ Hb' k k')) as M.
pose proof (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ (pi_Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ Hb' k k') (H X u _ _ _ _ Hb' k k')) as L.
split; [exact L|split; [exact (e_trans _ _ _ _ M N' L K')|split; [exact (e_trans _ _ _ _ (q_sym _ _ _ N) M (e_sym _ _ _ N K) L)|]]].
exact (e_trans _ _ _ _ (q_sym _ _ _ N) (q_trans _ _ _ _ M N') (e_sym _ _ _ N K) (e_trans _ _ _ _ M N' L K')).
Qed.
End Pi3.

(** * Well-formedness, and stability of neutrals *)
Lemma STB_var G (r : env G) n : okenv r -> STB r (tRel n) (ec (r n)) (ev (r n)).
Proof.
intros Hr; split; [exact (proj2 (Hr n))|]; intros D w r' H; destruct (H n) as [K K'].
exact (mix2 _ _ K K').
Qed.
Lemma STB_app G (r : env G) n u so G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) g v :
  wf (cPi G G0 w0 so a f) -> STB r n (cPi G G0 w0 so a f) g -> STB r u (rc w0 a) v -> forall k, STB r (tApp n u so) (f G w0 (inst r u) v k) (g G hid (inst r u) v k).
Proof.
intros Hc [Hn1 Hn2] [Hu1 Hu2] k; split; [exact (app_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hn1 Hu1 k k)|]; intros D w r' Hr.
pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ Hc) G hid) as Ha; pose proof (Q_rst _ _ _ _ _ _ w Hc) as Hcw.
assert (Hb : T (rc (w ∘ w0) a) (rc (w ∘ w0) a) (Rh w (inst r u)) (res (rc w0 a) w v) (inst r' u) (res (rc w0 a) w v)).
{ pose proof (EQ_rcc _ _ a _ w0 _ w _ _ Ha Hu1) as He; exact (EQ_T _ _ _ _ _ _ _ _ He (Hu2 D w r' Hr)). }
pose proof (proj2 (pi_K (w ∘ w0) so a f Hcw D hid _ _) (conj (proj2 (pi_dom _ _ _ _ _ _ _ _ Hcw) D hid) (e_l _ _ _ (proj2 (pi_dom _ _ _ _ _ _ _ _ Hcw) D hid) Hb))) as k1.
pose proof (proj2 (pi_K (w ∘ w0) so a f Hcw D hid _ _) (conj (proj2 (pi_dom _ _ _ _ _ _ _ _ Hcw) D hid) (e_r _ _ _ (proj2 (pi_dom _ _ _ _ _ _ _ _ Hcw) D hid) Hb))) as k2.
pose proof (app_T (w ∘ w0) so a f (w ∘ w0) so a f _ _ _ _ _ _ _ _ (Hn2 D w r' Hr) Hb k1 k2) as K.
pose proof (app_Q (w ∘ w0) so a f (w ∘ w0) so a f _ _ _ _ Hcw Hb k1 k2) as KQ.
destruct (app_nat w0 so a f _ _ _ _ D w Hc Hn1 (conj Ha Hu1) k k1) as [M1 M2].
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
Lemma STB_stk G (r : env G) s P a b n V (c : bcode G V) : okenv r -> wf c -> NRS r n vN -> CVS r (tNatElim s P a b n) -> STB r (tNatElim s P a b n) c (dv0 c).
Proof.
intros Hr Hc [Hn1 Hn2] Hv; apply STB_neu; [exact Hc| |].
- exact (Pred.N0_elim _ _ _ _ _ _ _ _ _ (proj2 Hn1) (CVS_i _ _ _ Hr Hv)).
- intros D w r' H; exact (Pred.N0_elim _ _ _ _ _ _ _ _ _ (proj2 (Hn2 D w r' H)) (Hv D w r' H)).
Qed.
Lemma N0_empty s P n P' n' : Pred.N0r n n' -> cv (tEmptyElim s P n) (tEmptyElim s P' n') -> Pred.N0r (tEmptyElim s P n) (tEmptyElim s P' n').
Proof.
intros [m m' H H' K K' _] Hc; exists (tEmptyElim s P m) (tEmptyElim s P' m'); [now apply redalg_natEmpty|now apply redalg_natEmpty|now constructor|now constructor|].
exact (Pred.cv_red _ _ _ _ (redalg_natEmpty H) (redalg_natEmpty H') Hc).
Qed.
Lemma STB_emp G (r : env G) s P e V (c : bcode G V) : okenv r -> wf c -> ERS r e -> CVS r (tEmptyElim s P e) -> STB r (tEmptyElim s P e) c (dv0 c).
Proof.
intros Hr Hc [Hn1 Hn2] Hv; apply STB_neu; [exact Hc| |].
- exact (N0_empty _ _ _ _ _ (proj1 Hn1) (CVS_i _ _ _ Hr Hv)).
- intros D w r' H; exact (N0_empty _ _ _ _ _ (proj1 (Hn2 D w r' H)) (Hv D w r' H)).
Qed.
Lemma ERS_ren D G (w : D ⊑ G) x r r' e : okenv r -> okenv r' -> REN w x r r' -> ERS r e -> ERS r' (ren_term x e).
Proof.
intros Hr Hr' H He; exact (STB_ren _ _ w x r r' e _ (cE G) tt _ (cE D) tt Hr Hr' (wfE G) H He (EQ_rst _ _ (cE G) tt _ (cE G) tt D w (conj (wfE G) (proj1 He)))).
Qed.
Lemma LR_wf so G r A V (c : bcode G V) : LR so G r A V c -> wf c.
Proof. induction 1; try assumption; eapply q_r; eassumption. Qed.
Lemma NE_ok G r t V (c : bcode G V) v : NE G r t V c v -> okenv r -> wf c /\ STB r t c v.
Proof.
induction 1 as [G r n V c v H|G r n u so G0 w0 Va a Ka Vf f g v k V c v' _ IH _ Hu H|s G r P a b n V0 c0 V c v Hn HL Hc H|s' s G r P e V0 c0 V c v Hn HL Hc H]; intros Hr; (split; [exact (q_r _ _ _ (proj1 H))|]).
- exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_var _ _ _ Hr) H).
- destruct (IH Hr) as [H1 H2]; exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 Hu _) H).
- exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_stk _ _ _ _ _ _ _ _ _ Hr (LR_wf _ _ _ _ _ _ HL) Hn Hc) H).
- exact (STB_eq _ _ _ _ _ _ _ _ _ (STB_emp _ _ _ _ _ _ _ Hr (LR_wf _ _ _ _ _ _ HL) Hn Hc) H).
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
Lemma CVS_ren D G (w : D ⊑ G) x (r : env G) r' t : okenv r -> REN w x r r' -> CVS r t -> CVS r' (ren_term x t).
Proof.
intros Hr H Ht X u r1 Hu.
pose proof (Ht D w _ H) as K1; pose proof (Ht X (u ∘ w) _ (REN_step _ _ _ u w x r r' r1 Hr H Hu)) as K2.
rewrite !inst_x; rewrite <- Rh_comp in K2; exact (cv_trans _ _ _ (cv_sym _ _ (cv_Rh _ _ u _ _ K1)) K2).
Qed.
Lemma inst_eta X G (w : X ⊑ G) (r : env G) e t so : inst (cons e (rste w r)) (tApp (shf t) (tRel 0) so) = tApp (Rh w (inst r t)) (et e) so.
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
- intros s' G r F so B G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs He D w x r' V' c' Hr Hr' H Hc.
  apply (lrPi s' D r' _ so _ G0 (w ∘ w0) _ a _ _ f).
  + apply (IHF _ w); auto; exact (Q_rcc _ _ a _ w0 _ w (LR_wf _ _ _ _ _ _ HF)).
  + intros X u b v k Hb; apply (IHB X (u ∘ w) b v k Hb _ hid).
    * apply sim_cons; [exact Hb|now apply sim_rst].
    * apply sim_cons; [exact Hb|now apply sim_rst].
    * now apply REN_under.
    * exact (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HB X (u ∘ w) b v k Hb))).
  + exact (Q_rst _ _ _ _ _ _ w Hs).
  + refine (q_trans _ _ _ _ (q_sym _ _ _ (pc_rc s' G _ (cPi G G0 w0 so a f) D w Hs)) (q_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w He) Hc)).
- intros so G r A C V c HN IH H D w x r' V' c' Hr Hr' HR Hc; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [H1 [H2 _]].
  apply (lrNeP so _ _ _ (rst w C)); [|exact (q_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w H) Hc)].
  apply (IH _ w); auto; exact (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ H1 H2)).
- intros G r A l S V c HN IH H D w x r' V' c' Hr Hr' HR Hc; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [H1 [H2 _]].
  apply (lrNeU _ _ _ l (res (cL U_leaf G l) w S)).
  + apply (IH _ w); auto; exact (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ H1 H2)).
  + change (Q (El (rc w (Uc S))) c'); rewrite El_rc; exact (q_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w H) Hc).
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
  pose proof (q_r _ _ _ (proj1 Hvv)) as Hw.
  pose proof (proj2 (Hk D hid _ _) (conj Hw (e_l _ _ _ Hw Hb))) as k1; pose proof (proj2 (Hk D hid _ _) (conj Hw (e_r _ _ _ Hw Hb))) as k2.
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
- intros s' s G r P n V0 c0 V c v Hn HL IH Hc He D w x r' V' c' v' Hr Hr' H Hv'; cbn [ren_term].
  pose proof (LR_wf _ _ _ _ _ _ HL) as Hs; pose proof (Q_rst _ _ _ _ _ _ w Hs) as Hsw.
  pose proof (CVS_ren _ _ w x r r' _ Hr H Hc) as Hc'.
  apply (neEmp s' _ _ _ _ _ _ (rc w c0)); [now apply (ERS_ren _ _ w x r)| |exact Hc'|].
  + replace (ren_term (upRen_term_term x) P)[(ren_term x n)..] with (ren_term x P[n..]) by now asimpl.
    now apply (IH _ w).
  + pose proof (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w He) Hv') as E1.
    apply (eq_ind _ (fun z : V0 D w => EQ (Rh w (inst r (tEmptyElim s P n))) (rc w c0) z c' v')) with (2 := res_dv _ _ c0 _ w) in E1; cbn beta in E1.
    refine (EQ_tm _ _ _ _ _ _ _ _ _ _ _ E1 Hsw _).
    pose proof (proj2 (STB_emp _ _ _ _ _ _ _ Hr Hs Hn Hc) D w (fun n => r' (x n)) H) as K.
    apply (eq_ind _ (fun z : V0 D w => T (rc w c0) (rc w c0) (Rh w (inst r (tEmptyElim s P n))) z (inst (fun n0 => r' (x n0)) (tEmptyElim s P n)) z)) with (2 := res_dv _ _ c0 _ w) in K; cbn beta in K.
    change (tEmptyElim s (ren_term (upRen_term_term x) P) (ren_term x n)) with (ren_term x (tEmptyElim s P n)); rewrite inst_x; exact K.
- intros G r u P v D w x r' V' c' v' _ _ _ [HQ _]; destruct c'; try contradiction; constructor.
- intros G r u v D w x r' V' c' v' _ _ _ [HQ _]; destruct c'; try contradiction; constructor.
- intros G r u so C HC IH D w x r' V' c' v' Hr Hr' H [HQ HT]; destruct c'; try contradiction; cbn in HQ; subst.
  destruct HT as (_&H1&H2&H3); constructor; apply (IH _ w); auto.
  exact (conj (cand_rst _ _ hid _ H1) (conj (cand_rst _ _ hid _ H2) (eqr_rst _ _ hid _ _ H3))).
- intros G r u l S HC IH D w x r' V' c' v' Hr Hr' H [HQ HT]; destruct c'; try contradiction.
  destruct HT as (_&H1); constructor; apply (IH _ w); auto; rewrite <- El_rc; apply El_iff; exact H1.
- intros G r u G0 w0 so Va a Ka Vf f g _ IH D w x r' V' c' v' Hr Hr' H He; destruct c' as [| | | |D G0' w0' so' Va' a' Ka' Vf' f']; try (destruct (proj1 He)).
  destruct (pi_dom (w ∘ w0) so a f w0' so' a' f' (proj1 He)) as [e Ha]; subst so'.
  constructor; intros X y b v1 k1 Hb.
  destruct (e_from _ _ _ (Ha X y) (proj2 Hb)) as [v Hv].
  assert (He' : eqE (Ent b (rc (y ∘ (w ∘ w0)) a) v) (Ent b (rc (y ∘ w0') a') v1)) by exact (conj (Ha X y) Hv).
  pose proof (eqE_l _ _ _ He') as Hb'; pose proof (proj2 (pi_K (w ∘ w0) so a f (q_l _ _ _ (proj1 He)) X y _ _) Hb') as k.
  assert (Eq : ren_term (upRen_term_term x) (tApp (shf u) (tRel 0) so) = tApp (shf (ren_term x u)) (tRel 0) so) by (cbn; now rewrite Pred.shf_ren).
  refine (eq_ind _ (fun t => VAL X _ t _ _ _) _ _ Eq).
  apply (IH X (y ∘ w) b v k Hb' _ hid); [apply sim_cons; [exact Hb'|now apply sim_rst]|apply sim_cons; [exact Hb|now apply sim_rst]|now apply REN_under|].
  refine (EQ_hidl X _ _ (f X (y ∘ w ∘ w0) b v k) (g X (y ∘ w) b v k) _ (f' X (y ∘ w0') b v1 k1) (v' X y b v1 k1) _); rewrite inst_eta; cbn [et].
  pose proof (pi_Q (w ∘ w0) so a f w0' so a' f' X y _ _ _ _ (proj1 He) Hv k k1) as K1.
  pose proof (pi_T (w ∘ w0) so a f w0' so a' f' _ _ _ _ X y _ _ _ _ (proj2 He) Hv k k1) as K2; rewrite Rh_comp in K2; exact (conj K1 K2).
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
| tApp n u so => exists G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) g v0 (k : Ka G w0 (inst r u) v0),
    NE G r n _ (cPi G G0 w0 so a f) g /\ VAL G r u _ (rc w0 a) v0 /\ STB r u (rc w0 a) v0 /\
    EQ (inst r (tApp n u so)) (f G w0 (inst r u) v0 k) (g G hid (inst r u) v0 k) c v
| tNatElim s P a b n => exists V0 (c0 : bcode G V0), NRS r n vN /\ LR s G r P[n..] V0 c0 /\ EQ (inst r (tNatElim s P a b n)) c0 (dv0 c0) c v
| tEmptyElim s P e => exists s' V0 (c0 : bcode G V0), ERS r e /\ LR s' G r P[e..] V0 c0 /\ EQ (inst r (tEmptyElim s P e)) c0 (dv0 c0) c v
| _ => False end.
Proof. destruct 1; [assumption|exists G0, w0, Va, a, Ka, Vf, f, g, v, k; auto|exists V0, c0; auto|exists s', V0, c0; auto]. Qed.
Definition VALi {G} (r : env G) t {V} (c : bcode G V) : V G hid -> Prop := match c in code _ G V return env G -> term -> V G hid -> Prop with
| cS _ _ _ => fun _ _ _ => True
| cN _ _ => fun _ _ _ => True
| cT _ G so => fun r t C => LR so G r t _ (cS U_leaf G C)
| cL _ G l => fun r t S => LR set G r t _ (El (Uc S))
| cP _ G G0 w0 so Va a Ka Vf f => fun r t g => forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) ->
   VAL D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) (tApp (shf t) (tRel 0) so) _ (f D (w ∘ w0) b v k) (g D w b v k) end r t.
Lemma VAL_inv G r t V (c : bcode G V) v : VAL G r t V c v -> VALi r t c v.
Proof. destruct 1; try exact I; assumption. Qed.
Lemma NE_nored G r t V (c : bcode G V) v : NE G r t V c v -> forall o t', red r t o t' -> False.
Proof.
induction 1 as [| |s G r P a b n V0 c0 V c v Hn|]; intros o t' Hred; inversion Hred; subst; eauto.
- match goal with H : NE _ _ (tLambda _ _ _) _ _ _ |- _ => exact (NE_inv _ _ _ _ _ _ H) end.
- match goal with K : NRS _ _ vZ |- _ => discriminate (NRS_uniq _ _ _ _ _ Hn K) end.
- match goal with K : NRS _ _ (vS _) |- _ => discriminate (NRS_uniq _ _ _ _ _ Hn K) end.
Qed.
Lemma LR_inv so G r A V (c : bcode G V) : LR so G r A V c -> (exists o A', red r A o A' /\ LR so G (ext o r) A' V c) \/
  match A with
  | tSort prop => so = set /\ Q (cT U_leaf G prop) c
  | tSort set => so = set /\ Q (cL U_leaf G tt) c
  | tNat => so = set /\ Q (cN U_leaf G) c
  | tEmpty s => so = s /\ Q (cE G) c
  | tProd F s B => exists G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)),
      LR s G r F _ (rc w0 a) /\
      (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR so D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) /\
      wf (cPi G G0 w0 s a f) /\ Q (pc so (cPi G G0 w0 s a f)) c
  | _ => (exists C, NE G r A _ (cT U_leaf G so) C /\ Q (cS U_leaf G C) c) \/ (so = set /\ exists l S, NE G r A _ (cL U_leaf G l) S /\ Q (El (Uc S)) c) end.
Proof.
destruct 1 as [so G r A o A' V c H H'|G r V c H|G r V c H|G r V c H|s G r V c H|s' G r F so B G0 w0 Va a Ka Vf f V c HF HB Hs He|so G r A C V c HN H|G r A l S V c HN H];
  [left; now exists o, A'|right..]; auto.
- exists G0, w0, Va, a, Ka, Vf, f; auto.
- pose proof (NE_inv _ _ _ _ _ _ HN) as K; destruct A; try (now destruct K); left; exists C; auto.
- pose proof (NE_inv _ _ _ _ _ _ HN) as K; destruct A; try (now destruct K); right; split; auto; exists l, S; auto.
Qed.
Lemma LR_ne_inv so G r A V0 (c0 : bcode G V0) v0 V (c : bcode G V) : NE G r A V0 c0 v0 -> LR so G r A V c ->
  (exists C, NE G r A _ (cT U_leaf G so) C /\ Q (cS U_leaf G C) c) \/ (so = set /\ exists l S, NE G r A _ (cL U_leaf G l) S /\ Q (El (Uc S)) c).
Proof.
intros HN H; destruct (LR_inv _ _ _ _ _ _ H) as [(o&A'&K&_)|K]; [destruct (NE_nored _ _ _ _ _ _ HN _ _ K)|].
pose proof (NE_inv _ _ _ _ _ _ HN) as K'; destruct A; try (now destruct K'); exact K.
Qed.

(** * Irrelevance *)
(* the sort of a type is unique too; this is needed as the eliminator of the empty type does not mention the sort of its motive *)
Theorem irr_sort :
  (forall so G r A V (c : bcode G V), LR so G r A V c -> forall s1 V' (c' : bcode G V'), okenv r -> LR s1 G r A V' c' -> so = s1 /\ Q c c') /\
  (forall G r t V (c : bcode G V) v, NE G r t V c v -> forall V' (c' : bcode G V') v', okenv r -> NE G r t V' c' v' -> EQ (inst r t) c v c' v') /\
  (forall G r t V (c : bcode G V) v, VAL G r t V c v -> forall V' (c' : bcode G V') v', okenv r -> Q c c' ->
     T c c (inst r t) v (inst r t) v -> T c' c' (inst r t) v' (inst r t) v' -> VAL G r t V' c' v' -> EQ (inst r t) c v c' v').
Proof.
apply LR_mut.
- intros so G r A o A' V c Hred _ IH s1 V' c' Hr Hj.
  destruct (LR_inv _ _ _ _ _ _ Hj) as [(o'&A''&Hred'&Hj')|Hj'].
  + destruct (red_det _ _ _ _ _ Hred _ _ Hred'); subst.
    apply IH; [exact (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr)|exact Hj'].
  + exfalso; destruct A; try (now inversion Hred); destruct Hj' as [(C&HN&_)|(_&l&S&HN&_)]; exact (NE_nored _ _ _ _ _ _ HN _ _ Hred).
- intros G r V c H s1 V' c' _ Hj; destruct (LR_inv _ _ _ _ _ _ Hj) as [(o'&A''&Hred'&_)|[e Hj']]; [inversion Hred'|].
  exact (conj (eq_sym e) (q_trans _ _ _ _ (q_sym _ _ _ H) Hj')).
- intros G r V c H s1 V' c' _ Hj; destruct (LR_inv _ _ _ _ _ _ Hj) as [(o'&A''&Hred'&_)|[e Hj']]; [inversion Hred'|].
  exact (conj (eq_sym e) (q_trans _ _ _ _ (q_sym _ _ _ H) Hj')).
- intros G r V c H s1 V' c' _ Hj; destruct (LR_inv _ _ _ _ _ _ Hj) as [(o'&A''&Hred'&_)|[e Hj']]; [inversion Hred'|].
  exact (conj (eq_sym e) (q_trans _ _ _ _ (q_sym _ _ _ H) Hj')).
- intros s G r V c H s1 V' c' _ Hj; destruct (LR_inv _ _ _ _ _ _ Hj) as [(o'&A''&Hred'&_)|[e Hj']]; [inversion Hred'|].
  exact (conj (eq_sym e) (q_trans _ _ _ _ (q_sym _ _ _ H) Hj')).
- intros s' G r F so B G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs He s1 V' c' Hr Hj.
  destruct (LR_inv _ _ _ _ _ _ Hj) as [(o'&A''&Hred'&_)|(G0'&w0'&Va'&a'&Ka'&Vf'&f'&HF'&HB'&Hs'&He')]; [inversion Hred'|].
  pose proof (proj2 (IHF _ _ _ Hr HF')) as Ha; pose proof (Q_e a a' Ha) as Ha'.
  assert (HBB : forall X (u : X ⊑ G) b v b' v', T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k', s' = s1 /\ Q (f X (u ∘ w0) b v k) (f' X (u ∘ w0') b' v' k')).
  { intros X u b v b' v' Hb k k'.
    assert (Hee : eqE (Ent b (rc (u ∘ w0) a) v) (Ent b' (rc (u ∘ w0') a') v')) by (split; [exact (Q_i a a' (Eq_rst _ _ _ _ _ _ _ _ _ u Ha'))|exact Hb]).
    apply (IHB X u b v k (eqE_l _ _ _ Hee)); [apply sim_cons; [exact (eqE_l _ _ _ Hee)|now apply sim_rst]|].
    refine (LR_sim _ _ _ _ _ _ _ _ (HB' X u b' v' k' (eqE_r _ _ _ Hee))); apply sim_cons; [now apply eqE_sym|now apply sim_rst]. }
  (* the sorts of the codomains agree: compare them at a variable *)
  assert (e : s' = s1).
  { set (u := of_wk (Pred.nxt G)); pose proof (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ u (Q_e a a (q_l _ _ _ Ha)))) as Hl; pose proof (Q_i a a' (Eq_rst _ _ _ _ _ _ _ _ _ u Ha')) as Hu.
    destruct (e_to _ _ _ Hu (neutral _ _ _ Hl (Pred.N0_var 0))) as [v1 Hv].
    refine (proj1 (HBB _ u _ _ _ _ Hv _ _)); [apply (pi_K _ _ _ _ Hs); exact (conj Hl (e_l _ _ _ Hu Hv))|apply (pi_K _ _ _ _ Hs'); exact (conj (q_r _ _ _ Hu) (e_r _ _ _ Hu Hv))]. }
  subst s1; split; [reflexivity|].
  refine (q_trans _ _ _ _ (q_sym _ _ _ He) (q_trans _ _ _ _ (pc_eq s' _ _ _ _ _ _) He')).
  apply pi_Q_intro; [exact Ha|exact (pi_K _ _ _ _ Hs)|exact (pi_K _ _ _ _ Hs')|exact (pi_fnat _ _ _ _ Hs)|exact (pi_fnat _ _ _ _ Hs')|].
  intros X u b v b' v' Hb k k'; exact (proj2 (HBB X u _ _ _ _ Hb k k')).
- intros so G r A C V c HN IH H s1 V' c' Hr Hj.
  destruct (LR_ne_inv _ _ _ _ _ _ _ _ _ HN Hj) as [(C'&HN'&H')|(_&l&S&HN'&_)]; pose proof (IH _ _ _ Hr HN') as [K1 K2]; [|destruct K1].
  split; [exact K1|]; refine (q_trans _ _ _ _ (q_sym _ _ _ H) (q_trans _ (cS U_leaf G C) (cS U_leaf G C') c' _ H')); destruct K2 as (_&E1&E2&E3).
  exact (conj (cand_rst _ _ hid _ E1) (conj (cand_rst _ _ hid _ E2) (eqr_rst _ _ hid _ _ E3))).
- intros G r A l S V c HN IH H s1 V' c' Hr Hj.
  destruct (LR_ne_inv _ _ _ _ _ _ _ _ _ HN Hj) as [(C'&HN'&_)|(e&l'&S'&HN'&H')]; pose proof (IH _ _ _ Hr HN') as [K1 K2]; [destruct K1|].
  split; [exact (eq_sym e)|]; refine (q_trans _ _ _ _ (q_sym _ _ _ H) (q_trans _ (El (Uc S)) (El (Uc S')) c' _ H')); apply El_iff; exact (proj2 K2).
- intros G r n V c v Hv V' c' v' Hr HN; apply NE_inv in HN; exact (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ Hv) HN).
- intros G r n u so G0 w0 Va a Ka Vf f g v k V c v1 Hn IHn _ IHu Hu Hv V' c' v' Hr HN; apply NE_inv in HN.
  destruct HN as (G0'&w0'&Va'&a'&Ka'&Vf'&f'&g'&v0&k0&Hn0&Hu0&Hok0&Hv0).
  destruct (IHn _ _ _ Hr Hn0) as [K1 K2]; pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ K1) G hid) as Ha.
  destruct (IHu _ _ _ Hr Ha (proj1 Hu) (proj1 Hok0) Hu0) as [_ Eu].
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ Hv) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ Hv0)).
  exact (conj (app_Q _ _ _ _ _ _ _ _ _ _ _ _ K1 Eu _ _) (app_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K2 Eu _ _)).
- intros s G r P a b n V0 c0 V c v Hn HL IH Hc He V' c' v' Hr HN; apply NE_inv in HN; destruct HN as (V1&c1&_&HL1&He1).
  pose proof (proj2 (IH _ _ _ Hr HL1)) as Hi.
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ He) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ He1)); split; [exact Hi|].
  exact (neutral _ _ _ Hi (Pred.N0_elim _ _ _ _ _ _ _ _ _ (proj2 (proj1 Hn)) (CVS_i _ _ _ Hr Hc))).
- intros s' s G r P n V0 c0 V c v Hn HL IH Hc He V' c' v' Hr HN; apply NE_inv in HN; destruct HN as (s1&V1&c1&_&HL1&He1).
  pose proof (proj2 (IH _ _ _ Hr HL1)) as Hi.
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ He) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ He1)); split; [exact Hi|].
  exact (neutral _ _ _ Hi (N0_empty _ _ _ _ _ (proj1 (proj1 Hn)) (CVS_i _ _ _ Hr Hc))).
- intros G r u P v V' c' v' _ HQ H1 H2 _; split; [exact HQ|]; destruct c'; try contradiction; exact (conj (proj1 H1) (proj1 H2)).
- intros G r u v V' c' v' _ HQ H1 H2 _; split; [exact HQ|]; destruct c'; try contradiction; split; [exact (nrel_uniq _ _ _ _ _ (proj2 H1) (proj2 H2))|exact (proj2 H1)].
- intros G r u so C _ IH V' c' v' Hr HQ H1 H2 H; split; [exact HQ|]; destruct c'; try contradiction; cbn in HQ; subst.
  destruct (proj2 (IH _ _ _ Hr (VAL_inv _ _ _ _ _ _ H))) as (K1&K2&K3); destruct H1 as (E0&E1&_), H2 as (_&E2&_); exact (conj E0 (conj E1 (conj E2 K3))).
- intros G r u l S _ IH V' c' v' Hr HQ H1 H2 H; split; [exact HQ|]; destruct c'; try contradiction.
  split; [exact (proj1 H1)|]; apply El_iff; exact (proj2 (IH _ _ _ Hr (VAL_inv _ _ _ _ _ _ H))).
- intros G r u G0 w0 so Va a Ka Vf f g _ IH V' c' g' Hr HQ H1 H2 H; split; [exact HQ|]; destruct c' as [| | | |G G0' w0' so' Va' a' Ka' Vf' f']; try contradiction.
  destruct (pi_dom _ _ _ _ _ _ _ _ HQ) as [e Ha]; subst so'; pose proof (VAL_inv _ _ _ _ _ _ H) as K; cbn [VALi] in K.
  apply pi_T_intro; [exact HQ|exact H1|exact H2|]; intros X y b v b' v' Hb k k'.
  pose proof (e_l _ _ _ (Ha X y) Hb) as Hl; destruct (e_to _ _ _ (Ha X y) Hl) as [v1 Hv].
  assert (He : eqE (Ent b (rc (y ∘ w0) a) v) (Ent b (rc (y ∘ w0') a') v1)) by exact (conj (Ha X y) Hv).
  pose proof (eqE_l _ _ _ He) as Ol; pose proof (eqE_r _ _ _ He) as Or.
  pose proof (proj2 (pi_K _ _ _ _ (q_r _ _ _ HQ) X y _ _) Or) as k1.
  pose proof (pi_Q _ _ _ _ _ _ _ _ X y _ _ _ _ HQ Hv k k1) as Qf.
  pose proof (pi_T _ _ _ _ _ _ _ _ _ _ _ _ X y _ _ _ _ H1 (proj2 Ol) k k) as T1; pose proof (pi_T _ _ _ _ _ _ _ _ _ _ _ _ X y _ _ _ _ H2 (proj2 Or) k1 k1) as T2.
  assert (V2 : VAL X (cons (Ent b (rc (y ∘ w0) a) v) (rste y r)) (tApp (shf u) (tRel 0) so) _ (f' X (y ∘ w0') b v1 k1) (g' X y b v1 k1)).
  { refine (VAL_sim _ _ _ _ _ _ _ _ _ _ _ _ (K X y b v1 k1 Or)); [apply sim_cons; [now apply eqE_sym|now apply sim_rst]|].
    rewrite inst_eta; exact (conj (q_r _ _ _ Qf) T2). }
  assert (E1 : EQ (tApp (Rh y (inst r u)) b so) (f X (y ∘ w0) b v k) (g X y b v k) (f' X (y ∘ w0') b v1 k1) (g' X y b v1 k1)).
  { pose proof (IH X y b v k Ol _ _ (g' X y b v1 k1) (sim_cons _ _ _ _ _ Ol (sim_rst _ _ y _ _ Hr)) Qf) as L; rewrite inst_eta in L; cbn [et ev] in L; exact (L T1 T2 V2). }
  assert (Hb2 : T (rc (y ∘ w0') a') (rc (y ∘ w0') a') b v1 b' v') by exact (e_trans _ _ _ _ (q_sym _ _ _ (Ha X y)) (Ha X y) (e_sym _ _ _ (Ha X y) Hv) Hb).
  exact (e_trans _ _ _ _ Qf (pi_Q _ _ _ _ _ _ _ _ X y _ _ _ _ (q_r _ _ _ HQ) Hb2 k1 k') (proj2 E1) (pi_T _ _ _ _ _ _ _ _ _ _ _ _ X y _ _ _ _ H2 Hb2 k1 k')).
Qed.
Theorem irr :
  (forall so G r A V (c : bcode G V), LR so G r A V c -> forall V' (c' : bcode G V'), okenv r -> LR so G r A V' c' -> Q c c') /\
  (forall G r t V (c : bcode G V) v, NE G r t V c v -> forall V' (c' : bcode G V') v', okenv r -> NE G r t V' c' v' -> EQ (inst r t) c v c' v') /\
  (forall G r t V (c : bcode G V) v, VAL G r t V c v -> forall V' (c' : bcode G V') v', okenv r -> Q c c' ->
     T c c (inst r t) v (inst r t) v -> T c' c' (inst r t) v' (inst r t) v' -> VAL G r t V' c' v' -> EQ (inst r t) c v c' v').
Proof. split; [intros so G r A V c H V' c' Hr H'; exact (proj2 (proj1 irr_sort _ _ _ _ _ _ H _ _ _ Hr H'))|exact (proj2 irr_sort)]. Qed.
(** two related environments give equivalent codes *)
Theorem irr_sim so G (r r' : env G) A V (c : bcode G V) V' (c' : bcode G V') : sim r r' -> LR so G r A V c -> LR so G r' A V' c' -> Q c c'.
Proof. intros H HA HA'; exact (proj1 irr _ _ _ _ _ _ (LR_sim _ _ _ _ _ _ _ H HA) _ _ (sim_r _ _ _ H) HA'). Qed.

(** the side condition [wf] of [lrPi] is derivable *)
Theorem lrPi_free s' G (r : env G) F so B G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) :
  okenv r -> Kok w0 a Ka -> LR so G r F _ (rc w0 a) ->
  (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR s' D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) ->
  wf (cPi G G0 w0 so a f) /\ LR s' G r (tProd F so B) _ (pc s' (cPi G G0 w0 so a f)).
Proof.
intros Hr Hk HF HB; pose proof (LR_wf _ _ _ _ _ _ HF) as Ha; pose proof (Q_e a a Ha) as Ha'.
assert (Hf : fnat w0 a f).
{ intros X u b v Hb Y y k k1; pose proof (T_e a a (proj2 Hb)) as Hb1; pose proof (Q_e a a (proj1 Hb)) as Hq.
  assert (Hb2 : okE (Ent (Rh y b) (rc (y ∘ u ∘ w0) a) (rv U_leaf a X (u ∘ w0) Y y v))).
  { split; [exact (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ y Hq))|exact (T_i a a (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ Hq Hb1))]. }
  apply (Q_e (f X (u ∘ w0) b v k) (f Y (y ∘ u ∘ w0) (Rh y b) (rv U_leaf a X (u ∘ w0) Y y v) k1) (w := y) (w' := hid)).
  refine (q_trans _ _ _ _ _ (q_sym _ _ _ (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HB Y (y ∘ u) _ _ k1 Hb2))))).
  pose proof (sim_cons _ _ _ _ _ Hb (sim_rst _ _ u _ _ Hr)) as Ho; pose proof (sim_rst _ _ y _ _ Ho) as Hoy.
  pose proof (proj1 renaming _ _ _ _ _ _ (HB X u b v k Hb) _ y id _ _ _ Ho Hoy Hoy (Q_rst _ _ _ _ _ _ y (LR_wf _ _ _ _ _ _ (HB X u b v k Hb)))) as H1.
  rewrite rinstId'_term in H1; refine (irr_sim _ _ _ _ _ _ _ _ _ _ H1 (HB Y (y ∘ u) _ _ k1 Hb2)).
  intros [|n]; [|exact (rstE_comp _ _ _ y u _ (Hr n))]; split; [exact (Q_rcc _ _ a _ (u ∘ w0) _ y (proj1 Hb))|].
  cbn [cons rste rstE et ec ev eV].
  apply (eq_ind _ (fun z : Va Y (y ∘ u ∘ w0) => T (rc y (rc (u ∘ w0) a)) (rc (y ∘ u ∘ w0) a) (Rh y b) (res (rc (u ∘ w0) a) y v) (Rh y b) z)) with (2 := rv_rc _ _ a _ (u ∘ w0) _ hid _ y v).
  exact (proj2 (EQ_rcc _ _ a _ (u ∘ w0) _ y b v (proj1 Hb) (proj2 Hb))). }
assert (Hs : wf (cPi G G0 w0 so a f)).
{ apply pi_Q_intro; [exact Ha|exact Hk|exact Hk|exact Hf|exact Hf|]; intros X u b v b' v' Hb k k'.
  assert (Hee : eqE (Ent b (rc (u ∘ w0) a) v) (Ent b' (rc (u ∘ w0) a) v')) by (split; [exact (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ u Ha'))|exact Hb]).
  refine (irr_sim _ _ _ _ _ _ _ _ _ _ (HB X u b v k (eqE_l _ _ _ Hee)) (HB X u b' v' k' (eqE_r _ _ _ Hee))); apply sim_cons; [exact Hee|now apply sim_rst]. }
split; [exact Hs|]; apply (lrPi s' G r F so B G0 w0 _ a _ _ f); [exact HF|exact HB|exact Hs|]; exact (pc_eq s' _ _ _ _ _ Hs).
Qed.

(** * Escape: reducible types normalize, and related environments give convertible types *)
Theorem LR_escape so G r A V (c : bcode G V) : LR so G r A V c -> okenv r -> CVS r A.
Proof.
induction 1 as [so G r A o A' V c Hred _ IH|G r V c _|G r V c _|G r V c _|s G r V c _|s' G r F so B G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs _|so G r A C V c HN _|G r A l S V c HN _]; intros Hr.
- pose proof (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) as Hr2; intros D w r' H; pose proof (IH Hr2) as IH2.
  destruct (red_ren _ _ w id r r' _ _ _ Hr (sim_r _ _ _ H) H Hred) as (o'&Ho&Hred'); rewrite !rinstId'_term in Hred'.
  pose proof (REN_ext _ _ w id r r' o o' H Ho) as H2.
  assert (R : forall G (r : env G) A o A', red r A o A' -> inhabited ([inst r A ⤳* inst (ext o r) A'])).
  { clear; intros G r A o A'; induction 1 as [A s t a|f o f' u s H [IH]|s0 P a b n [[_ [[Hn] _]] _]|s0 P a b n m v Hn [Hm]]; constructor.
    - replace (inst (ext None r) t[a..]) with ((subst_term (up_term_term (sub r)) t)[(inst r a)..]) by (unfold inst; now asimpl).
      apply redalg_one_step; constructor.
    - replace (inst (ext o r) (tApp f' (sh o u) s)) with (tApp (inst (ext o r) f') (inst r u) s); [now apply (redalg_app (s := s) (u := inst r u))|].
      destruct o; [|reflexivity]; cbn; f_equal; unfold inst; rewrite renSubst_term; now apply ext_term.
    - etransitivity; [exact (redalg_natElim Hn)|]; apply redalg_one_step; constructor.
    - etransitivity; [exact (redalg_natElim Hm)|].
      replace (inst (ext (Some (m, v)) r) _) with (tApp (tApp (inst r b) m set) (tNatElim s0 (subst_term (up_term_term (sub r)) P) (inst r a) (inst r b) m) s0).
      + apply redalg_one_step; constructor.
      + unfold inst, stp; cbn; rewrite !renSubst_term; f_equal; f_equal; apply ext_term; intros [|q]; reflexivity. }
  destruct (R _ _ _ _ _ Hred) as [R1], (R _ _ _ _ _ Hred') as [R2].
  assert (E0 : inst (ext o' r') (ren_term (shr o id) A') = inst (ext o' r') A') by (destruct o; cbn [shr]; [|now rewrite rinstId'_term]; rewrite inst_x; unfold inst; apply ext_term; now intros [|]).
  refine (Pred.cv_exp _ _ _ _ (Rh_red _ _ w _ _ R1) R2 _); rewrite <- ?E0, ?inst_x.
  exact (IH2 D w (fun n => ext o' r' (shr o id n)) H2).
- intros D w r' _; apply Pred.cv_dnf; constructor.
- intros D w r' _; apply Pred.cv_dnf; constructor.
- intros D w r' _; apply Pred.cv_dnf; constructor.
- intros D w r' _; apply Pred.cv_dnf; constructor.
- intros D w r' H; destruct (IHF Hr D w r' H) as [Q1].
  set (u := of_wk (Pred.nxt D)); pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ Hs) _ (u ∘ w)) as Ha.
  assert (Hv : okE (Ent (tRel 0) (rc (u ∘ w ∘ w0) a) (dv0 (rc (u ∘ w ∘ w0) a)))) by (split; [exact Ha|exact (neutral _ _ _ Ha (Pred.N0_var 0))]).
  set (e := Ent (tRel 0) (rc (u ∘ w ∘ w0) a) (dv0 (rc (u ∘ w ∘ w0) a))) in Hv.
  assert (Ho : okenv (cons e (rste (u ∘ w) r))) by (apply sim_cons; [exact Hv|now apply sim_rst]).
  pose proof (IHB _ (u ∘ w) _ _ (proj2 (pi_K _ _ _ _ Hs _ (u ∘ w) _ _) Hv) Hv Ho _ hid (cons e (rste u r'))) as K.
  assert (K' : cv (inst (cons e (rste (u ∘ w) r)) B) (inst (cons e (rste u r')) B)).
  { refine (eq_ind _ (fun t => cv t _) (K _) _ (Rh_id _ _)); intros [|n].
    - exact (rstE_id _ _ (Ho 0)).
    - eapply eqE_trans; [exact (rstE_id _ _ (Ho (S n)))|]; eapply eqE_trans; [apply eqE_sym, rstE_comp, Hr|apply eqE_rst, H]. }
  destruct K' as [Q2]; constructor.
  assert (U1 : Rh w (inst r (tProd F so B)) = tProd (Rh w (inst r F)) so (inst (cons e (rste (u ∘ w) r)) B)).
  { rewrite <- !inst_rst; unfold inst; cbn; f_equal; apply ext_term; intros [|n]; [reflexivity|]; symmetry; unfold sub; cbn [cons rste rstE et].
    now rewrite <- Rh_comp, (Rh_nxt D). }
  assert (U2 : inst r' (tProd F so B) = tProd (inst r' F) so (inst (cons e (rste u r')) B)).
  { unfold inst; cbn; f_equal; apply ext_term; intros [|n]; [reflexivity|]; symmetry; exact (Rh_nxt D _). }
  rewrite U1, U2; now apply eqNf_tProd.
- intros D w r' H; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [_ [_ K]]; exact (proj1 (K D w r' H)).
- intros D w r' H; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [_ [_ K]]; exact (proj1 (K D w r' H)).
Qed.

(* every type of sort PROP has a code without values *)
Definition isS {G V} (c : bcode G V) := match c with cS _ _ _ => True | _ => False end.
Lemma isS_Q G P V (c : bcode G V) : Q (cS U_leaf G P) c -> isS c. Proof. intros H; destruct c; try exact I; exact H. Qed.
Lemma prop_cS G r A V (c : bcode G V) : LR prop G r A V c -> isS c.
Proof. intros H; remember prop as so; induction H; try discriminate; subst; auto; eapply isS_Q; eassumption. Qed.
