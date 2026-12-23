(* Codes over a context, environments, and the elements of products and pairs. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Export Values Codes Escape Levels.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, sc, bot, bot_dec).
Set Universe Polymorphism.
Set Primitive Projections.

(** * Codes over a context, at the identity *)
Lemma rc_id {σ} G V (c : bcode σ G V) : rc hid c = c. Proof. destruct c; reflexivity. Qed.
Lemma rc_comp {σ} G V (c : bcode σ G V) D (w : D ⊑ G) X (u : X ⊑ D) : rc u (rc w c) = rc (u ∘ w) c. Proof. destruct c; reflexivity. Qed.
(* terms and values are related independently *)
Lemma mix2 {σ G V} {c : bcode σ G V} {σ' G' V'} {c' : bcode σ' G' V'} {D} {w : D ⊑ G} {w' : D ⊑ G'} {t v t' v'} : c ≈[w, w'] c' ->
  E (rl U_leaf c _ _ c') D w w' t v t' v' -> E (rl U_leaf c _ _ c) D w w t v t' v.
Proof. exact (l_mix2 (laws U_leaf c)). Qed.
Lemma mix {σ G V} {c : bcode σ G V} {σ' G' V'} {c' : bcode σ' G' V'} {D} {w : D ⊑ G} {w' : D ⊑ G'} {t v t' v'} : c ≈[w, w'] c' ->
  E (rl U_leaf c _ _ c') D w w' t v t v' -> E (rl U_leaf c _ _ c) D w w t v t' v -> E (rl U_leaf c _ _ c') D w w' t' v t' v'.
Proof. exact (l_mix (laws U_leaf c)). Qed.
Notation Q c c' := (Eq (rl U_leaf c _ _ c') _ hid hid).
Notation T c c' := (E (rl U_leaf c _ _ c') _ hid hid).
Infix "≃" := (fun c c' => Q c c') (at level 70, only parsing).
Notation wf c := (Q c c).
(* predicates on the arguments of a product; they are validity, see [Kok] *)
Notation KT Va := (forall D (w : D ⊑ _), term -> Va D w -> Prop).
(* restriction of codes and values *)
Definition res {σ G V} (c : bcode σ G V) {D} (w : D ⊑ G) (v : V G hid) : V D w := rv U_leaf c G hid D w v.
Lemma res_id {σ} G V (c : bcode σ G V) v : res c hid v = v. Proof. destruct c; try reflexivity; apply (Lr_id U_leaf). Qed.
Lemma res_comp {σ} G V (c : bcode σ G V) D (w : D ⊑ G) X (u : X ⊑ D) v : res (rc w c) u (res c w v) = res c (u ∘ w) v.
Proof. destruct c; try reflexivity; apply (Lr_comp U_leaf). Qed.
Lemma rv_rc {σ} G V (c : bcode σ G V) D (w : D ⊑ G) X (x : X ⊑ D) Y (y : Y ⊑ X) v : rv U_leaf (rc w c) X x Y y v = rv U_leaf c X (x ∘ w) Y y v.
Proof. destruct c; reflexivity. Qed.
Lemma dv_rc {σ} G V (c : bcode σ G V) D (w : D ⊑ G) X (x : X ⊑ D) : dv U_leaf (rc w c) X x = dv U_leaf c X (x ∘ w).
Proof. destruct c; reflexivity. Qed.
Lemma El_rc {σ} G V (c : scode σ G V) D (w : D ⊑ G) : El (rc w c) = rc w (El c). Proof. destruct c as [| | | |? []| |]; reflexivity. Qed.
Lemma Q_iff {σ} G V (c : bcode σ G V) {σ'} G' V' (c' : bcode σ' G' V') X (w : X ⊑ G) (w' : X ⊑ G') : Q (rc w c) (rc w' c') <-> Eq (rl U_leaf c _ _ c') X w w'.
Proof. destruct c, c'; reflexivity. Qed.
Lemma T_iff {σ} G V (c : bcode σ G V) {σ'} G' V' (c' : bcode σ' G' V') X (w : X ⊑ G) (w' : X ⊑ G') t v t' v' :
  T (rc w c) (rc w' c') t v t' v' <-> E (rl U_leaf c _ _ c') X w w' t v t' v'.
Proof. destruct c, c'; reflexivity. Qed.
Lemma Q_rst {σ} G V (c : bcode σ G V) {σ'} V' (c' : bcode σ' G V') D (w : D ⊑ G) : Q c c' -> Q (rc w c) (rc w c').
Proof. intros H; apply Q_iff; exact (Eq_rst _ _ _ _ _ _ _ _ _ w H). Qed.
Lemma T_rst {σ} G V (c : bcode σ G V) {σ'} V' (c' : bcode σ' G V') D (w : D ⊑ G) t v t' v' : Q c c' -> T c c' t v t' v' ->
  T (rc w c) (rc w c') (Rh w t) (res c w v) (Rh w t') (res c' w v').
Proof. intros H K; apply T_iff; exact (E_rst _ _ _ _ _ _ _ _ _ w _ _ _ _ H K). Qed.

(** two values of a term, at equivalent codes *)
Definition EQ {G} (t : term) {σ V} (c : bcode σ G V) (v : V G hid) {σ' V'} (c' : bcode σ' G V') (v' : V' G hid) : Prop := Q c c' /\ T c c' t v t v'.
Section EQ.
Context {G : context}.
Lemma EQ_refl t {σ} V (c : bcode σ G V) v : wf c -> T c c t v t v -> EQ t c v c v. Proof. now split. Qed.
Lemma EQ_sym t {σ} V (c : bcode σ G V) v {σ'} V' (c' : bcode σ' G V') v' : EQ t c v c' v' -> EQ t c' v' c v.
Proof. intros [H K]; split; [exact (q_sym H)|exact (e_sym H K)]. Qed.
Lemma EQ_trans t {σ} V (c : bcode σ G V) v {σ'} V' (c' : bcode σ' G V') v' {σ''} V'' (c'' : bcode σ'' G V'') v'' : EQ t c v c' v' -> EQ t c' v' c'' v'' -> EQ t c v c'' v''.
Proof. intros [H K] [H' K']; split; [exact (q_trans H H')|exact (e_trans H H' K K')]. Qed.
Lemma EQ_rst t {σ} V (c : bcode σ G V) v {σ'} V' (c' : bcode σ' G V') v' D (w : D ⊑ G) : EQ t c v c' v' -> EQ (Rh w t) (rc w c) (res c w v) (rc w c') (res c' w v').
Proof. intros [H K]; split; [now apply Q_rst|now apply T_rst]. Qed.
(* changing the term *)
Lemma EQ_tm t t' {σ1} V1 (c1 : bcode σ1 G V1) v1 {σ2} V2 (c2 : bcode σ2 G V2) v2 {σ3} V3 (c3 : bcode σ3 G V3) v3 :
  EQ t c1 v1 c2 v2 -> Q c1 c3 -> T c1 c3 t v1 t' v3 -> EQ t' c3 v3 c2 v2.
Proof.
intros [H K] H' K'; pose proof (q_sym H') as Hs; split; [exact (q_trans Hs H)|].
pose proof (mix2 H' K') as M; pose proof (mix H K M) as M'; pose proof (e_r (q_l H) M) as M2.
refine (e_trans Hs H _ M').
exact (e_trans Hs (q_l H) (e_sym H' K') M).
Qed.
Lemma EQ_T t t' {σ} V (c : bcode σ G V) v {σ'} V' (c' : bcode σ' G V') v' : EQ t c v c' v' -> T c c t v t' v -> T c' c' t v' t' v'.
Proof.
intros [H K] M; pose proof (mix H K M) as M'; pose proof (q_sym H) as Hs.
exact (e_trans Hs H (e_sym H K) (e_trans (q_l H) H M M')).
Qed.
Lemma EQ_l t {σ} V (c : bcode σ G V) v {σ'} V' (c' : bcode σ' G V') v' : EQ t c v c' v' -> EQ t c v c v.
Proof. intros H; exact (EQ_trans _ _ _ _ _ _ _ _ _ _ H (EQ_sym _ _ _ _ _ _ _ H)). Qed.
Lemma EQ_r t {σ} V (c : bcode σ G V) v {σ'} V' (c' : bcode σ' G V') v' : EQ t c v c' v' -> EQ t c' v' c' v'.
Proof. intros H; exact (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ H) H). Qed.
Lemma EQ_hid t {σ} V (c : bcode σ G V) v : wf c -> T c c t v t v -> EQ t (rc hid c) (res c hid v) c v.
Proof. intros H K; unfold EQ; rewrite (res_id _ _ c v); destruct c; exact (conj H K). Qed.
End EQ.
Lemma EQ_comp t {σ} G V (c : bcode σ G V) v D (w : D ⊑ G) X (u : X ⊑ D) : wf c -> T c c t v t v ->
  EQ (Rh (u ∘ w) t) (rc u (rc w c)) (res (rc w c) u (res c w v)) (rc (u ∘ w) c) (res c (u ∘ w) v).
Proof.
intros H K; pose proof (Q_rst _ _ _ _ _ _ (u ∘ w) H) as H'; pose proof (T_rst _ _ _ _ _ _ (u ∘ w) _ _ _ _ H K) as K'.
unfold EQ; rewrite (res_comp _ _ c _ w _ u v); destruct c; exact (conj H' K').
Qed.

(** * Environments *)
Unset Universe Polymorphism.
Record ent (G : context) := Ent { et : term; es : sort; eV : forall D, D ⊑ G -> Type; ec : bcode es G eV; ev : eV G hid }.
Arguments Ent {G} _ {es eV}. Arguments et {G}. Arguments es {G}. Arguments eV {G}. Arguments ec {G}. Arguments ev {G}.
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
Lemma eqE_sym G (e e' : ent G) : eqE e e' -> eqE e' e. Proof. intros [H K]; split; [exact (q_sym H)|exact (e_sym H K)]. Qed.
Lemma eqE_trans G (e e' e'' : ent G) : eqE e e' -> eqE e' e'' -> eqE e e''.
Proof. intros [H K] [H' K']; split; [exact (q_trans H H')|exact (e_trans H H' K K')]. Qed.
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
Proof. unfold inst, Rh, Basics.R; rewrite substRen_term; now apply ext_term. Qed.

(** a term whose instances are related in all related environments *)
Definition STB {G} (r : env G) t {σ V} (c : bcode σ G V) (v : V G hid) := T c c (inst r t) v (inst r t) v /\
  forall D (w : D ⊑ G) r', sim (rste w r) r' -> T (rc w c) (rc w c) (Rh w (inst r t)) (res c w v) (inst r' t) (res c w v).
Lemma STB_eq G (r : env G) t {σ} V (c : bcode σ G V) v {σ'} V' (c' : bcode σ' G V') v' : STB r t c v -> EQ (inst r t) c v c' v' -> STB r t c' v'.
Proof.
intros [H1 H2] He; split; [exact (EQ_T _ _ _ _ _ _ _ _ He H1)|]; intros D w r' Hr.
exact (EQ_T _ _ _ _ _ _ _ _ (EQ_rst _ _ _ _ _ _ _ _ w He) (H2 _ _ _ Hr)).
Qed.
Lemma REN_step X D G (u : X ⊑ D) (w : D ⊑ G) x (r : env G) r' r1 : okenv r -> REN w x r r' -> sim (rste u r') r1 -> sim (rste (u ∘ w) r) (fun n => r1 (x n)).
Proof. intros Hr H H1 n; exact (eqE_trans _ _ _ _ (eqE_sym _ _ _ (rstE_comp _ _ _ u w _ (Hr n))) (eqE_trans _ _ _ _ (eqE_rst _ _ u _ _ (H n)) (H1 (x n)))). Qed.
Lemma STB_gen D G (w : D ⊑ G) r r' t t' {σ} V (c : bcode σ G V) v : wf c -> STB r t c v ->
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
split; [exact (e_r Hcw A)|]; intros X u r1 Hu; pose proof (Q_rst _ _ _ _ _ _ u Hcw) as Hcu.
exact (e_trans Hcu Hcu (e_sym Hcu (T_rst _ _ _ _ _ _ u _ _ _ _ Hcw A)) (B X u r1 Hu)).
Qed.
Lemma STB_ren D G (w : D ⊑ G) x r r' t {σ} V (c : bcode σ G V) v {σ'} V' (c' : bcode σ' D V') v' : okenv r -> okenv r' -> wf c -> REN w x r r' -> STB r t c v ->
  EQ (Rh w (inst r t)) (rc w c) (res c w v) c' v' -> STB r' (ren_term x t) c' v'.
Proof.
intros Hr Hr' Hc H Ht He; refine (STB_eq _ _ _ _ _ _ _ _ _ (STB_gen _ _ w r _ t _ _ _ _ Hc Ht _ Hr') _).
- intros X u r1 Hu; exists (fun n => r1 (x n)); split; [now apply (REN_step _ _ _ u w x r r')|apply inst_x].
- pose proof (Q_rst _ _ _ _ _ _ w Hc) as Hcw; refine (EQ_tm _ _ _ _ _ _ _ _ _ _ _ He Hcw _).
  rewrite inst_x; exact (proj2 Ht D w (fun n => r' (x n)) H).
Qed.

(** * Numerals: a term determines its value *)
Lemma nrel_uniq G v : forall v' t t' t'', nrel G v t t' -> nrel G v' t t'' -> v = v'.
Proof.
assert (Z : forall t a b, [t ⤳* a] -> [t ⤳* b] -> whnf a -> whnf b -> a = b) by (intros; now apply (Basics.wh_det t)).
induction v as [|v IH|]; intros v' t t' t''; destruct v' as [|v'|]; cbn; try reflexivity.
- intros (_&_&[H]&_) (_&_&m&_&[K]&_); discriminate (Z _ _ _ H K ltac:(constructor) ltac:(constructor)).
- intros (_&_&[H]&_) [m m' _ _ K _ W _]; pose proof (Z _ _ _ H K ltac:(constructor) ltac:(now constructor)); subst; inversion W.
- intros (_&_&m&_&[H]&_) (_&_&[K]&_); discriminate (Z _ _ _ H K ltac:(constructor) ltac:(constructor)).
- intros (_&_&m&m'&[H]&_&L) (_&_&n&n'&[K]&_&L'); pose proof (Z _ _ _ H K ltac:(constructor) ltac:(constructor)) as e; injection e; intros; subst; f_equal; now apply (IH _ n m' n').
- intros (_&_&n&_&[H]&_) [m m' _ _ K _ W _]; pose proof (Z _ _ _ H K ltac:(constructor) ltac:(now constructor)); subst; inversion W.
- intros [m m' _ _ K _ W _] (_&_&[H]&_); pose proof (Z _ _ _ H K ltac:(constructor) ltac:(now constructor)); subst; inversion W.
- intros [m m' _ _ K _ W _] (_&_&n&_&[H]&_); pose proof (Z _ _ _ H K ltac:(constructor) ltac:(now constructor)); subst; inversion W.
Qed.

(** * Products *)
Notation cPi G G0 w0 so a f := (cP U_leaf G G0 w0 so _ a _ _ f).
Notation cSg G G0 w0 a f := (cG U_leaf G G0 w0 _ a _ _ f).
Notation dv0 c := (dv U_leaf c _ hid).
Lemma Q_l_iff {σ} G V (c : bcode σ G V) X {σ'} V' (c' : bcode σ' X V') (w : X ⊑ G) : Q (rc w c) c' <-> Eq (rl U_leaf c _ _ c') X w hid.
Proof. destruct c, c'; reflexivity. Qed.
Lemma T_l_iff {σ} G V (c : bcode σ G V) X {σ'} V' (c' : bcode σ' X V') (w : X ⊑ G) t v t' v' : T (rc w c) c' t v t' v' <-> E (rl U_leaf c _ _ c') X w hid t v t' v'.
Proof. destruct c, c'; reflexivity. Qed.
Lemma EQ_rcc {σ} G V (c : bcode σ G V) D (w : D ⊑ G) X (u : X ⊑ D) t v : wf (rc w c) -> T (rc w c) (rc w c) t v t v ->
  EQ (Rh u t) (rc u (rc w c)) (res (rc w c) u v) (rc (u ∘ w) c) (res (rc w c) u v).
Proof.
intros H K; pose proof (Q_rst _ _ _ _ _ _ u H) as H'; pose proof (T_rst _ _ _ _ _ _ u _ _ _ _ H K) as K'.
unfold EQ; destruct c; exact (conj H' K').
Qed.
Lemma Q_rcc {σ} G V (c : bcode σ G V) D (w : D ⊑ G) X (u : X ⊑ D) : wf (rc w c) -> Q (rc u (rc w c)) (rc (u ∘ w) c).
Proof. intros H; pose proof (Q_rst _ _ _ _ _ _ u H) as H'; destruct c; exact H'. Qed.
Lemma Q_hid {σ} G V (c : bcode σ G V) : wf c -> Q (rc hid c) c. Proof. intros H; destruct c; exact H. Qed.
Lemma EQ_hidl G t {σ} V (c : bcode σ G V) v {σ'} V' (c' : bcode σ' G V') v' : EQ t c v c' v' -> EQ (Rh (@hid G) t) (rc hid c) (res c hid v) c' v'.
Proof.
intros H; rewrite Rh_id; refine (EQ_trans _ _ _ _ _ _ _ _ _ _ _ H); destruct (EQ_l _ _ _ _ _ _ _ H) as [H1 H2]; now apply EQ_hid.
Qed.

Lemma T_e {σ G V} (c : bcode σ G V) {σ' G' V'} (c' : bcode σ' G' V') {X} {w : X ⊑ G} {w' : X ⊑ G'} {t v t' v'} :
  T (rc w c) (rc w' c') t v t' v' -> E (rl U_leaf c _ _ c') X w w' t v t' v'.
Proof. apply T_iff. Qed.

Lemma Q_e {σ G V} (c : bcode σ G V) {σ' G' V'} (c' : bcode σ' G' V') {X} {w : X ⊑ G} {w' : X ⊑ G'} : Q (rc w c) (rc w' c') -> Eq (rl U_leaf c _ _ c') X w w'.
Proof. apply Q_iff. Qed.
Lemma Q_i {σ G V} (c : bcode σ G V) {σ' G' V'} (c' : bcode σ' G' V') {X} {w : X ⊑ G} {w' : X ⊑ G'} : Eq (rl U_leaf c _ _ c') X w w' -> Q (rc w c) (rc w' c').
Proof. apply Q_iff. Qed.
Lemma T_i {σ G V} (c : bcode σ G V) {σ' G' V'} (c' : bcode σ' G' V') {X} {w : X ⊑ G} {w' : X ⊑ G'} {t v t' v'} :
  E (rl U_leaf c _ _ c') X w w' t v t' v' -> T (rc w c) (rc w' c') t v t' v'.
Proof. apply T_iff. Qed.

(* the validity proof given to a function does not matter: all the lemmas below are for arbitrary ones *)
Lemma K_hid {σa G0 Va} (a : bcode σa G0 Va) (Ka : KT Va) X (w : X ⊑ G0) b v : Ka X w b v -> Ka X (hid ∘ w) (Rh (@hid X) b) (rv U_leaf a X w X hid v).
Proof.
intros k; rewrite Rh_id; refine (eq_ind _ (fun z : Va X w => Ka X w b z) k _ _); destruct a; try reflexivity; symmetry; apply (Lr_id U_leaf).
Qed.
Section Pi.
Context {G G0 : context} (w0 : G ⊑ G0) (so : sort) {Va} (a : bcode so G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)).
Context {G0' : context} (w0' : G ⊑ G0') (so' : sort) {Va'} (a' : bcode so' G0' Va') {Ka' : KT Va'} {Vf' : forall D (w : D ⊑ G0') (b : term) (v : Va' D w) (k : Ka' D w b v) X, X ⊑ D -> Type}
  (f' : forall D (w : D ⊑ G0') b (v : Va' D w) (k : Ka' D w b v), bcode set D (Vf' D w b v k)).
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
Context {G G0 : context} (w0 : G ⊑ G0) (so : sort) {Va} (a : bcode so G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)).
Notation P := (cPi G G0 w0 so a f).
(* the domain of the codomain is validity *)
Definition Kok := forall X (u : X ⊑ G) b v, Ka X (u ∘ w0) b v <-> okE (Ent b (rc (u ∘ w0) a) v).
Lemma pi_K : wf P -> Kok.
Proof.
intros (_&Ha&S&_) X u b v; pose proof (Kl U_leaf _ a Ka (laws U_leaf a) Ha S X u b v) as H; split; intros K.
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
Arguments Kok {G G0} w0 {so Va} a Ka.

Lemma Kok_vK G G0 (w0 : G ⊑ G0) {σa} Va (a : bcode σa G0 Va) : Eq (rl U_leaf a _ _ a) G w0 w0 -> Kok w0 a (vK a).
Proof.
intros Ha X u b v; split; intros K; [split; [exact (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ u Ha))|exact (T_i a a K)]|exact (T_e a a (proj2 K))].
Qed.

Section Pi3.
Context {G G0 : context} (w0 : G ⊑ G0) (so : sort) {Va} (a : bcode so G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)).
Context {G0' : context} (w0' : G ⊑ G0') {Va'} (a' : bcode so G0' Va') {Ka' : KT Va'} {Vf' : forall D (w : D ⊑ G0') (b : term) (v : Va' D w) (k : Ka' D w b v) X, X ⊑ D -> Type}
  (f' : forall D (w : D ⊑ G0') b (v : Va' D w) (k : Ka' D w b v), bcode set D (Vf' D w b v k)).
Notation P := (cPi G G0 w0 so a f). Notation P' := (cPi G G0' w0' so a' f').
(* it is enough to compare codomains, and functions, at the identity *)
Lemma pi_Q_intro : Q (rc w0 a) (rc w0' a') -> Kok w0 a Ka -> Kok w0' a' Ka' -> fnat w0 so a f -> fnat w0' so a' f' ->
  (forall X (u : X ⊑ G) b v b' v', T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k', Q (f X (u ∘ w0) b v k) (f' X (u ∘ w0') b' v' k')) -> Q P P'.
Proof.
intros Ha Hk Hk' Hf Hf' H; apply (Q_e a a') in Ha; pose proof (q_l Ha) as Hal; pose proof (q_r Ha) as Har; split; [reflexivity|split; [exact Ha|split]].
{ exact (Ks_of U_leaf _ a (laws U_leaf a) Hal Ha (Kok_E _ _ _ Hal Hk) (Kok_E _ _ _ Har Hk')). }
intros X u b v b' v' Hb Y y k k1 k' k1'; cbv zeta.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u Ha) as Hu.
assert (O : okE (Ent b (rc (u ∘ w0) a) v)) by (split; [apply (Q_i a a); exact (q_l Hu)|apply (T_i a a); exact (e_l Hu Hb)]).
assert (O' : okE (Ent b' (rc (u ∘ w0') a') v')) by (split; [apply (Q_i a' a'); exact (q_r Hu)|apply (T_i a' a'); exact (e_r Hu Hb)]).
pose proof (Hf _ _ _ _ O Y y k k1) as N; pose proof (Hf' _ _ _ _ O' Y y k' k1') as N'; pose proof (T_i a a' (w := u ∘ w0) (w' := u ∘ w0') Hb) as Hb'.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y (H X u _ _ _ _ Hb' k k')) as M.
split; [exact M|split; [exact (q_trans M N')|split; [exact (q_trans (q_sym N) M)|exact (q_trans (q_sym N) (q_trans M N'))]]].
Qed.
Lemma pi_T_intro t g t' g' : Q P P' -> T P P t g t g -> T P' P' t' g' t' g' ->
  (forall X (u : X ⊑ G) b v b' v', T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k',
     T (f X (u ∘ w0) b v k) (f' X (u ∘ w0') b' v' k') (tApp (Rh u t) b so) (g X u b v k) (tApp (Rh u t') b' so) (g' X u b' v' k')) -> T P P' t g t' g'.
Proof.
intros HQ Hg Hg' H X u b v b' v' Hb Y y k k1 k' k1'; cbv zeta.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u (proj1 (proj2 HQ))) as Hu.
assert (O : okE (Ent b (rc (u ∘ w0) a) v)) by (split; [apply (Q_i a a); exact (q_l Hu)|apply (T_i a a); exact (e_l Hu Hb)]).
assert (O' : okE (Ent b' (rc (u ∘ w0') a') v')) by (split; [apply (Q_i a' a'); exact (q_r Hu)|apply (T_i a' a'); exact (e_r Hu Hb)]).
pose proof (pi_fnat _ _ _ _ (q_l HQ) _ _ _ _ O Y y k k1) as N; pose proof (pi_fnat _ _ _ _ (q_r HQ) _ _ _ _ O' Y y k' k1') as N'.
pose proof (pi_gnat _ _ _ _ _ _ _ _ _ _ _ y Hg O k k1) as K; pose proof (pi_gnat _ _ _ _ _ _ _ _ _ _ _ y Hg' O' k' k1') as K'; pose proof (T_i a a' (w := u ∘ w0) (w' := u ∘ w0') Hb) as Hb'.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y (pi_Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ Hb' k k')) as M.
pose proof (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ (pi_Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ Hb' k k') (H X u _ _ _ _ Hb' k k')) as L.
split; [exact L|split; [exact (e_trans M N' L K')|split; [exact (e_trans (q_sym N) M (e_sym N K) L)|]]].
exact (e_trans (q_sym N) (q_trans M N') (e_sym N K) (e_trans M N' L K')).
Qed.
End Pi3.

(** * Pairs *)
Lemma sg_P {G G0} {w0 : G ⊑ G0} {Va} {a : bcode set G0 Va} {Ka : KT Va} {Vf} {f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)}
  {G0'} {w0' : G ⊑ G0'} {Va'} {a' : bcode set G0' Va'} {Ka' : KT Va'} {Vf'} {f' : forall D (w : D ⊑ G0') b (v : Va' D w) (k : Ka' D w b v), bcode set D (Vf' D w b v k)} :
  Q (cSg G G0 w0 a f) (cSg G G0' w0' a' f') -> Q (cPi G G0 w0 set a f) (cPi G G0' w0' set a' f').
Proof. exact (fun H => H). Qed.
Section Sg.
Context {G G0 : context} (w0 : G ⊑ G0) {Va} (a : bcode set G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)).
Context {G0' : context} (w0' : G ⊑ G0') {Va'} (a' : bcode set G0' Va') {Ka' : KT Va'} {Vf' : forall D (w : D ⊑ G0') (b : term) (v : Va' D w) (k : Ka' D w b v) X, X ⊑ D -> Type}
  (f' : forall D (w : D ⊑ G0') b (v : Va' D w) (k : Ka' D w b v), bcode set D (Vf' D w b v k)).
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
assert (k1 : Ka G (hid ∘ hid ∘ w0) (Rh (@hid G) b) (g1 g G (hid ∘ hid))) by (rewrite Rh_id; exact k); assert (k1' : Ka' G (hid ∘ hid ∘ w0') (Rh (@hid G) b') (g1 g' G (hid ∘ hid))) by (rewrite Rh_id; exact k').
assert (q1 : gR g G (hid ∘ hid) (Rh (@hid G) b)) by (rewrite Rh_id; exact q); assert (q1' : gR g' G (hid ∘ hid) (Rh (@hid G) b')) by (rewrite Rh_id; exact q').
split; [exact (proj1 (G_E4 U_leaf w0 a Ka f (laws _ a) (fun D w b v k => laws _ (f D w b v k)) G hid _ _ w0' _ a' _ _ f' hid HQ _ _ _ _ (proj1 HT) G hid b b' Hc Hc' G hid k k1 k' k1'))|].
pose proof (proj1 (proj2 (proj2 (proj2 HT)) G hid b b' Hc Hc' G hid k k1 k' k1' q q1 q' q1')) as M; cbv zeta in M; change (@hid G ∘ hid) with (@hid G) in M; rewrite !Rh_id in M; exact (E_hidv _ _ _ _ _ _ _ M).
Qed.
End Sg.
Section Sg2.
Context {G G0 : context} (w0 : G ⊑ G0) {Va} (a : bcode set G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)).
Notation P := (cSg G G0 w0 a f).
Lemma sg_a : wf P -> wf (rc w0 a). Proof. intros H; exact (proj2 (pi_dom _ _ _ _ _ _ _ _ (sg_P H)) G hid). Qed.
Lemma sg_kb {b v} : wf P -> T (rc w0 a) (rc w0 a) b v b v -> Ka G w0 b v.
Proof. intros H K; exact (proj2 (pi_K _ _ _ _ (sg_P H) G hid _ _) (conj (sg_a H) K)). Qed.
Lemma sg_k {t g} : wf P -> T P P t g t g -> Ka G w0 (tFst t) (g1 g G hid). Proof. intros H K; exact (sg_kb H (sg_A _ _ _ _ _ _ K)). Qed.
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
split; [apply Q_l_iff; exact (proj1 (proj2 (G_E4 U_leaf w0 a Ka f (laws _ a) (fun D w b v k => laws _ (f D w b v k)) G hid _ _ w0 _ a _ _ f hid H _ _ _ _ (proj1 HT) G hid _ _ Hc Hc' D w k k1 k k1)))|].
apply T_l_iff; exact (proj1 (proj2 (proj2 (proj2 (proj2 HT)) G hid _ _ Hc Hc' D w k k1 k k1 q q1 q q1))).
Qed.
End Sg2.
Section Sg3.
Context {G G0 : context} (w0 : G ⊑ G0) {Va} (a : bcode set G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)).
Context {G0' : context} (w0' : G ⊑ G0') {Va'} (a' : bcode set G0' Va') {Ka' : KT Va'} {Vf' : forall D (w : D ⊑ G0') (b : term) (v : Va' D w) (k : Ka' D w b v) X, X ⊑ D -> Type}
  (f' : forall D (w : D ⊑ G0') b (v : Va' D w) (k : Ka' D w b v), bcode set D (Vf' D w b v k)).
Notation P := (cSg G G0 w0 a f). Notation P' := (cSg G G0' w0' a' f').
Let La := laws U_leaf a. Let Lf := (fun D w b v k => laws U_leaf (f D w b v k)).
Let La' := laws U_leaf a'. Let Lf' := (fun D w b v k => laws U_leaf (f' D w b v k)).
(* it is enough to compare the projections, at the identity *)
Lemma sg_T_intro t g t' g' : Q P P' -> T P P t g t g -> T P' P' t' g' t' g' -> T (rc w0 a) (rc w0' a') (tFst t) (g1 g G hid) (tFst t') (g1 g' G hid) ->
  (forall k q k' q', T (f G w0 (tFst t) (g1 g G hid) k) (f' G w0' (tFst t') (g1 g' G hid) k') (tSnd t) (g2 g G hid (tFst t) k q) (tSnd t') (g2 g' G hid (tFst t') k' q')) -> T P P' t g t' g'.
Proof.
intros HQ Hg Hg' M0 H; assert (Hl : wf P) by exact (q_l (c1 := P) (c2 := P') HQ); assert (Hr : wf P') by exact (q_r (c1 := P) (c2 := P') HQ).
assert (Qa : forall X (u : X ⊑ G), Eq (rl U_leaf a _ _ a') X (u ∘ w0) (u ∘ w0')) by (intros X u; exact (Eq_rst _ _ _ _ _ _ _ _ _ u (proj1 (proj2 HQ)))).
assert (M : forall X (u : X ⊑ G), E (rl U_leaf a _ _ a') X (u ∘ w0) (u ∘ w0') (tFst (Rh u t)) (g1 g X u) (tFst (Rh u t')) (g1 g' X u)).
{ intros X u; destruct (sg_N1 _ _ _ Hl Hg X u) as [R1 R2], (sg_N1 _ _ _ Hr Hg' X u) as [R1' R2'].
  pose proof (Q_rst _ _ _ _ _ _ u (Q_i a a' (proj1 (proj2 HQ)))) as Z; pose proof (T_rst _ _ _ _ _ _ u _ _ _ _ (Q_i a a' (proj1 (proj2 HQ))) M0) as Z'.
  exact (T_e a a' (e_trans (q_sym R1) (q_trans Z R1') (e_sym R1 R2) (e_trans Z R1' Z' R2'))). }
assert (k0 := sg_k _ _ _ Hl Hg); assert (q0 := sg_q _ _ _ _ _ _ Hg (sg_A _ _ _ _ _ _ Hg)); assert (k0' := sg_k _ _ _ Hr Hg'); assert (q0' := sg_q _ _ _ _ _ _ Hg' (sg_A _ _ _ _ _ _ Hg')).
assert (QF : forall X (u : X ⊑ G) k k', Q (f X (u ∘ w0) (tFst (Rh u t)) (g1 g X u) k) (f' X (u ∘ w0') (tFst (Rh u t')) (g1 g' X u) k')).
{ intros X u; exact (pi_Q w0 set a f w0' set a' f' X u _ _ _ _ (sg_P HQ) (T_i a a' (M X u))). }
assert (N : forall X (u : X ⊑ G) k q k' q', T (f X (u ∘ w0) (tFst (Rh u t)) (g1 g X u) k) (f' X (u ∘ w0') (tFst (Rh u t')) (g1 g' X u) k')
   (tSnd (Rh u t)) (g2 g X u (tFst (Rh u t)) k q) (tSnd (Rh u t')) (g2 g' X u (tFst (Rh u t')) k' q')).
{ intros X u k q k' q'; destruct (sg_N2 _ _ _ Hl Hg k0 q0 X u k q) as [R1 R2], (sg_N2 _ _ _ Hr Hg' k0' q0' X u k' q') as [R1' R2'].
  pose proof (QF G hid) as QG; change (@hid G ∘ w0) with w0 in QG; change (@hid G ∘ w0') with w0' in QG; rewrite !Rh_id in QG; specialize (QG k0 k0').
  pose proof (Q_rst _ _ _ _ _ _ u QG) as Z; pose proof (T_rst _ _ _ _ _ _ u _ _ _ _ QG (H k0 q0 k0' q0')) as Z'.
  exact (e_trans (q_sym R1) (q_trans Z R1') (e_sym R1 R2) (e_trans Z R1' Z' R2')). }
pose proof Hg as (A&B&B'&C); pose proof Hg' as (A'&D&D'&C').
split; [|split; [|split]].
- intros X u Y y; pose proof (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ (Qa X u) (M X u)) as M1; pose proof (M Y (y ∘ u)) as M4; cbv zeta; rewrite !(FR y u) in *.
  destruct (A X u Y y) as (_&A2&_), (A' X u Y y) as (_&_&A3&_); cbv zeta in *; rewrite !(FR y u) in *; pose proof (Qa Y (y ∘ u)) as q.
  split; [exact M1|split; [exact (e_trans (q_l q) q A2 M4)|split; [exact (e_trans q (q_r q) M4 A3)|exact M4]]].
- intros X u b Hb; apply (B X u b); exact (e_trans (Qa X u) (q_sym (Qa X u)) Hb (e_sym (Qa X u) (M X u))).
- intros X u b Hb; apply (D' X u b); exact (e_trans (q_sym (Qa X u)) (Qa X u) (e_sym (Qa X u) (M X u)) Hb).
- intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; pose proof (Qa X u) as qa; pose proof (M X u) as MX.
  pose proof (e_trans qa (q_sym qa) Hb (e_sym qa MX)) as Nb; pose proof (e_trans (q_sym qa) qa (e_sym qa MX) Hb') as Nb'.
  pose proof (e_l qa MX) as Nt; pose proof (e_r qa MX) as Nt'; pose proof (M Y (y ∘ u)) as MY; rewrite !(FR y u) in MY.
  assert (kt : Ka X (u ∘ w0) (tFst (Rh u t)) (g1 g X u)) by (apply (pi_K _ _ _ _ (sg_P Hl)); exact (conj (Q_i a a (q_l qa)) (T_i a a Nt))).
  assert (kt' : Ka' X (u ∘ w0') (tFst (Rh u t')) (g1 g' X u)) by (apply (pi_K _ _ _ _ (sg_P Hr)); exact (conj (Q_i a' a' (q_r qa)) (T_i a' a' Nt'))).
  assert (kty : Ka Y (y ∘ u ∘ w0) (Rh y (tFst (Rh u t))) (g1 g Y (y ∘ u))) by (apply (pi_K _ _ _ _ (sg_P Hl) Y (y ∘ u)); exact (conj (Q_i a a (q_l (Qa Y (y ∘ u)))) (T_i a a (e_l (Qa Y (y ∘ u)) MY)))).
  assert (kty' : Ka' Y (y ∘ u ∘ w0') (Rh y (tFst (Rh u t'))) (g1 g' Y (y ∘ u))) by (apply (pi_K _ _ _ _ (sg_P Hr) Y (y ∘ u)); exact (conj (Q_i a' a' (q_r (Qa Y (y ∘ u)))) (T_i a' a' (e_r (Qa Y (y ∘ u)) MY)))).
  pose proof (B X u _ Nt) as qt; pose proof (D X u _ Nt') as qt'.
  assert (qty : gR g Y (y ∘ u) (Rh y (tFst (Rh u t)))) by (rewrite <- FR; exact (B Y (y ∘ u) _ (e_l (Qa Y (y ∘ u)) (M Y (y ∘ u))))).
  assert (qty' : gR g' Y (y ∘ u) (Rh y (tFst (Rh u t')))) by (rewrite <- FR; exact (D Y (y ∘ u) _ (e_r (Qa Y (y ∘ u)) (M Y (y ∘ u))))).
  destruct (C X u b _ Nb Nt Y y k k1 kt kty q q1 qt qty) as (C1&_&C3&_), (G_E4 U_leaf w0 a Ka f La Lf G hid _ _ w0 _ a _ _ f hid Hl _ _ _ _ (proj1 Hg) X u _ _ Nb Nt Y y k k1 kt kty) as (F1&_&F3&_).
  destruct (C' X u _ b' Nt' Nb' Y y kt' kty' k' k1' qt' qty' q' q1') as (O1&O2&_), (G_E4 U_leaf w0' a' Ka' f' La' Lf' G hid _ _ w0' _ a' _ _ f' hid Hr _ _ _ _ (proj1 Hg') X u _ _ Nt' Nb' Y y kt' kty' k' k1') as (H1&H2&_).
  pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y (QF X u kt kt')) as Fm; pose proof (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ (QF X u kt kt') (N X u kt qt kt' qt')) as Cm; rewrite <- !SR in Cm; cbv zeta in *.
  split; [exact (e_trans F1 (q_trans Fm H1) C1 (e_trans Fm H1 Cm O1))|split; [exact (e_trans F1 (q_trans Fm H2) C1 (e_trans Fm H2 Cm O2))|split;
    [exact (e_trans F3 (q_trans Fm H1) C3 (e_trans Fm H1 Cm O1))|exact (e_trans F3 (q_trans Fm H2) C3 (e_trans Fm H2 Cm O2))]]].
Qed.
End Sg3.

