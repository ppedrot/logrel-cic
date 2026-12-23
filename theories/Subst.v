(* The substitution lemma for the logical relation over dependent codes. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Import LR.

Polymorphic Lemma Q_step {σ} G V (c : bcode σ G V) X (w : X ⊑ G) {σ'} V' (c' : bcode σ' X V') Y (y : Y ⊑ X) {σ''} V'' (c'' : bcode σ'' Y V'') :
  Q (rc w c) c' -> Q (rc y c') c'' -> Q (rc (y ∘ w) c) c''.
Proof.
intros H H'; pose proof (Q_rst _ _ _ _ _ _ y H) as K; pose proof (Q_rcc _ _ c _ w _ y (q_l H)) as L.
exact (q_trans (q_sym L) (q_trans K H')).
Qed.
Polymorphic Lemma Q_hidl {σ} G V (c : bcode σ G V) {σ'} V' (c' : bcode σ' G V') : Q c c' -> Q (rc hid c) c'.
Proof. intros H; exact (q_trans (Q_hid _ _ c (q_l H)) H). Qed.

(** * Codes at which variables may be substituted *)
(* the principle for one variable *)
Definition DS G {s0 V0} (d : bcode s0 G V0) : Prop := forall (r : env G) u v, okenv r -> VAL G r u _ d v -> STB r u d v ->
  forall t {σ} V (c : bcode σ G V) g, VAL G (cons (Ent (inst r u) d v) (rste hid r)) t _ c g -> VAL G r t[u..] _ c g.
(* it holds at the domain of all products to which a restriction of the code is equivalent, hereditarily in codomains and components *)
Inductive HS : forall {σ} G V, bcode σ G V -> Prop := | HSi {σ} G V (c : bcode σ G V) :
  (forall X (w : X ⊑ G) G0 (w0 : X ⊑ G0) so Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)),
     Q (rc w c) (cPi X G0 w0 so a f) -> DS X (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS X _ (f X w0 b v k)) ->
  (forall X (w : X ⊑ G) G0 (w0 : X ⊑ G0) Va (a : bcode set G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)),
     Q (rc w c) (cSg X G0 w0 a f) -> HS X _ (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS X _ (f X w0 b v k)) -> HS G V c.
Lemma HS_Q {σ} G V (c : bcode σ G V) {σ'} V' (c' : bcode σ' G V') : HS G V c -> Q c c' -> HS G V' c'.
Proof.
destruct 1 as [σ G V c H Hg]; intros Hc; constructor; [intros X w G0 w0 so Va a Ka Vf f HP|intros X w G0 w0 Va a Ka Vf f HP].
- exact (H X w G0 w0 so Va a Ka Vf f (q_trans (Q_rst _ _ _ _ _ _ w Hc) HP)).
- exact (Hg X w G0 w0 Va a Ka Vf f (q_trans (Q_rst _ _ _ _ _ _ w Hc) HP)).
Qed.
Lemma HS_pi G G0 (w0 : G ⊑ G0) so Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) :
  wf (cPi G G0 w0 so a f) -> HS G _ (cPi G G0 w0 so a f) -> DS G (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS G _ (f G w0 b v k).
Proof.
assert (K : forall {σ} V (c : bcode σ G V), HS G V c -> Q c (cPi G G0 w0 so a f) -> DS G (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS G _ (f G w0 b v k)).
{ destruct 1 as [σ G V c H _]; intros HP; exact (H G hid G0 w0 so Va a Ka Vf f (q_trans (Q_hid _ _ c (q_l HP)) HP)). }
intros Hc H; exact (K _ _ _ H Hc).
Qed.
Lemma HS_sg G G0 (w0 : G ⊑ G0) Va (a : bcode set G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) :
  wf (cSg G G0 w0 a f) -> HS G _ (cSg G G0 w0 a f) -> HS G _ (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS G _ (f G w0 b v k).
Proof.
assert (K : forall {σ} V (c : bcode σ G V), HS G V c -> Q c (cSg G G0 w0 a f) -> HS G _ (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS G _ (f G w0 b v k)).
{ destruct 1 as [σ G V c _ H]; intros HP; exact (H G hid G0 w0 Va a Ka Vf f (q_trans (Q_hid _ _ c (q_l HP)) HP)). }
intros Hc H; exact (K _ _ _ H Hc).
Qed.
Lemma HS_rc {σ} G V (c : bcode σ G V) D (w : D ⊑ G) : wf c -> HS G V c -> HS D _ (rc w c).
Proof.
intros Hc; destruct 1 as [σ G V c H Hg]; constructor; [intros X u G0 w0 so Va a Ka Vf f HP|intros X u G0 w0 Va a Ka Vf f HP].
- exact (H X (u ∘ w) G0 w0 so Va a Ka Vf f (q_trans (q_sym (Q_rcc _ _ c _ w _ u (Q_rst _ _ _ _ _ _ w Hc))) HP)).
- exact (Hg X (u ∘ w) G0 w0 Va a Ka Vf f (q_trans (q_sym (Q_rcc _ _ c _ w _ u (Q_rst _ _ _ _ _ _ w Hc))) HP)).
Qed.

(** * Substitutions *)
Definition shs {G} (o : option (ent G)) s := match o with None => s | Some _ => up_term_term s end.
(* a variable is renamed, or replaced by a term with the same value, at a code satisfying [HS] *)
Definition SUB {G} (s : nat -> term) (r r' : env G) := forall n, inst r' (s n) = et (r n) /\
  ((exists m, s n = tRel m /\ eqE (r n) (r' m)) \/ (HS G _ (ec (r n)) /\ VAL G r' (s n) _ (ec (r n)) (ev (r n)) /\ STB r' (s n) (ec (r n)) (ev (r n)))).
Lemma SUB_inst G s (r r' : env G) t : SUB s r r' -> inst r' (subst_term s t) = inst r t.
Proof. intros H; unfold inst; rewrite substSubst_term; apply ext_term; intros n; apply H. Qed.
(* environments related to a restriction of [r'] give environments related to a restriction of [r] *)
Lemma sub_env G s (r r' : env G) : okenv r -> SUB s r r' -> forall X (u : X ⊑ G) r1, sim (rste u r') r1 ->
  sim (rste u r) (fun n => Ent (inst r1 (s n)) (rc u (ec (r n))) (res (ec (r n)) u (ev (r n)))).
Proof.
intros Hr H X u r1 Hu n; destruct (Hr n) as [Hw Ho]; split; [exact (Q_rst _ _ _ _ _ _ u Hw)|]; cbn [et ec ev].
destruct (H n) as [E1 [(m&E2&E3)|(_&_&E3)]].
- rewrite E2; destruct (eqE_trans _ _ _ _ (eqE_rst _ _ u _ _ E3) (Hu m)) as [K1 K2]; exact (mix2 K1 K2).
- pose proof (proj2 E3 X u r1 Hu) as K; rewrite E1 in K; exact K.
Qed.
Lemma STB_sub G s (r r' : env G) t {σ} V (c : bcode σ G V) v : okenv r -> okenv r' -> SUB s r r' -> wf c -> STB r t c v -> STB r' (subst_term s t) c v.
Proof.
intros Hr Hr' H Hc Ht.
refine (STB_eq _ _ _ _ _ _ _ _ _ (STB_gen _ _ hid r r' t _ _ _ _ Hc Ht _ Hr') _).
- intros X u r1 Hu; eexists; split; [exact (sub_env _ _ _ _ Hr H _ _ _ Hu)|unfold inst; rewrite substSubst_term; now apply ext_term].
- rewrite (SUB_inst _ _ _ _ _ H); exact (EQ_hid _ _ _ _ Hc (proj1 Ht)).
Qed.
Lemma CVS_sub G s (r r' : env G) t : okenv r -> SUB s r r' -> CVS r t -> CVS r' (subst_term s t).
Proof.
intros Hr H Ht X u r1 Hu; rewrite (SUB_inst _ _ _ _ _ H).
pose proof (Ht X u (fun n => Ent (inst r1 (s n)) (rc u (ec (r n))) (res (ec (r n)) u (ev (r n)))) (sub_env _ _ _ _ Hr H _ _ _ Hu)) as K.
unfold inst at 2; rewrite substSubst_term; exact K.
Qed.
Lemma SC_sub G s (r r' : env G) t : okenv r -> SUB s r r' -> SC r t -> SC r' (subst_term s t).
Proof.
intros Hr H Ht X u r1 Hu.
pose proof (Ht X u (fun n => Ent (inst r1 (s n)) (rc u (ec (r n))) (res (ec (r n)) u (ev (r n)))) (sub_env _ _ _ _ Hr H _ _ _ Hu)) as K.
unfold inst; rewrite substSubst_term; exact K.
Qed.
Lemma CID_sub G s (r r' : env G) x y : okenv r -> SUB s r r' -> CID r x y -> CID r' (subst_term s x) (subst_term s y).
Proof. intros Hr H (Hx&Hy&K); split; [exact (CVS_sub _ _ _ _ _ Hr H Hx)|split; [exact (CVS_sub _ _ _ _ _ Hr H Hy)|now rewrite !(SUB_inst _ _ _ _ _ H)]]. Qed.
Lemma NID_sub G s (r r' : env G) x y : okenv r -> SUB s r r' -> NID r x y -> NID r' (subst_term s x) (subst_term s y).
Proof. intros Hr H (Hx&Hy&K); split; [exact (CVS_sub _ _ _ _ _ Hr H Hx)|split; [exact (CVS_sub _ _ _ _ _ Hr H Hy)|now rewrite !(SUB_inst _ _ _ _ _ H)]]. Qed.
Lemma red_sub G (r r' : env G) s A o A' : okenv r -> okenv r' -> SUB s r r' -> red r A o A' -> red r' (subst_term s A) o (subst_term (shs o s) A').
Proof.
intros Hr Hr' Hs; assert (Hi := fun t => SUB_inst G s r r' t Hs).
assert (HN : forall n v, NRS r n v -> NRS r' (subst_term s n) v) by (intros n v Hn; exact (STB_sub _ _ _ _ _ _ (cN U_leaf G) v Hr Hr' Hs I Hn)).
induction 1; cbn [shs].
- replace (subst_term s t[a..]) with ((subst_term (up_term_term s) t)[(subst_term s a)..]) by now asimpl.
  constructor.
- replace (subst_term (shs o s) (tApp f' (sh o u) s0)) with (tApp (subst_term (shs o s) f') (sh o (subst_term s u)) s0); [now constructor|].
  destruct o; cbn; now rewrite ?Basics.shf_sub.
- constructor; now apply HN.
- replace (subst_term (up_term_term s) (stp s0 P a b)) with (stp s0 (subst_term (up_term_term s) P) (subst_term s a) (subst_term s b)).
  + constructor; [now apply HN|now rewrite Hi].
  + unfold stp; cbn; now rewrite !Basics.shf_sub, Basics.shf_up_sub.
- constructor; exact (CID_sub _ _ _ _ _ _ Hr Hs H).
- constructor.
- constructor.
- now constructor.
- now constructor.
Qed.
Lemma REN_shift D G (w : D ⊑ G) e (r : env G) : okenv r -> REN w shift r (cons e (rste w r)).
Proof. intros H n; apply eqE_rst, H. Qed.
Lemma VAL_wk D G (w : D ⊑ G) e (r : env G) t {σ} V (c : bcode σ G V) v : okenv r -> okE e -> wf c -> STB r t c v -> VAL G r t _ c v ->
  VAL D (cons e (rste w r)) (shf t) _ (rc w c) (res c w v) /\ STB (cons e (rste w r)) (shf t) (rc w c) (res c w v).
Proof.
intros Hr He Hc Hs Ht; assert (Ho : okenv (cons e (rste w r))) by (apply sim_cons; [exact He|now apply sim_rst]).
pose proof (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Hc (proj1 Hs))) as E.
split; [exact (proj2 (proj2 renaming) _ _ _ _ _ _ _ Ht _ w shift _ _ _ _ _ Hr Ho (REN_shift _ _ w e _ Hr) E)|].
exact (STB_ren _ _ w shift r _ t _ _ _ _ _ _ Hr Ho Hc (REN_shift _ _ w e _ Hr) Hs E).
Qed.
Lemma SUB_cons D G (w : D ⊑ G) s (r r' : env G) e : okenv r -> okenv r' -> okE e -> SUB s r r' -> SUB (up_term_term s) (cons e (rste w r)) (cons e (rste w r')).
Proof.
intros Hr Hr' He H [|n]; [split; [reflexivity|left; exists 0; split; [reflexivity|exact He]]|].
change (up_term_term s (S n)) with (shf (s n)); destruct (H n) as [H1 H2]; split.
{ rewrite inst_x; change (inst (rste w r') (s n) = Rh w (et (r n))); now rewrite inst_rst, H1. }
destruct H2 as [(m&H2&H3)|(H2&H3&H4)]; [left; exists (S m); split; [now rewrite H2|exact (eqE_rst _ _ w _ _ H3)]|right].
pose proof (proj1 (Hr n)) as Hc; split; [exact (HS_rc _ _ _ _ w Hc H2)|exact (VAL_wk _ _ w e r' _ _ _ _ Hr' He Hc H4 H3)].
Qed.
Lemma SUB_ext G o s (r r' : env G) : oko o -> okenv r -> okenv r' -> SUB s r r' -> SUB (shs o s) (ext o r) (ext o r').
Proof.
intros Ho Hr Hr' H; destruct o as [e|]; [|exact H].
assert (Ho' : okenv (cons e r')) by now apply sim_cons.
assert (Hx : REN hid shift r' (cons e r')) by (intros n; exact (rstE_id _ _ (Hr' n))).
intros [|n]; [split; [reflexivity|left; exists 0; split; [reflexivity|exact Ho]]|].
change (shs (Some e) s (S n)) with (shf (s n)); destruct (H n) as [H1 H2]; split; [rewrite inst_x; exact H1|].
destruct H2 as [(m&H2&H3)|(H2&H3&H4)]; [left; exists (S m); split; [now rewrite H2|exact H3]|right; split; [exact H2|]].
pose proof (proj1 (Hr n)) as Hc; pose proof (EQ_hidl _ _ _ _ _ _ _ _ (EQ_refl _ _ _ _ Hc (proj1 H4))) as E; split.
- exact (proj2 (proj2 renaming) _ _ _ _ _ _ _ H3 _ hid shift _ _ _ _ _ Hr' Ho' Hx E).
- exact (STB_ren _ _ hid shift r' _ _ _ _ _ _ _ _ Hr' Ho' Hc Hx H4 E).
Qed.

(** * The main induction *)
Lemma apply_val G (r : env G) t u so G0 (w0 : G ⊑ G0) Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g v :
  DS G (rc w0 a) -> okenv r -> wf (rc w0 a) -> VAL G r t _ (cPi G G0 w0 so a f) g -> VAL G r u _ (rc w0 a) v -> STB r u (rc w0 a) v ->
  forall k, VAL G r (tApp t u so) _ (f G w0 (inst r u) v k) (g G hid (inst r u) v k).
Proof.
intros HD Hr Ha Ht Hu Hs k; pose proof (VAL_inv Ht) as K; cbn [VALi] in K.
pose proof (HD r u v Hr Hu Hs _ _ _ _ _ (K G hid (inst r u) v k (conj Ha (proj1 Hs)))) as K'.
assert (Eq : (tApp (shf t) (tRel 0) so)[u..] = tApp t u so) by (cbn; f_equal; now asimpl).
exact (eq_ind _ (fun x => VAL G r x _ _ _) K' _ Eq).
Qed.
Theorem substitution_all :
  (forall so G r A V (c : bcode so G V), LR so G r A V c -> forall σ r', okenv r -> okenv r' -> SUB σ r r' -> LR so G r' (subst_term σ A) V c) /\
  (forall G r t V (c : bcode set G V) v, NE G r t V c v -> forall σ r', okenv r -> okenv r' -> SUB σ r r' ->
     NE G r' (subst_term σ t) V c v \/ (HS G V c /\ VAL G r' (subst_term σ t) V c v)) /\
  (forall G r t {σ} V (c : bcode σ G V) v, VAL G r t V c v -> forall σ r', okenv r -> okenv r' -> SUB σ r r' -> VAL G r' (subst_term σ t) V c v).
Proof.
apply LR_mut.
- intros so G r A o A' V c Hred HSc _ IH σ r' Hr Hr' H; pose proof (red_ok _ _ _ _ _ Hred) as Ho.
  eapply lrRed; [exact (red_sub _ _ _ _ _ _ _ Hr Hr' H Hred)|exact (SC_sub _ _ _ _ _ Hr H HSc)|].
  apply IH; [now apply sim_ext|now apply sim_ext|now apply SUB_ext].
- intros; now apply lrProp.
- intros; now apply lrU.
- intros; now apply lrNat.
- intros; now apply lrEmp.
- intros G r F so B G0 w0 Va a Ka Vf f V c HF IHF _ IHB Hs He σ r' Hr Hr' H.
  apply (lrPi G r' _ so _ G0 w0 _ a _ _ f); [now apply IHF| |exact Hs|exact He].
  intros D w b v k Hv; apply (IHB D w b v k Hv); [apply sim_cons; [exact Hv|now apply sim_rst]|apply sim_cons; [exact Hv|now apply sim_rst]|now apply SUB_cons].
- intros G r F so B G0 w0 Va a Ka p V c HF IHF _ IHB Hs He σ r' Hr Hr' H.
  apply (lrPiP G r' _ so _ G0 w0 _ a _ p); [now apply IHF| |exact Hs|exact He].
  intros D w b v k Hv; apply (IHB D w b v k Hv); [apply sim_cons; [exact Hv|now apply sim_rst]|apply sim_cons; [exact Hv|now apply sim_rst]|now apply SUB_cons].
- intros G r A B G0 w0 Va a Ka Vf f V c HF IHF _ IHB Hs He σ r' Hr Hr' H.
  apply (lrSig G r' _ _ G0 w0 _ a _ _ f); [now apply IHF| |exact Hs|exact He].
  intros D w b v k Hv; apply (IHB D w b v k Hv); [apply sim_cons; [exact Hv|now apply sim_rst]|apply sim_cons; [exact Hv|now apply sim_rst]|now apply SUB_cons].
- intros G r A y z V a v v' V' c HA IHA _ IHy Hy _ IHz Hz He σ r' Hr Hr' H; pose proof (LR_wf _ _ _ _ _ _ HA) as Ha.
  apply (lrId G r' _ _ _ _ a v v'); [now apply IHA|now apply IHy|exact (STB_sub _ _ _ _ _ _ _ _ Hr Hr' H Ha Hy)|now apply IHz|exact (STB_sub _ _ _ _ _ _ _ _ Hr Hr' H Ha Hz)|].
  rewrite !(SUB_inst _ _ _ _ _ H); exact He.
- intros G r A C V c HN IH HC σ r' Hr Hr' H; destruct (IH σ r' Hr Hr' H) as [K|[_ K]]; [exact (lrNeP _ _ _ C _ _ K HC)|].
  exact (LR_Q _ _ _ _ _ _ _ _ Hr' (VAL_inv K) HC).
- intros G r A l S V c HN IH HC σ r' Hr Hr' H; destruct (IH σ r' Hr Hr' H) as [K|[_ K]]; [exact (lrNeU _ _ _ l S _ _ K HC)|].
  exact (LR_Q _ _ _ _ _ _ _ _ Hr' (VAL_inv K) HC).
- intros G r n V c v Hv σ r' Hr Hr' H; cbn; destruct (H n) as [H1 [(m&H2&H3)|(H2&H3&_)]].
  + left; rewrite H2; constructor; exact (EQ_tm _ _ _ _ _ _ _ _ _ _ _ Hv (proj1 H3) (proj2 H3)).
  + right; split; [exact (HS_Q _ _ _ _ _ H2 (proj1 Hv))|].
    refine (VAL_sim _ _ _ _ _ _ _ _ _ _ Hr' _ H3); rewrite H1; exact Hv.
- intros G r n u so G0 w0 Va a Ka Vf f g v k V c v' HN0 IHn _ IHu Hu Hv σ r' Hr Hr' H.
  destruct (NE_ok _ _ _ _ _ _ HN0 Hr) as [Hs _]; pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ Hs) G hid) as Ha; change (wf (rc w0 a)) in Ha.
  pose proof (STB_sub _ _ _ _ _ _ _ _ Hr Hr' H Ha Hu) as Hu'; specialize (IHu _ _ Hr Hr' H).
  assert (HI : exists k', EQ (inst r' (subst_term σ (tApp n u so))) (f G w0 (inst r' (subst_term σ u)) v k') (g G hid (inst r' (subst_term σ u)) v k') c v').
  { rewrite !(SUB_inst _ _ _ _ _ H); exists k; exact Hv. }
  destruct HI as [k' He].
  destruct (IHn _ _ Hr Hr' H) as [K|[HH K]].
  + left; exact (neApp G r' _ _ so G0 w0 _ a _ _ f g v k' _ c v' K IHu Hu' He).
  + right; destruct (HS_pi _ _ _ _ _ _ _ _ _ Hs HH) as [HD HC].
    split; [exact (HS_Q _ _ _ _ _ (HC _ v k (conj Ha (proj1 Hu))) (proj1 Hv))|].
    exact (VAL_sim _ _ _ _ _ _ _ _ _ _ Hr' He (apply_val G r' _ _ so G0 w0 _ a _ _ f g v HD Hr' Ha K IHu Hu' k')).
- intros s G r P a b n V0 c0 V c v Hn HL IH Hc He σ r' Hr Hr' H; left.
  assert (He' : EQ (inst r' (subst_term σ (tNatElim s P a b n))) c0 (dv0 c0) c v) by (rewrite (SUB_inst _ _ _ _ _ H); exact He).
  refine (neStk _ _ _ _ _ _ _ _ c0 _ c v (STB_sub _ _ _ _ _ _ (cN U_leaf G) vN Hr Hr' H I Hn) _ _ He').
  + replace (subst_term (up_term_term σ) P)[(subst_term σ n)..] with (subst_term σ P[n..]) by now asimpl.
    now apply IH.
  + exact (CVS_sub _ _ _ _ _ Hr H Hc).
- intros s G r P n V0 c0 V c v Hn HL IH Hc He σ r' Hr Hr' H; left.
  assert (He' : EQ (inst r' (subst_term σ (tEmptyElim s P n))) c0 (dv0 c0) c v) by (rewrite (SUB_inst _ _ _ _ _ H); exact He).
  refine (neEmp _ _ _ _ _ _ c0 _ c v (STB_sub _ _ _ _ _ _ (cE0 s G) tt Hr Hr' H (wfE s G) Hn) _ _ He').
  + replace (subst_term (up_term_term σ) P)[(subst_term σ n)..] with (subst_term σ P[n..]) by now asimpl.
    now apply IH.
  + exact (CVS_sub _ _ _ _ _ Hr H Hc).
- intros G r A y P hr z n V0 c0 V c v B Hn HL IH Hc He σ r' Hr Hr' H; left.
  assert (He' : EQ (inst r' (subst_term σ (tIdElim A y P hr z n))) c0 (dv0 c0) c v) by (rewrite (SUB_inst _ _ _ _ _ H); exact He).
  refine (neId _ _ _ _ _ _ _ _ _ c0 _ c v B (NID_sub _ _ _ _ _ _ Hr H Hn) _ _ He').
  + replace (subst_term (up_term_term (up_term_term σ)) P)[(subst_term σ n) .: (subst_term σ z)..] with (subst_term σ P[n .: z..]) by now asimpl.
    now apply IH.
  + exact (CVS_sub _ _ _ _ _ Hr H Hc).
- intros G r n G0 w0 Va a Ka Vf f g V c v HN0 IHn Hv σ r' Hr Hr' H; destruct (NE_ok _ _ _ _ _ _ HN0 Hr) as [Hs _].
  assert (He : EQ (inst r' (subst_term σ (tFst n))) (rc w0 a) (g1 g G hid) c v) by (rewrite (SUB_inst _ _ _ _ _ H); exact Hv).
  destruct (IHn _ _ Hr Hr' H) as [K|[HH K]]; [left; exact (neFst G r' _ G0 w0 _ a _ _ f g _ c v K He)|right].
  split; [exact (HS_Q _ _ _ _ _ (proj1 (HS_sg _ _ _ _ _ _ _ _ Hs HH)) (proj1 Hv))|exact (VAL_sim _ _ _ _ _ _ _ _ _ _ Hr' He (proj1 (VAL_inv K)))].
- intros G r n G0 w0 Va a Ka Vf f g k q V c v HN0 IHn Hv σ r' Hr Hr' H; destruct (NE_ok _ _ _ _ _ _ HN0 Hr) as [Hs [Hg _]].
  assert (HI : exists k' q', EQ (inst r' (subst_term σ (tSnd n))) (f G w0 (inst r' (subst_term σ (tFst n))) (g1 g G hid) k') (g2 g G hid (inst r' (subst_term σ (tFst n))) k' q') c v).
  { rewrite !(SUB_inst _ _ _ _ _ H); exists k, q; exact Hv. }
  destruct HI as (k'&q'&He).
  destruct (IHn _ _ Hr Hr' H) as [K|[HH K]]; [left; exact (neSnd G r' _ G0 w0 _ a _ _ f g k' q' _ c v K He)|right].
  split; [exact (HS_Q _ _ _ _ _ (proj2 (HS_sg _ _ _ _ _ _ _ _ Hs HH) _ _ k (conj (sg_a _ _ _ Hs) (sg_A _ _ _ _ _ _ Hg))) (proj1 Hv))|].
  exact (VAL_sim _ _ _ _ _ _ _ _ _ _ Hr' He (proj2 (VAL_inv K) k' q')).
- intros; constructor.
- intros; constructor.
- intros; constructor.
- intros G r u C _ IH σ r' Hr Hr' H; constructor; now apply IH.
- intros G r u l S _ IH σ r' Hr Hr' H; apply vlU; now apply IH.
- intros G r u G0 w0 so Va a Ka Vf f g _ IH σ r' Hr Hr' H; constructor; intros D w b v k Hb.
  assert (Eq : subst_term (up_term_term σ) (tApp (shf u) (tRel 0) so) = tApp (shf (subst_term σ u)) (tRel 0) so) by (cbn; now rewrite Basics.shf_sub).
  refine (eq_ind _ (fun t => VAL D _ t _ _ _) _ _ Eq).
  apply (IH D w b v k Hb); [apply sim_cons; [exact Hb|now apply sim_rst]|apply sim_cons; [exact Hb|now apply sim_rst]|now apply SUB_cons].
- intros G r u G0 w0 Va a Ka Vf f g Hs Hu _ IH1 _ IH2 σ r' Hr Hr' H; constructor.
  + exact Hs.
  + exact (STB_sub _ _ _ _ _ _ (cSg G G0 w0 a f) g Hr Hr' H Hs Hu).
  + exact (IH1 _ _ Hr Hr' H).
  + refine (eq_ind_r (fun z => forall (k : Ka G w0 z (g1 g G hid)) (q : gR g G hid z), VAL G r' (tSnd (subst_term σ u)) _ (f G w0 z (g1 g G hid) k) (g2 g G hid z k q)) _ (SUB_inst _ _ _ _ (tFst u) H)).
    intros k q; exact (IH2 k q _ _ Hr Hr' H).
Qed.

(** * All codes qualify *)
Lemma SUB_one G (r : env G) u {σ} V (d : bcode σ G V) v : okenv r -> HS G V d -> VAL G r u _ d v -> STB r u d v -> SUB (u..) (cons (Ent (inst r u) d v) r) r.
Proof. intros Hr Hd Hu Hs [|n]; split; [reflexivity|right; auto|reflexivity|left; exists n; split; [reflexivity|apply Hr]]. Qed.
Lemma HS_DS {σ} G V (d : bcode σ G V) : wf d -> HS G V d -> DS G d.
Proof.
intros Hd Hh r u v Hr Hu Hs t sg W c g Ht; pose proof (conj Hd (proj1 Hs)) as He; change (okE (Ent (inst r u) d v)) in He.
refine (proj2 (proj2 substitution_all) _ _ _ _ _ _ _ Ht (u..) r _ Hr _); [apply sim_cons; [exact He|now apply sim_rst]|].
intros [|n]; [exact (SUB_one _ _ _ _ _ _ Hr Hh Hu Hs 0)|split; [symmetry; apply Rh_id|left; exists n; split; [reflexivity|exact (rstE_id _ _ (Hr n))]]].
Qed.
(* the content of [HS], without assuming that the code itself is well-formed *)
Definition HB {σ} G V (c : bcode σ G V) : Prop :=
  (forall X (w : X ⊑ G) G0 (w0 : X ⊑ G0) so Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)),
    Q (rc w c) (cPi X G0 w0 so a f) -> DS X (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS X _ (f X w0 b v k)) /\
  (forall X (w : X ⊑ G) G0 (w0 : X ⊑ G0) Va (a : bcode set G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)),
    Q (rc w c) (cSg X G0 w0 a f) -> HS X _ (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS X _ (f X w0 b v k)).
Lemma HB_HS {σ} G V (c : bcode σ G V) : HB G V c -> forall X (w : X ⊑ G) {σ'} V' (c' : bcode σ' X V'), Q (rc w c) c' -> HS X V' c'.
Proof.
intros [H Hg] X w s' V' c' Hc; constructor; [intros Y y G1 w1 so1 Va1 a1 Ka1 Vf1 f1 HP|intros Y y G1 w1 Va1 a1 Ka1 Vf1 f1 HP].
- exact (H Y (y ∘ w) G1 w1 so1 Va1 a1 Ka1 Vf1 f1 (Q_step _ _ _ _ w _ c' _ y _ _ Hc HP)).
- exact (Hg Y (y ∘ w) G1 w1 Va1 a1 Ka1 Vf1 f1 (Q_step _ _ _ _ w _ c' _ y _ _ Hc HP)).
Qed.
(* by induction on the code *)
Lemma HB_all {σ} G V (c : bcode σ G V) : HB G V c.
Proof.
induction c as [G|G P|G|G|G l|G G0 w0 so Va a IHa Ka Vf f IHf|G G0 w0 Va a IHa Ka Vf f IHf]; (split; [intros X w G1 w1 so1 Va1 a1 Ka1 Vf1 f1 H|intros X w G1 w1 Va1 a1 Ka1 Vf1 f1 H]); try (destruct H; fail).
- change (Q (cPi X G0 (w ∘ w0) so a f) (cPi X G1 w1 so1 a1 f1)) in H.
  pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ H) X hid) as Ha; change (Q (rc (w ∘ w0) a) (rc w1 a1)) in Ha.
  split; [exact (HS_DS _ _ _ (q_r Ha) (HB_HS _ _ _ IHa _ _ _ _ Ha))|]; intros b v k [_ Hb].
  destruct (e_from Ha Hb) as [v0 Hv].
  pose proof (proj2 (pi_K _ _ _ _ (q_l H) X hid _ _) (conj (q_l Ha) (e_l Ha Hv))) as k0.
  exact (HB_HS _ _ _ (IHf X (w ∘ w0) b v0 k0) _ hid _ _ (Q_hidl _ _ _ _ _ (app_Q _ _ _ _ _ _ _ _ _ _ _ _ H Hv k0 k))).
- change (Q (cSg X G0 (w ∘ w0) a f) (cSg X G1 w1 a1 f1)) in H; apply sg_P in H.
  pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ H) X hid) as Ha; change (Q (rc (w ∘ w0) a) (rc w1 a1)) in Ha.
  split; [exact (HB_HS _ _ _ IHa _ _ _ _ Ha)|]; intros b v k [_ Hb].
  destruct (e_from Ha Hb) as [v0 Hv].
  pose proof (proj2 (pi_K _ _ _ _ (q_l H) X hid _ _) (conj (q_l Ha) (e_l Ha Hv))) as k0.
  exact (HB_HS _ _ _ (IHf X (w ∘ w0) b v0 k0) _ hid _ _ (Q_hidl _ _ _ _ _ (app_Q _ _ _ _ _ _ _ _ _ _ _ _ H Hv k0 k))).
Qed.
Corollary HS_wf {σ} G V (c : bcode σ G V) : wf c -> HS G V c.
Proof. intros H; exact (HB_HS _ _ c (HB_all _ _ c) _ hid _ _ (Q_hid _ _ _ H)). Qed.

(** * The substitution lemma *)
Theorem substitution so G (r : env G) B u {σ} V (d : bcode σ G V) v V' (c : bcode so G V') : okenv r -> wf d -> VAL G r u _ d v -> STB r u d v ->
  LR so G (cons (Ent (inst r u) d v) r) B _ c -> LR so G r B[u..] _ c.
Proof.
intros Hr Hd Hu Hs H; refine (proj1 substitution_all _ _ _ _ _ _ H (u..) r _ Hr (SUB_one _ _ _ _ _ _ Hr (HS_wf _ _ _ Hd) Hu Hs)).
apply sim_cons; [exact (conj Hd (proj1 Hs))|exact Hr].
Qed.
Theorem substitution_VAL G (r : env G) t u {σ} V (d : bcode σ G V) v {σ'} V' (c : bcode σ' G V') g : okenv r -> wf d -> VAL G r u _ d v -> STB r u d v ->
  VAL G (cons (Ent (inst r u) d v) r) t _ c g -> VAL G r t[u..] _ c g.
Proof.
intros Hr Hd Hu Hs H; refine (proj2 (proj2 substitution_all) _ _ _ _ _ _ _ H (u..) r _ Hr (SUB_one _ _ _ _ _ _ Hr (HS_wf _ _ _ Hd) Hu Hs)).
apply sim_cons; [exact (conj Hd (proj1 Hs))|exact Hr].
Qed.
(** application of reducible terms *)
Theorem application G (r : env G) t u so G0 (w0 : G ⊑ G0) Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g v :
  okenv r -> wf (cPi G G0 w0 so a f) -> VAL G r t _ (cPi G G0 w0 so a f) g -> STB r t (cPi G G0 w0 so a f) g -> VAL G r u _ (rc w0 a) v -> STB r u (rc w0 a) v ->
  forall k, VAL G r (tApp t u so) _ (f G w0 (inst r u) v k) (g G hid (inst r u) v k) /\ STB r (tApp t u so) (f G w0 (inst r u) v k) (g G hid (inst r u) v k).
Proof.
intros Hr Hc Ht Hts Hu Hs k; pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ Hc) G hid) as Ha; change (wf (rc w0 a)) in Ha.
split; [|exact (STB_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hts Hs k)].
exact (apply_val _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HS_DS _ _ _ Ha (HS_wf _ _ _ Ha)) Hr Ha Ht Hu Hs k).
Qed.

(** * Neutral terms are valid *)
(* there is nothing to check for proofs *)
Definition NEs {s G} (r : env G) t {V} : bcode s G V -> V G hid -> Prop := match s return bcode s G V -> V G hid -> Prop with set => fun c v => NE G r t V c v | prop => fun _ _ => True end.
Lemma NEs_var G (r : env G) n s V (c : bcode s G V) v : EQ (et (r n)) (ec (r n)) (ev (r n)) c v -> NEs r (tRel n) c v.
Proof. destruct s; [now constructor|intros _; exact I]. Qed.
Lemma reflect_all {σ} G V (c : bcode σ G V) : forall X (w : X ⊑ G) s' V' (c' : bcode s' X V'), Q (rc w c) c' ->
  forall (r : env X) t v, okenv r -> NEs r t c' v -> VAL X r t _ c' v.
Proof.
induction c as [G|G P|G|G|G l|G G0 w0 so Va a IHa Ka Vf f IHf|G G0 w0 Va a IHa Ka Vf f IHf]; intros X w s' V' c' Hc r t v Hr HN; destruct c' as [X|X P'|X|X|X l'|X G0' w0' so' Va' a' Ka' Vf' f'|X G0' w0' Va' a' Ka' Vf' f']; try (destruct Hc; fail); cbn [NEs] in HN.
- apply vlE.
- apply vlS.
- apply vlN.
- destruct (NE_ok _ _ _ _ _ _ HN Hr) as [_ [(_&H&_) _]]; apply vlT, (lrNeP _ _ _ v); [exact HN|now apply wfS].
- destruct (NE_ok _ _ _ _ _ _ HN Hr) as [_ [(_&H&_) _]]; apply vlU, (lrNeU _ _ _ l' v); [exact HN|]; apply El_iff; exact H.
- apply vlA; intros D y b x k Hb; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [Hs [Ht _]].
  change (Q (cPi X G0 (w ∘ w0) so a f) (cPi X G0' w0' so' a' f')) in Hc.
  pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ Hc) D y) as Ha; destruct (e_from Ha (proj2 Hb)) as [x0 Hx].
  pose proof (proj2 (pi_K _ _ _ _ (q_l Hc) D y _ _) (conj (q_l Ha) (e_l Ha Hx))) as k0.
  set (e := Ent b (rc (y ∘ w0') a') x); assert (Ho : okenv (cons e (rste y r))) by (apply sim_cons; [exact Hb|now apply sim_rst]).
  apply (IHf D (y ∘ w ∘ w0) b x0 k0 _ hid _ _ _ (Q_hidl _ _ _ _ _ (pi_Q _ _ _ _ _ _ _ _ D y _ _ _ _ Hc Hx k0 k))); [exact Ho|].
  refine (neApp D (cons e (rste y r)) _ (tRel 0) so' G0' (y ∘ w0') _ a' _ _ f' (res (cPi X G0' w0' so' a' f') y v) x k _ _ _ _ _ (STB_var _ (cons e (rste y r)) 0 Ho) _).
  + refine (proj1 (proj2 renaming) _ _ _ _ _ _ HN _ y shift _ _ _ _ Hr Ho (REN_shift _ _ y e _ Hr) _).
    exact (EQ_rst _ _ _ _ _ _ _ _ y (EQ_refl _ _ _ _ Hs Ht)).
  + exact (IHa D (y ∘ w ∘ w0) _ _ _ Ha _ _ _ Ho (NEs_var _ (cons e (rste y r)) 0 _ _ _ _ Hb)).
  + pose proof (pi_Q _ _ _ _ _ _ _ _ D y _ _ _ _ Hs (proj2 Hb) k k) as K1; pose proof (pi_T _ _ _ _ _ _ _ _ _ _ _ _ D y _ _ _ _ Ht (proj2 Hb) k k) as K2.
    rewrite inst_eta; exact (conj K1 K2).
- destruct (NE_ok _ _ _ _ _ _ HN Hr) as [Hs [Ht Ht2]]; change (Q (cSg X G0 (w ∘ w0) a f) (cSg X G0' w0' a' f')) in Hc; apply vlG; [exact Hs|exact (conj Ht Ht2)| |].
  + refine (IHa X (w ∘ w0) _ _ _ (proj2 (pi_dom _ _ _ _ _ _ _ _ (sg_P Hc)) X hid) _ _ _ Hr _).
    exact (neFst X r t G0' w0' _ a' _ _ f' v _ _ _ HN (conj (sg_a _ _ _ Hs) (sg_A _ _ _ _ _ _ Ht))).
  + intros k q.
    pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ (sg_P Hc)) X hid) as Ha; change (Q (rc (w ∘ w0) a) (rc w0' a')) in Ha.
    pose proof (sg_A _ _ _ _ _ _ Ht) as HA; destruct (e_from Ha HA) as [x0 Hx].
    pose proof (proj2 (pi_K _ _ _ _ (q_l (sg_P Hc)) X hid _ _) (conj (q_l Ha) (e_l Ha Hx))) as k0.
    refine (IHf X (w ∘ w0) _ x0 k0 _ hid _ _ _ (Q_hidl _ _ _ _ _ (app_Q _ _ _ _ _ _ _ _ _ _ _ _ (sg_P Hc) Hx k0 k)) _ _ _ Hr _).
    exact (neSnd X r t G0' w0' _ a' _ _ f' v k q _ _ _ HN (sg_B _ _ _ _ _ _ Hs Ht HA HA k q k q)).
Qed.
Theorem reflect G (r : env G) t V (c : bcode set G V) v : okenv r -> NE G r t _ c v -> VAL G r t _ c v.
Proof. intros Hr H; exact (reflect_all _ _ c _ hid _ _ _ (Q_hid _ _ _ (proj1 (NE_ok _ _ _ _ _ _ H Hr))) _ _ _ Hr H). Qed.
Corollary VAL_var G (r : env G) n : okenv r -> VAL G r (tRel n) _ (ec (r n)) (ev (r n)) /\ STB r (tRel n) (ec (r n)) (ev (r n)).
Proof.
intros Hr; split; [|now apply STB_var].
exact (reflect_all _ _ (ec (r n)) _ hid _ _ _ (Q_hid _ _ _ (proj1 (Hr n))) _ _ _ Hr (NEs_var _ _ _ _ _ _ _ (Hr n))).
Qed.
