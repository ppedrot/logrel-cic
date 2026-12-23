(* The substitution lemma for the logical relation over dependent codes. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel IdRel LR.
Section Gt.
Context {GT : GenTyping}.


Polymorphic Lemma Q_step G V (c : bcode G V) X (w : X ⊑ G) V' (c' : bcode X V') Y (y : Y ⊑ X) V'' (c'' : bcode Y V'') :
  Q (rc w c) c' -> Q (rc y c') c'' -> Q (rc (y ∘ w) c) c''.
Proof.
intros H H'; pose proof (Q_rst _ _ _ _ _ _ y H) as K; pose proof (Q_rcc _ _ c _ w _ y (q_l _ _ _ H)) as L.
exact (q_trans _ _ _ _ (q_sym _ _ _ L) (q_trans _ _ _ _ K H')).
Qed.
Polymorphic Lemma Q_hidl G V (c : bcode G V) V' (c' : bcode G V') : Q c c' -> Q (rc hid c) c'.
Proof. intros H; exact (q_trans _ _ _ _ (Q_hid _ _ c (q_l _ _ _ H)) H). Qed.

(** * Codes at which variables may be substituted *)
(* the principle for one variable *)
Definition DS G {V0} (d : bcode G V0) : Prop := forall (r : env G) u v, okenv r -> VAL G r u _ d v -> STB r u d v ->
  forall t V (c : bcode G V) g, VAL G (cons (Ent (inst r u) d v) (rste hid r)) t _ c g -> VAL G r t[u..] _ c g.
(* it holds at the domain of all products to which a restriction of the code is equivalent, hereditarily in codomains and components. Nothing
   is needed for propositions, whose elements are all valid: the domains of equivalent products of propositions are unrelated *)
Inductive HS : forall G V, bcode G V -> Prop := HSi G V (c : bcode G V) :
  (forall X (w : X ⊑ G) (Bf : bfam X) G0 (w0 : X ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)),
     Q (rc w c) (cPi X Bf G0 w0 a f) -> plh (cPi X Bf G0 w0 a f) \/ DS X (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS X _ (f X w0 b v k)) ->
  (forall X (w : X ⊑ G) (Bf : bfam X) G0 (w0 : X ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)),
     Q (rc w c) (cSg X Bf G0 w0 a f) -> HS X _ (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS X _ (f X w0 b v k)) -> HS G V c.
Lemma HS_Q G V (c : bcode G V) V' (c' : bcode G V') : HS G V c -> Q c c' -> HS G V' c'.
Proof.
destruct 1 as [G V c H Hg]; intros Hc; constructor; [intros X w Bf G0 w0 Va a Ka Vf f HP|intros X w Bf G0 w0 Va a Ka Vf f HP].
- exact (H X w Bf G0 w0 Va a Ka Vf f (q_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w Hc) HP)).
- exact (Hg X w Bf G0 w0 Va a Ka Vf f (q_trans _ _ _ _ (Q_rst _ _ _ _ _ _ w Hc) HP)).
Qed.
Lemma HS_pi G (Bf : bfam G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) :
  wf (cPi G Bf G0 w0 a f) -> HS G _ (cPi G Bf G0 w0 a f) -> plh (cPi G Bf G0 w0 a f) \/ DS G (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS G _ (f G w0 b v k).
Proof.
assert (K : forall V (c : bcode G V), HS G V c -> Q c (cPi G Bf G0 w0 a f) -> plh (cPi G Bf G0 w0 a f) \/ DS G (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS G _ (f G w0 b v k)).
{ destruct 1 as [G V c H _]; intros HP; exact (H G hid Bf G0 w0 Va a Ka Vf f (q_trans _ _ _ _ (Q_hid _ _ c (q_l _ _ _ HP)) HP)). }
intros Hc H; exact (K _ _ H Hc).
Qed.
Lemma pl_rc G V (c : bcode G V) D (w : D ⊑ G) : plh c -> plh (rc w c).
Proof. intros H; pose proof (pl_rst U_leaf c _ hid D w H) as K; destruct c; exact K. Qed.
Lemma pl_HS G V (c : bcode G V) : plh c -> HS G V c.
Proof.
intros H; constructor; [intros X w Bf G0 w0 Va a Ka Vf f HP; left|intros X w Bf G0 w0 Va a Ka Vf f HP; exfalso]; exact (pl_Q _ _ _ _ _ HP (pl_rc _ _ _ _ w H)).
Qed.
Lemma HS_sg G (Bf : bfam G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) :
  wf (cSg G Bf G0 w0 a f) -> HS G _ (cSg G Bf G0 w0 a f) -> HS G _ (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS G _ (f G w0 b v k).
Proof.
assert (K : forall V (c : bcode G V), HS G V c -> Q c (cSg G Bf G0 w0 a f) -> HS G _ (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS G _ (f G w0 b v k)).
{ destruct 1 as [G V c _ H]; intros HP; exact (H G hid Bf G0 w0 Va a Ka Vf f (q_trans _ _ _ _ (Q_hid _ _ c (q_l _ _ _ HP)) HP)). }
intros Hc H; exact (K _ _ H Hc).
Qed.
Lemma HS_rc G V (c : bcode G V) D (w : D ⊑ G) : wf c -> HS G V c -> HS D _ (rc w c).
Proof.
intros Hc; destruct 1 as [G V c H Hg]; constructor; [intros X u Bf G0 w0 Va a Ka Vf f HP|intros X u Bf G0 w0 Va a Ka Vf f HP].
- exact (H X (u ∘ w) Bf G0 w0 Va a Ka Vf f (q_trans _ _ _ _ (q_sym _ _ _ (Q_rcc _ _ c _ w _ u (Q_rst _ _ _ _ _ _ w Hc))) HP)).
- exact (Hg X (u ∘ w) Bf G0 w0 Va a Ka Vf f (q_trans _ _ _ _ (q_sym _ _ _ (Q_rcc _ _ c _ w _ u (Q_rst _ _ _ _ _ _ w Hc))) HP)).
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
- rewrite E2; destruct (eqE_trans _ _ _ _ (eqE_rst _ _ u _ _ E3) (Hu m)) as [K1 K2]; exact (mix2 _ _ K1 K2).
- pose proof (proj2 E3 X u r1 Hu) as K; rewrite E1 in K; exact K.
Qed.
Lemma STB_sub G s (r r' : env G) t V (c : bcode G V) v : okenv r -> okenv r' -> SUB s r r' -> wf c -> STB r t c v -> STB r' (subst_term s t) c v.
Proof.
intros Hr Hr' H Hc Ht.
refine (STB_eq _ _ _ _ _ _ _ _ _ (STB_gen _ _ hid r r' t _ _ _ _ Hc Ht _ Hr') _).
- intros X u r1 Hu; eexists; split; [exact (sub_env _ _ _ _ Hr H _ _ _ Hu)|unfold inst; rewrite substSubst_term; now apply ext_term].
- rewrite (SUB_inst _ _ _ _ _ H); exact (EQ_hid _ _ _ _ Hc (proj1 Ht)).
Qed.
Lemma inst_sub G s (r1 : env G) t (R : nat -> ent G) : (forall n, et (R n) = inst r1 (s n)) -> inst R t = inst r1 (subst_term s t).
Proof. intros H; unfold inst; rewrite substSubst_term; apply ext_term; intros n; exact (H n). Qed.
Lemma sub_env' G s (r r' : env G) : okenv r -> SUB s r r' -> forall X (u : X ⊑ G) (r1 : env X), sim (rste u r') r1 -> exists R : env X, sim (rste u r) R /\ forall t, inst R t = inst r1 (subst_term s t).
Proof. intros Hr H X u r1 Hu; eexists; split; [exact (sub_env _ _ _ _ Hr H _ _ _ Hu)|intros t; apply inst_sub; reflexivity]. Qed.
Lemma TS_sub G s (r r' : env G) A V (c : bcode G V) : okenv r -> SUB s r r' -> TS r A c -> TS r' (subst_term s A) c.
Proof. intros Hr H HA X u r1 Hu; pose proof (HA X u _ (sub_env _ _ _ _ Hr H _ _ _ Hu)) as K; rewrite (inst_sub _ s r1) in K; [exact K|reflexivity]. Qed.
Lemma NS_sub G s (r r' : env G) t V (c : bcode G V) : okenv r -> SUB s r r' -> NS r t c -> NS r' (subst_term s t) c.
Proof. intros Hr H Ht X u r1 Hu; pose proof (Ht X u _ (sub_env _ _ _ _ Hr H _ _ _ Hu)) as K; rewrite (inst_sub _ s r1) in K; [rewrite (SUB_inst _ _ _ _ _ H); exact K|reflexivity]. Qed.
Lemma NEs_sub G s (r r' : env G) t : okenv r -> SUB s r r' -> NEs r t -> NEs r' (subst_term s t).
Proof. intros Hr H Ht X u r1 Hu; pose proof (Ht X u _ (sub_env _ _ _ _ Hr H _ _ _ Hu)) as K; rewrite (inst_sub _ s r1) in K; [exact K|reflexivity]. Qed.
Lemma accRed_sub A R P F x f σ : subst_term σ (accRed A R P F x f) =
  accRed (subst_term σ A) (subst_term σ R) (subst_term (up_term_term (up_term_term σ)) P) (subst_term σ F) (subst_term σ x) (subst_term σ f).
Proof.
assert (E : forall t, subst_term (up_term_term σ) (shf t) = shf (subst_term σ t)) by (intros t; apply Pred.shf_sub).
assert (E2 : forall t, subst_term (up_term_term (up_term_term σ)) (shf (shf t)) = shf (shf (subst_term σ t))) by (intros t; now rewrite Pred.shf_sub, E).
unfold accRed, accIh; cbn; change (@ren1 _ _ _ Ren_term) with ren_term.
rewrite !E, !E2, !Pred.shf_up2_sub; reflexivity.
Qed.
Lemma red_sub G (r r' : env G) s A o A' : okenv r -> okenv r' -> SUB s r r' -> red r A o A' -> red r' (subst_term s A) o (subst_term (shs o s) A').
Proof.
intros Hr Hr' Hs; assert (Hi := fun t => SUB_inst G s r r' t Hs).
assert (HN : forall n v, NRS r n v -> NRS r' (subst_term s n) v) by (intros n v Hn; exact (STB_sub _ _ _ _ _ _ (cN U_leaf G) v Hr Hr' Hs I Hn)).
induction 1; cbn [shs].
- replace (subst_term s t[a..]) with ((subst_term (up_term_term s) t)[(subst_term s a)..]) by now asimpl.
  constructor.
- replace (subst_term (shs o s) (tApp f' (sh o u))) with (tApp (subst_term (shs o s) f') (sh o (subst_term s u))); [now constructor|].
  destruct o; cbn; now rewrite ?Pred.shf_sub.
- constructor; now apply HN.
- replace (subst_term (up_term_term s) (stp P a b)) with (stp (subst_term (up_term_term s) P) (subst_term s a) (subst_term s b)).
  + constructor; [now apply HN|now rewrite Hi].
  + unfold stp; cbn; now rewrite !Pred.shf_sub, Pred.shf_up_sub.
- replace (subst_term (up_term_term s) (accRed (shf A) (shf R) (ren_term (upRen_term_term (upRen_term_term shift)) P) (shf F) (shf b) (tRel 0)))
    with (accRed (shf (subst_term s A)) (shf (subst_term s R)) (ren_term (upRen_term_term (upRen_term_term shift)) (subst_term (up_term_term (up_term_term s)) P)) (shf (subst_term s F)) (shf (subst_term s b)) (tRel 0)).
  + constructor; destruct H as (H0&H1&H2&H3&H4); split; [unfold Iv; rewrite !Hi; exact H0|split; [exact H1|split; [exact H2|split; [now rewrite Hi|]]]].
    intros X u r1 Hu; destruct (sub_env' _ _ _ _ Hr Hs _ _ _ Hu) as (R2&S1&S2); destruct (H4 X u _ S1) as (T1&f'&K1&K2); rewrite S2 in K1; unfold Iv in T1; rewrite !S2 in T1; split; [exact T1|]; exists f'; split; [exact K1|exact K2].
  + rewrite accRed_sub, !Pred.shf_sub, Pred.shf_up2_sub; reflexivity.
- constructor; destruct H as [H1 H2]; split; [now rewrite Hi|]; intros X u r1 Hu; pose proof (H2 X u _ (sub_env _ _ _ _ Hr Hs _ _ _ Hu)) as K.
  refine (eq_ind _ isRu K _ _); unfold inst; rewrite substSubst_term; now apply ext_term.
- constructor.
- constructor.
- now constructor.
- now constructor.
Qed.
Lemma REN_shift D G (w : D ⊑ G) e (r : env G) : okenv r -> REN w shift r (cons e (rste w r)).
Proof. intros H n; apply eqE_rst, H. Qed.
Lemma VAL_wk D G (w : D ⊑ G) e (r : env G) t V (c : bcode G V) v : okenv r -> okE e -> wf c -> STB r t c v -> VAL G r t _ c v ->
  VAL D (cons e (rste w r)) (shf t) _ (rc w c) (res c w v) /\ STB (cons e (rste w r)) (shf t) (rc w c) (res c w v).
Proof.
intros Hr He Hc Hs Ht; assert (Ho : okenv (cons e (rste w r))) by (apply sim_cons; [exact He|now apply sim_rst]).
pose proof (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Hc (proj1 Hs))) as E.
split; [exact (proj2 (proj2 renaming) _ _ _ _ _ _ Ht _ w shift _ _ _ _ Hr Ho (REN_shift _ _ w e _ Hr) E)|].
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
- exact (proj2 (proj2 renaming) _ _ _ _ _ _ H3 _ hid shift _ _ _ _ Hr' Ho' Hx E).
- exact (STB_ren _ _ hid shift r' _ _ _ _ _ _ _ _ Hr' Ho' Hc Hx H4 E).
Qed.

(** * The main induction *)
Lemma apply_val G (r : env G) t u (Bf : bfam G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g v :
  DS G (rc w0 a) -> okenv r -> wf (rc w0 a) -> VAL G r t _ (cPi G Bf G0 w0 a f) g -> VAL G r u _ (rc w0 a) v -> STB r u (rc w0 a) v ->
  forall k, VAL G r (tApp t u) _ (f G w0 (inst r u) v k) (g G hid (inst r u) v k).
Proof.
intros HD Hr Ha Ht Hu Hs k; pose proof (VAL_inv _ _ _ _ _ _ Ht) as K; cbn [VALi] in K.
pose proof (HD r u v Hr Hu Hs _ _ _ _ (K G hid (inst r u) v k (conj Ha (proj1 Hs)))) as K'.
assert (Eq : (tApp (shf t) (tRel 0))[u..] = tApp t u) by (cbn; f_equal; now asimpl).
exact (eq_ind _ (fun x => VAL G r x _ _ _) K' _ Eq).
Qed.
Theorem substitution_all :
  (forall so G r A V (c : bcode G V), LR so G r A V c -> forall σ r', okenv r -> okenv r' -> SUB σ r r' -> LR so G r' (subst_term σ A) V c) /\
  (forall G r t V (c : bcode G V) v, NE G r t V c v -> forall σ r', okenv r -> okenv r' -> SUB σ r r' ->
     NE G r' (subst_term σ t) V c v \/ (HS G V c /\ VAL G r' (subst_term σ t) V c v)) /\
  (forall G r t V (c : bcode G V) v, VAL G r t V c v -> forall σ r', okenv r -> okenv r' -> SUB σ r r' -> VAL G r' (subst_term σ t) V c v).
Proof.
apply LR_mut.
- intros so G r A o A' V c Hred Ht _ IH σ r' Hr Hr' H; pose proof (red_ok _ _ _ _ _ Hred) as Ho.
  eapply lrRed; [exact (red_sub _ _ _ _ _ _ _ Hr Hr' H Hred)|exact (TS_sub _ _ _ _ _ _ _ Hr H Ht)|].
  apply IH; [now apply sim_ext|now apply sim_ext|now apply SUB_ext].
- intros; now apply lrProp.
- intros; now apply lrU.
- intros; now apply lrNat.
- intros; now apply lrEmp.
- intros s' so G r F B Bf G0 w0 Va a Ka Vf f V c HF IHF _ IHB Hs Hp He σ r' Hr Hr' H.
  apply (lrPi s' so G r' _ _ Bf G0 w0 _ a _ _ f); [now apply IHF| |exact Hs|exact Hp|exact He].
  intros D w b v k Hv; apply (IHB D w b v k Hv); [apply sim_cons; [exact Hv|now apply sim_rst]|apply sim_cons; [exact Hv|now apply sim_rst]|now apply SUB_cons].
- intros sA sB G r A B Bf G0 w0 Va a Ka Vf f V c HF IHF _ IHB Hs He σ r' Hr Hr' H.
  apply (lrSig sA sB G r' _ _ Bf G0 w0 _ a _ _ f); [now apply IHF| |exact Hs|exact He].
  intros D w b v k Hv; apply (IHB D w b v k Hv); [apply sim_cons; [exact Hv|now apply sim_rst]|apply sim_cons; [exact Hv|now apply sim_rst]|now apply SUB_cons].
- intros sA G r A R b V a vR v V' c HA IHA _ IHR HR _ IHb Hb He σ r' Hr Hr' H; pose proof (LR_wf _ _ _ _ _ _ HA) as Ha.
  apply (lrAcc sA G r' _ _ _ _ a vR v); [now apply IHA|now apply IHR|exact (STB_sub _ _ _ _ _ _ _ _ Hr Hr' H (cRB_Eq _ _ a _ _ a G hid hid Ha) HR)|now apply IHb|exact (STB_sub _ _ _ _ _ _ _ _ Hr Hr' H Ha Hb)|].
  rewrite !(SUB_inst _ _ _ _ _ H); exact He.
- intros sA G r A y z V a v v' V' c HA IHA _ IHy Hy _ IHz Hz He σ r' Hr Hr' H; pose proof (LR_wf _ _ _ _ _ _ HA) as Ha.
  apply (lrId sA G r' _ _ _ _ a v v'); [now apply IHA|now apply IHy|exact (STB_sub _ _ _ _ _ _ _ _ Hr Hr' H Ha Hy)|now apply IHz|exact (STB_sub _ _ _ _ _ _ _ _ Hr Hr' H Ha Hz)|].
  rewrite !(SUB_inst _ _ _ _ _ H); exact He.
- intros so G r A C V c HN IH HC σ r' Hr Hr' H; pose proof (SUB_inst _ _ _ _ A H) as e; destruct (IH σ r' Hr Hr' H) as [K|[_ K]]; [apply (lrNeP _ _ _ _ C _ _ K); rewrite e; exact HC|].
  refine (LR_Q _ _ _ _ _ _ _ _ Hr' (VAL_inv _ _ _ _ _ _ K) _); rewrite e; exact HC.
- intros G r A V c _ IH σ r' Hr Hr' H; apply lrCum; exact (IH _ _ Hr Hr' H).
- intros G r A l S V c HN IH HC σ r' Hr Hr' H; destruct (IH σ r' Hr Hr' H) as [K|[_ K]]; [exact (lrNeU _ _ _ l S _ _ K HC)|].
  exact (LR_Q _ _ _ _ _ _ _ _ Hr' (VAL_inv _ _ _ _ _ _ K) HC).
- intros G r n V c v Hv σ r' Hr Hr' H; cbn; destruct (H n) as [H1 [(m&H2&H3)|(H2&H3&_)]].
  + left; rewrite H2; constructor; exact (EQ_tm _ _ _ _ _ _ _ _ _ _ _ Hv (proj1 H3) (proj2 H3)).
  + right; split; [exact (HS_Q _ _ _ _ _ H2 (proj1 Hv))|].
    refine (VAL_sim _ _ _ _ _ _ _ _ _ _ Hr' _ H3); rewrite H1; exact Hv.
- intros G r n u Bf G0 w0 Va a Ka Vf f g v k V c v' Hs HN0 IHn _ IHu Hu Hv σ r' Hr Hr' H.
  pose proof ((pi_dom _ _ _ _ _ _ Hs) G hid) as Ha; change (wf (rc w0 a)) in Ha.
  pose proof (STB_sub _ _ _ _ _ _ _ _ Hr Hr' H Ha Hu) as Hu'; specialize (IHu _ _ Hr Hr' H).
  assert (HI : exists k', EQ (inst r' (subst_term σ (tApp n u))) (f G w0 (inst r' (subst_term σ u)) v k') (g G hid (inst r' (subst_term σ u)) v k') c v').
  { rewrite !(SUB_inst _ _ _ _ _ H); exists k; exact Hv. }
  destruct HI as [k' He].
  destruct (IHn _ _ Hr Hr' H) as [K|[HH K]].
  + left; exact (neApp G r' _ _ Bf G0 w0 _ a _ _ f g v k' _ c v' Hs K IHu Hu' He).
  + right; destruct (HS_pi _ _ _ _ _ _ _ _ _ (S_Q _ _ _ _ _ _ Hs) HH) as [HP|[HD HC]].
    { assert (Hp : plh c) by exact (pl_Q _ _ _ _ _ (proj1 Hv) (HP G hid (inst r u) v k)); split; [exact (pl_HS _ _ _ Hp)|exact (VAL_pl _ _ _ Hp _ _ _)]. }
    split; [exact (HS_Q _ _ _ _ _ (HC _ v k (conj Ha (proj1 Hu))) (proj1 Hv))|].
    exact (VAL_sim _ _ _ _ _ _ _ _ _ _ Hr' He (apply_val G r' _ _ Bf G0 w0 _ a _ _ f g v HD Hr' Ha K IHu Hu' k')).
- intros s G r P a b n V0 c0 V c v Hn HL IH Hc He σ r' Hr Hr' H; left.
  assert (He' : EQ (inst r' (subst_term σ (tNatElim P a b n))) c0 (dvt c0 (inst r' (subst_term σ (tNatElim P a b n)))) c v) by (rewrite !(SUB_inst _ _ _ _ _ H); exact He).
  refine (neStk _ _ _ _ _ _ _ _ c0 _ c v (STB_sub _ _ _ _ _ _ (cN U_leaf G) vN Hr Hr' H I Hn) _ _ He').
  + replace (subst_term (up_term_term σ) P)[(subst_term σ n)..] with (subst_term σ P[n..]) by now asimpl.
    now apply IH.
  + exact (NS_sub _ _ _ _ _ _ _ Hr H Hc).
- intros s' G r P n V0 c0 V c v Hn HL IH Hc He σ r' Hr Hr' H; left.
  assert (He' : EQ (inst r' (subst_term σ (tEmptyElim P n))) c0 (dvt c0 (inst r' (subst_term σ (tEmptyElim P n)))) c v) by (rewrite !(SUB_inst _ _ _ _ _ H); exact He).
  refine (neEmp s' _ _ _ _ _ c0 _ c v (NEs_sub _ _ _ _ _ Hr H Hn) _ _ He').
  + replace (subst_term (up_term_term σ) P)[(subst_term σ n)..] with (subst_term σ P[n..]) by now asimpl.
    now apply IH.
  + exact (NS_sub _ _ _ _ _ _ _ Hr H Hc).
- intros s' G r A R P F b n V0 c0 V c v Hn HL IH Hc He σ r' Hr Hr' H; left.
  assert (He' : EQ (inst r' (subst_term σ (tAccElim A R P F b n))) c0 (dvt c0 (inst r' (subst_term σ (tAccElim A R P F b n)))) c v) by (rewrite !(SUB_inst _ _ _ _ _ H); exact He).
  refine (neAcc _ _ _ _ _ _ _ _ _ _ c0 _ c v (NEs_sub _ _ _ _ _ Hr H Hn) _ _ He').
  + replace (subst_term (up_term_term (up_term_term σ)) P)[(subst_term σ n) .: (subst_term σ b)..] with (subst_term σ P[n .: b..]) by now asimpl.
    now apply IH.
  + exact (NS_sub _ _ _ _ _ _ _ Hr H Hc).
- intros s' G r A y P hr z n V0 c0 V c v Hn HL IH Hc He σ r' Hr Hr' H; left.
  assert (He' : EQ (inst r' (subst_term σ (tIdElim A y P hr z n))) c0 (dvt c0 (inst r' (subst_term σ (tIdElim A y P hr z n)))) c v) by (rewrite !(SUB_inst _ _ _ _ _ H); exact He).
  refine (neId s' _ _ _ _ _ _ _ _ _ c0 _ c v (NEs_sub _ _ _ _ _ Hr H Hn) _ _ He').
  + replace (subst_term (up_term_term (up_term_term σ)) P)[(subst_term σ n) .: (subst_term σ z)..] with (subst_term σ P[n .: z..]) by now asimpl.
    now apply IH.
  + exact (NS_sub _ _ _ _ _ _ _ Hr H Hc).
- intros G r n Bf G0 w0 Va a Ka Vf f g V c v HN0 IHn Hv σ r' Hr Hr' H; destruct (NE_ok _ _ _ _ _ _ HN0 Hr) as [Hs _].
  assert (He : EQ (inst r' (subst_term σ (tFst n))) (rc w0 a) (g1 g G hid) c v) by (rewrite (SUB_inst _ _ _ _ _ H); exact Hv).
  destruct (IHn _ _ Hr Hr' H) as [K|[HH K]]; [left; exact (neFst G r' _ Bf G0 w0 _ a _ _ f g _ c v K He)|right].
  split; [exact (HS_Q _ _ _ _ _ (proj1 (HS_sg _ _ _ _ _ _ _ _ _ Hs HH)) (proj1 Hv))|exact (VAL_sim _ _ _ _ _ _ _ _ _ _ Hr' He (proj1 (VAL_inv _ _ _ _ _ _ K)))].
- intros G r n Bf G0 w0 Va a Ka Vf f g k q V c v HN0 IHn Hv σ r' Hr Hr' H; destruct (NE_ok _ _ _ _ _ _ HN0 Hr) as [Hs [Hg _]].
  assert (HI : exists k' q', EQ (inst r' (subst_term σ (tSnd n))) (f G w0 (inst r' (subst_term σ (tFst n))) (g1 g G hid) k') (g2 g G hid (inst r' (subst_term σ (tFst n))) k' q') c v).
  { rewrite !(SUB_inst _ _ _ _ _ H); exists k, q; exact Hv. }
  destruct HI as (k'&q'&He).
  destruct (IHn _ _ Hr Hr' H) as [K|[HH K]]; [left; exact (neSnd G r' _ Bf G0 w0 _ a _ _ f g k' q' _ c v K He)|right].
  split; [exact (HS_Q _ _ _ _ _ (proj2 (HS_sg _ _ _ _ _ _ _ _ _ Hs HH) _ _ k (conj (sg_a _ _ _ Hs) (sg_A _ _ _ _ _ _ Hg))) (proj1 Hv))|].
  exact (VAL_sim _ _ _ _ _ _ _ _ _ _ Hr' He (proj2 (VAL_inv _ _ _ _ _ _ K) k' q')).
- intros; constructor.
- intros; constructor.
- intros G r u so C _ IH σ r' Hr Hr' H; apply vlT; rewrite (SUB_inst _ _ _ _ _ H); now apply IH.
- intros G r u l S _ IH σ r' Hr Hr' H; constructor; now apply IH.
- intros G r u Bf G0 w0 Va a Ka Vf f g _ IH σ r' Hr Hr' H; constructor; intros D w b v k Hb.
  assert (Eq : subst_term (up_term_term σ) (tApp (shf u) (tRel 0)) = tApp (shf (subst_term σ u)) (tRel 0)) by (cbn; now rewrite Pred.shf_sub).
  refine (eq_ind _ (fun t => VAL D _ t _ _ _) _ _ Eq).
  apply (IH D w b v k Hb); [apply sim_cons; [exact Hb|now apply sim_rst]|apply sim_cons; [exact Hb|now apply sim_rst]|now apply SUB_cons].
- intros G r u Bf G0 w0 Va a Ka Vf f g Hs Hu _ IH1 _ IH2 σ r' Hr Hr' H; constructor.
  + exact Hs.
  + exact (STB_sub _ _ _ _ _ _ (cSg G Bf G0 w0 a f) g Hr Hr' H Hs Hu).
  + exact (IH1 _ _ Hr Hr' H).
  + refine (eq_ind_r (fun z => forall (k : Ka G w0 z (g1 g G hid) z (g1 g G hid)) (q : gR g G hid z), VAL G r' (tSnd (subst_term σ u)) _ (f G w0 z (g1 g G hid) k) (g2 g G hid z k q)) _ (SUB_inst _ _ _ _ (tFst u) H)).
    intros k q; exact (IH2 k q _ _ Hr Hr' H).
Qed.

(** * All codes qualify *)
Lemma SUB_one G (r : env G) u V (d : bcode G V) v : okenv r -> HS G V d -> VAL G r u _ d v -> STB r u d v -> SUB (u..) (cons (Ent (inst r u) d v) r) r.
Proof. intros Hr Hd Hu Hs [|n]; split; [reflexivity|right; auto|reflexivity|left; exists n; split; [reflexivity|apply Hr]]. Qed.
Lemma HS_DS G V (d : bcode G V) : wf d -> HS G V d -> DS G d.
Proof.
intros Hd Hh r u v Hr Hu Hs t W c g Ht; pose proof (conj Hd (proj1 Hs)) as He; change (okE (Ent (inst r u) d v)) in He.
refine (proj2 (proj2 substitution_all) _ _ _ _ _ _ Ht (u..) r _ Hr _); [apply sim_cons; [exact He|now apply sim_rst]|].
intros [|n]; [exact (SUB_one _ _ _ _ _ _ Hr Hh Hu Hs 0)|split; [symmetry; apply Rh_id|left; exists n; split; [reflexivity|exact (rstE_id _ _ (Hr n))]]].
Qed.
(* the content of [HS], without assuming that the code itself is well-formed *)
Definition HB G V (c : bcode G V) : Prop :=
  (forall X (w : X ⊑ G) (Bf : bfam X) G0 (w0 : X ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)),
    Q (rc w c) (cPi X Bf G0 w0 a f) -> plh (cPi X Bf G0 w0 a f) \/ DS X (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS X _ (f X w0 b v k)) /\
  (forall X (w : X ⊑ G) (Bf : bfam X) G0 (w0 : X ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)),
    Q (rc w c) (cSg X Bf G0 w0 a f) -> HS X _ (rc w0 a) /\ forall b v k, okE (Ent b (rc w0 a) v) -> HS X _ (f X w0 b v k)).
Lemma HB_HS G V (c : bcode G V) : HB G V c -> forall X (w : X ⊑ G) V' (c' : bcode X V'), Q (rc w c) c' -> HS X V' c'.
Proof.
intros [H Hg] X w V' c' Hc; constructor; [intros Y y Bf1 G1 w1 Va1 a1 Ka1 Vf1 f1 HP|intros Y y Bf1 G1 w1 Va1 a1 Ka1 Vf1 f1 HP].
- exact (H Y (y ∘ w) Bf1 G1 w1 Va1 a1 Ka1 Vf1 f1 (Q_step _ _ _ _ w _ c' _ y _ _ Hc HP)).
- exact (Hg Y (y ∘ w) Bf1 G1 w1 Va1 a1 Ka1 Vf1 f1 (Q_step _ _ _ _ w _ c' _ y _ _ Hc HP)).
Qed.
(* by induction on the code *)
Lemma HB_all G V (c : bcode G V) : HB G V c.
Proof.
induction c as [G T0 P|G|G so|G l|G Bf G0 w0 Va a IHa Ka Vf f IHf|G Bf G0 w0 Va a IHa Ka Vf f IHf]; (split; [intros X w Bf1 G1 w1 Va1 a1 Ka1 Vf1 f1 H|intros X w Bf1 G1 w1 Va1 a1 Ka1 Vf1 f1 H]); try (destruct H; fail).
- left; exact (proj1 (proj2 H)).
- destruct H as [H|H]; [left; exact (proj1 (proj2 H))|right]; change (Sq (cPi X (rstb w Bf) G0 (w ∘ w0) a f) (cPi X Bf1 G1 w1 a1 f1)) in H.
  pose proof ((pi_dom _ _ _ _ _ _ H) X hid) as Ha; change (Q (rc (w ∘ w0) a) (rc w1 a1)) in Ha.
  split; [exact (HS_DS _ _ _ (q_r _ _ _ Ha) (HB_HS _ _ _ IHa _ _ _ _ Ha))|]; intros b v k [_ Hb].
  destruct (e_from _ _ _ Ha Hb) as [v0 Hv].
  pose proof (proj2 (pi_K _ _ _ (S_l _ _ _ _ _ _ H) X hid _ _) (conj (q_l _ _ _ Ha) (e_l _ _ _ Ha Hv))) as k0.
  exact (HB_HS _ _ _ (IHf X (w ∘ w0) b v0 k0) _ hid _ _ (Q_hidl _ _ _ _ _ (app_Q _ _ _ _ _ _ _ _ _ _ H Hv k0 k))).
- change (Q (cSg X (rstb w Bf) G0 (w ∘ w0) a f) (cSg X Bf1 G1 w1 a1 f1)) in H; apply sg_P in H.
  pose proof ((pi_dom _ _ _ _ _ _ H) X hid) as Ha; change (Q (rc (w ∘ w0) a) (rc w1 a1)) in Ha.
  split; [exact (HB_HS _ _ _ IHa _ _ _ _ Ha)|]; intros b v k [_ Hb].
  destruct (e_from _ _ _ Ha Hb) as [v0 Hv].
  pose proof (proj2 (pi_K _ _ _ (S_l _ _ _ _ _ _ H) X hid _ _) (conj (q_l _ _ _ Ha) (e_l _ _ _ Ha Hv))) as k0.
  exact (HB_HS _ _ _ (IHf X (w ∘ w0) b v0 k0) _ hid _ _ (Q_hidl _ _ _ _ _ (app_Q _ _ _ _ _ _ _ _ _ _ H Hv k0 k))).
Qed.
Corollary HS_wf G V (c : bcode G V) : wf c -> HS G V c.
Proof. intros H; exact (HB_HS _ _ c (HB_all _ _ c) _ hid _ _ (Q_hid _ _ _ H)). Qed.

(** * The substitution lemma *)
Theorem substitution so G (r : env G) B u V (d : bcode G V) v V' (c : bcode G V') : okenv r -> wf d -> VAL G r u _ d v -> STB r u d v ->
  LR so G (cons (Ent (inst r u) d v) r) B _ c -> LR so G r B[u..] _ c.
Proof.
intros Hr Hd Hu Hs H; refine (proj1 substitution_all _ _ _ _ _ _ H (u..) r _ Hr (SUB_one _ _ _ _ _ _ Hr (HS_wf _ _ _ Hd) Hu Hs)).
apply sim_cons; [exact (conj Hd (proj1 Hs))|exact Hr].
Qed.
Theorem substitution_VAL G (r : env G) t u V (d : bcode G V) v V' (c : bcode G V') g : okenv r -> wf d -> VAL G r u _ d v -> STB r u d v ->
  VAL G (cons (Ent (inst r u) d v) r) t _ c g -> VAL G r t[u..] _ c g.
Proof.
intros Hr Hd Hu Hs H; refine (proj2 (proj2 substitution_all) _ _ _ _ _ _ H (u..) r _ Hr (SUB_one _ _ _ _ _ _ Hr (HS_wf _ _ _ Hd) Hu Hs)).
apply sim_cons; [exact (conj Hd (proj1 Hs))|exact Hr].
Qed.
(** application of reducible terms *)
Theorem application G (r : env G) t u (Bf : bfam G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) g v :
  okenv r -> Sq (cPi G Bf G0 w0 a f) (cPi G Bf G0 w0 a f) -> VAL G r t _ (cPi G Bf G0 w0 a f) g -> STB r t (cPi G Bf G0 w0 a f) g -> VAL G r u _ (rc w0 a) v -> STB r u (rc w0 a) v ->
  forall k, VAL G r (tApp t u) _ (f G w0 (inst r u) v k) (g G hid (inst r u) v k) /\ STB r (tApp t u) (f G w0 (inst r u) v k) (g G hid (inst r u) v k).
Proof.
intros Hr Hc Ht Hts Hu Hs k; pose proof ((pi_dom _ _ _ _ _ _ Hc) G hid) as Ha; change (wf (rc w0 a)) in Ha.
split; [|exact (STB_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hts Hs k)].
exact (apply_val _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HS_DS _ _ _ Ha (HS_wf _ _ _ Ha)) Hr Ha Ht Hu Hs k).
Qed.

(** * Neutral terms are valid *)
Lemma cS_wf G A (P : rel G) : cand (tmf A) P -> Tcv G A A -> wf (cS U_leaf G (tmf A) P).
Proof.
intros H K; split; [exact (cand_rst _ _ hid _ _ H)|split; [exact (cand_rst _ _ hid _ _ H)|split; [exact (eqr_refl _ _)|]]].
change (Tcv G (Rh (@hid _ G) A) (Rh (@hid _ G) A)); now rewrite Rh_id.
Qed.
Lemma reflect_all G V (c : bcode G V) : forall X (w : X ⊑ G) V' (c' : bcode X V'), Q (rc w c) c' ->
  forall (r : env X) t v, okenv r -> NE X r t _ c' v -> VAL X r t _ c' v.
Proof.
induction c as [G T0 P|G|G so|G l|G Bf G0 w0 Va a IHa Ka Vf f IHf|G Bf G0 w0 Va a IHa Ka Vf f IHf]; intros X w V' c' Hc r t v Hr HN; destruct c' as [X T1 P'|X|X so'|X l'|X Bf' G0' w0' Va' a' Ka' Vf' f'|X Bf' G0' w0' Va' a' Ka' Vf' f']; try (destruct Hc; fail);
  [constructor|apply VAL_pl; exact (proj1 (proj2 Hc))|constructor|constructor|constructor|constructor| |constructor].
- destruct (NE_ok _ _ _ _ _ _ HN Hr) as [_ [(K&H&_) _]]; apply (lrNeP _ _ _ _ v); [exact HN|].
  exact (cS_wf _ _ _ H (Tcv_tm _ _ _ _ K)).
- destruct (NE_ok _ _ _ _ _ _ HN Hr) as [_ [(_&H&_) _]]; apply (lrNeU _ _ _ l' v); [exact HN|]; apply El_iff; exact H.
- destruct Hc as [Hc|Hc]; [apply VAL_pl; exact (proj1 (proj2 Hc))|constructor].
  intros D y b x k Hb; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [Hwf [Ht _]].
  change (Sq (cPi X (rstb w Bf) G0 (w ∘ w0) a f) (cPi X Bf' G0' w0' a' f')) in Hc; pose proof (S_r _ _ _ _ _ _ Hc) as Hs.
  pose proof ((pi_dom _ _ _ _ _ _ Hc) D y) as Ha; destruct (e_from _ _ _ Ha (proj2 Hb)) as [x0 Hx].
  pose proof (proj2 (pi_K _ _ _ (S_l _ _ _ _ _ _ Hc) D y _ _) (conj (q_l _ _ _ Ha) (e_l _ _ _ Ha Hx))) as k0.
  set (e := Ent b (rc (y ∘ w0') a') x); assert (Ho : okenv (cons e (rste y r))) by (apply sim_cons; [exact Hb|now apply sim_rst]).
  apply (IHf D (y ∘ w ∘ w0) b x0 k0 _ hid _ _ (Q_hidl _ _ _ _ _ (pi_Q _ _ _ _ _ _ D y _ _ _ _ Hc Hx k0 k))); [exact Ho|].
  refine (neApp D (cons e (rste y r)) _ (tRel 0) (rstb y Bf') G0' (y ∘ w0') _ a' _ _ f' (res (cPi X Bf' G0' w0' a' f') y v) x k _ _ _ (S_rst _ _ _ _ _ _ _ y Hs) _ _ (STB_var _ (cons e (rste y r)) 0 Ho) _).
  + refine (proj1 (proj2 renaming) _ _ _ _ _ _ HN _ y shift _ _ _ _ Hr Ho (REN_shift _ _ y e _ Hr) _).
    exact (EQ_rst _ _ _ _ _ _ _ _ y (EQ_refl _ _ _ _ Hwf Ht)).
  + apply (IHa D (y ∘ w ∘ w0) _ _ Ha _ _ _ Ho); constructor; exact Hb.
  + pose proof (pi_Q _ _ _ _ _ _ D y _ _ _ _ Hs (proj2 Hb) k k) as K1; pose proof (pi_T _ _ _ _ _ _ Hs _ _ _ _ D y _ _ _ _ Ht (proj2 Hb) k k) as K2.
    rewrite inst_eta; exact (conj K1 K2).
- exact (proj1 (NE_ok _ _ _ _ _ _ HN Hr)).
- exact (proj2 (NE_ok _ _ _ _ _ _ HN Hr)).
- destruct (NE_ok _ _ _ _ _ _ HN Hr) as [Hs [Ht _]]; change (Q (cSg X (rstb w Bf) G0 (w ∘ w0) a f) (cSg X Bf' G0' w0' a' f')) in Hc.
  refine (IHa X (w ∘ w0) _ _ ((pi_dom _ _ _ _ _ _ (sg_P Hc)) X hid) _ _ _ Hr _).
  exact (neFst X r t Bf' G0' w0' _ a' _ _ f' v _ _ _ HN (conj (sg_a _ _ _ Hs) (sg_A _ _ _ _ _ _ Ht))).
- intros k q; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [Hs [Ht _]]; change (Q (cSg X (rstb w Bf) G0 (w ∘ w0) a f) (cSg X Bf' G0' w0' a' f')) in Hc.
  pose proof ((pi_dom _ _ _ _ _ _ (sg_P Hc)) X hid) as Ha; change (Q (rc (w ∘ w0) a) (rc w0' a')) in Ha.
  pose proof (sg_A _ _ _ _ _ _ Ht) as HA; destruct (e_from _ _ _ Ha HA) as [x0 Hx].
  pose proof (proj2 (pi_K _ _ _ (S_l _ _ _ _ _ _ (sg_P Hc)) X hid _ _) (conj (q_l _ _ _ Ha) (e_l _ _ _ Ha Hx))) as k0.
  refine (IHf X (w ∘ w0) _ x0 k0 _ hid _ _ (Q_hidl _ _ _ _ _ (app_Q _ _ _ _ _ _ _ _ _ _ (sg_P Hc) Hx k0 k)) _ _ _ Hr _).
  exact (neSnd X r t Bf' G0' w0' _ a' _ _ f' v k q _ _ _ HN (sg_B _ _ _ _ _ _ Hs Ht HA HA k q k q)).
Qed.
Theorem reflect G (r : env G) t V (c : bcode G V) v : okenv r -> NE G r t _ c v -> VAL G r t _ c v.
Proof. intros Hr H; exact (reflect_all _ _ c _ hid _ _ (Q_hid _ _ _ (proj1 (NE_ok _ _ _ _ _ _ H Hr))) _ _ _ Hr H). Qed.
Corollary VAL_var G (r : env G) n : okenv r -> VAL G r (tRel n) _ (ec (r n)) (ev (r n)) /\ STB r (tRel n) (ec (r n)) (ev (r n)).
Proof. intros Hr; split; [apply reflect; [exact Hr|constructor; exact (Hr n)]|now apply STB_var]. Qed.

End Gt.

Print Assumptions substitution_all. Print Assumptions HS_wf. Print Assumptions substitution. Print Assumptions substitution_VAL. Print Assumptions application. Print Assumptions reflect.
