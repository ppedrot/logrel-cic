(* Irrelevance: the code of a type is unique up to equivalence, and so is the value of a term. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel IdRel LR Subst.
Section Gt.
Context {GT : GenTyping}.


(** * Shrinking candidates *)
(* Reduction chooses a candidate for the argument of an introduction of accessibility, so two derivations may
   have different ones. We compare them in an environment with their intersection. *)
Definition SH {G} (r r1 : env G) := forall n, r1 n = r n \/ exists (F F1 : fam G) t (P P1 : rel G), r n = Ent t (cS U_leaf G F P) tt /\ r1 n = Ent t (cS U_leaf G F1 P1) tt /\ forall D w u u', P1 D w u u' -> P D w u u'.
Lemma SH_refl G (r : env G) : SH r r. Proof. now left. Qed.
Lemma SH_inst G (r r1 : env G) t : SH r r1 -> inst r1 t = inst r t.
Proof. intros H; unfold inst; apply ext_term; intros n; unfold sub; destruct (H n) as [->|(F&F1&u&P&P1&->&->&_)]; reflexivity. Qed.
Lemma SH_cons D G (w : D ⊑ G) e (r r1 : env G) : SH r r1 -> SH (cons e (rste w r)) (cons e (rste w r1)).
Proof.
intros H [|n]; [now left|]; destruct (H n) as [e1|(F&F1&t&P&P1&e1&e2&K)]; cbn [cons]; unfold rste.
- left; now rewrite e1.
- right; exists (rstf w F), (rstf w F1), (Rh w t), (rst w P), (rst w P1); rewrite e1, e2; split; [reflexivity|split; [reflexivity|]]; intros X u a b; exact (K X (u ∘ w) a b).
Qed.
Lemma SH_ext G o (r r1 : env G) : SH r r1 -> SH (ext o r) (ext o r1).
Proof. intros H; destruct o; [|exact H]; intros [|n]; [now left|exact (H n)]. Qed.
Lemma SH_SUB G (r r1 : env G) : okenv r1 -> SH r r1 -> SUB tRel r r1.
Proof.
intros Hr H n; destruct (H n) as [e|(F&F1&t&P&P1&e&e1&K)].
- split; [change (et (r1 n) = et (r n)); now rewrite e|left; exists n; split; [reflexivity|rewrite <- e; exact (Hr n)]].
- split; [change (et (r1 n) = et (r n)); now rewrite e, e1|right].
  pose proof (STB_var _ r1 n Hr) as Hs; rewrite e; rewrite e1 in Hs; cbn [ec ev accE] in Hs |- *.
  split; [|split; [constructor|]].
  + exact (pl_HS _ _ (cS U_leaf G _ _) I).
  + destruct Hs as [[H1 H2] H3]; split; [split; [exact (K _ _ _ _ H1)|exact (K _ _ _ _ H2)]|].
    intros D w r' Hu; destruct (H3 D w r' Hu) as [K1 K2]; split; [exact (K _ _ _ _ K1)|exact (K _ _ _ _ K2)].
Qed.
Lemma LR_sh so G (r r1 : env G) A V (c : bcode G V) : okenv r -> okenv r1 -> SH r r1 -> LR so G r A V c -> LR so G r1 A V c.
Proof. intros Hr Hr1 H HA; rewrite <- (instId'_term A); exact (proj1 substitution_all _ _ _ _ _ _ HA tRel r1 Hr Hr1 (SH_SUB _ _ _ Hr1 H)). Qed.
Lemma red_sh G (r r1 : env G) A o A' : okenv r -> okenv r1 -> SH r r1 -> red r A o A' -> red r1 A o A'.
Proof.
intros Hr Hr1 H Hred; pose proof (red_sub _ _ _ _ _ _ _ Hr Hr1 (SH_SUB _ _ _ Hr1 H) Hred) as K.
rewrite (instId'_term A) in K; refine (eq_ind _ (fun t => red r1 A o t) K _ _).
destruct o; [|apply instId'_term]; cbn [shs]; rewrite <- (instId'_term A') at 2; apply ext_term; now intros [|].
Qed.
(* the intersection of two candidates *)
Definition capr {G} (P P' : rel G) : rel G := fun D w t t' => P D w t t' /\ P' D w t t'.
Lemma cand_cap G F F' (P P' : rel G) : Tcv G F F' -> cand (tmf F) P -> cand (tmf F') P' -> cand (tmf F) (capr P P').
Proof.
intros HF H H'; assert (HF' : forall D (w : D ⊑ G), Tcv D (Rh w F) (Rh w F')) by (intros D w; exact (Tcv_Rh _ _ w _ _ HF)); constructor; unfold capr; intros D w.
- intros t t' [K K']; split; [exact (c_sym H _ _ _ _ K)|exact (c_sym H' _ _ _ _ K')].
- intros t t' t'' [K K'] [L L']; split; [exact (c_trans H _ _ _ _ _ K L)|exact (c_trans H' _ _ _ _ _ K' L')].
- intros X u t t' [K K']; split; [exact (c_mono H _ _ _ _ _ _ K)|exact (c_mono H' _ _ _ _ _ _ K')].
- intros t t' N; split; [exact (c_ne H D w _ _ N)|exact (c_ne H' D w _ _ (ncv_conv _ _ _ _ _ N (HF' D w)))].
- intros t u t' u' R R' [K K']; split; [exact (c_exp H D w _ _ _ _ R R' K)|exact (c_exp H' D w _ _ _ _ (trd_conv _ _ _ _ _ R (HF' D w)) (trd_conv _ _ _ _ _ R' (HF' D w)) K')].
- intros t t' [K _]; exact (c_esc H _ _ _ _ K).
Qed.
Lemma okE_accE (G : con) F f (P : rel G) : okE (accE F f P) -> cand (tmf F) P /\ P G hid f f.
Proof. intros [[H _] [K _]]; exact (conj H K). Qed.
(* two choices of candidates have a common shrinking *)
Lemma cmpo_cap G (r r1 : env G) o o' : SH r r1 -> okenv r1 -> cmpo o o' -> oko o -> oko o' -> exists o1, oko o1 /\ SH (ext o r) (ext o1 r1) /\ SH (ext o' r1) (ext o1 r1).
Proof.
intros H Hr [->|(f&F&P&F'&P'&HF&->&->)] Ho Ho'; [exists o'; split; [exact Ho|split; [now apply SH_ext|apply SH_refl]]|].
destruct (okE_accE _ _ _ _ Ho) as [C1 K1], (okE_accE _ _ _ _ Ho') as [C2 K2].
exists (Some (accE F f (capr P P'))); split; [exact (accE_eq _ _ _ _ _ (Tcv_l _ _ _ HF) (cand_cap _ _ _ _ _ HF C1 C2) (conj K1 K2))|split].
- intros [|n]; [right; exists (tmf F), (tmf F), f, P, (capr P P'); split; [reflexivity|split; [reflexivity|now intros D w u u' []]]|exact (H n)].
- intros [|n]; [right; exists (tmf F'), (tmf F), f, P', (capr P P'); split; [reflexivity|split; [reflexivity|now intros D w u u' []]]|now left].
Qed.

(* the inversion of types which are neutral in a larger environment *)
Lemma NE_nored_sh G (r r1 : env G) t V (c : bcode G V) v : okenv r -> okenv r1 -> SH r r1 -> NE G r t V c v -> forall o t', red r1 t o t' -> False.
Proof.
intros Hr Hr1 Hsh; assert (HN : forall n v v', NRS r n v -> NRS r1 n v' -> v = v').
{ intros n v0 v0' H H'; refine (NRS_uniq _ _ _ _ _ _ H'); rewrite <- (instId'_term n); exact (STB_sub _ _ _ _ _ _ (cN U_leaf G) v0 Hr Hr1 (SH_SUB _ _ _ Hr1 Hsh) I H). }
induction 1 as [| |s G r P a b n V0 c0 V c v Hn| |s' G r A R P F b p V0 c0 V c v Hn|s' G r A x P hr y e V0 c0 V c v Hn| |]; intros o t' Hred; inversion Hred; subst; eauto.
- match goal with H : NE _ _ (tLambda _ _) _ _ _ |- _ => exact (NE_inv _ _ _ _ _ _ H) end.
- match goal with K : NRS _ _ vZ |- _ => discriminate (HN _ _ _ Hn K) end.
- match goal with K : NRS _ _ (vS _) |- _ => discriminate (HN _ _ _ Hn K) end.
- match goal with K : IRS _ _ _ _ _ _ _ _ |- _ => pose proof (proj1 (proj2 (proj2 (proj2 K)))) as K'; rewrite (SH_inst _ _ _ _ Hsh) in K'; exact (neu1_acc _ _ (NEs_id _ _ _ Hr Hn) K') end.
- match goal with K : RFS _ _ |- _ => pose proof (proj1 K) as K'; rewrite (SH_inst _ _ _ _ Hsh) in K'; exact (neu1_id _ (NEs_id _ _ _ Hr Hn) K') end.
- match goal with H : NE _ _ (tPair _ _ _ _) _ _ _ |- _ => exact (NE_inv _ _ _ _ _ _ H) end.
- match goal with H : NE _ _ (tPair _ _ _ _) _ _ _ |- _ => exact (NE_inv _ _ _ _ _ _ H) end.
Qed.
Lemma LR_ne_inv' so G (r r1 : env G) A V0 (c0 : bcode G V0) v0 V (c : bcode G V) : okenv r -> okenv r1 -> SH r r1 -> NE G r A V0 c0 v0 -> LR so G r1 A V c ->
  (exists s C, NE G r1 A _ (cT U_leaf G s) C /\ Q (cS U_leaf G (tmf (inst r1 A)) C) c) \/ (so = set /\ exists l S, NE G r1 A _ (cL U_leaf G l) S /\ Q (El (Uc S)) c).
Proof.
intros Hr Hr1 Hsh HN H; destruct (LR_inv _ _ _ _ _ _ H) as [(o&A'&K&_)|K]; [destruct (NE_nored_sh _ _ _ _ _ _ _ Hr Hr1 Hsh HN _ _ K)|].
pose proof (NE_inv _ _ _ _ _ _ HN) as K'; destruct A; try (now destruct K'); exact K.
Qed.

(* the values of a stuck term at equivalent codes *)
Lemma NS_val G (r : env G) t V (c : bcode G V) V' (c' : bcode G V') : okenv r -> Q c c' -> NS r t c -> T c c' (inst r t) (dvt c (inst r t)) (inst r t) (dvt c' (inst r t)).
Proof.
intros Hr Hi H; pose proof (H G hid r (fun n => rstE_id _ _ (Hr n))) as N; rewrite Rh_id in N.
exact (neu _ _ _ Hi _ _ N).
Qed.
Lemma pi_coB {G : con} {Bf : bfam G} {G0} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf} (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) :
  Sq (cPi G Bf G0 w0 a f) (cPi G Bf G0 w0 a f) -> coB U_leaf Bf w0 a Ka f G hid.
Proof. intros H; exact (proj1 (proj2 (proj2 (proj1 (proj2 H))))). Qed.

(** * Irrelevance *)
(* The sorts are arbitrary: a proposition has equivalent codes as a proposition and as a type. The type of a neutral term is only
   determined when it is not a proposition: a variable whose type is a proposition also has all the types which are equivalent to it,
   and the codomains of equivalent products of propositions are unrelated. *)
Lemma EQ_pl G t V (c : bcode G V) v V' (c' : bcode G V') v' : Q c c' -> plh c -> T c c t v t v -> T c' c' t v' t v' -> EQ t c v c' v'.
Proof.
intros HQ Hp H H'; split; [exact HQ|]; exact (pl_E U_leaf c c' G hid hid t v t v' Hp (pl_Q _ _ _ _ _ HQ Hp) (E_Sl _ _ _ _ _ _ _ _ _ _ H) (E_Sl _ _ _ _ _ _ _ _ _ _ H')).
Qed.
(* the code of a product of sort PROP is equivalent to the structural one *)
Lemma pi_pc s so G r F B (Bf : bfam G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) V (c : bcode G V) :
  LR so G r F _ (rc w0 a) -> (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR s D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) ->
  Sq (cPi G Bf G0 w0 a f) (cPi G Bf G0 w0 a f) -> Q (pc s (cPi G Bf G0 w0 a f)) c -> Q (cPi G Bf G0 w0 a f) c.
Proof.
intros _ HB Hs He; destruct s; [exact He|refine (q_trans _ _ _ _ (pl_sqr _ _ _ (S_Q _ _ _ _ _ _ Hs) _) He)].
intros X u b v k; exact (prop_pl _ _ _ _ _ (HB X u b v k (proj1 (pi_K _ _ _ Hs X u b v) k))).
Qed.
Theorem irr_sh :
  (forall so G r A V (c : bcode G V), LR so G r A V c -> forall s1 r1 V' (c' : bcode G V'), okenv r -> okenv r1 -> SH r r1 -> LR s1 G r1 A V' c' -> Q c c') /\
  (forall G r t V (c : bcode G V) v, NE G r t V c v -> forall r1 V' (c' : bcode G V') v', okenv r -> okenv r1 -> SH r r1 -> NE G r1 t V' c' v' ->
     EQ (inst r t) c v c' v' \/ (plh c /\ plh c')) /\
  (forall G r t V (c : bcode G V) v, VAL G r t V c v -> forall r1 V' (c' : bcode G V') v', okenv r -> okenv r1 -> SH r r1 -> Q c c' ->
     T c c (inst r t) v (inst r t) v -> T c' c' (inst r t) v' (inst r t) v' -> VAL G r1 t V' c' v' -> EQ (inst r t) c v c' v').
Proof.
apply LR_mut.
- intros so G r A o A' V c Hred _ _ IH s1 r1 V' c' Hr Hr1 Hsh Hj; pose proof (red_sh _ _ _ _ _ _ Hr Hr1 Hsh Hred) as Hred1.
  destruct (LR_inv _ _ _ _ _ _ Hj) as [(o'&A''&Hred'&_&Hj')|Hj'].
  + destruct (red_det _ _ _ _ _ Hred1 _ _ Hred') as [Ho e]; subst A''; pose proof (red_ok _ _ _ _ _ Hred) as K; pose proof (red_ok _ _ _ _ _ Hred') as K'.
    destruct (cmpo_cap _ _ _ _ _ Hsh Hr1 Ho K K') as (o1&K1&S1&S2); pose proof (sim_ext _ _ _ K1 Hr1) as Hr2.
    exact (IH _ _ _ _ (sim_ext _ _ _ K Hr) Hr2 S1 (LR_sh _ _ _ _ _ _ _ (sim_ext _ _ _ K' Hr1) Hr2 S2 Hj')).
  + exfalso; destruct A; try (now inversion Hred1); destruct Hj' as [(s2&C&HN&_)|(_&l&S&HN&_)]; exact (NE_nored _ _ _ _ _ _ HN Hr1 _ _ Hred1).
- intros G r V c H s1 r1 V' c' _ _ _ Hj; destruct (LR_inv _ _ _ _ _ _ Hj) as [(o'&A''&Hred'&_)|[e Hj']]; [inversion Hred'|].
  exact (q_trans _ _ _ _ (q_sym _ _ _ H) Hj').
- intros G r V c H s1 r1 V' c' _ _ _ Hj; destruct (LR_inv _ _ _ _ _ _ Hj) as [(o'&A''&Hred'&_)|[e Hj']]; [inversion Hred'|].
  exact (q_trans _ _ _ _ (q_sym _ _ _ H) Hj').
- intros G r V c H s1 r1 V' c' _ _ _ Hj; destruct (LR_inv _ _ _ _ _ _ Hj) as [(o'&A''&Hred'&_)|[e Hj']]; [inversion Hred'|].
  exact (q_trans _ _ _ _ (q_sym _ _ _ H) Hj').
- intros s G r V c H s1 r1 V' c' _ _ _ Hj; destruct (LR_inv _ _ _ _ _ _ Hj) as [(o'&A''&Hred'&_)|Hj']; [inversion Hred'|].
  exact (q_trans _ _ _ _ (q_sym _ _ _ H) Hj').
- intros s' so G r F B Bf G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs Hp He s1 r1 V' c' Hr Hr1 Hsh Hj.
  destruct (LR_inv _ _ _ _ _ _ Hj) as [(o'&A''&Hred'&_)|(so'&Bf'&G0'&w0'&Va'&a'&Ka'&Vf'&f'&HF'&HB'&Hs'&Hp'&He')]; [inversion Hred'|].
  pose proof (IHF _ _ _ _ Hr Hr1 Hsh HF') as Ha; pose proof (Q_e a a' Ha) as Ha'.
  refine (q_trans _ _ _ _ (q_sym _ _ _ (pi_pc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF HB Hs He)) (q_trans _ _ _ _ (S_Q w0 a f w0' a' f' _) He')).
  apply pi_Q_intro; [exact Ha|exact (pi_Kv _ _ _ Hs)|exact (pi_Kv _ _ _ Hs')|exact (pi_fnat _ _ _ Hs)|exact (pi_fnat _ _ _ Hs')|exact (pi_coB _ _ _ Hs)|exact (pi_coB _ _ _ Hs')|].
  intros X u b v b' v' Hb k k'.
  assert (Hee : eqE (Ent b (rc (u ∘ w0) a) v) (Ent b' (rc (u ∘ w0') a') v')) by (split; [exact (Q_i a a' (Eq_rst _ _ _ _ _ _ _ _ _ u Ha'))|exact Hb]).
  refine (IHB X u b v k (eqE_l _ _ _ Hee) _ (cons (Ent b (rc (u ∘ w0) a) v) (rste u r1)) _ _ _ _ _ _); [apply sim_cons; [exact (eqE_l _ _ _ Hee)|now apply sim_rst]|apply sim_cons; [exact (eqE_l _ _ _ Hee)|exact (sim_rst _ _ u _ _ Hr1)]|now apply SH_cons|].
  refine (LR_sim _ _ _ _ _ _ _ _ (HB' X u b' v' k' (eqE_r _ _ _ Hee))); apply sim_cons; [now apply eqE_sym|now apply sim_rst].
- intros sA sB G r F B Bf G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs He s1 r1 V' c' Hr Hr1 Hsh Hj.
  destruct (LR_inv _ _ _ _ _ _ Hj) as [(o'&A''&Hred'&_)|(e&sA'&sB'&Bf'&G0'&w0'&Va'&a'&Ka'&Vf'&f'&HF'&HB'&Hs'&He')]; [inversion Hred'|].
  pose proof (IHF _ _ _ _ Hr Hr1 Hsh HF') as Ha; pose proof (Q_e a a' Ha) as Ha'.
  refine (q_trans _ _ _ _ (q_sym _ _ _ He) (q_trans _ (cSg G Bf G0 w0 a f) (cSg G Bf' G0' w0' a' f') c' _ He')).
  refine (pi_Q_intro w0 a f w0' a' f' Ha (pi_Kv _ _ _ (sg_P Hs)) (pi_Kv _ _ _ (sg_P Hs')) (pi_fnat _ _ _ (sg_P Hs)) (pi_fnat _ _ _ (sg_P Hs')) (pi_coB _ _ _ (sg_P Hs)) (pi_coB _ _ _ (sg_P Hs')) _).
  intros X u b v b' v' Hb k k'.
  assert (Hee : eqE (Ent b (rc (u ∘ w0) a) v) (Ent b' (rc (u ∘ w0') a') v')) by (split; [exact (Q_i a a' (Eq_rst _ _ _ _ _ _ _ _ _ u Ha'))|exact Hb]).
  refine (IHB X u b v k (eqE_l _ _ _ Hee) _ (cons (Ent b (rc (u ∘ w0) a) v) (rste u r1)) _ _ _ _ _ _); [apply sim_cons; [exact (eqE_l _ _ _ Hee)|now apply sim_rst]|apply sim_cons; [exact (eqE_l _ _ _ Hee)|exact (sim_rst _ _ u _ _ Hr1)]|now apply SH_cons|].
  refine (LR_sim _ _ _ _ _ _ _ _ (HB' X u b' v' k' (eqE_r _ _ _ Hee))); apply sim_cons; [now apply eqE_sym|now apply sim_rst].
- intros sA G r A R b V a vR v V' c HA IHA _ IHR HR _ IHb Hb He s1 r1 V1 c1 Hr Hr1 Hsh Hj.
  destruct (LR_inv _ _ _ _ _ _ Hj) as [(o'&A''&Hred'&_)|(sA'&V0&a'&vR'&v'&HA'&HVR'&HR'&HVb'&Hb'&He')]; [inversion Hred'|].
  pose proof (IHA _ _ _ _ Hr Hr1 Hsh HA') as Ha; pose proof (Q_i (cRB a) (cRB a') (w := hid) (w' := hid) (cRB_Eq _ _ a _ _ a' G hid hid Ha)) as HQR.
  pose proof (okA_i _ _ _ _ _ _ _ _ (LR_wf _ _ _ _ _ _ HA) HR Hb) as O1; pose proof (okA_i _ _ _ _ _ _ _ _ (LR_wf _ _ _ _ _ _ HA') HR' Hb') as O2.
  pose proof (proj1 HR') as T1; pose proof (proj1 Hb') as T2; rewrite (SH_inst _ _ _ _ Hsh) in T1; rewrite (SH_inst _ _ _ _ Hsh) in T2.
  pose proof (IHR r1 _ (cRB a') vR' Hr Hr1 Hsh HQR (proj1 HR) T1 HVR') as [_ ER]; pose proof (IHb _ _ _ _ Hr Hr1 Hsh Ha (proj1 Hb) T2 HVb') as [_ Eb].
  rewrite !(SH_inst _ _ _ _ Hsh) in O2; rewrite !(SH_inst _ _ _ _ Hsh) in He'.
  refine (q_trans _ _ _ _ (q_sym _ _ _ He) (q_trans _ (cAcc a (inst r R) vR (inst r b) v) (cAcc a' (inst r R) vR' (inst r b) v') c1 _ He')).
  exact (acc_Q _ _ _ _ _ _ _ _ _ _ _ _ _ O1 O2 Ha ER Eb).
- intros sA G r A x y V a v v' V' c HA IHA _ IHx Hx _ IHy Hy He s1 r1 V1 c1 Hr Hr1 Hsh Hj.
  destruct (LR_inv _ _ _ _ _ _ Hj) as [(o'&A''&Hred'&_)|(sA'&V0&a'&v1&v1'&HA'&HVx'&Hx'&HVy'&Hy'&He')]; [inversion Hred'|].
  pose proof (IHA _ _ _ _ Hr Hr1 Hsh HA') as Ha.
  pose proof (proj1 Hx') as T1; pose proof (proj1 Hy') as T2; rewrite (SH_inst _ _ _ _ Hsh) in T1; rewrite (SH_inst _ _ _ _ Hsh) in T2.
  pose proof (IHx _ _ _ _ Hr Hr1 Hsh Ha (proj1 Hx) T1 HVx') as [_ Ex]; pose proof (IHy _ _ _ _ Hr Hr1 Hsh Ha (proj1 Hy) T2 HVy') as [_ Ey].
  rewrite !(SH_inst _ _ _ _ Hsh) in He'.
  refine (q_trans _ _ _ _ (q_sym _ _ _ He) (q_trans _ (cId a (inst r x) v (inst r y) v') (cId a' (inst r x) v1 (inst r y) v1') c1 _ He')).
  exact (id_Q _ _ _ _ _ _ _ _ _ _ _ _ _ (LR_wf _ _ _ _ _ _ HA) (LR_wf _ _ _ _ _ _ HA') Ha Ex Ey).
- intros so G r A C V c HN IH H s1 r1 V' c' Hr Hr1 Hsh Hj.
  destruct (LR_ne_inv' _ _ _ _ _ _ _ _ _ _ Hr Hr1 Hsh HN Hj) as [(s2&C'&HN'&H')|(_&l&S&HN'&_)]; destruct (IH _ _ _ _ Hr Hr1 Hsh HN') as [[K1 K2]|[[] _]]; [|destruct K1].
  refine (q_trans _ _ _ _ (q_sym _ _ _ H) (q_trans _ (cS U_leaf G (tmf (inst r A)) C) (cS U_leaf G (tmf (inst r A)) C') c' _ _)); [|rewrite (SH_inst _ _ _ _ Hsh) in H'; exact H'].
  destruct K2 as (E0&E1&E2&E3); pose proof (Tcv_tm _ _ _ _ E0) as E4.
  split; [exact (cand_rst _ _ hid _ _ E1)|split; [exact (cand_rst _ _ hid _ _ E2)|split; [exact (eqr_rst _ _ hid _ _ E3)|exact (proj2 (proj2 (proj2 (cS_wf _ _ _ E1 E4))))]]].
- intros G r A V c _ IH; exact IH.
- intros G r A l S V c HN IH H s1 r1 V' c' Hr Hr1 Hsh Hj.
  destruct (LR_ne_inv' _ _ _ _ _ _ _ _ _ _ Hr Hr1 Hsh HN Hj) as [(s2&C'&HN'&_)|(e&l'&S'&HN'&H')]; destruct (IH _ _ _ _ Hr Hr1 Hsh HN') as [[K1 K2]|[[] _]]; [destruct K1|].
  refine (q_trans _ _ _ _ (q_sym _ _ _ H) (q_trans _ (El (Uc S)) (El (Uc S')) c' _ H')); apply El_iff; exact (proj1 (proj2 K2)).
- intros G r n V c v Hv r1 V' c' v' Hr Hr1 Hsh HN; apply NE_inv in HN; destruct (Hsh n) as [e|(F&F1&t&P&P1&e&e1&_)].
  + left; rewrite e in HN; exact (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ Hv) HN).
  + right; rewrite e in Hv; rewrite e1 in HN; split; [exact (pl_Q _ _ _ _ _ (proj1 Hv) I)|exact (pl_Q _ _ _ _ _ (proj1 HN) I)].
- intros G r n u Bf G0 w0 Va a Ka Vf f g v k V c v1 Hs Hn IHn _ IHu Hu Hv r1 V' c' v' Hr Hr1 Hsh HN; apply NE_inv in HN.
  destruct HN as (Bf'&G0'&w0'&Va'&a'&Ka'&Vf'&f'&g'&v0&k0&Hs0&Hn0&Hu0&Hok0&Hv0); pose proof (proj1 Hok0) as T1; clear Hok0.
  revert k0 Hv0; rewrite !(SH_inst _ _ _ _ Hsh); rewrite (SH_inst _ _ _ _ Hsh) in T1; intros k0 Hv0.
  assert (HP : Sq (cPi G Bf G0 w0 a f) (cPi G Bf' G0' w0' a' f') /\ T (cPi G Bf G0 w0 a f) (cPi G Bf' G0' w0' a' f') (inst r n) g (inst r n) g' \/ plh (cPi G Bf G0 w0 a f) /\ plh (cPi G Bf' G0' w0' a' f')).
  { destruct (IHn _ _ _ _ Hr Hr1 Hsh Hn0) as [[[K1|K1] K2]|K]; [right; exact (conj (proj1 K1) (proj1 (proj2 K1)))|left; exact (conj K1 K2)|right; exact K]. }
  destruct HP as [[K1 K2]|[P1 P2]]; [left|right; split; [exact (pl_Q _ _ _ _ _ (proj1 Hv) (P1 G hid _ _ k))|exact (pl_Q _ _ _ _ _ (proj1 Hv0) (P2 G hid _ _ k0))]].
  pose proof ((pi_dom _ _ _ _ _ _ K1) G hid) as Ha.
  destruct (IHu _ _ _ _ Hr Hr1 Hsh Ha (proj1 Hu) T1 Hu0) as [_ Eu].
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ Hv) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ Hv0)).
  exact (conj (app_Q _ _ _ _ _ _ _ _ _ _ K1 Eu _ _) (app_T _ _ _ _ _ _ K1 _ _ _ _ _ _ _ _ K2 Eu _ _)).
- intros s G r P a b n V0 c0 V c v Hn HL IH Hc He r1 V' c' v' Hr Hr1 Hsh HN; left; apply NE_inv in HN; destruct HN as (s1&V1&c1&_&HL1&_&He1); rewrite !(SH_inst _ _ _ _ Hsh) in He1.
  pose proof (IH _ _ _ _ Hr Hr1 Hsh HL1) as Hi.
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ He) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ He1)); split; [exact Hi|].
  exact (NS_val _ _ _ _ _ _ _ Hr Hi Hc).
- intros s' G r P n V0 c0 V c v Hn HL IH Hc He r1 V' c' v' Hr Hr1 Hsh HN; left; apply NE_inv in HN; destruct HN as (s1&V1&c1&_&HL1&_&He1); rewrite !(SH_inst _ _ _ _ Hsh) in He1.
  pose proof (IH _ _ _ _ Hr Hr1 Hsh HL1) as Hi.
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ He) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ He1)); split; [exact Hi|].
  exact (NS_val _ _ _ _ _ _ _ Hr Hi Hc).
- intros s' G r A R P F b n V0 c0 V c v Hn HL IH Hc He r1 V' c' v' Hr Hr1 Hsh HN; left; apply NE_inv in HN; destruct HN as (s1&V1&c1&_&HL1&_&He1); rewrite !(SH_inst _ _ _ _ Hsh) in He1.
  pose proof (IH _ _ _ _ Hr Hr1 Hsh HL1) as Hi.
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ He) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ He1)); split; [exact Hi|].
  exact (NS_val _ _ _ _ _ _ _ Hr Hi Hc).
- intros s' G r A x P hr y n V0 c0 V c v Hn HL IH Hc He r1 V' c' v' Hr Hr1 Hsh HN; left; apply NE_inv in HN; destruct HN as (s1&V1&c1&_&HL1&_&He1); rewrite !(SH_inst _ _ _ _ Hsh) in He1.
  pose proof (IH _ _ _ _ Hr Hr1 Hsh HL1) as Hi.
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ He) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ He1)); split; [exact Hi|].
  exact (NS_val _ _ _ _ _ _ _ Hr Hi Hc).
- intros G r n Bf G0 w0 Va a Ka Vf f g V c v Hn IHn Hv r1 V' c' v' Hr Hr1 Hsh HN; left; apply NE_inv in HN.
  destruct HN as (Bf'&G0'&w0'&Va'&a'&Ka'&Vf'&f'&g'&Hn0&Hv0); rewrite (SH_inst _ _ _ _ Hsh) in Hv0; destruct (IHn _ _ _ _ Hr Hr1 Hsh Hn0) as [[K1 K2]|[[] _]].
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ Hv) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ Hv0)).
  exact (conj ((pi_dom _ _ _ _ _ _ (sg_P K1)) G hid) (sg_A _ _ _ _ _ _ K2)).
- intros G r n Bf G0 w0 Va a Ka Vf f g k q V c v Hn IHn Hv r1 V' c' v' Hr Hr1 Hsh HN; left; apply NE_inv in HN.
  destruct HN as (Bf'&G0'&w0'&Va'&a'&Ka'&Vf'&f'&g'&k0&q0&Hn0&Hv0); revert k0 q0 Hv0; rewrite !(SH_inst _ _ _ _ Hsh); intros k0 q0 Hv0.
  destruct (IHn _ _ _ _ Hr Hr1 Hsh Hn0) as [[K1 K2]|[[] _]]; pose proof (sg_A _ _ _ _ _ _ K2) as HA.
  refine (EQ_trans _ _ _ _ _ _ _ _ _ _ (EQ_sym _ _ _ _ _ _ _ Hv) (EQ_trans _ _ _ _ _ _ _ _ _ _ _ Hv0)).
  exact (sg_B _ _ _ _ _ _ K1 K2 HA HA k q k0 q0).
- intros G r u T0 P v r1 V' c' v' _ _ _ HQ H1 H2 _; exact (EQ_pl _ _ _ _ _ _ _ _ HQ I H1 H2).
- intros G r u v r1 V' c' v' _ _ _ HQ H1 H2 _; split; [exact HQ|]; destruct c'; try contradiction; split; [exact (nrel_uniq _ _ _ _ _ _ (proj2 H1) (proj2 H2))|exact (proj2 H1)].
- intros G r u so C _ IH r1 V' c' v' Hr Hr1 Hsh HQ H1 H2 H; split; [exact HQ|]; destruct c'; try contradiction; cbn in HQ; subst.
  destruct (IH _ _ _ _ Hr Hr1 Hsh (VAL_inv _ _ _ _ _ _ H)) as (K1&K2&K3&_); destruct H1 as (E0&E1&_), H2 as (_&E2&_); exact (conj E0 (conj E1 (conj E2 K3))).
- intros G r u l S _ IH r1 V' c' v' Hr Hr1 Hsh HQ H1 H2 H; split; [exact HQ|]; destruct c'; try contradiction.
  split; [exact (proj1 H1)|split; [apply El_iff; exact (IH _ _ _ _ Hr Hr1 Hsh (VAL_inv _ _ _ _ _ _ H))|exact (conj (proj1 (proj2 (proj2 H1))) (proj2 (proj2 (proj2 H2))))]].
- intros G r u Bf G0 w0 Va a Ka Vf f g _ IH r1 V' c' g' Hr Hr1 Hsh HQ' H1 H2 H; destruct c' as [G P'| | | |G Bf' G0' w0' Va' a' Ka' Vf' f'|]; try contradiction; [exact (EQ_pl _ _ _ _ _ _ _ _ HQ' (proj1 HQ') H1 H2)|].
  destruct HQ' as [HQ|HQ]; [exact (EQ_pl _ _ _ (cPi G Bf G0 w0 a f) _ _ (cPi G Bf' G0' w0' a' f') _ (or_introl HQ) (proj1 HQ) H1 H2)|]; split; [exact (S_Q _ _ _ _ _ _ HQ)|].
  pose proof (S_l _ _ _ _ _ _ HQ) as HQl; pose proof (S_r _ _ _ _ _ _ HQ) as HQr.
  pose proof (pi_dom _ _ _ _ _ _ HQ) as Ha; pose proof (VAL_inv _ _ _ _ _ _ H) as K; cbn [VALi] in K.
  apply pi_T_intro; [exact HQ|exact H1|exact H2|]; intros X y b v b' v' Hb k k'.
  pose proof (e_l _ _ _ (Ha X y) Hb) as Hl; destruct (e_to _ _ _ (Ha X y) Hl) as [v1 Hv].
  assert (He : eqE (Ent b (rc (y ∘ w0) a) v) (Ent b (rc (y ∘ w0') a') v1)) by exact (conj (Ha X y) Hv).
  pose proof (eqE_l _ _ _ He) as Ol; pose proof (eqE_r _ _ _ He) as Or.
  pose proof (proj2 (pi_K _ _ _ HQr X y _ _) Or) as k1.
  pose proof (pi_Q _ _ _ _ _ _ X y _ _ _ _ HQ Hv k k1) as Qf.
  pose proof (pi_T _ _ _ _ _ _ HQl _ _ _ _ X y _ _ _ _ H1 (proj2 Ol) k k) as T1; pose proof (pi_T _ _ _ _ _ _ HQr _ _ _ _ X y _ _ _ _ H2 (proj2 Or) k1 k1) as T2.
  assert (V2 : VAL X (cons (Ent b (rc (y ∘ w0) a) v) (rste y r1)) (tApp (shf u) (tRel 0)) _ (f' X (y ∘ w0') b v1 k1) (g' X y b v1 k1)).
  { refine (VAL_sim _ _ _ _ _ _ _ _ _ _ _ _ (K X y b v1 k1 Or)); [apply sim_cons; [now apply eqE_sym|now apply sim_rst]|].
    rewrite inst_eta, (SH_inst _ _ _ _ Hsh); exact (conj (q_r _ _ _ Qf) T2). }
  assert (E1 : EQ (tApp (Rh y (inst r u)) b) (f X (y ∘ w0) b v k) (g X y b v k) (f' X (y ∘ w0') b v1 k1) (g' X y b v1 k1)).
  { pose proof (IH X y b v k Ol _ _ _ (g' X y b v1 k1) (sim_cons _ _ _ _ _ Ol (sim_rst _ _ y _ _ Hr)) (sim_cons _ _ _ _ _ Ol (sim_rst _ _ y _ _ Hr1)) (SH_cons _ _ y _ _ _ Hsh) Qf) as L; rewrite inst_eta in L; cbn [et ev] in L; exact (L T1 T2 V2). }
  assert (Hb2 : T (rc (y ∘ w0') a') (rc (y ∘ w0') a') b v1 b' v') by exact (e_trans _ _ _ _ (q_sym _ _ _ (Ha X y)) (Ha X y) (e_sym _ _ _ (Ha X y) Hv) Hb).
  exact (e_trans _ _ _ _ Qf (pi_Q _ _ _ _ _ _ X y _ _ _ _ HQr Hb2 k1 k') (proj2 E1) (pi_T _ _ _ _ _ _ HQr _ _ _ _ X y _ _ _ _ H2 Hb2 k1 k')).
- intros G r u Bf G0 w0 Va a Ka Vf f g Hs _ _ IH1 _ IH2 r1 V' c' g' Hr Hr1 Hsh HQ H1 H2 H; split; [exact HQ|]; destruct c' as [| | | | |G Bf' G0' w0' Va' a' Ka' Vf' f']; try contradiction.
  destruct (VAL_inv _ _ _ _ _ _ H) as [L1 L2]; rewrite (SH_inst _ _ _ _ Hsh) in L2.
  pose proof (sg_A _ _ _ _ _ _ H1) as A1; pose proof (sg_A _ _ _ _ _ _ H2) as A2.
  pose proof (proj2 (IH1 _ _ _ _ Hr Hr1 Hsh ((pi_dom _ _ _ _ _ _ (sg_P HQ)) G hid) A1 A2 L1)) as M0.
  apply sg_T_intro; [exact HQ|exact H1|exact H2|exact M0|]; intros k q k' q'.
  exact (proj2 (IH2 k q _ _ _ _ Hr Hr1 Hsh (app_Q _ _ _ _ _ _ _ _ _ _ (sg_P HQ) M0 k k') (proj2 (sg_B _ _ _ _ _ _ Hs H1 A1 A1 k q k q))
    (proj2 (sg_B _ _ _ _ _ _ (q_r _ _ _ HQ) H2 A2 A2 k' q' k' q')) (L2 k' q'))).
Qed.
Corollary irr_sort so s1 G (r : env G) A V (c : bcode G V) V' (c' : bcode G V') : okenv r -> LR so G r A V c -> LR s1 G r A V' c' -> Q c c'.
Proof. intros Hr H H'; exact (proj1 irr_sh _ _ _ _ _ _ H _ _ _ _ Hr Hr (SH_refl _ _) H'). Qed.
Theorem irr :
  (forall so G r A V (c : bcode G V), LR so G r A V c -> forall V' (c' : bcode G V'), okenv r -> LR so G r A V' c' -> Q c c') /\
  (forall G r t V (c : bcode G V) v, NE G r t V c v -> forall V' (c' : bcode G V') v', okenv r -> NE G r t V' c' v' -> EQ (inst r t) c v c' v' \/ plh c /\ plh c') /\
  (forall G r t V (c : bcode G V) v, VAL G r t V c v -> forall V' (c' : bcode G V') v', okenv r -> Q c c' ->
     T c c (inst r t) v (inst r t) v -> T c' c' (inst r t) v' (inst r t) v' -> VAL G r t V' c' v' -> EQ (inst r t) c v c' v').
Proof.
split; [intros so G r A V c H V' c' Hr H'; exact (irr_sort _ _ _ _ _ _ _ _ _ Hr H H')|split].
- intros G r t V c v H V' c' v' Hr H'; exact (proj1 (proj2 irr_sh) _ _ _ _ _ _ H _ _ _ _ Hr Hr (SH_refl _ _) H').
- intros G r t V c v H V' c' v' Hr; exact (proj2 (proj2 irr_sh) _ _ _ _ _ _ H _ _ _ _ Hr Hr (SH_refl _ _)).
Qed.
(** two related environments give equivalent codes *)
Theorem irr_sim so G (r r' : env G) A V (c : bcode G V) V' (c' : bcode G V') : sim r r' -> LR so G r A V c -> LR so G r' A V' c' -> Q c c'.
Proof. intros H HA HA'; exact (proj1 irr _ _ _ _ _ _ (LR_sim _ _ _ _ _ _ _ H HA) _ _ (sim_r _ _ _ H) HA'). Qed.

(** the well-formedness condition of [lrPi] is derivable *)
Theorem lrPi_free s' so G (r : env G) F B (Bf : bfam G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) :
  okenv r -> Kok w0 a Ka -> coB U_leaf Bf w0 a Ka f G hid -> LR so G r F _ (rc w0 a) ->
  (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR s' D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) ->
  Sq (cPi G Bf G0 w0 a f) (cPi G Bf G0 w0 a f) /\ (plo s' (cPi G Bf G0 w0 a f) -> LR s' G r (tProd F B) _ (pc s' (cPi G Bf G0 w0 a f))).
Proof.
intros Hr Hk Hc HF HB; pose proof (LR_wf _ _ _ _ _ _ HF) as Ha; pose proof (Q_e a a Ha) as Ha'.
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
assert (Hs : Sq (cPi G Bf G0 w0 a f) (cPi G Bf G0 w0 a f)).
{ apply pi_Q_intro; [exact Ha|exact Hk|exact Hk|exact Hf|exact Hf|exact Hc|exact Hc|]; intros X u b v b' v' Hb k k'.
  assert (Hee : eqE (Ent b (rc (u ∘ w0) a) v) (Ent b' (rc (u ∘ w0) a) v')) by (split; [exact (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ u Ha'))|exact Hb]).
  refine (irr_sim _ _ _ _ _ _ _ _ _ _ (HB X u b v k (eqE_l _ _ _ Hee)) (HB X u b' v' k' (eqE_r _ _ _ Hee))); apply sim_cons; [exact Hee|now apply sim_rst]. }
split; [exact Hs|]; intros Hp; apply (lrPi s' so G r F B Bf G0 w0 _ a _ _ f); [exact HF|exact HB|exact Hs|exact Hp|]; exact (pc_eq s' _ _ _ _ _ (S_Q _ _ _ _ _ _ Hs) Hp Hp).
Qed.
(** the same for pairs, whose codes are well-formed as those of products are *)
Theorem lrSig_free sA sB G (r : env G) A B (Bf : bfam G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v b v), bcode D (Vf D w b v k)) :
  okenv r -> Kok w0 a Ka -> coB U_leaf Bf w0 a Ka f G hid -> LR sA G r A _ (rc w0 a) ->
  (forall D (w : D ⊑ G) b v (k : Ka D (w ∘ w0) b v b v), okE (Ent b (rc (w ∘ w0) a) v) -> LR sB D (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) B _ (f D (w ∘ w0) b v k)) ->
  wf (cSg G Bf G0 w0 a f) /\ LR set G r (tSig A B) _ (cSg G Bf G0 w0 a f).
Proof.
intros Hr Hk Hc HA HB; destruct (lrPi_free sB sA G r A B Bf G0 w0 Va a Ka Vf f Hr Hk Hc HA HB) as [Hs _].
change (wf (cSg G Bf G0 w0 a f)) in Hs; split; [exact Hs|].
exact (lrSig sA sB G r A B Bf G0 w0 _ a _ _ f _ _ HA HB Hs Hs).
Qed.


Theorem substitution_iff so G (r : env G) B u V (d : bcode G V) v V0 (c0 : bcode G V0) V' (c : bcode G V') :
  okenv r -> wf d -> VAL G r u _ d v -> STB r u d v -> LR so G (cons (Ent (inst r u) d v) r) B _ c0 ->
  (LR so G (cons (Ent (inst r u) d v) r) B _ c <-> LR so G r B[u..] _ c).
Proof.
intros Hr Hd Hu Hs H0; split; [exact (substitution _ _ _ _ _ _ _ _ _ _ Hr Hd Hu Hs)|intros H].
assert (Ho : okenv (cons (Ent (inst r u) d v) r)) by (apply sim_cons; [exact (conj Hd (proj1 Hs))|exact Hr]).
exact (LR_Q _ _ _ _ _ _ _ _ Ho H0 (proj1 irr _ _ _ _ _ _ (substitution _ _ _ _ _ _ _ _ _ _ Hr Hd Hu Hs H0) _ _ Hr H)).
Qed.

End Gt.

Print Assumptions irr. Print Assumptions irr_sim. Print Assumptions lrPi_free. Print Assumptions substitution_iff.
