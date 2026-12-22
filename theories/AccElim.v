(* The eliminator of accessibility: correct values, by recursion on the domain of the relation. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes AccRel LR Subst Irr Valid Sem Rules Nat Acc.
Import Pred (cv, cv_sym, cv_trans).

(** * Syntax *)
Lemma accIh_sub sA s A R P F x f σ : subst_term σ (accIh sA s A R P F x f) =
  accIh sA s (subst_term σ A) (subst_term σ R) (subst_term (up_term_term σ) P) (subst_term σ F) (subst_term σ x) (subst_term σ f).
Proof. exact (f_equal (fun t => match t with tApp _ i _ => i | _ => t end) (accRed_sub sA s A R P F x f σ)). Qed.
Lemma ren2 x t : ren_term shift (ren_term x t) = ren_term (fun n => S (x n)) t. Proof. rewrite renRen_term; now apply extRen_term. Qed.
Lemma ren2_up x t : ren_term (upRen_term_term shift) (ren_term (upRen_term_term x) t) = ren_term (upRen_term_term (fun n => S (x n))) t.
Proof. rewrite renRen_term; apply extRen_term; now intros [|n]. Qed.
Lemma sub_up_ren G (r : env G) x t : subst_term (up_term_term (sub r)) (ren_term (upRen_term_term x) t) = subst_term (up_term_term (sub (fun n => r (x n)))) t.
Proof. rewrite renSubst_term; apply ext_term; now intros [|n]. Qed.
Lemma pc_isS s G V (c : bcode G V) : s = prop -> isS (pc s c). Proof. intros ->; exact I. Qed.
Definition cdV {G V} (_ : bcode G V) := V.
Lemma wk0 G V (c : bcode G V) v (r : env G) t t' X (u : X ⊑ G) e : okenv r -> okE e -> wf c -> V2 r t t' c v -> V2 (cons e (rste u r)) (shf t) (shf t') (rc u c) (res c u v).
Proof.
intros Hr He Hc H; pose proof (cons_ok _ _ _ u e Hr He) as Ho.
exact (V2_ren _ _ _ _ _ _ _ _ u shift _ _ _ _ Hr Ho Hc (REN_shift _ _ u e _ Hr) H (EQ_rst _ _ _ _ _ _ _ _ u (EQ_refl _ _ _ _ Hc (proj1 (proj2 (proj1 H)))))).
Qed.

Section Elim.
Context {G : context} {V} (sA s : sort) (a : bcode G V) vR (Ha : wf a) (HvR : exists t, T (cRB sA a) (cRB sA a) t vR t vR).
Context {CV : forall D (w : D ⊑ G) x v, vK a D w x v -> forall X, X ⊑ D -> Type} (Cn : forall D (w : D ⊑ G) x v (k : vK a D w x v), bcode D (CV D w x v k)).
Notation R := (ord U_leaf a vR).
Notation AW := (AW sA a vR). Notation IW := (IW sA a vR).
Notation RR := (RR a vR Ha). Notation KO := (KO a). Notation ko := (ko sA a vR Ha HvR).
Notation ihI := (ihI sA a vR Ha HvR Cn). Notation ihP := (ihP sA a vR Ha HvR s Cn). Notation ivk := (ivk a Ha).
Notation brI := (brI sA a vR Ha HvR s Cn). Notation brF := (brF sA a vR Ha HvR s Cn). Notation brP := (brP sA a vR Ha HvR s Cn).
Notation ae := (ae a Ha).
Context (r : env G) (A A' R1 R1' P P' F F' : term).
Context (Hok : OK sA a vR G hid r A R1) (HPK : PK a s Cn G hid r P) (HPK' : PK a s Cn G hid r P') vF (HF : V2 r F F' (pc s brP) vF).
Context (HcP : forall D (w : D ⊑ G) r3 r4, sim (rste w r) r3 -> sim (rste w r) r4 -> cv (subst_term (up_term_term (sub r3)) P) (subst_term (up_term_term (sub r4)) P')).

(** * Extended environments *)
Definition At {D} (w : D ⊑ G) (r1 : env D) (ρ : nat -> nat) : Prop := okenv r1 /\ REN w ρ r r1.
Lemma r_ok : okenv r. Proof. exact (proj1 Hok). Qed.
Lemma At_wk D (w : D ⊑ G) r1 ρ X (u : X ⊑ D) e : At w r1 ρ -> okE e -> At (u ∘ w) (cons e (rste u r1)) (fun n => S (ρ n)).
Proof.
intros [Hr H] He; split; [now apply cons_ok|]; intros n; exact (eqE_trans _ _ _ _ (eqE_sym _ _ _ (rstE_comp _ _ _ u w _ (r_ok n))) (eqE_rst _ _ u _ _ (H n))).
Qed.
Lemma At_ext D (w : D ⊑ G) r1 ρ e : At w r1 ρ -> okE e -> At w (cons e r1) (fun n => S (ρ n)).
Proof. intros [Hr H] He; split; [now apply sim_cons|exact H]. Qed.
Lemma At_hid D (w : D ⊑ G) : At w (rste w r) (fun n => n). Proof. pose proof (sim_rst _ _ w _ _ r_ok) as H; exact (conj H H). Qed.
Lemma At_OK D (w : D ⊑ G) r1 ρ : At w r1 ρ -> OK sA a vR D w r1 (ren_term ρ A) (ren_term ρ R1).
Proof.
intros [Hr H]; destruct Hok as (H0&HA&HR); split; [exact Hr|split].
- exact (proj1 renaming _ _ _ _ _ _ HA _ w ρ _ _ _ H0 Hr H (Q_rcc _ _ a _ hid _ w (LR_wf _ _ _ _ _ _ HA))).
- pose proof (HcR sA a Ha _ hid) as Hc; exact (V2_ren _ _ _ _ _ _ _ _ w ρ _ _ _ _ H0 Hr Hc H HR (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Hc (proj1 (proj2 (proj1 HR)))))).
Qed.
Lemma At_PK D (w : D ⊑ G) r1 ρ P0 : PK a s Cn G hid r P0 -> At w r1 ρ -> PK a s Cn D w r1 (ren_term (upRen_term_term ρ) P0).
Proof.
intros HP [Hr H] Y z y vy k r4 ρ4 Hr4 Hs; rewrite renRen_term; refine (HP Y (z ∘ w) y vy k r4 _ Hr4 _).
intros [|n]; [exact (Hs 0)|]; refine (eqE_trans _ _ _ _ (eqE_sym _ _ _ (rstE_comp _ _ _ z w _ (r_ok n))) (eqE_trans _ _ _ _ (eqE_rst _ _ z _ _ (H n)) (Hs (S (ρ n))))).
Qed.
Lemma okx D (w : D ⊑ G) x v : vK a D w x v -> okE (Ent x (rc w a) v). Proof. exact (proj2 (kv a Ha D w x v)). Qed.
(* the code of the motive does not depend on the representatives *)
Lemma acc_Cn_LR D (w : D ⊑ G) x v k : LR s D (cons (Ent x (rc w a) v) (rste w r)) P _ (Cn D w x v k).
Proof.
pose proof (cons_ok _ _ _ w _ r_ok (okx _ _ _ _ k)) as Ho; pose proof (HPK D w x v k _ (fun n => n) Ho Ho) as H; now rewrite (rinstId'_term P : ren_term (fun n => n) P = P) in H.
Qed.
Lemma acc_Cn_wf D (w : D ⊑ G) x v k : wf (Cn D w x v k). Proof. exact (LR_wf _ _ _ _ _ _ (acc_Cn_LR D w x v k)). Qed.
Lemma Cn_S D (w : D ⊑ G) x v k : s = prop -> isS (Cn D w x v k).
Proof. intros e; pose proof (acc_Cn_LR D w x v k) as H; revert H; generalize (Cn D w x v k); destruct s; [discriminate e|]; intros c H; exact (prop_cS _ _ _ _ _ H). Qed.
Lemma Cn_Q D (w : D ⊑ G) x v k x' v' k' : T (rc w a) (rc w a) x v x' v' -> Q (Cn D w x v k) (Cn D w x' v' k').
Proof. intros H; refine (irr_sim _ _ _ _ _ _ _ _ _ _ (acc_Cn_LR D w x v k) (acc_Cn_LR D w x' v' k')); apply sim_cons; [exact (conj (aw a Ha D w) H)|exact (sim_rst _ _ w _ _ r_ok)]. Qed.

(** * Recursive calls *)
Definition EL ρ A P F x p := fun R1 => tAccElim sA s (ren_term ρ A) (ren_term ρ R1) (ren_term (upRen_term_term ρ) P) (ren_term ρ F) x p.
Definition KA {D} (w : D ⊑ G) x v k p (z : CV D w x v k D hid) : Prop := forall (r1 : env D) ρ tx tx' tp tp', At w r1 ρ ->
  V2 r1 tx tx' (rc w a) v -> T (rc w a) (rc w a) x v (inst r1 tx) v -> V2 r1 tp tp' (cS U_leaf D (AW D w x v)) tt -> AW D w x v D hid p (inst r1 tp) ->
  V2 r1 (EL ρ A P F tx tp R1) (EL ρ A' P' F' tx' tp' R1') (Cn D w x v k) z.
Notation app2 f y r := (tApp (tApp f y sA) r prop).
Definition Rec {D} (w : D ⊑ G) x v kx f := forall X (u : X ⊑ D) y vy (ky : vK a X (u ∘ w) y vy) q, RR w x v kx X u y vy ky X hid q q -> { z | KA (u ∘ w) y vy ky (app2 (Rh u f) y q) z }.
Lemma RRq D (w : D ⊑ G) x v kx X (u : X ⊑ D) y vy (ky : KO w X u y vy) Y (z : Y ⊑ X) q t (kq : KR (RR w x v kx X u y vy (ko w X u y vy ky)) Y z q t) k1 :
  RR w x v kx Y (z ∘ u) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) k1 Y hid q q.
Proof. exact (proj1 (RR_nat sA a vR Ha HvR w x v kx X u y vy (ko w X u y vy ky) Y z k1 Y hid q q) (proj1 (proj2 kq))). Qed.
Definition ihw {D} (w : D ⊑ G) x v kx f (Z : Rec w x v kx f) X (u : X ⊑ D) y vy (ky : KO w X u y vy) Y (z : Y ⊑ X) q t (kq : KR (RR w x v kx X u y vy (ko w X u y vy ky)) Y z q t) :=
  let k1 := vK_rst U_leaf a X (u ∘ w) Y z y vy (ae X (u ∘ w)) (ko w X u y vy ky) in proj1_sig (Z Y (z ∘ u) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) k1 q (RRq D w x v kx X u y vy ky Y z q t kq k1)).
Definition ihv {D} (w : D ⊑ G) x v kx f (Z : Rec w x v kx f) := fun X (u : X ⊑ D) y vy (ky : KO w X u y vy) => @pin s X (cdV (ihI D w x v kx X u y vy ky)) (ihw w x v kx f Z X u y vy ky).
Lemma AW_hid D (w : D ⊑ G) x v p p' : AW D w x v D hid p p' <-> AccC U_leaf sA a R D w x v p p'.
Proof.
split; intros H; [exact (AccC_tr _ _ _ _ _ _ _ _ _ _ _ _ (Rh_id _ _) (rv_id _ _ a _ w v) H)|exact (AccC_tr _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym (Rh_id _ _)) (eq_sym (rv_id _ _ a _ w v)) H)].
Qed.
(* the recursive calls of an argument *)
Lemma rec_arg_V2 D (w : D ⊑ G) x v kx (r1 : env D) tx tf tf' ρ : At w r1 ρ -> Vx a D w r1 tx x v -> V2 r1 tf tf' (cS U_leaf D (IW D w x v)) tt ->
  forall X (u : X ⊑ D) y vy (ky : KO w X u y vy) Y (z : Y ⊑ X) q t (kq : KR (RR w x v kx X u y vy (ko w X u y vy ky)) Y z q t),
  V2 (cons (Ent q (rc z (cS U_leaf X (RR w x v kx X u y vy (ko w X u y vy ky)))) t) (rste z (cons (Ent y (rc u (rc w a)) vy) (rste u r1)))) (app2 (shf (shf tf)) (tRel 1) (tRel 0)) (app2 (shf (shf tf')) (tRel 1) (tRel 0))
    (cS U_leaf Y (AW Y (z ∘ u ∘ w) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy))) tt.
Proof.
intros H Hx Ht X u y vy ky Y z q t kq; pose proof (At_OK _ _ _ _ H) as O; pose proof (proj1 H) as Hr1.
assert (Hin : forall X (u : X ⊑ D) y vy ky, wf (inP sA a vR Ha w x v kx X u y vy ky)) by (intros; exact (proj1 (inv_LR0 sA a vR Ha HvR D w x v kx r1 _ _ _ O Hx) _ _ _ _ _)).
pose proof (proj1 (proj2 (inv_LR0 sA a vR Ha HvR D w x v kx r1 _ _ _ O Hx))) as Hout.
pose proof (inv_iff sA a vR Ha HvR w x v kx Hin Hout) as HE.
(* as a function, applied to the last variable, twice *)
pose proof (V2_S _ _ _ _ _ _ Hr1 (cand_eqr _ _ _ (sqr_cand _ _ _ Hout) HE) (eqr_sym _ _ _ HE) Ht) as T0.
pose proof (out_V2 hid sA (rc w a) (fun X (u : X ⊑ D) y vy (ky : KO w X u y vy) => cS U_leaf X (sqr (inP sA a vR Ha w x v kx X u y vy (ko _ _ _ _ _ ky)))) prop (fun _ _ _ _ _ _ _ => I) r1 _ _ tt T0) as T1.
pose proof (wk0 _ _ _ _ _ _ _ _ u _ Hr1 ky Hout T1) as T2; pose proof (cons_ok _ _ _ u _ Hr1 ky) as Hr2; pose proof (Q_rst _ _ _ _ _ _ u Hout) as Hc2.
pose proof (app_V2 X _ _ _ _ _ sA D u _ (rc w a) _ _ (fun X (u : X ⊑ D) y vy (ky : KO w X u y vy) => cS U_leaf X (sqr (inP sA a vR Ha w x v kx X u y vy (ko _ _ _ _ _ ky)))) _ vy y Hr2 Hc2 T2 (var_V2 _ _ 0 _ _ _ Hr2 ky) (proj2 ky) ky) as T3.
pose proof (out_V2 hid prop (cS U_leaf X (RR w x v kx X u y vy (ko _ _ _ _ _ ky))) (fun Y (z : Y ⊑ X) r t (_ : KR (RR w x v kx X u y vy (ko _ _ _ _ _ ky)) Y z r t) => cS U_leaf Y (rst z (AW X (u ∘ w) y vy))) prop (fun _ _ _ _ _ _ _ => I) _ _ _ _ T3) as T4.
pose proof (wk0 X _ (inP sA a vR Ha w x v kx X u y vy (ko _ _ _ _ _ ky)) _ _ _ _ _ z _ Hr2 kq (Hin X u y vy (ko _ _ _ _ _ ky)) T4) as T5; pose proof (cons_ok _ _ _ z _ Hr2 kq) as Hr3; pose proof (Q_rst _ _ (inP sA a vR Ha w x v kx X u y vy (ko _ _ _ _ _ ky)) _ (inP sA a vR Ha w x v kx X u y vy (ko _ _ _ _ _ ky)) _ z (Hin X u y vy (ko _ _ _ _ _ ky))) as Hc3.
pose proof (app_V2 Y _ _ _ _ _ prop X z _ (cS U_leaf X (RR w x v kx X u y vy (ko _ _ _ _ _ ky))) _ _ (fun Y (z : Y ⊑ X) r t (_ : KR (RR w x v kx X u y vy (ko _ _ _ _ _ ky)) Y z r t) => cS U_leaf Y (rst z (AW X (u ∘ w) y vy))) _ t q Hr3 Hc3 T5 (var_V2 _ _ 0 _ _ _ Hr3 kq) (proj2 kq) kq) as T6.
exact (V2_S _ _ _ _ _ _ Hr3 (cand_rst _ _ z _ (AW_cand sA a vR Ha HvR _ _ _ _ (ko _ _ _ _ _ ky))) (AW_rst sA a vR _ _ _ _ _ z) T6).
Qed.

(** * Neutral proofs *)
Lemma V2_cross X (r1 r1' : env X) t t' V0 (c : bcode X V0) v : sim r1 r1' -> wf c -> V2 r1 t t' c v -> T c c (inst r1 t) v (inst r1' t') v.
Proof. intros Hs Hc H; exact (e_trans _ _ _ _ Hc Hc (proj2 (proj2 H)) (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs Hc (proj1 (proj2 H)) (proj1 (proj2 (V2_sim _ _ _ _ _ _ _ _ Hc Hs H))))). Qed.
Lemma V2_cv X (r1 r1' : env X) t t' V0 (c : bcode X V0) v : sim r1 r1' -> wf c -> V2 r1 t t' c v -> cv (inst r1 t) (inst r1' t').
Proof. intros Hs Hc H; exact (escape _ _ _ Hc (V2_cross _ _ _ _ _ _ _ _ Hs Hc H)). Qed.
Lemma At_sim D (w : D ⊑ G) r1 r1' ρ : At w r1 ρ -> sim r1 r1' -> At w r1' ρ.
Proof. intros [H1 H2] Hs; split; [exact (sim_r _ _ _ Hs)|intros n; exact (eqE_trans _ _ _ _ (H2 n) (Hs (ρ n)))]. Qed.
Lemma At_rst D (w : D ⊑ G) r1 ρ X (u : X ⊑ D) : At w r1 ρ -> At (u ∘ w) (rste u r1) ρ.
Proof. intros [H1 H2]; split; [exact (sim_rst _ _ u _ _ H1)|intros n; exact (eqE_trans _ _ _ _ (eqE_sym _ _ _ (rstE_comp _ _ _ u w _ (r_ok n))) (eqE_rst _ _ u _ _ (H2 n)))]. Qed.
Lemma F_V2 D (w : D ⊑ G) r1 ρ : At w r1 ρ -> V2 r1 (ren_term ρ F) (ren_term ρ F') (rc w (pc s brP)) (res (pc s brP) w vF).
Proof.
intros [Hr H]; destruct (br_LR sA a vR Ha HvR s Cn r A R1 P Hok HPK) as (Hb&HL&_); pose proof (LR_wf _ _ _ _ _ _ HL) as Hc.
exact (V2_ren _ _ _ _ _ _ _ _ w ρ _ _ _ _ r_ok Hr Hc H HF (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Hc (proj1 (proj2 (proj1 HF)))))).
Qed.
Lemma F_wf D (w : D ⊑ G) : wf (rc w (pc s brP)).
Proof. destruct (br_LR sA a vR Ha HvR s Cn r A R1 P Hok HPK) as (_&HL&_); exact (Q_rst _ _ _ _ _ _ w (LR_wf _ _ _ _ _ _ HL)). Qed.
Lemma el_cv X (w : X ⊑ G) r1 r1' ρ tx tx' tp tp' : At w r1 ρ -> sim r1 r1' -> cv (inst r1 tx) (inst r1' tx') -> Pred.N0r (inst r1 tp) (inst r1' tp') ->
  cv (inst r1 (EL ρ A P F tx tp R1)) (inst r1' (EL ρ A' P' F' tx' tp' R1')).
Proof.
intros H Hs [Kx] [m m' M M' W W' [Kp]]; refine (Pred.cv_exp _ _ _ _ (redalg_accElim M) (redalg_accElim M') _).
destruct (V2_cv _ _ _ _ _ _ _ _ Hs (F_wf _ w) (F_V2 _ _ _ _ H)) as [KF].
destruct (HcP X w (fun n => r1 (ρ n)) (fun n => r1' (ρ n)) (proj2 H) (proj2 (At_sim _ _ _ _ _ H Hs))) as [KP].
rewrite <- (sub_up_ren _ r1 ρ P), <- (sub_up_ren _ r1' ρ P') in KP; constructor; exact (eqNf_tAccElim _ _ _ _ _ _ _ _ _ _ _ _ _ _ W W' KP KF Kx Kp).
Qed.
Lemma N0_Rh X D (u : X ⊑ D) p p' : Pred.N0r p p' -> Pred.N0r (Rh u p) (Rh u p'). Proof. intros H; now apply Pred.N0_ren. Qed.
Definition NA {X} (C : rel X) := forall D (u : D ⊑ X) p p', C D u p p' -> Pred.N0r p p -> Pred.N0r p p'.
Lemma NA_rst X (C : rel X) D (u : D ⊑ X) : NA C -> NA (rst u C).
Proof. intros H Y y p p' K; exact (H Y (y ∘ u) p p' K). Qed.
(* [wf] is a notation which duplicates its argument, hence its universes *)
Lemma S_wf X (r1 : env X) (C : rel X) : cand C -> ltac:(let c := constr:(cS U_leaf X C) in let _ := constr:(V2 r1 (tRel 0) (tRel 0) c) in exact (wf c)).
Proof. intros HC; exact (S_Q _ _ _ HC (fun _ _ _ _ => iff_refl _)). Qed.
Lemma S_sim X (r1 r1' : env X) t t' (C : rel X) : sim r1 r1' -> cand C -> V2 r1 t t' (cS U_leaf X C) tt -> V2 r1' t t' (cS U_leaf X C) tt.
Proof. intros Hs HC H; exact (V2_sim _ _ _ _ _ _ (cS U_leaf X C) tt (S_wf _ r1 _ HC) Hs H). Qed.
Lemma S_rst X (r1 : env X) t t' (C : rel X) D (u : D ⊑ X) : okenv r1 -> cand C -> V2 r1 t t' (cS U_leaf X C) tt -> V2 (rste u r1) t t' (cS U_leaf D (rst u C)) tt.
Proof. intros Hr HC H; exact (V2_rst _ _ _ _ _ (cS U_leaf X C) tt _ u Hr (S_wf _ r1 _ HC) H). Qed.
Lemma S_N0 X (r1 r1' : env X) t t' (C : rel X) : sim r1 r1' -> cand C -> NA C -> V2 r1 t t' (cS U_leaf X C) tt -> Pred.N0r (inst r1 t) (inst r1 t) -> Pred.N0r (inst r1 t) (inst r1' t').
Proof. intros Hs HC HN H N; exact (HN _ _ _ _ (proj1 (V2_cross _ _ _ _ _ _ (cS U_leaf X C) tt Hs (S_wf _ r1 _ HC) H)) N). Qed.
Lemma AW_NA D (w : D ⊑ G) x v : NA (AW D w x v).
Proof. intros X u p p' [H|f f' H _ _ _] Hp; [exact H|destruct (toI_ne _ _ _ Hp H)]. Qed.
Section Args.
Context {D : context} (w : D ⊑ G) x v (kx : vK a D w x v) (r1 : env D) ρ (tx tx' tp tp' : term) (H : At w r1 ρ).
Context (Htx : V2 r1 tx tx' (rc w a) v) (Htp : V2 r1 tp tp' (cS U_leaf D (AW D w x v)) tt).
Notation cA := (cS U_leaf D (AW D w x v)).
Lemma AWc : cand (AW D w x v). Proof. exact (AW_cand sA a vR Ha HvR _ _ _ _ kx). Qed.
Lemma arg_N0 X (u : X ⊑ D) r2 r2' : Pred.N0r (inst r1 tp) (inst r1 tp) -> sim (rste u r1) r2 -> sim r2 r2' -> Pred.N0r (inst r2 tp) (inst r2' tp').
Proof.
intros N Hs Hs2; pose proof (S_rst _ _ _ _ _ _ u (proj1 H) AWc Htp) as K; pose proof (cand_rst _ _ u _ AWc) as Hc; pose proof (NA_rst _ _ _ u (AW_NA D w x v)) as HN.
assert (N1 : Pred.N0r (inst (rste u r1) tp) (inst (rste u r1) tp)) by (rewrite inst_rst; exact (N0_Rh _ _ u _ _ N)).
pose proof (S_N0 _ _ _ _ _ _ Hs Hc HN (V2_l _ _ _ _ _ _ _ K) N1) as N2; pose proof (Pred.N0_trans _ _ _ (Pred.N0_sym _ _ N2) N2) as N3.
exact (S_N0 _ _ _ _ _ _ Hs2 Hc HN (S_sim _ _ _ _ _ _ Hs Hc K) N3).
Qed.
Lemma arg_cv X (u : X ⊑ D) r2 r2' : sim (rste u r1) r2 -> sim r2 r2' -> cv (inst r2 tx) (inst r2' tx').
Proof.
intros Hs Hs2; pose proof (aw a Ha D w) as Haw; pose proof (Q_rst _ _ _ _ _ _ u Haw) as Hc.
exact (V2_cv _ _ _ _ _ _ _ _ Hs2 Hc (V2_sim _ _ _ _ _ _ _ _ Hc Hs (V2_rst _ _ _ _ _ _ _ _ u (proj1 H) Haw Htx))).
Qed.
Lemma el_CVS : Pred.N0r (inst r1 tp) (inst r1 tp) -> CVS r1 (EL ρ A P F tx tp R1) /\ CVS r1 (EL ρ A' P' F' tx' tp' R1').
Proof.
intros N; assert (K : forall X (u : X ⊑ D) r2 r2', sim (rste u r1) r2 -> sim r2 r2' -> cv (inst r2 (EL ρ A P F tx tp R1)) (inst r2' (EL ρ A' P' F' tx' tp' R1'))).
{ intros X u r2 r2' Hs Hs2; refine (el_cv _ (u ∘ w) _ _ _ _ _ _ _ (At_sim _ _ _ _ _ (At_rst _ _ _ _ _ u H) Hs) Hs2 (arg_cv _ u _ _ Hs Hs2) (arg_N0 _ u _ _ N Hs Hs2)). }
split; intros X u r2 Hs; rewrite <- inst_rst; pose proof (sim_rst _ _ u _ _ (proj1 H)) as H0; pose proof (sim_r _ _ _ Hs) as H2.
- exact (cv_trans _ _ _ (K _ u _ _ H0 Hs) (cv_sym _ _ (K _ u _ _ Hs H2))).
- exact (cv_trans _ _ _ (cv_sym _ _ (K _ u _ _ H0 H0)) (K _ u _ _ H0 Hs)).
Qed.
Lemma tp_ERS t : Vd r1 t (cS U_leaf D (AW D w x v)) tt -> Pred.N0r (inst r1 t) (inst r1 t) -> ERS r1 t.
Proof.
intros Ht N; split; [exact (neutral _ (cE _) (cE _) (wfE _) N)|]; intros X u r' Hs; refine (neutral _ (rc u (cE D)) (rc u (cE D)) (Q_rst _ _ (cE D) _ (cE D) _ u (wfE D)) _).
exact (AW_NA _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 Ht) X u r' Hs)) (N0_Rh _ _ u _ _ N)).
Qed.
Lemma P_LR P0 t : PK a s Cn G hid r P0 -> Vd r1 t (rc w a) v -> T (rc w a) (rc w a) x v (inst r1 t) v -> LR s D r1 (ren_term (upRen_term_term ρ) P0)[t..] _ (Cn D w x v kx).
Proof.
intros HP [Ht1 Ht2] Ex; pose proof (aw a Ha D w) as Haw.
pose proof (At_PK _ _ _ _ _ HP H D hid x v kx (cons (Ent (inst r1 t) (rc w a) v) r1) (fun n => n)) as K; rewrite (rinstId'_term _ : ren_term (fun n => n) _ = _) in K.
refine (substitution _ _ _ _ _ _ (rc w a) v _ _ (proj1 H) Haw Ht1 Ht2 (K _ _)).
- apply sim_cons; [exact (conj Haw (proj1 Ht2))|exact (proj1 H)].
- change (sim (cons (Ent x (rc w a) v) (rste hid r1)) (cons (Ent (inst r1 t) (rc w a) v) r1)); apply sim_cons; [exact (conj Haw Ex)|intros n; exact (rstE_id _ _ (proj1 H n))].
Qed.
End Args.
Lemma KA_neu D (w : D ⊑ G) x v k p : Pred.N0r p p -> KA w x v k p (dv0 (Cn D w x v k)).
Proof.
intros N r1 ρ tx tx' tp tp' H Htx Ex Htp Ep; pose proof (acc_Cn_wf _ _ _ _ k) as Hc; pose proof (AW_NA _ _ _ _ _ _ _ _ Ep N) as N1.
assert (N2 : Pred.N0r (inst r1 tp) (inst r1 tp)) by exact (Pred.N0_trans _ _ _ (Pred.N0_sym _ _ N1) N1).
pose proof (AW_NA _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 Htp))) N2) as N3; pose proof (Pred.N0_trans _ _ _ (Pred.N0_sym _ _ N3) N3) as N4.
pose proof (tp_ERS w x v r1 _ (proj1 Htp) N2) as E1; pose proof (tp_ERS w x v r1 _ (proj1 (proj2 Htp)) N4) as E2.
pose proof (P_LR _ _ _ k _ _ H _ _ HPK (proj1 Htx) Ex) as L1; pose proof (P_LR _ _ _ k _ _ H _ _ HPK' (proj1 (proj2 Htx)) (e_trans _ _ _ _ (aw a Ha D w) (aw a Ha D w) Ex (proj2 (proj2 Htx)))) as L2.
destruct (el_CVS _ _ _ k _ _ _ _ _ _ H Htx Htp N2) as [C1 C2].
pose proof (STB_acc _ _ _ _ _ _ _ _ _ _ _ _ (proj1 H) Hc E1 C1) as S1; pose proof (STB_acc _ _ _ _ _ _ _ _ _ _ _ _ (proj1 H) Hc E2 C2) as S2.
split; [split; [|exact S1]|split; [split; [|exact S2]|]].
- apply reflect; [exact (proj1 H)|]; exact (neAcc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E1 L1 C1 (EQ_refl _ _ _ _ Hc (proj1 S1))).
- apply reflect; [exact (proj1 H)|]; exact (neAcc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E2 L2 C2 (EQ_refl _ _ _ _ Hc (proj1 S2))).
- refine (neutral _ _ _ Hc (N0_acc _ _ _ _ _ _ _ _ _ _ _ _ _ _ N3 _)).
  exact (el_cv _ w _ _ _ _ _ _ _ H (proj1 H) (V2_cv _ _ _ _ _ _ _ _ (proj1 H) (aw a Ha D w) Htx) N3).
Qed.

(** * Introductions *)
Definition IH ρ A P F R1 tx tf := accIh sA s (ren_term ρ A) (ren_term ρ R1) (ren_term (upRen_term_term ρ) P) (ren_term ρ F) tx tf.
Lemma IH_eq ρ A0 P0 F0 R0 tx tf : IH ρ A0 P0 F0 R0 tx tf = tLambda (ren_term ρ A0) sA (tLambda (accRel sA (shf (ren_term ρ R0)) (tRel 0) (shf tx)) prop
  (EL (fun n => S (S (ρ n))) A0 P0 F0 (tRel 1) (app2 (shf (shf tf)) (tRel 1) (tRel 0)) R0)).
Proof.
assert (E : forall t, shf (shf (ren_term ρ t)) = ren_term (fun n => S (S (ρ n))) t) by (intros t; rewrite (ren2 ρ t); exact (ren2 _ t)).
assert (E' : ren_term (upRen_term_term shift) (ren_term (upRen_term_term shift) (ren_term (upRen_term_term ρ) P0)) = ren_term (upRen_term_term (fun n => S (S (ρ n)))) P0) by (rewrite (ren2_up ρ P0); exact (ren2_up _ P0)).
unfold IH, EL; rewrite <- E', <- !E; reflexivity.
Qed.
Lemma IH_inst X (r1 : env X) ρ A0 P0 F0 R0 tx tf : inst r1 (IH ρ A0 P0 F0 R0 tx tf) =
  accIh sA s (inst (fun n => r1 (ρ n)) A0) (inst (fun n => r1 (ρ n)) R0) (subst_term (up_term_term (sub (fun n => r1 (ρ n)))) P0) (inst (fun n => r1 (ρ n)) F0) (inst r1 tx) (inst r1 tf).
Proof. unfold IH, inst at 1; rewrite accIh_sub, sub_up_ren; f_equal; exact (inst_x _ _ _ _). Qed.
Lemma IW_c D (w : D ⊑ G) x v (kx : vK a D w x v) (r1 : env D) ρ tx : At w r1 ρ -> Vx a D w r1 tx x v -> cand (IW D w x v).
Proof. intros H Hx; exact (proj1 (inv_LR sA a vR Ha HvR D w x v kx r1 _ _ _ (At_OK _ _ _ _ H) Hx)). Qed.
Definition Arg {D} (w : D ⊑ G) x v (r1 : env D) tx tx' f tf tf' := V2 r1 tx tx' (rc w a) v /\ T (rc w a) (rc w a) x v (inst r1 tx) v /\ V2 r1 tf tf' (cS U_leaf D (IW D w x v)) tt /\ IW D w x v D hid f (inst r1 tf).
Lemma ihP_LR D (w : D ⊑ G) x v kx (r1 : env D) ρ tx : At w r1 ρ -> Vx a D w r1 tx x v -> 
  wf (ihP D w x v kx) /\ LR s D r1 (accIhTy sA (ren_term ρ A) (ren_term ρ R1) (ren_term (upRen_term_term ρ) P) tx) _ (pc s (ihP D w x v kx)) /\
  forall X (u : X ⊑ D) y vy (ky : KO w X u y vy), wf (ihI D w x v kx X u y vy ky).
Proof.
intros H Hx; destruct (ih_LR sA a vR Ha HvR s Cn D w x v kx r1 _ _ _ _ (At_OK _ _ _ _ H) (At_PK _ _ _ _ _ HPK H) Hx) as (I1&I2&I3).
exact (conj I1 (conj I2 (fun X u y vy ky => proj1 (I3 X u y vy ky)))).
Qed.
Lemma ihP_SC D (w : D ⊑ G) x v kx : s = prop -> SC hid (rc w a) (fun X (u : X ⊑ D) y vy (ky : KO w X u y vy) => pc s (ihI D w x v kx X u y vy ky)).
Proof. intros e X u y vy ky _; exact (pc_isS _ _ _ _ e). Qed.
Lemma ihI_SC D (w : D ⊑ G) x v kx X (u : X ⊑ D) y vy (ky : KO w X u y vy) : s = prop -> SC hid (cS U_leaf X (RR w x v kx X u y vy (ko _ _ _ _ _ ky))) (fun Y (z : Y ⊑ X) q t (_ : KR (RR w x v kx X u y vy (ko _ _ _ _ _ ky)) Y z q t) =>
    Cn Y (z ∘ u ∘ w) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) (vK_rst U_leaf a X (u ∘ w) Y z y vy (ae X (u ∘ w)) (ko _ _ _ _ _ ky))).
Proof. intros e Y z q t kq _; exact (Cn_S _ _ _ _ _ e). Qed.
Lemma ih_V2 D (w : D ⊑ G) x v kx f (Z : Rec w x v kx f) (r1 : env D) ρ tx tx' tf tf' : At w r1 ρ -> Arg w x v r1 tx tx' f tf tf' ->
  V2 r1 (IH ρ A P F R1 tx tf) (IH ρ A' P' F' R1' tx' tf') (pc s (ihP D w x v kx)) (pin s (ihv w x v kx f Z)).
Proof.
intros H (Htx&Ex&Htf&Ef); pose proof (conj (V2_l _ _ _ _ _ _ _ Htx) Ex : Vx a D w r1 tx x v) as Hx; destruct (ihP_LR _ _ _ _ kx _ _ _ H Hx) as (I1&_&I3).
rewrite !IH_eq; refine (in_V2 hid sA (rc w a) (fun X (u : X ⊑ D) y vy (ky : KO w X u y vy) => pc s (ihI D w x v kx X u y vy ky)) s I1 (ihP_SC _ w x v kx) r1 _ _ (ihv w x v kx f Z) _).
refine (ll_V2 D r1 D hid sA _ (rc w a) _ _ (fun X (u : X ⊑ D) y vy (ky : KO w X u y vy) => pc s (ihI D w x v kx X u y vy ky)) (ihv w x v kx f Z) _ _ _ _ I1 (proj1 H) _).
intros X u y vy ky Hy; pose proof (At_wk _ _ _ _ _ u _ H Hy) as H2; pose proof (proj1 H2) as Hr2.
refine (in_V2 hid prop (cS U_leaf X (RR w x v kx X u y vy (ko _ _ _ _ _ ky))) (fun Y (z : Y ⊑ X) q t (_ : KR (RR w x v kx X u y vy (ko _ _ _ _ _ ky)) Y z q t) =>
    Cn Y (z ∘ u ∘ w) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) (vK_rst U_leaf a X (u ∘ w) Y z y vy (ae X (u ∘ w)) (ko _ _ _ _ _ ky))) s (I3 X u y vy ky) (ihI_SC _ w x v kx X u y vy ky) _ _ _ (ihw w x v kx f Z X u y vy ky) _).
refine (ll_V2 X _ X hid prop _ (cS U_leaf X (RR w x v kx X u y vy (ko _ _ _ _ _ ky))) _ _ (fun Y (z : Y ⊑ X) q t (_ : KR (RR w x v kx X u y vy (ko _ _ _ _ _ ky)) Y z q t) =>
    Cn Y (z ∘ u ∘ w) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) (vK_rst U_leaf a X (u ∘ w) Y z y vy (ae X (u ∘ w)) (ko _ _ _ _ _ ky))) (ihw w x v kx f Z X u y vy ky) _ _ _ _ (I3 X u y vy ky) Hr2 _).
intros Y z q t kq Hq; pose proof (At_wk _ _ _ _ _ z _ H2 Hq) as H3.
pose proof (Vx_wk a Ha _ _ _ _ _ _ _ z _ Hr2 (Vx_0 sA a vR Ha HvR D w r1 X u y vy (proj1 H) ky) Hq) as [Y1 Y2].
unfold ihw; cbv zeta; match goal with |- V2 _ _ _ _ (proj1_sig ?S) => refine (proj2_sig S _ _ _ _ _ _ H3 Y1 Y2 (rec_arg_V2 _ _ _ _ kx _ _ _ _ _ H Hx Htf X u y vy ky Y z q t kq) _) end.
apply AW_hid.
match goal with |- AccC _ _ _ _ _ _ _ _ _ (inst ?r4 _) => assert (e : Rh (z ∘ u) (inst r1 tf) = inst r4 (shf (shf tf))) end.
{ rewrite !inst_x, <- inst_rst; unfold inst; apply ext_term; intros n; symmetry; exact (Rh_comp _ _ _ _ _ _). }
pose (k1 := vK_rst U_leaf a X (u ∘ w) Y z y vy (ae X (u ∘ w)) (ko w X u y vy ky)).
exact (eq_ind _ (fun T0 => AccC U_leaf sA a R Y (z ∘ u ∘ w) (Rh z y) (rv U_leaf a X (u ∘ w) Y z vy) (app2 (Rh (z ∘ u) f) (Rh z y) q) (app2 T0 (Rh z y) q))
  (Ef Y (z ∘ u) _ _ k1 (xk a Ha w x v kx Y (z ∘ u)) _ _ q q k1 (RRq _ _ _ _ _ _ _ _ _ _ _ _ _ _ kq k1)) _ e).
Qed.
(* the representative of the recursive calls in the environment where [x] and [f] are variables *)
Definition rcan {D} (w : D ⊑ G) x v f (r1 : env D) : env D := cons (Ent f (cS U_leaf D (IW D w x v)) tt) (cons (Ent x (rc w a) v) r1).
Definition ihb {D} (w : D ⊑ G) x v f := inst (rcan w x v f (rste w r)) (IH (fun n => S (S n)) A P F R1 (tRel 1) (tRel 0)).
Lemma rcan_At D (w : D ⊑ G) x v (kx : vK a D w x v) f r1 ρ : cand (IW D w x v) -> IW D w x v D hid f f -> At w r1 ρ -> At w (rcan w x v f r1) (fun n => S (S (ρ n))).
Proof.
intros HC Hf H; apply At_ext; [apply At_ext; [exact H|exact (okx _ _ _ _ kx)]|exact (conj (S_Q _ _ _ HC (fun _ _ _ _ => iff_refl _)) (conj Hf Hf))].
Qed.
Lemma sh2_inst D (r1 : env D) e e' t : inst (cons e (cons e' r1)) (shf (shf t)) = inst r1 t. Proof. rewrite !inst_x; reflexivity. Qed.
Lemma ihb_T D (w : D ⊑ G) x v kx f (Z : Rec w x v kx f) (r1 : env D) ρ tx tx' tf tf' : At w r1 ρ -> Arg w x v r1 tx tx' f tf tf' -> IW D w x v D hid f f ->
  T (pc s (ihP D w x v kx)) (pc s (ihP D w x v kx)) (ihb w x v f) (pin s (ihv w x v kx f Z)) (inst r1 (IH ρ A P F R1 tx tf)) (pin s (ihv w x v kx f Z)).
Proof.
intros H (Htx&Ex&Htf&Ef) Hf; pose proof (conj (V2_l _ _ _ _ _ _ _ Htx) Ex : Vx a D w r1 tx x v) as Hx.
pose proof (IW_c _ _ _ _ kx _ _ _ H Hx) as HC; pose proof (LR_wf _ _ _ _ _ _ (proj1 (proj2 (ihP_LR _ _ _ _ kx _ _ _ H Hx)))) as Hc.
pose proof (rcan_At _ w x v kx f _ _ HC Hf (At_hid _ w)) as C1; pose proof (rcan_At _ w x v kx f _ _ HC Hf H) as C2.
assert (Var : forall r0 : env D, okenv (rcan w x v f r0) -> V2 (rcan w x v f r0) (tRel 1) (tRel 1) (rc w a) v /\ V2 (rcan w x v f r0) (tRel 0) (tRel 0) (cS U_leaf D (IW D w x v)) tt).
{ intros r0 H0; split; [exact (var_V2 _ _ 1 _ (rc w a) v H0 (H0 1))|exact (var_V2 _ _ 0 _ (cS U_leaf D (IW D w x v)) tt H0 (H0 0))]. }
pose proof (proj2 (okx _ _ _ _ kx)) as Exx.
destruct (Var _ (proj1 C1)) as [X1 F1]; destruct (Var _ (proj1 C2)) as [X2 F2].
pose proof (ih_V2 _ _ _ _ _ _ Z _ _ _ _ _ _ C1 (conj X1 (conj Exx (conj F1 Hf)))) as K1.
assert (Hs : sim (rcan w x v f (rste w r)) (rcan w x v f (fun n => r1 (ρ n)))).
{ apply sim_cons; [exact (proj1 C1 0)|apply sim_cons; [exact (proj1 C1 1)|exact (proj2 H)]]. }
pose proof (V2_cross _ _ _ _ _ _ _ _ Hs Hc K1) as T1.
assert (e1 : inst (rcan w x v f (fun n => r1 (ρ n))) (IH (fun n => S (S n)) A' P' F' R1' (tRel 1) (tRel 0)) = inst (rcan w x v f r1) (IH (fun n => S (S (ρ n))) A' P' F' R1' (tRel 1) (tRel 0))) by (rewrite !IH_inst; reflexivity).
assert (W : forall t V0 (c : bcode D V0) v0, wf c -> Vd r1 t c v0 -> Vd (rcan w x v f r1) (shf (shf t)) c v0).
{ intros t V0 c v0 Hc0 Ht; rewrite (ren2 shift t); refine (proj1 (V2_wk _ _ _ _ t _ _ _ (proj1 C2) Hc0 _)); exact (conj Ht (conj Ht (proj1 (proj2 Ht)))). }
assert (K2 : V2 (rcan w x v f r1) (IH (fun n => S (S (ρ n))) A P F R1 (shf (shf tx)) (shf (shf tf))) (IH (fun n => S (S (ρ n))) A' P' F' R1' (tRel 1) (tRel 0)) (pc s (ihP D w x v kx)) (pin s (ihv w x v kx f Z))).
{ refine (ih_V2 _ _ _ _ _ _ Z _ _ _ _ _ _ C2 (conj (conj (W _ _ _ _ (aw a Ha D w) (proj1 Htx)) (conj (proj1 X2) _)) (conj _ (conj (conj (W _ _ (cS U_leaf D (IW D w x v)) tt (S_wf _ r1 _ HC) (proj1 Htf)) (conj (proj1 F2) _)) _)))); unfold rcan; rewrite ?sh2_inst.
  - exact (e_sym _ _ _ (aw a Ha D w) Ex).
  - exact Ex.
  - exact (conj (c_sym _ HC _ _ _ _ Ef) (c_sym _ HC _ _ _ _ Ef)).
  - exact Ef. }
pose proof (proj2 (proj2 K2)) as T2; pose proof (eq_ind _ (fun t => T (pc s (ihP D w x v kx)) (pc s (ihP D w x v kx)) (ihb w x v f) (pin s (ihv w x v kx f Z)) t (pin s (ihv w x v kx f Z))) T1 _ e1) as T1'.
assert (e2 : inst (rcan w x v f r1) (IH (fun n => S (S (ρ n))) A P F R1 (shf (shf tx)) (shf (shf tf))) = inst r1 (IH ρ A P F R1 tx tf)) by (unfold rcan; rewrite !IH_inst, !sh2_inst; reflexivity).
rewrite e2 in T2; exact (e_trans _ _ _ _ Hc Hc T1' (e_sym _ _ _ Hc T2)).
Qed.

(* the index is transported along the laws of categories *)
Lemma IWc D (w : D ⊑ G) x v : vK a D w x v -> cand (IW D w x v).
Proof.
intros kx; pose proof (At_ext _ w _ _ _ (At_hid _ w) (okx _ _ _ _ kx)) as H.
exact (IW_c _ _ _ _ kx _ _ (tRel 0) H (conj (var_V2 _ _ 0 _ (rc w a) v (proj1 H) (okx _ _ _ _ kx)) (proj2 (okx _ _ _ _ kx)))).
Qed.
Lemma Arg_tr D (w : D ⊑ G) x v r1 tx tx' f tf tf' x0 v0 : x0 = x -> v0 = v -> Arg w x v r1 tx tx' f tf tf' -> Arg w x0 v0 r1 tx tx' f tf tf'.
Proof. intros -> ->; exact (fun H => H). Qed.
Lemma IW_tr D (w : D ⊑ G) x v x0 v0 f f' : x0 = x -> v0 = v -> IW D w x v D hid f f' -> IW D w x0 v0 D hid f f'.
Proof. intros -> ->; exact (fun H => H). Qed.
Lemma Rec_tr D (w : D ⊑ G) x v kx f x0 v0 k0 : x0 = x -> v0 = v -> Rec w x v kx f -> Rec w x0 v0 k0 f.
Proof. intros ex ev Z X u y vy ky q Hq; refine (Z X u y vy ky q _); clear Z; subst; exact (proj1 (ord_irr sA a vR Ha HvR _ _ _ _ _ _ _ _ _ _ X hid q q) Hq). Qed.
Lemma ihb_ok D (w : D ⊑ G) x v kx f (Z : Rec w x v kx f) : IW D w x v D hid f f -> okE (Ent (ihb w x v f) (rc hid (pc s (ihP D w x v kx))) (pin s (ihv w x v kx f Z))).
Proof.
intros Hf; pose proof (IWc _ _ _ _ kx) as HC; pose proof (rcan_At _ w x v kx f _ _ HC Hf (At_hid _ w)) as C1; pose proof (proj2 (okx _ _ _ _ kx)) as Exx.
pose proof (var_V2 _ _ 1 _ (rc w a) v (proj1 C1) (proj1 C1 1)) as X1; pose proof (var_V2 _ _ 0 _ (cS U_leaf D (IW D w x v)) tt (proj1 C1) (proj1 C1 0)) as F1.
pose proof (LR_wf _ _ _ _ _ _ (proj1 (proj2 (ihP_LR _ _ _ _ kx _ _ _ C1 (conj X1 Exx))))) as Hc.
pose proof (ihb_T _ _ _ _ _ _ Z _ _ _ _ _ _ C1 (conj X1 (conj Exx (conj F1 Hf))) Hf) as K.
exact (conj (Q_rst _ _ _ _ _ _ hid Hc) (T_rhid _ _ _ _ _ _ _ (e_l _ _ _ Hc K))).
Qed.

(* the branch *)
Lemma br_ok : wf brP /\ forall D (w : D ⊑ G) x v (kx : okE (Ent x (rc w a) v)), wf (brF D w x v (proj1 (kv a Ha D w x v) kx)) /\
  forall Y (z : Y ⊑ D) f t, okE (Ent f (rc z (cS U_leaf D (IW D w x v))) t) -> wf (brI D w x v (proj1 (kv a Ha D w x v) kx) Y z).
Proof. destruct (br_LR sA a vR Ha HvR s Cn r A R1 P Hok HPK) as (Hb&_&K); exact (conj Hb K). Qed.
Lemma brP_SC : s = prop -> SC hid a (fun D (w : D ⊑ G) x v (kx : okE (Ent x (rc w a) v)) => pc s (brF D w x v (proj1 (kv a Ha D w x v) kx))).
Proof. intros e D w x v kx _; exact (pc_isS _ _ _ _ e). Qed.
Definition vF0 := pout s brP vF.
Lemma F_out D (w : D ⊑ G) r1 ρ : At w r1 ρ -> V2 r1 (ren_term ρ F) (ren_term ρ F') (rc w brP) (res brP w vF0).
Proof.
intros [Hr H]; pose proof (proj1 br_ok) as Hc.
pose proof (out_V2 hid sA a (fun D (w : D ⊑ G) x v (kx : okE (Ent x (rc w a) v)) => pc s (brF D w x v (proj1 (kv a Ha D w x v) kx))) s brP_SC r _ _ _ HF) as K.
exact (V2_ren _ _ _ _ _ _ _ _ w ρ _ _ _ _ r_ok Hr Hc H K (EQ_rst _ _ _ _ _ _ _ _ w (EQ_refl _ _ _ _ Hc (proj1 (proj2 (proj1 K)))))).
Qed.

(* reduction *)
Lemma AccC_toI D (w : D ⊑ G) x v p p' f : AccC U_leaf sA a R D w x v p p' -> toI p f -> exists f', toI p' f'.
Proof. intros [N|g g' H H' _ _] K; [destruct (toI_ne _ _ _ N K)|exact (ex_intro _ g' H')]. Qed.
Lemma IRS_i D (w : D ⊑ G) x v (kx : vK a D w x v) (r1 : env D) t g : Vd r1 t (cS U_leaf D (AW D w x v)) tt -> toI (inst r1 t) g -> IRS r1 t g (IW D w x v).
Proof.
intros [_ [H1 H2]] Hg; split; [exact (IWc _ _ _ _ kx)|split; [exact (AccW_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 H1) Hg Hg)|split; [exact Hg|]]].
intros X u r' Hs; pose proof (proj1 (H2 X u r' Hs)) as K; pose proof (toI_ren _ _ u _ _ Hg) as Hg'; destruct (AccC_toI _ _ _ _ _ _ _ K Hg') as [g' K'].
exists g'; split; [exact K'|exact (AccW_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ K Hg' K')].
Qed.
Lemma RED_eq ρ A0 P0 F0 R0 tx : accRed sA s (shf (ren_term ρ A0)) (shf (ren_term ρ R0)) (ren_term (upRen_term_term shift) (ren_term (upRen_term_term ρ) P0)) (shf (ren_term ρ F0)) (shf tx) (tRel 0) =
  tApp (tApp (tApp (ren_term (fun n => S (ρ n)) F0) (shf tx) sA) (tRel 0) prop) (IH (fun n => S (ρ n)) A0 P0 F0 R0 (shf tx) (tRel 0)) s.
Proof. rewrite (ren2 ρ A0), (ren2 ρ R0), (ren2 ρ F0), (ren2_up ρ P0); reflexivity. Qed.
(* the value is also that of the reduct *)
Definition redt ρ A P F R1 tx tf := tApp (tApp (tApp (ren_term ρ F) tx sA) tf prop) (IH ρ A P F R1 tx tf) s.
Definition KB {D} (w : D ⊑ G) x v k f (z : CV D w x v k D hid) : Prop := forall (r1 : env D) ρ tx tx' tf tf', At w r1 ρ -> Arg w x v r1 tx tx' f tf tf' ->
  V2 r1 (redt ρ A P F R1 tx tf) (redt ρ A' P' F' R1' tx' tf') (Cn D w x v k) z.
Theorem KA_intro D (w : D ⊑ G) x v k p f : toI p f -> AccC U_leaf sA a R D w x v p p -> Rec w x v k f -> { z | KA w x v k p z /\ KB w x v k f z }.
Proof.
intros Hp Hpp Z.
pose (kx := okx _ _ _ _ k); pose (k' := proj1 (kv a Ha D w x v) kx).
pose (x0 := Rh (@hid D) x); pose (v0 := rv U_leaf a D w D hid v); pose (k0 := ivk w x v k' D hid : vK a D w x0 v0).
assert (ex : x0 = x) by exact (Rh_id _ _); assert (ev : v0 = v) by exact (rv_id _ _ a _ w v).
pose (Z0 := Rec_tr _ _ _ _ _ _ x0 v0 k0 ex ev Z).
assert (Hf : IW D w x v D hid f f) by exact (AccW_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 (AW_hid _ _ _ _ _ _) Hpp) Hp Hp).
pose proof (IWc _ _ _ _ k) as HC.
assert (kf : okE (Ent f (rc hid (cS U_leaf D (IW D w x v))) tt)) by exact (conj (S_Q _ _ _ HC (fun _ _ _ _ => iff_refl _)) (conj Hf Hf)).
pose proof (ihb_ok _ _ _ _ k0 _ Z0 (IW_tr _ _ _ _ _ _ _ _ ex ev Hf)) as kih.
assert (HQ : Q (Cn D (hid ∘ hid ∘ w) (Rh (@hid D ∘ hid) x) (rv U_leaf a D w D (hid ∘ hid) v) (ivk w x v k' D (hid ∘ hid))) (Cn D w x v k)).
{ apply Cn_Q; assert (A0 : forall x1 v1, x1 = x -> v1 = v -> T (rc w a) (rc w a) x1 v1 x v) by (intros ? ? -> ->; exact (proj2 kx)); exact (A0 _ _ ex ev). }
exists (cst HQ (pout s (brI D w x v k' D hid) (pout s (brF D w x v k') (vF0 D w x v kx) D hid f tt kf) D hid (ihb w x0 v0 f) (pin s (ihv w x0 v0 k0 f Z0)) kih)).
assert (HB : forall (r1 : env D) ρ tx tx' tf tf', At w r1 ρ -> Arg w x v r1 tx tx' f tf tf' ->
  V2 r1 (redt ρ A P F R1 tx tf) (redt ρ A' P' F' R1' tx' tf') (Cn D w x v k) (cst HQ (pout s (brI D w x v k' D hid) (pout s (brF D w x v k') (vF0 D w x v kx) D hid f tt kf) D hid (ihb w x0 v0 f) (pin s (ihv w x0 v0 k0 f Z0)) kih))).
{ intros r1 ρ tx tx' tf tf' Hat HA; pose proof (proj1 Hat) as Hr2; pose proof HA as (X2&Ex2&V0&E1); pose proof (Arg_tr _ _ _ _ _ _ _ _ _ _ _ _ ex ev HA) as HA0.
pose proof (Q_rst _ _ _ _ _ _ w (proj1 br_ok)) as W0; destruct (proj2 br_ok D w x v kx) as [W1 W2']; pose proof (W2' D hid f tt kf) as W2.
pose proof (app_V2 D _ _ _ tx tx' sA G w _ a _ _ (fun D (w : D ⊑ G) x v (kx : okE (Ent x (rc w a) v)) => pc s (brF D w x v (proj1 (kv a Ha D w x v) kx))) _ v x Hr2 W0 (F_out _ w _ _ Hat) X2 Ex2 kx) as A1.
pose proof (out_V2 hid prop (cS U_leaf D (IW D w x v)) (fun Y (z : Y ⊑ D) f t (_ : KR (IW D w x v) Y z f t) => pc s (brI D w x v k' Y z)) s (fun e _ _ _ _ _ _ => pc_isS _ _ _ _ e) _ _ _ _ A1) as A1'.
pose proof (app_V2 D _ _ _ tf tf' prop D hid _ (cS U_leaf D (IW D w x v)) _ _ (fun Y (z : Y ⊑ D) f t (_ : KR (IW D w x v) Y z f t) => pc s (brI D w x v k' Y z)) _ tt f Hr2 W1 A1' V0 (conj E1 E1) kf) as A2.
pose proof (out_V2 hid s (pc s (ihP D w x0 v0 k0)) (fun Z (q : Z ⊑ D) ih vih (_ : okE (Ent ih (rc q (pc s (ihP D w x0 v0 k0))) vih)) =>
    Cn Z (q ∘ hid ∘ w) (Rh (q ∘ hid) x) (rv U_leaf a D w Z (q ∘ hid) v) (ivk w x v k' Z (q ∘ hid))) s (fun e _ _ _ _ _ _ => Cn_S _ _ _ _ _ e) _ _ _ _ A2) as A2'.
pose proof (ih_V2 _ _ _ _ _ _ Z0 _ _ _ _ _ _ Hat HA0) as B; pose proof (ihb_T _ _ _ _ _ _ Z0 _ _ _ _ _ _ Hat HA0 (IW_tr _ _ _ _ _ _ _ _ ex ev Hf)) as TB.
pose proof (app_V2 D _ _ _ _ _ s D hid _ (pc s (ihP D w x0 v0 k0)) _ _ (fun Z (q : Z ⊑ D) ih vih (_ : okE (Ent ih (rc q (pc s (ihP D w x0 v0 k0))) vih)) =>
    Cn Z (q ∘ hid ∘ w) (Rh (q ∘ hid) x) (rv U_leaf a D w Z (q ∘ hid) v) (ivk w x v k' Z (q ∘ hid))) _ _ _ Hr2 W2 A2' (V2_rhid _ _ _ _ _ _ _ Hr2 (LR_wf _ _ _ _ _ _ (proj1 (proj2 (ihP_LR _ _ _ _ k0 _ _ _ Hat (conj (V2_l _ _ _ _ _ _ _ (proj1 HA0)) (proj1 (proj2 HA0))))))) B) (T_rhid _ _ _ _ _ _ _ TB) kih) as A3.
exact (V2_cst _ _ _ _ _ _ _ _ _ HQ Hr2 A3). }
split; [|exact HB].
intros r1 ρ tx tx' tp tp' H Htx Ex Htp Ep; pose proof (acc_Cn_wf _ _ _ _ k) as Hc.
destruct (AccC_toI _ _ _ _ _ _ _ Ep Hp) as [f1 H1]; destruct (AccC_toI _ _ _ _ _ _ _ (proj1 (proj2 (proj2 Htp))) H1) as [f2 H2].
pose proof (AccW_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ep Hp H1 : IW D w x v D hid f f1) as E1.
pose proof (AccW_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 Htp))) H1 H2 : IW D w x v D hid f1 f2) as E2.
assert (Hs : sim (cons (accE f1 (IW D w x v)) r1) (cons (accE f2 (IW D w x v)) r1)) by (apply sim_cons; [exact (accE_eq _ _ _ _ HC E2)|exact (proj1 H)]).
refine (V2_red2 _ _ _ _ (Some (accE f1 (IW D w x v))) (Some (accE f2 (IW D w x v))) _ _ _ _ _ (proj1 H) Hc Hs (rI _ _ _ _ _ _ _ _ _ _ _ (IRS_i _ _ _ _ k _ _ _ (proj1 Htp) H1)) (rI _ _ _ _ _ _ _ _ _ _ _ (IRS_i _ _ _ _ k _ _ _ (proj1 (proj2 Htp)) H2)) _).
cbn [ext]; rewrite !RED_eq; pose proof (sim_r _ _ _ (sim_sym _ _ _ Hs)) as Hr2; pose proof (At_ext _ _ _ _ _ H (Hr2 0)) as Hat.
pose proof (V2_wk _ (cons (accE f1 (IW D w x v)) r1) shift _ _ _ (rc w a) v Hr2 (aw a Ha D w) Htx) as X2.
pose proof (var_V2 _ _ 0 _ (cS U_leaf D (IW D w x v)) tt Hr2 (Hr2 0)) as V0.
assert (Ex2 : T (rc w a) (rc w a) x v (inst (cons (accE f1 (IW D w x v)) r1) (shf tx)) v) by (rewrite inst_x; exact Ex).
pose proof (conj X2 (conj Ex2 (conj V0 E1)) : Arg w x v (cons (accE f1 (IW D w x v)) r1) (shf tx) (shf tx') f (tRel 0) (tRel 0)) as HA.
exact (HB _ _ _ _ _ _ Hat HA).
Qed.
(** ** Correct values exist for all proofs in the relation *)
Theorem KA_ex D (w : D ⊑ G) x v p : dom U_leaf sA a R D w x v p -> forall k, AccC U_leaf sA a R D w x v p p -> { z | KA w x v k p z /\ forall f, toI p f -> KB w x v k f z }.
Proof.
revert D w x v p; fix IH 6; intros D w x v p Hd k Hpp.
assert (Hw : wn p) by (destruct Hd as [Hw _]; exact Hw).
destruct (wh p Hw) as (n&Wn&Rn).
assert (S : { f | toI p f } + { Pred.N0r p p }).
{ assert (S1 : (exists f, toI p f) \/ Pred.N0r p p) by (destruct Hpp as [N|f f' H _ _ _]; [now right|left; exact (ex_intro _ f H)]).
  assert (D1 : { f & ∑ sA' A0 R0 x1, n = tAccIntro sA' A0 R0 x1 f } + { forall sA' A0 R0 x1 f, n <> tAccIntro sA' A0 R0 x1 f }).
  { destruct n; try (right; intros; discriminate); left; eexists; do 4 eexists; reflexivity. }
  destruct D1 as [(f&sA'&A0&R0&x1&e)|D1]; [left; exists f; exists sA', A0, R0, x1; constructor; rewrite <- e; exact Rn|].
  right; destruct S1 as [[f (sA'&A0&R0&x1&[RI])]|N]; [|exact N].
  destruct (D1 sA' A0 R0 x1 f); exact (Pred.wh_det _ _ _ Rn RI Wn ltac:(constructor)). }
destruct S as [[f Hf]|N]; [|exact (exist _ _ (conj (KA_neu _ _ _ _ _ _ N) (fun f H => match toI_ne _ _ _ N H with end)))].
refine (let (z, Hz) := KA_intro _ _ _ _ k _ _ Hf Hpp _ in exist _ z (conj (proj1 Hz) (fun g Hg => eq_ind _ (fun g => KB w x v k g z) (proj2 Hz) _ (toI_det _ _ _ Hf Hg)))); intros X u y vy ky q Hq.
refine (let (z, Hz) := IH X (u ∘ w) y vy (app2 (Rh u f) y q) _ ky _ in exist _ z (proj1 Hz)); [destruct Hd as [_ K]; exact (K f Hf X u y vy ky _ q Hq)|].
pose proof (AccW_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 (AW_hid _ _ _ _ _ _) Hpp) Hf Hf : IW D w x v D hid f f) as E1.
exact (E1 X u y vy ky _ y vy q q ky Hq).
Defined.
End Elim.
