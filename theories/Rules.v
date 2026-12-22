(* Semantic rules: application, eta, universes. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Codes AccRel LR Subst Irr Valid Sem.
Import Pred (cv, cv_sym, cv_trans).

(** * Propositions have no values: moving between a product and its collapse *)
Lemma E_S G V (c : bcode G V) G' V' (c' : bcode G' V') D (w : D ⊑ G) (w' : D ⊑ G') t v t' v' x x' : isS c -> isS c' ->
  E (rl U_leaf c _ _ c') D w w' t v t' v' -> E (rl U_leaf c _ _ c') D w w' t x t' x'.
Proof. intros H H'; destruct c; try contradiction; destruct c'; try contradiction; exact (fun K => K). Qed.
Lemma VAL_S G (r : env G) t V (c : bcode G V) v : isS c -> VAL G r t _ c v.
Proof. intros H; destruct c; try contradiction; constructor. Qed.
Definition pin (s : sort) {G V} : V G hid -> pV s (G := G) V G hid := match s with set => fun g => g | prop => fun _ => tt end.
Definition pout (s : sort) {G V} (P : bcode G V) : pV s V G hid -> V G hid := match s with set => fun g => g | prop => fun _ => dv0 P end.

Section Collapse.
Context {G G0 : context} (w0 : G ⊑ G0) (so : sort) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)).
Notation P := (cPi G G0 w0 so a f).
Definition SC := forall D (w : D ⊑ G) b v k, okE (Ent b (rc (w ∘ w0) a) v) -> isS (f D (w ∘ w0) b v k).
Lemma dvT t g t' g' : wf P -> SC -> T P P t g t' g' -> T P P t (dv0 P) t' (dv0 P).
Proof.
intros Hc HS H X u b v b' v' Hb Y y k k1 k' k1'; destruct (H X u _ _ _ _ Hb Y y k k1 k' k1') as (H1&H2&H3&H4).
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u (proj1 (proj2 Hc))) as Hu; pose proof (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ Hu Hb) as Hb'; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y Hu) as Hy.
pose proof (HS X u b v k (conj (Q_i a a Hu) (T_i a a (e_l _ _ _ Hu Hb)))) as S1; pose proof (HS X u b' v' k' (conj (Q_i a a Hu) (T_i a a (e_r _ _ _ Hu Hb)))) as S2.
pose proof (HS Y (y ∘ u) _ _ k1 (conj (Q_i a a Hy) (T_i a a (e_l _ _ _ Hy Hb')))) as S3; pose proof (HS Y (y ∘ u) _ _ k1' (conj (Q_i a a Hy) (T_i a a (e_r _ _ _ Hy Hb')))) as S4.
split; [exact (E_S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S1 S2 H1)|split; [exact (E_S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S1 S4 H2)|split;
  [exact (E_S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S3 S2 H3)|exact (E_S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S3 S4 H4)]]].
Qed.
End Collapse.
Section Collapse2.
Context {G G0 : context} (w0 : G ⊑ G0) (so : sort) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) (s : sort).
Notation P := (cPi G G0 w0 so a f).
Context (Hc : wf P) (HS : s = prop -> SC w0 a f).
Lemma HS_w (e : s = prop) D (w : D ⊑ G) : SC (w ∘ w0) a f. Proof. intros X u; exact (HS e X (u ∘ w)). Qed.
Lemma in_T t t' g : T P P t g t' g -> T (pc s P) (pc s P) t (pin s g) t' (pin s g).
Proof. intros H; pose proof HS as K; destruct s; [exact H|]; pose proof (dvT w0 so a f _ _ _ _ Hc (K eq_refl) H) as H'; exact (conj H' H'). Qed.
Lemma in_T_w D (w : D ⊑ G) t t' g : T (rc w P) (rc w P) t (res P w g) t' (res P w g) -> T (rc w (pc s P)) (rc w (pc s P)) t (res (pc s P) w (pin s g)) t' (res (pc s P) w (pin s g)).
Proof.
intros H; pose proof HS_w as K; destruct s; [exact H|].
pose proof (dvT (w ∘ w0) so a f _ _ _ _ (Q_rst _ _ _ _ _ _ w Hc) (K eq_refl D w) H) as H'; exact (conj H' H').
Qed.
Lemma in_Vd (r : env G) t g : Vd r t P g -> Vd r t (pc s P) (pin s g).
Proof.
intros [H1 [H2 H3]]; split; [clear HS; destruct s; [exact H1|constructor]|].
split; [exact (in_T _ _ _ H2)|]; intros D w r' Hr; exact (in_T_w _ w _ _ _ (H3 D w r' Hr)).
Qed.
Lemma in_V2 (r : env G) t u g : V2 r t u P g -> V2 r t u (pc s P) (pin s g).
Proof. intros (H1&H2&H3); split; [exact (in_Vd _ _ _ H1)|split; [exact (in_Vd _ _ _ H2)|exact (in_T _ _ _ H3)]]. Qed.
Lemma out_T t t' v : T (pc s P) (pc s P) t v t' v -> T P P t (pout s P v) t' (pout s P v).
Proof. clear HS; destruct s; [exact (fun H => H)|]; intros [H _]; exact H. Qed.
Lemma out_Vd (r : env G) t v : Vd r t (pc s P) v -> Vd r t P (pout s P v).
Proof.
intros [H1 [H2 H3]]; split.
- destruct s; [exact H1|]; refine (vlA G r t G0 w0 so _ a _ _ f _ _); intros D w b x k Hb; exact (VAL_S _ _ _ _ _ _ (HS eq_refl D w b x k Hb)).
- split; [exact (out_T _ _ _ H2)|]; intros D w r' Hr; pose proof (H3 D w r' Hr) as K; clear HS; destruct s; [exact K|destruct K as [K _]; exact K].
Qed.
Lemma out_V2 (r : env G) t u v : V2 r t u (pc s P) v -> V2 r t u P (pout s P v).
Proof. intros (H1&H2&H3); split; [exact (out_Vd _ _ _ H1)|split; [exact (out_Vd _ _ _ H2)|exact (out_T _ _ _ H3)]]. Qed.
End Collapse2.

Lemma EQ_rhid G t V (c : bcode G V) v : wf c -> T c c t v t v -> EQ t c v (rc hid c) v.
Proof. intros H K; destruct c; exact (conj H K). Qed.
Lemma V2_rhid G (r : env G) t u V (c : bcode G V) v : okenv r -> wf c -> V2 r t u c v -> V2 r t u (rc hid c) v.
Proof. intros Hr Hc H; exact (V2_EQ _ _ _ _ _ _ _ _ _ _ Hr H (EQ_rhid _ _ _ _ _ Hc (proj1 (proj2 (proj1 H))))). Qed.
Lemma Pi_SC Γ sA s (ca : cfam Γ) A B (cb : cfam (Γ ,, A @ sA)) G (r : env G) (HA : LRf Γ sA A ca) (HB : LRf (Γ ,, A @ sA) s B cb) (Hr : VE Γ r) : s = prop ->
  SC hid (cc (ca G r Hr)) (fun D w b v (k : okE (Ex b (ca G r Hr) w v)) => cc (cb D (bnd ca Hr D w b v) (bnd_VE HA Hr w k))).
Proof. intros e D w b v k Hb; subst; exact (prop_cS _ _ _ _ _ (HB _ _ (bnd_VE HA Hr w k))). Qed.

(** * Application *)
(* the argument given to a function may be replaced by a related term *)
Lemma app_mix G G0 (w0 : G ⊑ G0) so Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) t g b v b1 :
  wf (cPi G G0 w0 so a f) -> T (cPi G G0 w0 so a f) (cPi G G0 w0 so a f) t g t g -> T (rc w0 a) (rc w0 a) b v b1 v ->
  forall k, T (f G w0 b v k) (f G w0 b v k) (tApp t b so) (g G hid b v k) (tApp t b1 so) (g G hid b v k).
Proof.
intros Hc Ht Hb k; pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ Hc) G hid) as Ha; change (wf (rc w0 a)) in Ha.
pose proof (proj2 (pi_K _ _ _ _ Hc G hid b1 v) (conj Ha (e_r _ _ _ Ha Hb))) as k1.
exact (mix2 _ _ (app_Q _ _ _ _ _ _ _ _ _ _ _ _ Hc Hb k k1) (app_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb k k1)).
Qed.
Lemma app_T2 G G0 (w0 : G ⊑ G0) so Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) t t' g b v b' v' b1 b1' :
  wf (cPi G G0 w0 so a f) -> T (cPi G G0 w0 so a f) (cPi G G0 w0 so a f) t g t' g -> T (rc w0 a) (rc w0 a) b v b' v' ->
  T (rc w0 a) (rc w0 a) b v b1 v -> T (rc w0 a) (rc w0 a) b' v' b1' v' ->
  forall k k', T (f G w0 b v k) (f G w0 b' v' k') (tApp t b1 so) (g G hid b v k) (tApp t' b1' so) (g G hid b' v' k').
Proof.
intros Hc Ht Hb H1 H2 k k'; pose proof (app_Q _ _ _ _ _ _ _ _ _ _ _ _ Hc Hb k k') as HQ.
pose proof (app_mix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc (e_l _ _ _ Hc Ht) H1 k) as K1; pose proof (app_mix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc (e_r _ _ _ Hc Ht) H2 k') as K2.
pose proof (app_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb k k') as K.
exact (e_trans _ _ _ _ (q_l _ _ _ HQ) HQ (e_sym _ _ _ (q_l _ _ _ HQ) K1) (e_trans _ _ _ _ HQ (q_r _ _ _ HQ) K K2)).
Qed.
Lemma app_V2 G (r : env G) t t' u u' so G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) g v b :
  okenv r -> wf (cPi G G0 w0 so a f) -> V2 r t t' (cPi G G0 w0 so a f) g -> V2 r u u' (rc w0 a) v -> T (rc w0 a) (rc w0 a) b v (inst r u) v ->
  forall k, V2 r (tApp t u so) (tApp t' u' so) (f G w0 b v k) (g G hid b v k).
Proof.
intros Hr Hc (H1&H2&H3) (K1&K2&K3) Hb k; pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ Hc) G hid) as Ha; change (wf (rc w0 a)) in Ha.
assert (S : forall x y, Vd r x (cPi G G0 w0 so a f) g -> Vd r y (rc w0 a) v -> T (rc w0 a) (rc w0 a) b v (inst r y) v -> Vd r (tApp x y so) (f G w0 b v k) (g G hid b v k)).
{ intros x y [X1 X2] [Y1 Y2] Z; pose proof (proj2 (pi_K _ _ _ _ Hc G hid _ v) (conj Ha (proj1 Y2))) as k0.
  refine (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hr (application _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr Hc X1 X2 Y1 Y2 k0) _).
  pose proof (app_Q _ _ _ _ _ _ _ _ _ _ _ _ Hc Z k k0) as HQ; split; [exact (q_sym _ _ _ HQ)|].
  exact (app_T2 _ _ w0 so _ a _ _ f _ _ _ _ _ _ _ _ _ Hc (proj1 X2) (e_sym _ _ _ Ha Z) (proj1 Y2) Z k0 k). }
pose proof (e_trans _ _ _ _ Ha Ha Hb K3) as Hb'.
split; [exact (S _ _ H1 K1 Hb)|split; [exact (S _ _ H2 K2 Hb')|]].
exact (app_T2 _ _ w0 so _ a _ _ f _ _ _ _ _ _ _ _ _ Hc H3 (e_l _ _ _ Ha Hb) Hb Hb' k k).
Qed.

Section App.
Context {Γ : context} {sA s : sort} {ca : cfam Γ} {A B : term} {cb : cfam (Γ ,, A @ sA)} (HA : LRf Γ sA A ca) (HB : LRf (Γ ,, A @ sA) s B cb).
Context {G : context} {r : env G} (Hr : VE Γ r).
Lemma fn_Q V (c : bcode G V) : LR s G r (tProd A sA B) _ c -> Q c (pc s (Pi HA cb Hr)).
Proof. intros Hc; exact (proj1 irr _ _ _ _ _ _ Hc _ _ (proj1 Hr) (proj2 (Pi_ok HA _ HB _ _ Hr))). Qed.
Definition fnv {V} {c : bcode G V} (Hc : LR s G r (tProd A sA B) _ c) (v : V G hid) := pout s (Pi HA cb Hr) (cst (fn_Q _ _ Hc) v).
Lemma fn_V2 t t' V (c : bcode G V) v (Hc : LR s G r (tProd A sA B) _ c) : V2 r t t' c v -> V2 r t t' (Pi HA cb Hr) (fnv Hc v).
Proof.
intros H; pose proof (Pi_ok HA _ HB _ _ Hr) as [H1 H2].
refine (out_V2 hid sA (cc (ca G r Hr)) (fun D w b v (k : okE (Ex b (ca G r Hr) w v)) => cc (cb D (bnd ca Hr D w b v) (bnd_VE HA Hr w k))) s (Pi_SC _ _ _ _ _ _ _ _ _ HA HB Hr) r t t' _ _).
exact (V2_cst _ _ _ _ _ _ _ _ _ (fn_Q _ _ Hc) (proj1 Hr) H).
Qed.
Lemma arg_Q V (c : bcode G V) : LR sA G r A _ c -> Q c (cc (ca G r Hr)).
Proof. intros Hc; exact (proj1 irr _ _ _ _ _ _ Hc _ _ (proj1 Hr) (HA _ _ Hr)). Qed.
Definition arg {V} {c : bcode G V} (Hc : LR sA G r A _ c) (v : V G hid) : cV (ca G r Hr) G hid := cst (arg_Q _ _ Hc) v.
Lemma arg_V2 u u' V (c : bcode G V) v (Hc : LR sA G r A _ c) : V2 r u u' c v -> V2 r u u' (rc hid (cc (ca G r Hr))) (arg Hc v).
Proof.
intros H; exact (V2_rhid _ _ _ _ _ _ _ (proj1 Hr) (q_r _ _ _ (arg_Q _ _ Hc)) (V2_cst _ _ _ _ _ _ _ _ _ (arg_Q _ _ Hc) (proj1 Hr) H)).
Qed.
Lemma arg_ok u v : Vd r u (rc hid (cc (ca G r Hr))) v -> okE (Ex (inst r u) (ca G r Hr) hid v).
Proof. intros [_ H2]; exact (conj (Q_rst _ _ _ _ _ _ hid (LR_wf _ _ _ _ _ _ (HA _ _ Hr))) (proj1 H2)). Qed.
Lemma inst_LR u v : Vd r u (rc hid (cc (ca G r Hr))) v -> forall k, LR s G r B[u..] _ (cc (cb G (bnd ca Hr G hid (inst r u) v) (bnd_VE HA Hr hid k))).
Proof.
intros [H1 H2] k; pose proof (LR_wf _ _ _ _ _ _ (HA _ _ Hr)) as Ha; pose proof (Q_rst _ _ _ _ _ _ hid Ha) as Ha'.
refine (substitution _ _ _ _ _ _ (rc hid (cc (ca G r Hr))) v _ _ (proj1 Hr) Ha' H1 H2 _).
refine (LR_sim _ _ _ _ _ _ _ _ (HB _ _ (bnd_VE HA Hr hid k))).
apply sim_cons; [exact (conj Ha' (proj1 H2))|intros n; exact (rstE_id _ _ (proj1 Hr n))].
Qed.
End App.

(** * Eta *)
Lemma E_beta G G0 (w0 : G ⊑ G0) so Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) t t1 t' t1' g g' :
  wf (cPi G G0 w0 so a f) -> (forall X (u : X ⊑ G) b, [tApp (Rh u t) b so ⤳* tApp (Rh u t1) b so]) -> (forall X (u : X ⊑ G) b, [tApp (Rh u t') b so ⤳* tApp (Rh u t1') b so]) ->
  T (cPi G G0 w0 so a f) (cPi G G0 w0 so a f) t1 g t1' g' -> T (cPi G G0 w0 so a f) (cPi G G0 w0 so a f) t g t' g'.
Proof.
intros (_&_&_&Hc) R R' H X u b v b' v' Hb Y y k k1 k' k1'; destruct (Hc X u _ _ _ _ Hb Y y k k1 k' k1') as (K1&K2&K3&K4), (H X u _ _ _ _ Hb Y y k k1 k' k1') as (H1&H2&H3&H4).
pose proof (Rh_red _ _ y _ _ (R X u b)) as Rl; pose proof (Rh_red _ _ y _ _ (R' X u b')) as Rr.
split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ K1 Rl Rr H1)|split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ K2 Rl Rr H2)|split;
  [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ K3 Rl Rr H3)|exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ K4 Rl Rr H4)]]].
Qed.
Lemma eta_V2 G (r : env G) t A1 so G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) g :
  okenv r -> wf (cPi G G0 w0 so a f) -> Vd r t (cPi G G0 w0 so a f) g -> V2 r (tLambda A1 so (tApp (shf t) (tRel 0) so)) t (cPi G G0 w0 so a f) g.
Proof.
intros Hr Hc [H1 [H2 H3]].
assert (R : forall D (r : env D) X (u : X ⊑ D) b, [tApp (Rh u (inst r (tLambda A1 so (tApp (shf t) (tRel 0) so)))) b so ⤳* tApp (Rh u (inst r t)) b so]).
{ intros D r1 X u b; pose proof (beta_inst _ r1 _ u A1 so (tApp (shf t) (tRel 0) so) (Ent b (cN U_leaf X) vN)) as K; rewrite inst_eta in K; exact K. }
assert (R0 : forall D (x : term) X (u : X ⊑ D) b, [tApp (Rh u x) b so ⤳* tApp (Rh u x) b so]) by (intros; reflexivity).
split; [|split; [exact (conj H1 (conj H2 H3))|exact (E_beta _ _ w0 so _ a _ _ f _ _ _ _ _ _ Hc (R _ r) (R0 _ _) H2)]].
split; [|split; [exact (E_beta _ _ w0 so _ a _ _ f _ _ _ _ _ _ Hc (R _ r) (R _ r) H2)|]].
- refine (vlA G r _ G0 w0 so _ a _ _ f g _); intros D w b v k Hb; pose proof (VAL_inv _ _ _ _ _ _ H1 D w b v k Hb) as K.
  assert (Ho : okenv (cons (Ent b (rc (w ∘ w0) a) v) (rste w r))) by (apply sim_cons; [exact Hb|now apply sim_rst]).
  refine (VAL_red_gen _ _ _ _ _ _ K Ho _ _ None id Ho _ (sim_REN _ _ _ Ho Ho)); rewrite rinstId'_term.
  refine (eq_ind _ (fun z => red _ _ None z) (rBeta _ _ so _ (tRel 0)) _ _); cbn; f_equal.
  change ((ren_term (upRen_term_term shift) (shf t))[(tRel 0)..] = shf t); rewrite (rinstInst'_term shift t) at 2; rewrite !renSubst_term; now apply ext_term.
- intros D w r' Hs; refine (E_beta _ _ (w ∘ w0) so _ a _ _ f _ _ _ _ _ _ (Q_rst _ _ _ _ _ _ w Hc) _ (R _ r') (H3 D w r' Hs)).
  intros X u b; rewrite !Rh_comp; exact (R _ r _ (u ∘ w) b).
Qed.

(** * Products as types *)
Lemma inst_up G (r : env G) e B : et e = tRel 0 -> inst (cons e (rste (of_wk (Pred.nxt G)) r)) B = subst_term (up_term_term (sub r)) B.
Proof. intros H; unfold inst; apply ext_term; intros [|n]; [exact H|exact (Rh_nxt G _)]. Qed.
Section PiTy.
Context {Γ : context} {sA s : sort} {ca : cfam Γ} {A B C D : term} {cb : cfam (Γ ,, A @ sA)}.
Context (HA : LRf Γ sA A ca) (HC : LRf Γ sA C ca) (HB : LRf (Γ ,, A @ sA) s B cb) (HD : LRf (Γ ,, A @ sA) s D cb).
Context (HAC : forall G (r : env G), VE Γ r -> cv (inst r A) (inst r C)) (HBD : forall G (r : env G), VE (Γ ,, A @ sA) r -> cv (inst r B) (inst r D)).
Lemma Pi_cong G (r : env G) (Hr : VE Γ r) : LR s G r (tProd A sA B) _ (pc s (Pi HA cb Hr)) /\ LR s G r (tProd C sA D) _ (pc s (Pi HA cb Hr)) /\
  cv (inst r (tProd A sA B)) (inst r (tProd C sA D)).
Proof.
split; [exact (proj2 (Pi_ok HA _ HB _ _ Hr))|split].
- refine (proj2 (lrPi_free s G r C sA D G hid _ (cc (ca G r Hr)) _ _ (fun X w b v (k : okE (Ex b (ca G r Hr) w v)) => cc (cb X (bnd ca Hr X w b v) (bnd_VE HA Hr w k))) (proj1 Hr) (fun X u b v => iff_refl _) _ _)).
  + exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (HC _ _ Hr) (q_sym _ _ _ (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HC _ _ Hr))))).
  + intros X w b v k He; exact (HD _ _ (bnd_VE HA Hr w k)).
- destruct (HAC _ _ Hr) as [K1]; set (u := of_wk (Pred.nxt G)); pose proof (Q_rst _ _ _ _ _ _ u (LR_wf _ _ _ _ _ _ (HA _ _ Hr))) as Ha.
  assert (k : okE (Ex (tRel 0) (ca G r Hr) u (dv0 (rc u (cc (ca G r Hr)))))) by exact (conj Ha (neutral _ _ _ Ha (Pred.N0_var 0))).
  destruct (HBD _ _ (bnd_VE HA Hr u k)) as [K2].
  unfold bnd in K2; rewrite !inst_up in K2 by reflexivity; constructor; now apply eqNf_tProd.
Qed.
End PiTy.

(** * Universes *)
Definition uV (s : sort) (G : context) : Type := match s with set => Uval G | prop => rel G end.
Definition ucd (s : sort) (G : context) : bcode G (fun D _ => uV s D) := match s with set => cL U_leaf G tt | prop => cT U_leaf G prop end.
Definition sm (s : sort) {G} : uV s G -> Uval G := match s with set => fun x => x | prop => fun C => mkU (cS no_leaf G C) end.
Lemma ucd_LR s G (r : env G) : LR set G r (tSort s) _ (ucd s G).
Proof. destruct s; [apply lrU; exact I|apply lrProp; exact eq_refl]. Qed.
Lemma u_out s G (r : env G) A x : VAL G r A _ (ucd s G) x -> LR s G r A _ (El (Uc (sm s x))).
Proof. destruct s; exact (VAL_inv _ _ _ _ _ _). Qed.
Lemma u_T s G t t' (x : uV s G) : wf (El (Uc (sm s x))) -> cv t t' -> T (ucd s G) (ucd s G) t x t' x.
Proof.
destruct s; intros H Hc; [split; [exact Hc|apply El_iff; exact H]|].
destruct H as (H1&_); exact (conj Hc (conj H1 (conj H1 (fun X u t t' => conj (fun k => k) (fun k => k))))).
Qed.
Lemma u_in s G (r : env G) A x : okenv r -> LR s G r A _ (El (Uc (sm s x))) -> Vd r A (ucd s G) x.
Proof.
intros Hr H; pose proof (LR_escape _ _ _ _ _ _ H Hr) as Hc; pose proof (u_T s _ _ _ x (LR_wf _ _ _ _ _ _ H) (CVS_i _ _ _ Hr Hc)) as HT.
split; [destruct s; constructor; exact H|split; [exact HT|]]; intros D w r' Hs.
pose proof (T_rst _ _ _ _ _ _ w _ _ _ _ (LR_wf _ _ _ _ _ _ (ucd_LR s _ r)) HT) as K; pose proof (Hc D w r' Hs) as K'.
destruct s; destruct K as [_ K]; exact (conj K' K).
Qed.
Lemma u_V2 s G (r : env G) A B x : okenv r -> LR s G r A _ (El (Uc (sm s x))) -> LR s G r B _ (El (Uc (sm s x))) -> cv (inst r A) (inst r B) -> V2 r A B (ucd s G) x.
Proof. intros Hr H H' Hc; split; [now apply u_in|split; [now apply u_in|exact (u_T _ _ _ _ _ (LR_wf _ _ _ _ _ _ H) Hc)]]. Qed.
(* the elements of a universe, as families of small codes *)
Lemma u_Q {Γ A B s} (e : ETm Γ set A B (tSort s)) G (r : env G) (Hr : VE Γ r) : Q (pc0 (tmc e G r Hr)) (ucd s G).
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok e _ _ Hr)) _ _ (proj1 Hr) (ucd_LR s _ r)). Qed.
Definition smf {Γ A B s} (e : ETm Γ set A B (tSort s)) G (r : env G) (Hr : VE Γ r) : uV s G := cst (u_Q e G r Hr) (pv0 (tmc e G r Hr)).
Lemma smf_V2 Γ A B s (e : ETm Γ set A B (tSort s)) G (r : env G) (Hr : VE Γ r) : V2 r A B (ucd s G) (smf e G r Hr).
Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ (u_Q e G r Hr) (proj1 Hr) (proj2 (tm_ok e _ _ Hr))). Qed.
Definition univ_ty {Γ A B s} (e : ETm Γ set A B (tSort s)) : ETy Γ s A B.
Proof.
refine {| tyc := fun G r Hr => mkCd (El (Uc (sm s (smf e G r Hr)))) |}.
intros G r Hr; destruct (smf_V2 _ _ _ _ e _ _ Hr) as (H1&H2&H3); split; [exact (u_out _ _ _ _ _ (proj1 H1))|split; [exact (u_out _ _ _ _ _ (proj1 H2))|]].
destruct s; exact (proj1 H3).
Defined.
