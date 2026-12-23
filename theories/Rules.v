(* Semantic rules: application, eta, universes. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel IdRel LR Subst Irr Valid Sem.
Section Gt.
Context {GT : GenTyping}.


(** * Propositions have no values: moving between a product and its collapse *)
Lemma VAL_S G (r : env G) t V (c : bcode G V) v : isS c -> VAL G r t _ c v.
Proof. intros H; destruct c; try contradiction; constructor. Qed.
Lemma VAL_pl G V (c : bcode G V) : pl c G hid -> forall r t v, VAL G r t _ c v.
Proof.
induction c as [G A P|G|G so|G l|G Bf G0 w0 Va a IHa Ka Vf f IHf|G Bf G0 w0 Va a IHa Ka Vf f IHf]; intros H r t v; try contradiction; constructor.
intros D w b x k _; exact (IHf D (w ∘ w0) b x k (H D w b x k) _ _ _).
Qed.
Definition pin (s : sort) {G V} : V G hid -> pV s (G := G) V G hid := match s with set => fun g => g | prop => fun _ => tt end.
(* the values of propositions are arbitrary *)
Definition pout (s : sort) {G V} (P : bcode G V) : pV s V G hid -> V G hid := match s with set => fun g => g | prop => fun _ => dvt P tNat end.
Section Collapse.
Context {G : con} {V} (P : bcode G V) (s : sort) (Hc : wf P) (HS : plo s P).
Lemma in_T t t' g g' : T P P t g t' g' -> T (pc s P) (pc s P) t (pin s g) t' (pin s g').
Proof. intros H; pose proof HS as K; destruct s; [exact H|]; pose proof (sqr_i _ _ _ _ hid _ _ _ _ Hc K H) as H'; exact (conj H' H'). Qed.
Lemma out_T t t' v v' : T (pc s P) (pc s P) t v t' v' -> T P P t (pout s P v) t' (pout s P v').
Proof. intros H; pose proof HS as K; destruct s; [exact H|]; exact (sqr_v _ _ _ _ hid _ _ _ _ Hc K (proj1 H)). Qed.
End Collapse.
Section Collapse2.
Context {G : con} {V} (P : bcode G V) (s : sort) (Hc : wf P) (HS : plo s P).
Lemma in_Vd (r : env G) t g : Vd r t P g -> Vd r t (pc s P) (pin s g).
Proof.
intros [H1 [H2 H3]]; split; [clear HS; destruct s; [exact H1|constructor]|]; split; [exact (in_T _ _ Hc HS _ _ _ _ H2)|]; intros D w r' Hr; pose proof (H3 D w r' Hr) as K.
pose proof HS as HS'; destruct s; [exact K|]; pose proof (sqr_i _ _ (rc w P) _ hid _ _ _ _ (Q_rst _ _ _ _ _ _ w Hc) (plo_rc prop _ _ _ _ w HS') K) as H'.
unfold sqr in H'; destruct P; exact (conj H' H').
Qed.
Lemma in_V2 (r : env G) t u g : V2 r t u P g -> V2 r t u (pc s P) (pin s g).
Proof. intros (H1&H2&H3); split; [exact (in_Vd _ _ _ H1)|split; [exact (in_Vd _ _ _ H2)|exact (in_T _ _ Hc HS _ _ _ _ H3)]]. Qed.
Lemma out_Vd (r : env G) t v : Vd r t (pc s P) v -> Vd r t P (pout s P v).
Proof.
intros [H1 [H2 H3]]; split; [|split; [exact (out_T _ _ Hc HS _ _ _ _ H2)|]].
- pose proof HS as K; destruct s; [exact H1|exact (VAL_pl _ _ _ K _ _ _)].
- intros D w r' Hr; pose proof (H3 D w r' Hr) as K; pose proof HS as HS'; destruct s; [exact K|]; destruct K as [K _].
  refine (sqr_v _ _ (rc w P) _ hid _ _ _ _ (Q_rst _ _ _ _ _ _ w Hc) (plo_rc prop _ _ _ _ w HS') _); unfold sqr; destruct P; exact K.
Qed.
Lemma out_V2 (r : env G) t u v : V2 r t u (pc s P) v -> V2 r t u P (pout s P v).
Proof. intros (H1&H2&H3); split; [exact (out_Vd _ _ _ H1)|split; [exact (out_Vd _ _ _ H2)|exact (out_T _ _ Hc HS _ _ _ _ H3)]]. Qed.
End Collapse2.

Lemma EQ_rhid G t V (c : bcode G V) v : wf c -> T c c t v t v -> EQ t c v (rc hid c) v.
Proof. intros H K; destruct c; exact (conj H K). Qed.
Lemma V2_rhid G (r : env G) t u V (c : bcode G V) v : okenv r -> wf c -> V2 r t u c v -> V2 r t u (rc hid c) v.
Proof. intros Hr Hc H; exact (V2_EQ _ _ _ _ _ _ _ _ _ _ Hr H (EQ_rhid _ _ _ _ _ Hc (proj1 (proj2 (proj1 H))))). Qed.
(** * Application *)
(* the argument given to a function may be replaced by a related term *)
Lemma app_mix G (Bf : bfam G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) t g b v b1 :
  wf (cPi G Bf G0 w0 a f) -> T (cPi G Bf G0 w0 a f) (cPi G Bf G0 w0 a f) t g t g -> T (rc w0 a) (rc w0 a) b v b1 v ->
  forall k, T (f G w0 b v k) (f G w0 b v k) (tApp t b) (g G hid b v k) (tApp t b1) (g G hid b v k).
Proof.
intros Hc Ht Hb k; pose proof ((pi_dom _ _ _ _ _ _ Hc) G hid) as Ha; change (wf (rc w0 a)) in Ha.
pose proof (proj2 (pi_K _ _ _ Hc G hid b1 v) (conj Ha (e_r _ _ _ Ha Hb))) as k1.
exact (mix2 _ _ (app_Q _ _ _ _ _ _ _ _ _ _ Hc Hb k k1) (app_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb k k1)).
Qed.
Lemma app_T2 G (Bf : bfam G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) t t' g b v b' v' b1 b1' :
  wf (cPi G Bf G0 w0 a f) -> T (cPi G Bf G0 w0 a f) (cPi G Bf G0 w0 a f) t g t' g -> T (rc w0 a) (rc w0 a) b v b' v' ->
  T (rc w0 a) (rc w0 a) b v b1 v -> T (rc w0 a) (rc w0 a) b' v' b1' v' ->
  forall k k', T (f G w0 b v k) (f G w0 b' v' k') (tApp t b1) (g G hid b v k) (tApp t' b1') (g G hid b' v' k').
Proof.
intros Hc Ht Hb H1 H2 k k'; pose proof (app_Q _ _ _ _ _ _ _ _ _ _ Hc Hb k k') as HQ.
pose proof (app_mix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc (e_l _ _ _ Hc Ht) H1 k) as K1; pose proof (app_mix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc (e_r _ _ _ Hc Ht) H2 k') as K2.
pose proof (app_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb k k') as K.
exact (e_trans _ _ _ _ (q_l _ _ _ HQ) HQ (e_sym _ _ _ (q_l _ _ _ HQ) K1) (e_trans _ _ _ _ HQ (q_r _ _ _ HQ) K K2)).
Qed.
Lemma app_V2 G (r : env G) t t' u u' (Bf : bfam G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) g v b :
  okenv r -> wf (cPi G Bf G0 w0 a f) -> V2 r t t' (cPi G Bf G0 w0 a f) g -> V2 r u u' (rc w0 a) v -> T (rc w0 a) (rc w0 a) b v (inst r u) v ->
  forall k, V2 r (tApp t u) (tApp t' u') (f G w0 b v k) (g G hid b v k).
Proof.
intros Hr Hc (H1&H2&H3) (K1&K2&K3) Hb k; pose proof ((pi_dom _ _ _ _ _ _ Hc) G hid) as Ha; change (wf (rc w0 a)) in Ha.
assert (S : forall x y, Vd r x (cPi G Bf G0 w0 a f) g -> Vd r y (rc w0 a) v -> T (rc w0 a) (rc w0 a) b v (inst r y) v -> Vd r (tApp x y) (f G w0 b v k) (g G hid b v k)).
{ intros x y [X1 X2] [Y1 Y2] Z; pose proof (proj2 (pi_K _ _ _ Hc G hid _ v) (conj Ha (proj1 Y2))) as k0.
  refine (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hr (application _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr Hc X1 X2 Y1 Y2 k0) _).
  pose proof (app_Q _ _ _ _ _ _ _ _ _ _ Hc Z k k0) as HQ; split; [exact (q_sym _ _ _ HQ)|].
  exact (app_T2 _ _ _ w0 _ a _ _ f _ _ _ _ _ _ _ _ _ Hc (proj1 X2) (e_sym _ _ _ Ha Z) (proj1 Y2) Z k0 k). }
pose proof (e_trans _ _ _ _ Ha Ha Hb K3) as Hb'.
split; [exact (S _ _ H1 K1 Hb)|split; [exact (S _ _ H2 K2 Hb')|]].
exact (app_T2 _ _ _ w0 _ a _ _ f _ _ _ _ _ _ _ _ _ Hc H3 (e_l _ _ _ Ha Hb) Hb Hb' k k).
Qed.

Section App.
Context {Γ : context} {sA s : sort} {ca : cfam Γ} {A B : term} {cb : cfam (Γ ,, A @ sA)} (HA : LRf Γ sA A ca) (HB : LRf (Γ ,, A @ sA) s B cb).
Context {G : con} {r : env G} (Hr : VE Γ r).
Lemma fn_Q V (c : bcode G V) : LR s G r (tProd A B) _ c -> Q c (pc s (Pi HA cb B Hr)).
Proof. intros Hc; exact (proj1 irr _ _ _ _ _ _ Hc _ _ (proj1 Hr) (proj2 (Pi_ok HA _ _ HB _ _ Hr))). Qed.
Definition fnv {V} {c : bcode G V} (Hc : LR s G r (tProd A B) _ c) (v : V G hid) := pout s (Pi HA cb B Hr) (cst (fn_Q _ _ Hc) v).
Lemma fn_V2 t t' V (c : bcode G V) v (Hc : LR s G r (tProd A B) _ c) : V2 r t t' c v -> V2 r t t' (Pi HA cb B Hr) (fnv Hc v).
Proof.
intros H; pose proof (Pi_ok HA _ _ HB _ _ Hr) as [H1 H2].
refine (out_V2 (Pi HA cb B Hr) s H1 (Pi_plo HA _ _ HB _ _ Hr) r t t' _ _).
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
Lemma upi_shf G (r : env G) t : upi r (shf t) = shf (inst r t). Proof. unfold upi, inst; apply Pred.shf_sub. Qed.
Section Eta.
Context {G : con} {Bf : bfam G} {G0 : con} (w0 : G ⊑ G0) {Va} (a : bcode G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)).
Notation P := (cPi G Bf G0 w0 a f).
Context (Hc : wf P).
(* the codomain, under a variable of a type convertible to the domain *)
Lemma cod_BC D (w : D ⊑ G) C : Tcv D C (ty a D (w ∘ w0)) -> Tcv (ct D ,, C @ set) (Bf D w) (Bf D w).
Proof.
intros HC; pose proof (Tcv_l _ _ _ HC) as KC; pose proof (Tcv_Rh _ _ (nxt D C KC) _ _ HC) as E1; rewrite Rh_nxt, (fn (ty a) D (w ∘ w0) _ (nxt D C KC)) in E1.
pose proof (N0_conv _ _ _ _ _ (N0_ne _ _ _ _ (ncv_var0 D C KC)) E1) as N; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ (nxt D C KC ∘ w) (proj1 Hc)) as Hu; pose proof (neu _ _ _ Hu _ _ N) as Hb.
pose proof (proj2 (pi_K _ _ _ Hc _ (nxt D C KC ∘ w) _ _) (conj (Q_i a a Hu) (T_i a a Hb))) as k.
pose proof (Tcv_r _ _ _ (proj2 (pi_coB _ _ _ Hc) _ (nxt D C KC ∘ w) _ _ k)) as K.
exact (eq_ind _ (fun T => Tcv (ct D ,, C @ set) T T) K _ (nxt_B C KC (rstb w Bf))).
Qed.
Lemma eta_ttm D (w : D ⊑ G) C t : Tcv D C (ty a D (w ∘ w0)) -> ttm D (ty P D w) t -> ttm D (ty P D w) (tLambda C (tApp (shf t) (tRel 0))) /\
  forall b v k, okE (Ent b (rc (w ∘ w0) a) v) -> trd D (ty (f D (w ∘ w0) b v k) D hid) (tApp (tLambda C (tApp (shf t) (tRel 0))) b) (tApp t b).
Proof.
intros HC Ht; pose proof (cod_BC D w C HC) as HB; pose proof (Tcv_l _ _ _ HC) as KC; pose proof (Tcv_l _ _ _ (Eq_ty _ _ _ (Eq_rst _ _ _ _ _ _ _ _ _ w (proj1 Hc)))) as HA; pose proof (cod_BC D w _ HA) as HB'.
change (ttm D (tProd (ty a D (w ∘ w0)) (Bf D w)) t) in Ht.
assert (Hx : ttm (ct D ,, C @ set) (Bf D w) (tApp (shf t) (tRel 0))).
{ pose proof (ttm_Rh _ _ (nxt D C KC) _ _ Ht) as K; pose proof (Tcv_Rh _ _ (nxt D C KC) _ _ HA) as K1; pose proof (Tcv_Rb _ _ (nxt D C KC) _ _ _ HA HB') as K2; pose proof (Tcv_Rh _ _ (nxt D C KC) _ _ HC) as K3.
  pose proof (ncv_l _ _ _ _ (ncv_var0 D C KC)) as K0; rewrite <- (Rh_nxt D C KC C) in K0.
  pose proof (ttm_app _ _ _ _ _ K1 K2 K (ttm_conv _ _ _ _ K0 K3)) as M; rewrite Rh_nxt, <- sb_eq, sb_nxt in M; exact M. }
split; [exact (ttm_conv _ _ _ _ (ttm_lam _ _ _ _ KC HB Hx) (Tcv_prod _ _ _ _ _ HC HB HB'))|].
intros b v k [O1 O2]; pose proof (proj2 (pi_coB _ _ _ Hc) D w b v k) as KB; pose proof (tcv_l _ _ _ _ (escape _ _ _ (Q_e a a O1) (T_e a a O2))) as Kb.
refine (trd_conv _ _ _ _ _ _ (Tcv_sym _ _ _ KB)); change (hid ∘ w) with w.
assert (e : tApp t b = (tApp (shf t) (tRel 0))[b..]) by (cbn; f_equal; symmetry; apply Pred.shf_one).
refine (eq_ind_r (fun z => trd D (Bf D w)[b..] (tApp (tLambda C (tApp (shf t) (tRel 0))) b) z) _ e).
refine (trd_beta _ _ _ _ _ KC HB Hx (ttm_conv _ _ _ _ Kb (Tcv_sym _ _ _ HC)) _); refine (eq_ind _ (fun z => ttm D (Bf D w)[b..] z) _ _ e); exact (ttm_app _ _ _ _ _ HA HB' Ht Kb).
Qed.
Lemma E_beta t t1 t' t1' g g' : ttm G (ty P G hid) t -> ttm G (ty P G hid) t' ->
  (forall X (u : X ⊑ G) b v k, okE (Ent b (rc (u ∘ w0) a) v) -> trd X (ty (f X (u ∘ w0) b v k) X hid) (tApp (Rh u t) b) (tApp (Rh u t1) b)) ->
  (forall X (u : X ⊑ G) b v k, okE (Ent b (rc (u ∘ w0) a) v) -> trd X (ty (f X (u ∘ w0) b v k) X hid) (tApp (Rh u t') b) (tApp (Rh u t1') b)) ->
  T P P t1 g t1' g' -> T P P t g t' g'.
Proof.
intros Tt Tt' R R' H; split.
{ refine (pi_tcv _ _ _ _ _ _ t g t' g' Hc Tt Tt' _); intros X u b v b' v' Hb k k'; pose proof (pi_Q _ _ _ _ _ _ X u _ _ _ _ Hc Hb k k') as HQ.
  pose proof ((pi_dom _ _ _ _ _ _ Hc) X u) as Ha; refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ (R X u b v k (conj Ha (e_l _ _ _ Ha Hb))) _ (pi_T _ _ _ _ _ _ _ _ _ _ X u _ _ _ _ H Hb k k')).
  exact (trd_conv _ _ _ _ _ (R' X u b' v' k' (conj Ha (e_r _ _ _ Ha Hb))) (Tcv_sym _ _ _ (Eq_ty _ _ _ HQ))). }
destruct Hc as (Ha&_&Hf), H as [_ H]; intros X u b v b' v' Hb Y y k k1 k' k1'; destruct (Hf X u _ _ _ _ Hb Y y k k1 k' k1') as (K1&K2&K3&K4), (H X u _ _ _ _ Hb Y y k k1 k' k1') as (H1&H2&H3&H4).
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u Ha) as Hu; pose proof (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ Hu Hb) as Hb'; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y Hu) as Hy.
pose proof (R X u b v k (conj (Q_i a a Hu) (T_i a a (e_l _ _ _ Hu Hb)))) as S1; pose proof (R' X u b' v' k' (conj (Q_i a a Hu) (T_i a a (e_r _ _ _ Hu Hb)))) as S2.
pose proof (R Y (y ∘ u) _ _ k1 (conj (Q_i a a Hy) (T_i a a (e_l _ _ _ Hy Hb')))) as S3; pose proof (R' Y (y ∘ u) _ _ k1' (conj (Q_i a a Hy) (T_i a a (e_r _ _ _ Hy Hb')))) as S4.
pose proof (trd_fn (ty (f X (u ∘ w0) b v k)) X hid _ y _ _ S1) as Rl; pose proof (trd_fn (ty (f X (u ∘ w0) b' v' k')) X hid _ y _ _ S2) as Rr.
rewrite <- !(Rh_comp _ _ _ y u) in S3, S4.
split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ K1 Rl (trd_conv _ _ _ _ _ Rr (Tcv_sym _ _ _ (Eq_ty _ _ _ K1))) H1)|].
split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ K2 Rl (trd_conv _ _ _ _ _ S4 (Tcv_sym _ _ _ (Eq_ty _ _ _ K2))) H2)|].
split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ K3 S3 (trd_conv _ _ _ _ _ Rr (Tcv_sym _ _ _ (Eq_ty _ _ _ K3))) H3)|exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ K4 S3 (trd_conv _ _ _ _ _ S4 (Tcv_sym _ _ _ (Eq_ty _ _ _ K4))) H4)].
Qed.
End Eta.
Lemma eta_V2 G (r : env G) t A1 (Bf : bfam G) G0 (w0 : G ⊑ G0) Va (a : bcode G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode D (Vf D w b v k)) g :
  okenv r -> wf (cPi G Bf G0 w0 a f) -> TS r A1 (rc w0 a) -> Vd r t (cPi G Bf G0 w0 a f) g -> V2 r (tLambda A1 (tApp (shf t) (tRel 0))) t (cPi G Bf G0 w0 a f) g.
Proof.
intros Hr Hc HA1 [H1 H2]; pose proof (proj1 H2) as Ht; set (l := tLambda A1 (tApp (shf t) (tRel 0))).
assert (El : forall D (r' : env D), inst r' l = tLambda (inst r' A1) (tApp (shf (inst r' t)) (tRel 0))).
{ intros D r'; change (inst r' l) with (tLambda (inst r' A1) (tApp (upi r' (shf t)) (tRel 0))); now rewrite upi_shf. }
assert (HA1' : forall D (w : D ⊑ G) r', sim (rste w r) r' -> forall X (u : X ⊑ D), Tcv X (Rh u (inst r' A1)) (ty a X (u ∘ w ∘ w0))).
{ intros D w r' Hr' X u; pose proof (Tcv_Rh _ _ u _ _ (HA1 D w r' Hr')) as K; rewrite ty_rc, (fn (ty a)) in K; exact K. }
assert (Tt : forall D (w : D ⊑ G) r', sim (rste w r) r' -> forall X (u : X ⊑ D), ttm X (ty (cPi G Bf G0 w0 a f) X (u ∘ w)) (Rh u (inst r' t))).
{ intros D w r' Hr' X u; pose proof (escape _ _ _ (Q_rst _ _ _ _ _ _ w Hc) (proj2 H2 D w r' Hr')) as K; apply tcv_r in K; pose proof (ttm_Rh _ _ u _ _ K) as K'; rewrite (fn (ty (rc w (cPi G Bf G0 w0 a f)))) in K'; exact K'. }
assert (RR : forall D (w : D ⊑ G) r', sim (rste w r) r' -> ttm D (ty (cPi G Bf G0 w0 a f) D w) (inst r' l) /\
  forall X (u : X ⊑ D) b v k, okE (Ent b (rc (u ∘ w ∘ w0) a) v) -> trd X (ty (f X (u ∘ w ∘ w0) b v k) X hid) (tApp (Rh u (inst r' l)) b) (tApp (Rh u (inst r' t)) b)).
{ intros D w r' Hr'; split.
  - rewrite El; pose proof (HA1' D w r' Hr' _ hid) as K; pose proof (Tt D w r' Hr' _ hid) as K'; rewrite Rh_id in K, K'; exact (proj1 (eta_ttm w0 a f Hc D w _ _ K K')).
  - intros X u b v k Hb; rewrite El; pose proof (proj2 (eta_ttm w0 a f Hc X (u ∘ w) _ _ (HA1' D w r' Hr' _ u) (Tt D w r' Hr' _ u)) b v k Hb) as K.
    replace (Rh u (tLambda (inst r' A1) (tApp (shf (inst r' t)) (tRel 0)))) with (tLambda (Rh u (inst r' A1)) (tApp (shf (Rh u (inst r' t))) (tRel 0))); [exact K|].
    unfold Rh, Pred.R; cbn; f_equal; f_equal; symmetry; apply Pred.shf_ren. }
assert (Id : sim (rste hid r) r) by (intros n; exact (rstE_id _ _ (Hr n))).
assert (R0 : forall D (w : D ⊑ G) r', sim (rste w r) r' -> forall X (u : X ⊑ D) b v k, okE (Ent b (rc (u ∘ w ∘ w0) a) v) -> trd X (ty (f X (u ∘ w ∘ w0) b v k) X hid) (tApp (Rh u (inst r' t)) b) (tApp (Rh u (inst r' t)) b)).
{ intros D w r' Hr' X u b v k Hb; exact (trd_refl _ _ _ (trd_r _ _ _ _ (proj2 (RR D w r' Hr') X u b v k Hb))). }
pose proof (Tt G hid r Id G hid) as T0; rewrite Rh_id in T0; pose proof (RR G hid r Id) as [L0 L1].
pose proof (E_beta w0 a f Hc _ _ _ _ _ _ L0 T0 L1 (R0 G hid r Id) Ht) as K1; pose proof (E_beta w0 a f Hc _ _ _ _ _ _ L0 L0 L1 L1 Ht) as K2.
assert (HS : STB r l (cPi G Bf G0 w0 a f) g).
{ split; [exact K2|]; intros D w r' Hs; destruct (RR D w r' Hs) as [L2 L3]; pose proof (RR D w (rste w r) (sim_rst _ _ w _ _ Hr)) as [L4 L5]; rewrite <- inst_rst in *.
  refine (E_beta (w ∘ w0) a f (Q_rst _ _ _ _ _ _ w Hc) _ _ _ _ _ _ L4 L2 L5 L3 _); rewrite inst_rst; exact (proj2 H2 D w r' Hs). }
split; [split; [|exact HS]|split; [exact (conj H1 H2)|exact K1]].
refine (vlA G r _ _ G0 w0 _ a _ _ f g _); intros D w b v k Hb; pose proof (VAL_inv _ _ _ _ _ _ H1 D w b v k Hb) as K.
assert (Ho : okenv (cons (Ent b (rc (w ∘ w0) a) v) (rste w r))) by (apply sim_cons; [exact Hb|now apply sim_rst]).
refine (VAL_red_gen _ _ _ _ _ _ K Ho _ _ None id Ho _ (sim_REN _ _ _ Ho Ho) (pi_Q _ _ _ _ _ _ D w _ _ _ _ Hc (proj2 Hb) k k) (STB_appv _ _ _ _ _ _ _ _ _ _ _ _ Hr Hc HS D w b v k Hb) _).
- rewrite rinstId'_term; refine (eq_ind _ (fun z => red _ _ None z) (rBeta _ _ _ (tRel 0)) _ _); cbn; f_equal.
  change ((ren_term (upRen_term_term shift) (shf t))[(tRel 0)..] = shf t); rewrite (rinstInst'_term shift t) at 2; rewrite !renSubst_term; now apply ext_term.
- rewrite !inst_eta; exact (pi_T _ _ _ _ _ _ _ _ _ _ D w _ _ _ _ (e_sym _ _ _ Hc K1) (proj2 Hb) k k).
Qed.

(** * Products as types *)
Section PiTy.
Context {Γ : context} {sA s : sort} {ca : cfam Γ} {A B C D : term} {cb : cfam (Γ ,, A @ sA)}.
Context (HA : LRf Γ sA A ca) (HC : LRf Γ sA C ca) (HB : LRf (Γ ,, A @ sA) s B cb) (HD : LRf (Γ ,, A @ sA) s D cb).
Context (HAC : forall G (r : env G), VE Γ r -> Tcv G (inst r A) (inst r C)) (HBD : forall G (r : env G), VE (Γ ,, A @ sA) r -> Tcv G (inst r B) (inst r D)).
Lemma Pi_cong G (r : env G) (Hr : VE Γ r) : LR s G r (tProd A B) _ (pc s (Pi HA cb B Hr)) /\ LR s G r (tProd C D) _ (pc s (Pi HA cb B Hr)) /\
  Tcv G (inst r (tProd A B)) (inst r (tProd C D)).
Proof.
split; [exact (proj2 (Pi_ok HA _ _ HB _ _ Hr))|split].
- refine (proj2 (lrPi_free s sA G r C D (bdf (upi r B)) G hid _ (cc (ca G r Hr)) _ _ (fun X w b v (k : okE (Ex b (ca G r Hr) w v)) => cc (cb X (bnd ca Hr X w b v) (bnd_VE HA Hr w k))) (proj1 Hr) (fun X u b v => iff_refl _) (Pi_coB HA _ _ HB _ _ Hr) _ _) (Pi_plo HA _ _ HB _ _ Hr)).
  + exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (HC _ _ Hr) (q_sym _ _ _ (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HC _ _ Hr))))).
  + intros X w b v k He; exact (HD _ _ (bnd_VE HA Hr w k)).
- pose proof (HAC _ _ Hr) as K1; destruct (fresh _ _ _ _ _ _ _ _ Hr (HA _ _ Hr) (Tcv_l _ _ _ K1)) as (KC&r1&V1&_&E1); destruct (fresh _ _ _ _ _ _ _ _ Hr (HA _ _ Hr) (Tcv_sym _ _ _ K1)) as (KC'&r2&V2&_&E2).
  pose proof (HBD _ _ V1) as K2; pose proof (Tcv_r _ _ _ (HBD _ _ V2)) as K3; rewrite !E1 in K2; rewrite E2 in K3; exact (Tcv_prod _ _ _ _ _ K1 K2 K3).
Qed.
End PiTy.

(** * Universes *)
Definition uV (s : sort) (G : con) : Type := match s with set => Uval G | prop => rel G end.
Definition ucd (s : sort) (G : con) : bcode G (fun D _ => uV s D) := match s with set => cL U_leaf G tt | prop => cT U_leaf G prop end.
(* the small code of a type, given by a term *)
Definition sm (s : sort) {G : con} (t : term) : uV s G -> Uval G := match s with set => fun x => x | prop => fun C => mkU (cS no_leaf G (tmf t) C) end.
Lemma ucd_LR s G (r : env G) : LR set G r (tSort s) _ (ucd s G).
Proof. destruct s; [apply lrU; exact I|apply lrProp; exact eq_refl]. Qed.
Lemma u_out s G (r : env G) A x : VAL G r A _ (ucd s G) x -> LR s G r A _ (El (Uc (sm s (inst r A) x))).
Proof. destruct s; exact (VAL_inv _ _ _ _ _ _). Qed.
Lemma sm_Q s G t t' x x' : T (ucd s G) (ucd s G) t x t' x' -> Q (El (Uc (sm s t x))) (El (Uc (sm s t' x'))).
Proof. destruct s; intros H; [apply El_iff; exact (proj1 (proj2 H))|exact (cT_Q _ _ _ _ _ _ H)]. Qed.
(* terms with the same code, and convertible in the universe, are related *)
Lemma u_T s G t t' (x : uV s G) : wf (El (Uc (sm s t x))) -> tcv G (tSort s) t t' -> Tcv G t (ty (El (Uc (sm s t x))) G hid) -> T (ucd s G) (ucd s G) t x t' x.
Proof.
destruct s; intros H Hc HT; [split; [exact Hc|split; [apply El_iff; exact H|]]|].
- rewrite ty_El in HT; exact (conj HT (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ (Tcv_tm _ _ _ _ Hc)) HT)).
- destruct H as (H1&_); assert (H2 : cand (tmf t) x) by exact H1.
  split; [exact Hc|split; [exact H2|split; [|exact (eqr_refl _ _)]]]; refine (cand_cv _ (tmf t) (tmf t') _ _ H2); cbn; rewrite !Rh_id; exact (Tcv_tm _ _ _ _ Hc).
Qed.
Lemma u_in s G (r : env G) A x : okenv r -> (forall D (w : D ⊑ G) r', sim (rste w r) r' -> tcv D (tSort s) (Rh w (inst r A)) (inst r' A)) -> LR s G r A _ (El (Uc (sm s (inst r A) x))) -> Vd r A (ucd s G) x.
Proof.
intros Hr HT H; pose proof (HT G hid r (fun n => rstE_id _ _ (Hr n))) as H0; rewrite Rh_id in H0.
pose proof (u_T s _ _ _ x (LR_wf _ _ _ _ _ _ H) H0 (LR_Tcv _ _ _ _ _ _ Hr H)) as K; split; [destruct s; [exact (vlU _ _ _ _ _ H)|exact (vlT _ _ _ _ _ H)]|split; [exact K|]]; intros D w r' Hs.
pose proof (T_rst _ _ _ _ _ _ w _ _ _ _ (LR_wf _ _ _ _ _ _ (ucd_LR s _ r)) K) as K1; pose proof (HT D w r' Hs) as K2; pose proof (Tcv_tm _ _ _ _ K2) as K3.
destruct s.
- destruct K1 as (_&K4&K5&_); exact (conj K2 (conj K4 (conj K5 (Tcv_trans _ _ _ _ (Tcv_sym _ _ _ K3) K5)))).
- destruct K1 as (_&K4&_); refine (conj K2 (conj K4 (conj _ (eqr_refl _ _)))); refine (cand_cv _ (tmf (Rh w (inst r A))) (tmf (inst r' A)) _ _ K4); cbn; rewrite !Rh_id; exact K3.
Qed.
Lemma u_V2 s G (r : env G) A B x : okenv r -> (forall D (w : D ⊑ G) r', sim (rste w r) r' -> tcv D (tSort s) (Rh w (inst r A)) (inst r' A)) -> (forall D (w : D ⊑ G) r', sim (rste w r) r' -> tcv D (tSort s) (Rh w (inst r B)) (inst r' B)) ->
  tcv G (tSort s) (inst r A) (inst r B) -> LR s G r A _ (El (Uc (sm s (inst r A) x))) -> LR s G r B _ (El (Uc (sm s (inst r A) x))) -> V2 r A B (ucd s G) x.
Proof.
intros Hr HA HB Hc H H'; pose proof (u_T _ _ _ _ _ (LR_wf _ _ _ _ _ _ H) Hc (LR_Tcv _ _ _ _ _ _ Hr H)) as K.
split; [now apply u_in|split; [apply u_in; [exact Hr|exact HB|exact (LR_Q _ _ _ _ _ _ _ _ Hr H' (sm_Q _ _ _ _ _ _ K))]|exact K]].
Qed.
(* the elements of a universe, as families of small codes *)
Lemma u_Q {Γ A B s} (e : ETm Γ set A B (tSort s)) G (r : env G) (Hr : VE Γ r) : Q (pc0 (tmc e G r Hr)) (ucd s G).
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok e _ _ Hr)) _ _ (proj1 Hr) (ucd_LR s _ r)). Qed.
Definition smf {Γ A B s} (e : ETm Γ set A B (tSort s)) G (r : env G) (Hr : VE Γ r) : uV s G := cst (u_Q e G r Hr) (pv0 (tmc e G r Hr)).
Lemma smf_V2 Γ A B s (e : ETm Γ set A B (tSort s)) G (r : env G) (Hr : VE Γ r) : V2 r A B (ucd s G) (smf e G r Hr).
Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ (u_Q e G r Hr) (proj1 Hr) (proj2 (tm_ok e _ _ Hr))). Qed.
Definition univ_ty {Γ A B s} (e : ETm Γ set A B (tSort s)) : ETy Γ s A B.
Proof.
refine {| tyc := fun G r Hr => mkCd (El (Uc (sm s (inst r A) (smf e G r Hr)))) |}.
intros G r Hr; destruct (smf_V2 _ _ _ _ e _ _ Hr) as (H1&H2&H3); split; [exact (u_out _ _ _ _ _ (proj1 H1))|split; [exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (u_out _ _ _ _ _ (proj1 H2)) (q_sym _ _ _ (sm_Q _ _ _ _ _ _ H3)))|]].
apply (Tcv_tm _ _ _ s); destruct s; exact (proj1 H3).
Defined.

End Gt.
