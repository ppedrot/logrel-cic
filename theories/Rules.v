(* Semantic rules: application, eta, universes. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Import LR Subst Irr Valid Sem.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, sc, bot, bot_dec).

Lemma EQ_rhid G t {σ} V (c : bcode σ G V) v : wf c -> T c c t v t v -> EQ t c v (rc hid c) v.
Proof. intros H K; destruct c; exact (conj H K). Qed.
Lemma V2_rhid G (r : env G) t u {σ} V (c : bcode σ G V) v : okenv r -> wf c -> V2 r t u c v -> V2 r t u (rc hid c) v.
Proof. intros Hr Hc H; exact (V2_EQ _ _ _ _ _ _ _ _ _ _ Hr H (EQ_rhid _ _ _ _ _ Hc (proj1 (proj2 (proj1 H))))). Qed.
(** * Application *)
(* the argument given to a function may be replaced by a related term *)
Lemma app_mix G G0 (w0 : G ⊑ G0) so Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) t g b v b1 :
  wf (cPi G G0 w0 so a f) -> T (cPi G G0 w0 so a f) (cPi G G0 w0 so a f) t g t g -> T (rc w0 a) (rc w0 a) b v b1 v ->
  forall k, T (f G w0 b v k) (f G w0 b v k) (tApp t b so) (g G hid b v k) (tApp t b1 so) (g G hid b v k).
Proof.
intros Hc Ht Hb k; pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ Hc) G hid) as Ha; change (wf (rc w0 a)) in Ha.
pose proof (proj2 (pi_K _ _ _ _ Hc G hid b1 v) (conj Ha (e_r Ha Hb))) as k1.
exact (mix2 (app_Q _ _ _ _ _ _ _ _ _ _ _ _ Hc Hb k k1) (app_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb k k1)).
Qed.
Lemma app_T2 G G0 (w0 : G ⊑ G0) so Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) t t' g b v b' v' b1 b1' :
  wf (cPi G G0 w0 so a f) -> T (cPi G G0 w0 so a f) (cPi G G0 w0 so a f) t g t' g -> T (rc w0 a) (rc w0 a) b v b' v' ->
  T (rc w0 a) (rc w0 a) b v b1 v -> T (rc w0 a) (rc w0 a) b' v' b1' v' ->
  forall k k', T (f G w0 b v k) (f G w0 b' v' k') (tApp t b1 so) (g G hid b v k) (tApp t' b1' so) (g G hid b' v' k').
Proof.
intros Hc Ht Hb H1 H2 k k'; pose proof (app_Q _ _ _ _ _ _ _ _ _ _ _ _ Hc Hb k k') as HQ.
pose proof (app_mix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc (e_l Hc Ht) H1 k) as K1; pose proof (app_mix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc (e_r Hc Ht) H2 k') as K2.
pose proof (app_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht Hb k k') as K.
exact (e_trans (q_l HQ) HQ (e_sym (q_l HQ) K1) (e_trans HQ (q_r HQ) K K2)).
Qed.
Lemma app_V2 G (r : env G) t t' u u' so G0 (w0 : G ⊑ G0) Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g v b :
  okenv r -> wf (cPi G G0 w0 so a f) -> V2 r t t' (cPi G G0 w0 so a f) g -> V2 r u u' (rc w0 a) v -> T (rc w0 a) (rc w0 a) b v (inst r u) v ->
  forall k, V2 r (tApp t u so) (tApp t' u' so) (f G w0 b v k) (g G hid b v k).
Proof.
intros Hr Hc (H1&H2&H3) (K1&K2&K3) Hb k; pose proof (proj2 (pi_dom _ _ _ _ _ _ _ _ Hc) G hid) as Ha; change (wf (rc w0 a)) in Ha.
assert (S : forall x y, Vd r x (cPi G G0 w0 so a f) g -> Vd r y (rc w0 a) v -> T (rc w0 a) (rc w0 a) b v (inst r y) v -> Vd r (tApp x y so) (f G w0 b v k) (g G hid b v k)).
{ intros x y [X1 X2] [Y1 Y2] Z; pose proof (proj2 (pi_K _ _ _ _ Hc G hid _ v) (conj Ha (proj1 Y2))) as k0.
  refine (Vd_EQ _ _ _ _ _ _ _ _ _ _ Hr (application _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr Hc X1 X2 Y1 Y2 k0) _).
  pose proof (app_Q _ _ _ _ _ _ _ _ _ _ _ _ Hc Z k k0) as HQ; split; [exact (q_sym HQ)|].
  exact (app_T2 _ _ w0 so _ a _ _ f _ _ _ _ _ _ _ _ _ Hc (proj1 X2) (e_sym Ha Z) (proj1 Y2) Z k0 k). }
pose proof (e_trans Ha Ha Hb K3) as Hb'.
split; [exact (S _ _ H1 K1 Hb)|split; [exact (S _ _ H2 K2 Hb')|]].
exact (app_T2 _ _ w0 so _ a _ _ f _ _ _ _ _ _ _ _ _ Hc H3 (e_l Ha Hb) Hb Hb' k k).
Qed.

Section App.
Context {Γ : context} {sA : sort} {ca : cfam sA Γ} {A B : term} (HA : LRf Γ sA A ca).
Context {G : context} {r : env G} (Hr : VE Γ r).
Section Fun.
Context {cb : cfam set (Γ ,, A @ sA)} (HB : LRf (Γ ,, A @ sA) set B cb).
Lemma fn_Q V (c : bcode set G V) : LR set G r (tProd A sA B) _ c -> Q c (Pi HA cb Hr).
Proof. intros Hc; exact (proj1 irr _ _ _ _ _ _ Hc _ _ (proj1 Hr) (proj2 (Pi_ok HA _ HB _ _ Hr))). Qed.
Definition fnv {V} {c : bcode set G V} (Hc : LR set G r (tProd A sA B) _ c) (v : V G hid) := cst (fn_Q _ _ Hc) v.
Lemma fn_V2 t t' V (c : bcode set G V) v (Hc : LR set G r (tProd A sA B) _ c) : V2 r t t' c v -> V2 r t t' (Pi HA cb Hr) (fnv Hc v).
Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ (fn_Q _ _ Hc) (proj1 Hr)). Qed.
End Fun.
(* the application of a proof to an argument *)
Lemma pf_app {cb : cfam prop (Γ ,, A @ sA)} (HB : LRf (Γ ,, A @ sA) prop B cb) V (c : bcode prop G V) : LR prop G r (tProd A sA B) _ c -> holds c ->
  forall u v k, holds (cc (cb G (bnd ca Hr G hid u v) (bnd_VE HA Hr hid k))).
Proof.
intros Hc H; pose proof (holds_Q _ _ (proj1 irr _ _ _ _ _ _ Hc _ _ (proj1 Hr) (proj2 (PiC_ok HA _ HB _ _ Hr))) H) as K.
intros u v k; exact (proj1 (PiC_holds HA cb _ _ Hr) K G hid u v k).
Qed.
Lemma arg_Q V (c : bcode sA G V) : LR sA G r A _ c -> Q c (cc (ca G r Hr)).
Proof. intros Hc; exact (proj1 irr _ _ _ _ _ _ Hc _ _ (proj1 Hr) (HA _ _ Hr)). Qed.
Definition arg {V} {c : bcode sA G V} (Hc : LR sA G r A _ c) (v : V G hid) : cV (ca G r Hr) G hid := cst (arg_Q _ _ Hc) v.
Lemma arg_V2 u u' V (c : bcode sA G V) v (Hc : LR sA G r A _ c) : V2 r u u' c v -> V2 r u u' (rc hid (cc (ca G r Hr))) (arg Hc v).
Proof.
intros H; exact (V2_rhid _ _ _ _ _ _ _ (proj1 Hr) (q_r (arg_Q _ _ Hc)) (V2_cst _ _ _ _ _ _ _ _ _ (arg_Q _ _ Hc) (proj1 Hr) H)).
Qed.
Lemma arg_ok u v : Vd r u (rc hid (cc (ca G r Hr))) v -> okE (Ex (inst r u) (ca G r Hr) hid v).
Proof. intros [_ H2]; exact (conj (Q_rst _ _ _ _ _ _ hid (LR_wf _ _ _ _ _ _ (HA _ _ Hr))) (proj1 H2)). Qed.
Lemma inst_LR {s} {cb : cfam s (Γ ,, A @ sA)} (HB : LRf (Γ ,, A @ sA) s B cb) u v : Vd r u (rc hid (cc (ca G r Hr))) v -> forall k, LR s G r B[u..] _ (cc (cb G (bnd ca Hr G hid (inst r u) v) (bnd_VE HA Hr hid k))).
Proof.
intros [H1 H2] k; pose proof (LR_wf _ _ _ _ _ _ (HA _ _ Hr)) as Ha; pose proof (Q_rst _ _ _ _ _ _ hid Ha) as Ha'.
refine (substitution _ _ _ _ _ _ (rc hid (cc (ca G r Hr))) v _ _ (proj1 Hr) Ha' H1 H2 _).
refine (LR_sim _ _ _ _ _ _ _ _ (HB _ _ (bnd_VE HA Hr hid k))).
apply sim_cons; [exact (conj Ha' (proj1 H2))|intros n; exact (rstE_id _ _ (proj1 Hr n))].
Qed.
End App.

(** * Eta *)
Lemma E_beta G G0 (w0 : G ⊑ G0) so Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) t t1 t' t1' g g' :
  wf (cPi G G0 w0 so a f) -> sc G t -> sc G t' -> (forall X (u : X ⊑ G) b, [tApp (Rh u t) b so ⤳* tApp (Rh u t1) b so]) -> (forall X (u : X ⊑ G) b, [tApp (Rh u t') b so ⤳* tApp (Rh u t1') b so]) ->
  T (cPi G G0 w0 so a f) (cPi G G0 w0 so a f) t1 g t1' g' -> T (cPi G G0 w0 so a f) (cPi G G0 w0 so a f) t g t' g'.
Proof.
intros (_&Hd&_&Hc) S S' R R' H X u b v b' v' Hb Y y k k1 k' k1'; destruct (Hc X u _ _ _ _ Hb Y y k k1 k' k1') as (K1&K2&K3&K4), (H X u _ _ _ _ Hb Y y k k1 k' k1') as (H1&H2&H3&H4).
assert (Z : forall t, sc G t -> forall b v, E (rl U_leaf a _ _ a) X (u ∘ w0) (u ∘ w0) b v b v -> sc Y (Rh y (tApp (Rh u t) b so))).
{ intros t0 H0 b0 v0 Hb0; apply sc_Rh, Basics.sc_app; [now apply sc_Rh|]; intros e; exact (proj1 (sc_code _ _ _ _ _ _ _ e (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ u Hd)) (T_i a a Hb0))). }
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u Hd) as Hu.
pose proof (Z _ S _ _ (e_l Hu Hb)) as Sl; pose proof (Z _ S' _ _ (e_r Hu Hb)) as Sr.
pose proof (Rh_red _ _ y _ _ (R X u b)) as Rl; pose proof (Rh_red _ _ y _ _ (R' X u b')) as Rr.
split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K1 (fun _ => conj Sl Sr) Rl Rr H1)|split; [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K2 (fun _ => conj Sl Sr) Rl Rr H2)|split;
  [exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K3 (fun _ => conj Sl Sr) Rl Rr H3)|exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K4 (fun _ => conj Sl Sr) Rl Rr H4)]]].
Qed.
Lemma eta_SC G (r : env G) t A1 so : SC r t -> SC r (tLambda A1 so (tApp (shf t) (tRel 0) so)).
Proof.
intros H D w r' Hs; refine (sc_lam _ so _ _ _); apply Basics.sc_app; [|intros ->; exact eq_refl].
change (sc (D ,, tNat @ so) (subst_term (up_term_term (sub r')) (shf t))); rewrite Basics.shf_sub.
exact (proj2 (rscoped_shift _ _ _) (H D w r' Hs)).
Qed.
Lemma eta_V2 G (r : env G) t A1 so G0 (w0 : G ⊑ G0) Va (a : bcode so G0 Va) (Ka : KT Va) Vf (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) g :
  okenv r -> wf (cPi G G0 w0 so a f) -> Vd r t (cPi G G0 w0 so a f) g -> V2 r (tLambda A1 so (tApp (shf t) (tRel 0) so)) t (cPi G G0 w0 so a f) g.
Proof.
intros Hr Hc [H1 [H2 H3]]; pose proof (SC_STB _ _ _ (cPi G G0 w0 so a f) g eq_refl Hc (conj H2 H3)) as St; pose proof (eta_SC _ _ _ A1 so St) as Se; pose proof (SC_i _ _ _ Hr St) as St'; pose proof (SC_i _ _ _ Hr Se) as Se'.
assert (R : forall D (r : env D) X (u : X ⊑ D) b, [tApp (Rh u (inst r (tLambda A1 so (tApp (shf t) (tRel 0) so)))) b so ⤳* tApp (Rh u (inst r t)) b so]).
{ intros D r1 X u b; pose proof (beta_inst _ r1 _ u A1 so (tApp (shf t) (tRel 0) so) (Ent b (cN U_leaf X) vN)) as K; rewrite inst_eta in K; exact K. }
assert (R0 : forall D (x : term) X (u : X ⊑ D) b, [tApp (Rh u x) b so ⤳* tApp (Rh u x) b so]) by (intros; reflexivity).
split; [|split; [exact (conj H1 (conj H2 H3))|exact (E_beta _ _ w0 so _ a _ _ f _ _ _ _ _ _ Hc Se' St' (R _ r) (R0 _ _) H2)]].
split; [|split; [exact (E_beta _ _ w0 so _ a _ _ f _ _ _ _ _ _ Hc Se' Se' (R _ r) (R _ r) H2)|]].
- refine (vlA G r _ G0 w0 so _ a _ _ f g _); intros D w b v k Hb; pose proof (VAL_inv H1 D w b v k Hb) as K.
  assert (Ho : okenv (cons (Ent b (rc (w ∘ w0) a) v) (rste w r))) by (apply sim_cons; [exact Hb|now apply sim_rst]).
  refine (VAL_red_gen _ _ _ _ _ _ _ K Ho _ _ None id Ho (fun _ => SC_app _ _ _ _ _ (SC_ren _ _ w shift r _ _ Hr (REN_shift _ _ w (Ent b (rc (w ∘ w0) a) v) _ Hr) Se) (fun e => SC_rel _ (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) 0 e)) _ (sim_REN _ _ _ Ho Ho)); rewrite rinstId'_term.
  assert (e : (ren_term (upRen_term_term shift) (tApp (shf t) (tRel 0) so))[(tRel 0)..] = tApp (shf t) (tRel 0) so).
  { refine (f_equal (fun z => tApp z (tRel 0) so) _); rewrite !renSubst_term; rewrite (rinstInst'_term shift t); apply ext_term; intros n; reflexivity. }
  exact (eq_ind _ (fun z => red (cons (Ent b (rc (w ∘ w0) a) v) (rste w r)) (tApp (shf (tLambda A1 so (tApp (shf t) (tRel 0) so))) (tRel 0) so) None z) (rBeta _ _ so _ (tRel 0)) _ e).
- intros D w r' Hs; refine (E_beta _ _ (w ∘ w0) so _ a _ _ f _ _ _ _ _ _ (Q_rst _ _ _ _ _ _ w Hc) (sc_Rh _ _ w _ Se') (Se D w r' Hs) _ (R _ r') (H3 D w r' Hs)).
  intros X u b; rewrite !Rh_comp; exact (R _ r _ (u ∘ w) b).
Qed.

(** * Products as types *)
Section PiTy.
Context {Γ : context} {sA : sort} {A C B D : term} (eA : ETy Γ sA A C).
Notation HA := (fun G r H => proj1 (ty_ok eA G r H)).
Lemma Pi_cv s (eB : ETy (Γ ,, A @ sA) s B D) G (r : env G) (Hr : VE Γ r) : cv G (inst r (tProd A sA B)) (inst r (tProd C sA D)).
Proof. exact (cv_tProd _ _ _ _ _ _ (ty_cv _ _ _ _ eA _ _ _ Hr (proj1 Hr)) (bnd_cv HA _ _ (ty_cv _ _ _ _ eB) _ _ _ Hr (proj1 Hr))). Qed.
Lemma dom_LR G (r : env G) (Hr : VE Γ r) : LR sA G r C _ (rc hid (cc (tyc eA G r Hr))).
Proof. pose proof (proj1 (proj2 (ty_ok eA _ _ Hr))) as H; exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) H (q_sym (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H)))). Qed.
Definition ty_pi_set (eB : ETy (Γ ,, A @ sA) set B D) : ETy Γ set (tProd A sA B) (tProd C sA D).
Proof.
refine {| tyc := fun G r Hr => mkCd (Pi HA (tyc eB) Hr) |}; intros G r Hr.
split; [exact (proj2 (Pi_ok HA _ (fun G r H => proj1 (ty_ok eB G r H)) _ _ Hr))|split; [|exact (Pi_cv _ eB _ _ Hr)]].
refine (proj2 (lrPi_free G r C sA D G hid _ (cc (tyc eA G r Hr)) _ _ (fun X w b v (k : okE (Ex b (tyc eA G r Hr) w v)) => cc (tyc eB X (bnd (tyc eA) Hr X w b v) (bnd_VE HA Hr w k))) (proj1 Hr) (fun X u b v => iff_refl _) (dom_LR _ _ Hr) _)).
intros X w b v k He; exact (proj1 (proj2 (ty_ok eB _ _ (bnd_VE HA Hr w k)))).
Defined.
Definition ty_pi_prop (eB : ETy (Γ ,, A @ sA) prop B D) : ETy Γ prop (tProd A sA B) (tProd C sA D).
Proof.
refine {| tyc := fun G r Hr => mkCd (PiC HA (tyc eB) Hr) |}; intros G r Hr.
split; [exact (proj2 (PiC_ok HA _ (fun G r H => proj1 (ty_ok eB G r H)) _ _ Hr))|split; [|exact (Pi_cv _ eB _ _ Hr)]].
refine (proj2 (lrPiP_free G r C sA D G hid _ (cc (tyc eA G r Hr)) _ (fun X w b v (k : okE (Ex b (tyc eA G r Hr) w v)) => trv (cc (tyc eB X (bnd (tyc eA) Hr X w b v) (bnd_VE HA Hr w k)))) (proj1 Hr) (fun X u b v => iff_refl _) (dom_LR _ _ Hr) _)).
intros X w b v k He; pose proof (proj1 (proj2 (ty_ok eB _ _ (bnd_VE HA Hr w k)))) as K.
exact (LR_Q _ _ _ _ _ _ _ _ (proj1 (bnd_VE HA Hr w k)) K (proj2 (Q_trv _ (LR_wf _ _ _ _ _ _ K)))).
Defined.
Definition ty_pi {s} : ETy (Γ ,, A @ sA) s B D -> ETy Γ s (tProd A sA B) (tProd C sA D) := match s with set => ty_pi_set | prop => ty_pi_prop end.
End PiTy.

(** * The terms of a universe reduce to the type formers of their codes *)
Lemma Q_r_iff {σ G V} (c : bcode σ G V) {σ' G' V'} (c' : bcode σ' G' V') (w : G ⊑ G') : Q c (rc w c') <-> Eq (rl U_leaf c _ _ c') G hid w.
Proof. destruct c, c'; reflexivity. Qed.
Lemma inst_sbs G (r : env G) X (u : X ⊑ G) s V (c : bcode s X V) b v B : inst (cons (Ent b c v) (rste u r)) B = sbs u (subst_term (up_term_term (sub r)) B) b.
Proof.
unfold sbs, inst; rewrite substRen_term, substSubst_term; apply ext_term; intros [|n]; [reflexivity|].
unfold up_term_term, sub, core.funcomp; cbn; unfold core.funcomp; cbn; symmetry; exact (eq_trans (f_equal (fun z => z[b..]) (Basics.shf_ren _ _)) (Basics.shf_one _ _)).
Qed.
Lemma prop_Ty {G V} (S : scode prop G V) D (w : D ⊑ G) t : cv D t t -> Ty S D w t.
Proof. assert (A : forall s (S : scode s G V), s = prop -> cv D t t -> Ty S D w t); [|exact (A _ S eq_refl)]; clear; intros s S e H; destruct S; try discriminate e; exact H. Qed.
Lemma LR_Ty so G r A V (c : bcode so G V) : LR so G r A V c -> okenv r -> forall s' G' V' (S : scode s' G' V') (w : G ⊑ G'), Q c (rc w (El S)) -> Ty S G w (inst r A).
Proof.
intros H; pose proof (LR_escape _ _ _ _ _ _ H) as Esc; revert Esc.
induction H as [so G r A o A' V c Hred HS H IH|G r V c Hc|G r V c Hc|G r V c Hc|s G r V c Hc|G r F so B G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs Hc|G r F so B G0 w0 Va a Ka p V c HF IHF HB IHB Hk Hc
  |G r F B G0 w0 Va a Ka Vf f V c HF IHF HB IHB Hs Hc|G r A x y V a v v' V' c HA IHA _ Hx _ Hy Hc|G r A C V c HN Hc|G r A l S0 V c HN Hc]; intros Esc Hr s' G' V1' S w HQ.
all: pose proof (CVS_i _ _ _ Hr (Esc Hr)) as E.
all: assert (P : s' = prop -> Ty S G w (inst r _)) by (intros ->; apply prop_Ty; exact E).
- destruct (red_inst _ _ _ _ _ Hred) as [R]; refine (Ty_exp _ _ _ _ _ (SC_i _ _ _ Hr HS) R (IH _ (sim_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) _ _ _ _ _ HQ)); exact (LR_escape _ _ _ _ _ _ H).
- pose proof (q_trans Hc HQ) as K; destruct S; try contradiction; try destruct l; split; [exact E|constructor; reflexivity].
- pose proof (q_trans Hc HQ) as K; destruct S; try contradiction; destruct l.
- pose proof (q_trans Hc HQ) as K; destruct S; try contradiction; try destruct l; split; [exact E|constructor; reflexivity].
- pose proof (Q_sort _ _ HQ) as e; destruct s; [|exact (P (eq_sym e))].
  pose proof (q_trans Hc HQ) as K; destruct S; try contradiction; try destruct l; split; [exact E|right; constructor; reflexivity].
- pose proof (q_trans Hc HQ) as K; destruct S as [| | | |? []|G1 G0' w0' so' Va' a' K' Vf' f'|]; try contradiction; split; [exact E|].
  change (Q (cPi G G0 w0 so a f) (cPi G G0' (w ∘ w0') so' (El a') (fun D w b v k => El (f' D w b v k)))) in K.
  destruct (pi_dom _ _ _ _ _ _ _ _ K) as [<- Hd]; exists (inst r F), (subst_term (up_term_term (sub r)) B); split; [constructor; change (inst r (tProd F so B)) with (tProd (inst r F) so (subst_term (up_term_term (sub r)) B)); reflexivity|split].
  + exact (IHF (LR_escape _ _ _ _ _ _ HF) Hr _ _ _ _ _ (Hd G hid)).
  + intros X u b v k; pose proof (proj1 (pi_K _ _ _ _ (q_r K) X u b v) k) as Hv.
    destruct (cst_EQ _ b _ _ _ _ v (q_sym (Hd X u)) (proj2 Hv)) as [Q1 T1]; set (x := cst _ v) in *.
    pose proof (e_sym Q1 T1) as T2; assert (Hx : okE (Ent b (rc (u ∘ w0) a) x)) by exact (conj (q_l (Hd X u)) (e_l (Hd X u) T2)).
    pose proof (proj2 (pi_K _ _ _ _ Hs X u b x) Hx) as k0.
    assert (Ho : okenv (cons (Ent b (rc (u ∘ w0) a) x) (rste u r))) by (apply sim_cons; [exact Hx|now apply sim_rst]).
    pose proof (pi_Q _ _ _ _ _ _ _ _ X u _ _ _ _ K T2 k0 k) as Hf.
    pose proof (IHB X u b x k0 Hx (LR_escape _ _ _ _ _ _ (HB X u b x k0 Hx)) Ho _ _ _ (f' X (u ∘ w ∘ w0') b v k) hid (q_trans Hf (q_sym (Q_hid _ _ _ (q_r Hf))))) as L.
    rewrite inst_sbs in L; exact L.
- exact (P (eq_sym (Q_sort _ _ HQ))).
- pose proof (q_trans Hc HQ) as K; destruct S as [| | | |? []| |G1 G0' w0' Va' a' K' Vf' f']; try contradiction; split; [exact E|].
  change (Q (cSg G G0 w0 a f) (cSg G G0' (w ∘ w0') (El a') (fun D w b v k => El (f' D w b v k)))) in K; apply sg_P in K.
  destruct (pi_dom _ _ _ _ _ _ _ _ K) as [_ Hd]; exists (inst r F), (subst_term (up_term_term (sub r)) B); split; [constructor; change (inst r (tSig F B)) with (tSig (inst r F) (subst_term (up_term_term (sub r)) B)); reflexivity|split].
  + exact (IHF (LR_escape _ _ _ _ _ _ HF) Hr _ _ _ _ _ (Hd G hid)).
  + intros X u b v k; pose proof (proj1 (pi_K _ _ _ _ (q_r K) X u b v) k) as Hv.
    destruct (cst_EQ _ b _ _ _ _ v (q_sym (Hd X u)) (proj2 Hv)) as [Q1 T1]; set (x := cst _ v) in *.
    pose proof (e_sym Q1 T1) as T2; assert (Hx : okE (Ent b (rc (u ∘ w0) a) x)) by exact (conj (q_l (Hd X u)) (e_l (Hd X u) T2)).
    pose proof (proj2 (pi_K _ _ _ _ (sg_P Hs) X u b x) Hx) as k0.
    assert (Ho : okenv (cons (Ent b (rc (u ∘ w0) a) x) (rste u r))) by (apply sim_cons; [exact Hx|now apply sim_rst]).
    pose proof (pi_Q _ _ _ _ _ _ _ _ X u _ _ _ _ K T2 k0 k) as Hf.
    pose proof (IHB X u b x k0 Hx (LR_escape _ _ _ _ _ _ (HB X u b x k0 Hx)) Ho _ _ _ (f' X (u ∘ w ∘ w0') b v k) hid (q_trans Hf (q_sym (Q_hid _ _ _ (q_r Hf))))) as L.
    rewrite inst_sbs in L; exact L.
- exact (P (eq_sym (Q_sort _ _ HQ))).
- exact (P (eq_sym (Q_sort _ _ HQ))).
- destruct (NE_ok _ _ _ _ _ _ HN Hr) as [_ [(_&_&K&_) _]].
  exact (Ty_eq _ _ _ _ _ _ _ _ _ (proj1 (proj1 (El_iff _ _ _ (Uc S0) _ _ _ S _ _ _)) (proj1 (Q_r_iff _ _ _) (q_trans Hc HQ))) K).
Qed.

(** * Universes *)
(* the values of the terms of a universe, and the small codes that they denote *)
Definition uV (s : sort) (G : context) : Type := match s with set => Uval G | prop => prp G end.
Definition ucd (s : sort) (G : context) : bcode set G (fun D _ => uV s D) := match s with set => cL U_leaf G tt | prop => cT U_leaf G end.
Record Sm s G := mkSm { sV : forall D, D ⊑ G -> Type; sc_ : scode s G sV }.
Arguments mkSm {s G sV}. Arguments sV {s G}. Arguments sc_ {s G}.
Definition sm (s : sort) {G} : uV s G -> Sm s G := match s with set => fun x => mkSm (Uc x) | prop => fun C => mkSm (cS no_leaf G C) end.
Notation Els s x := (El (sc_ (sm s x))).
Lemma ucd_LR s G (r : env G) : LR set G r (tSort s) _ (ucd s G).
Proof. destruct s; [apply lrU; exact I|apply lrProp; exact I]. Qed.
Lemma u_out s G (r : env G) A x : VAL G r A _ (ucd s G) x -> LR s G r A _ (Els s x).
Proof. destruct s; exact VAL_inv. Qed.
Lemma u_T s G (r r' : env G) t t' (x : uV s G) : okenv r -> okenv r' -> LR s G r t _ (Els s x) -> LR s G r' t' _ (Els s x) -> cv G (inst r t) (inst r' t') -> T (ucd s G) (ucd s G) (inst r t) x (inst r' t') x.
Proof.
intros Hr Hr' H H' Hc; pose proof (LR_wf _ _ _ _ _ _ H) as Hw; destruct s.
- pose proof (proj1 (proj1 (El_iff _ _ _ (Uc x) _ _ _ (Uc x) _ _ _)) Hw) as K; pose proof (q_sym (Q_hid _ _ _ Hw)) as Hh.
  exact (conj Hc (conj K (conj (LR_Ty _ _ _ _ _ _ H Hr _ _ _ (Uc x) hid Hh) (LR_Ty _ _ _ _ _ _ H' Hr' _ _ _ (Uc x) hid Hh)))).
- pose proof (proj1 (wfS _ _) Hw) as K; exact (conj Hc (conj K (conj K (eqp_refl _ _)))).
Qed.
Lemma u_rst s G (x : uV s G) D (w : D ⊑ G) (r : env D) A : LR s D r A _ (rc w (Els s x)) -> LR s D r A _ (Els s (res (ucd s G) w x)).
Proof. destruct s; [|exact (fun H => H)]; cbn; rewrite <- El_rc; exact (fun H => H). Qed.
Lemma u_in s G (r : env G) A x : okenv r -> LR s G r A _ (Els s x) -> Vd r A (ucd s G) x.
Proof.
intros Hr H; pose proof (LR_escape _ _ _ _ _ _ H Hr) as Hc.
split; [destruct s; [apply vlU|apply vlT]; exact H|split; [exact (u_T _ _ _ _ _ _ _ Hr Hr H H (CVS_i _ _ _ Hr Hc))|]]; intros D w r' Hs.
pose proof (u_rst _ _ _ _ w _ _ (LR_rst _ _ _ _ _ _ _ w Hr H)) as K; pose proof (LR_sim _ _ _ _ _ _ _ Hs K) as K'; pose proof (Hc D w r' Hs) as K2; rewrite <- inst_rst in *.
pose proof (u_T _ _ _ _ _ _ _ (sim_rst _ _ w _ _ Hr) (sim_r _ _ _ Hs) K K' K2) as L; destruct s; exact L.
Qed.
Lemma u_V2 s G (r : env G) A B x : okenv r -> LR s G r A _ (Els s x) -> LR s G r B _ (Els s x) -> cv G (inst r A) (inst r B) -> V2 r A B (ucd s G) x.
Proof. intros Hr H H' Hc; split; [now apply u_in|split; [now apply u_in|exact (u_T _ _ _ _ _ _ _ Hr Hr H H' Hc)]]. Qed.
(* the elements of a universe, as families of small codes *)
Lemma u_Q {Γ A B s} (e : ETm Γ set A B (tSort s)) G (r : env G) (Hr : VE Γ r) : Q (pc0 (tmc e G r Hr)) (ucd s G).
Proof. exact (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok e _ _ Hr)) _ _ (proj1 Hr) (ucd_LR s _ r)). Qed.
Definition smf {Γ A B s} (e : ETm Γ set A B (tSort s)) G (r : env G) (Hr : VE Γ r) : uV s G := cst (u_Q e G r Hr) (pv0 (tmc e G r Hr)).
Lemma smf_V2 Γ A B s (e : ETm Γ set A B (tSort s)) G (r : env G) (Hr : VE Γ r) : V2 r A B (ucd s G) (smf e G r Hr).
Proof. exact (V2_cst _ _ _ _ _ _ _ _ _ (u_Q e G r Hr) (proj1 Hr) (proj2 (tm_ok e _ _ Hr))). Qed.
Definition univ_ty {Γ A B s} (e : ETm Γ set A B (tSort s)) : ETy Γ s A B.
Proof.
refine {| tyc := fun G r Hr => mkCd (Els s (smf e G r Hr)) |}.
intros G r Hr; destruct (smf_V2 _ _ _ _ e _ _ Hr) as (H1&H2&H3); split; [exact (u_out _ _ _ _ _ (proj1 H1))|split; [exact (u_out _ _ _ _ _ (proj1 H2))|]].
destruct s; exact (proj1 H3).
Defined.
