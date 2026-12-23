(* Semantic judgements, and the rules for products. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Import LR Subst Irr Valid.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, sc, bot, bot_dec).

(** * Valid environments *)
Record Cd s G := mkCd { cV : forall D, D ⊑ G -> Type; cc : bcode s G cV }.
Record Pt s G := mkPt { pV0 : forall D, D ⊑ G -> Type; pc0 : bcode s G pV0; pv0 : pV0 G hid }.
Arguments mkCd {s G cV}. Arguments cV {s G}. Arguments cc {s G}. Arguments mkPt {s G pV0}. Arguments pV0 {s G}. Arguments pc0 {s G}. Arguments pv0 {s G}.
Lemma Q_sort {s G V} (c : bcode s G V) {s' V'} (c' : bcode s' G V') : Q c c' -> s = s'. Proof. destruct c, c'; try contradiction; reflexivity. Qed.
(* the code of an entry, when its sort is known *)
Definition ecs {G} (e : ent G) {s} (H : es e = s) : bcode s G (eV e) := match H in _ = s return bcode s G (eV e) with eq_refl => ec e end.
Definition LRe s {G} (r : env G) A (e : ent G) : Prop := exists H : es e = s, LR s G r A _ (ecs e H).
Lemma LRe_sim s G (r : env G) A e e' : okenv r -> LRe s r A e -> eqE e e' -> LRe s r A e'.
Proof.
intros Hr [H HL] [Hq _]; pose proof (Q_sort _ _ Hq) as E; destruct e as [b s1 V c v], e' as [b' s1' V' c' v']; cbn in *; subst; exists eq_refl; exact (LR_Q _ _ _ _ _ _ _ _ Hr HL Hq).
Qed.
Lemma LRe_env s G (r r' : env G) A e : sim r r' -> LRe s r A e -> LRe s r' A e.
Proof. intros Hr [H HL]; exists H; exact (LR_sim _ _ _ _ _ _ _ Hr HL). Qed.
Lemma LRe_rst s G (r : env G) A e D (w : D ⊑ G) : okenv r -> LRe s r A e -> LRe s (rste w r) A (rstE w e).
Proof. intros Hr [H HL]; destruct e as [b s1 V c v]; cbn in *; subst; exists eq_refl; exact (LR_rst _ _ _ _ _ _ _ w Hr HL). Qed.
Lemma LRe_Q s G (r : env G) A e V (c : bcode s G V) : okenv r -> LRe s r A e -> LR s G r A _ c -> Q (ec e) c.
Proof. intros Hr [H HL] K; destruct e as [b s1 V1 c1 v]; cbn in *; subst; exact (proj1 irr _ _ _ _ _ _ HL _ _ Hr K). Qed.

Fixpoint ctxr (Γ : context) {G} (r : env G) : Prop := match Γ with
| nil => True | Datatypes.cons d Γ => ctxr Γ (fun n => r (S n)) /\ LRe (decl_sort d) (fun n => r (S n)) (decl_type d) (r 0) end.
Definition VE (Γ : context) {G} (r : env G) : Prop := okenv r /\ ctxr Γ r.
Notation Ex b c w v := (@Ent _ b _ (fun X y => cV c X (y ∘ w)) (rc w (cc c)) v).
Lemma VE_tl Γ s A G (r : env G) : VE (Γ ,, A @ s) r -> VE Γ (fun n => r (S n)).
Proof. intros [Hr [H _]]; split; [intros n; exact (Hr (S n))|exact H]. Qed.
Lemma VE_rst Γ G (r : env G) D (w : D ⊑ G) : VE Γ r -> VE Γ (rste w r).
Proof.
intros [Hr H]; split; [exact (sim_rst _ _ w _ _ Hr)|]; revert r Hr H; induction Γ as [|d Γ IH]; intros r Hr H; [exact I|]; destruct H as [H1 H2].
assert (Hr' : okenv (fun n => r (S n))) by (intros n; exact (Hr (S n))); split; [exact (IH _ Hr' H1)|exact (LRe_rst _ _ _ _ _ _ w Hr' H2)].
Qed.
Lemma VE_ext Γ s A G (r : env G) D (w : D ⊑ G) V (c : bcode s G V) b v : VE Γ r -> LR s G r A _ c -> okE (@Ent _ b _ (fun X y => V X (y ∘ w)) (rc w c) v) ->
  VE (Γ ,, A @ s) (cons (@Ent _ b _ (fun X y => V X (y ∘ w)) (rc w c) v) (rste w r)).
Proof.
intros Hr HA He; split; [apply sim_cons; [exact He|exact (sim_rst _ _ w _ _ (proj1 Hr))]|split; [exact (proj2 (VE_rst _ _ _ _ w Hr))|exists eq_refl; exact (LR_rst _ _ _ _ _ _ _ w (proj1 Hr) HA)]].
Qed.
Lemma VE_cons Γ s A G (r : env G) V (c : bcode s G V) b v : VE Γ r -> LR s G r A _ c -> okE (Ent b c v) -> VE (Γ ,, A @ s) (cons (Ent b c v) r).
Proof. intros Hr HA He; split; [apply sim_cons; [exact He|exact (proj1 Hr)]|split; [exact (proj2 Hr)|exists eq_refl; exact HA]]. Qed.
Lemma VE_sim Γ G (r r' : env G) : VE Γ r -> sim r r' -> VE Γ r'.
Proof.
intros [Hr H] Hs; split; [exact (sim_r _ _ _ Hs)|]; revert r r' Hr H Hs; induction Γ as [|d Γ IH]; intros r r' Hr H Hs; [exact I|]; destruct H as [H1 H2].
assert (Hs' : sim (fun n => r (S n)) (fun n => r' (S n))) by (intros n; exact (Hs (S n))); assert (Hr' : okenv (fun n => r (S n))) by (intros n; exact (Hr (S n))).
split; [exact (IH _ _ Hr' H1 Hs')|exact (LRe_sim _ _ _ _ _ _ (sim_r _ _ _ Hs') (LRe_env _ _ _ _ _ _ Hs' H2) (Hs 0))].
Qed.
Lemma VE_var : forall Γ n A s, in_ctx Γ n A s -> forall G (r : env G), VE Γ r -> LRe s r A (r n).
Proof.
assert (T : forall Γ s A G (r : env G) B s' e, VE (Γ ,, A @ s) r -> LRe s' (fun n => r (S n)) B e -> LRe s' r (shf B) e).
{ intros Δ s0 A0 G r B s' e Hr [He H]; assert (Hx : REN hid shift (fun n => r (S n)) r) by (intros n; exact (rstE_id _ _ (proj1 Hr (S n)))).
  exists He; exact (proj1 renaming _ _ _ _ _ _ H _ hid shift _ _ _ (proj1 (VE_tl _ _ _ _ _ Hr)) (proj1 Hr) Hx (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ H))). }
induction 1 as [Δ d s0|Δ d s0 [d' s'] n Hn IH]; intros G r Hr.
- exact (T _ _ _ _ _ _ _ _ Hr (proj2 (proj2 Hr))).
- exact (T _ _ _ _ _ _ _ _ Hr (IH _ _ (VE_tl _ _ _ _ _ Hr))).
Qed.

(** * Semantic conversion: families of codes and values, over valid environments *)
(* they take the proof that the environment is valid; by [fam_Q] and [tm_rel], the result does not depend on it *)
Definition cfam s Γ := forall G (r : env G), VE Γ r -> Cd s G.
Definition LRf Γ s A (c : cfam s Γ) : Prop := forall G (r : env G) (H : VE Γ r), LR s G r A _ (cc (c G r H)).
Record ETy Γ s A B := { tyc : cfam s Γ; ty_ok : forall G (r : env G) (H : VE Γ r), LR s G r A _ (cc (tyc G r H)) /\ LR s G r B _ (cc (tyc G r H)) /\ cv G (inst r A) (inst r B) }.
Definition tfam s Γ := forall G (r : env G), VE Γ r -> Pt s G.
Record ETm Γ s t u A := { tmc : tfam s Γ; tm_ok : forall G (r : env G) (H : VE Γ r), LR s G r A _ (pc0 (tmc G r H)) /\ V2 r t u (pc0 (tmc G r H)) (pv0 (tmc G r H)) }.
Arguments tyc {Γ s A B}. Arguments ty_ok {Γ s A B}. Arguments tmc {Γ s t u A}. Arguments tm_ok {Γ s t u A}.
Lemma fam_Q Γ s A (c : cfam s Γ) G (r : env G) D (w : D ⊑ G) r' (Hr : VE Γ r) (Hr' : VE Γ r') : LRf Γ s A c -> sim (rste w r) r' -> Q (rc w (cc (c G r Hr))) (cc (c D r' Hr')).
Proof. intros H Hs; exact (irr_sim _ _ _ _ _ _ _ _ _ Hs (LR_rst _ _ _ _ _ _ _ w (proj1 Hr) (H _ _ Hr)) (H _ _ Hr')). Qed.
Lemma tm_rel Γ s t A (e : ETm Γ s t t A) G (r r' : env G) (Hr : VE Γ r) (Hr' : VE Γ r') : sim r r' ->
  Q (pc0 (tmc e G r Hr)) (pc0 (tmc e G r' Hr')) /\ T (pc0 (tmc e G r Hr)) (pc0 (tmc e G r' Hr')) (inst r t) (pv0 (tmc e G r Hr)) (inst r' t) (pv0 (tmc e G r' Hr')).
Proof.
intros Hs; destruct (tm_ok e _ _ Hr) as [H1 [H2 _]], (tm_ok e _ _ Hr') as [K1 [K2 _]].
pose proof (irr_sim _ _ _ _ _ _ _ _ _ Hs H1 K1) as HQ; split; [exact HQ|exact (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs HQ H2 K2)].
Qed.
(* in particular, for two proofs that the same environment is valid *)
Corollary tm_irr Γ s t A (e : ETm Γ s t t A) G (r : env G) (Hr Hr' : VE Γ r) : EQ (inst r t) (pc0 (tmc e G r Hr)) (pv0 (tmc e G r Hr)) (pc0 (tmc e G r Hr')) (pv0 (tmc e G r Hr')).
Proof. exact (tm_rel _ _ _ _ e _ _ _ Hr Hr' (proj1 Hr)). Qed.

(** ** Convertibility of instances, for types and relevant terms *)
Lemma V2_cv G (r r' : env G) t u V (c : bcode set G V) v : okenv r -> wf c -> V2 r t u c v -> sim r r' -> cv G (inst r t) (inst r' u).
Proof.
intros Hr Hc (H2&H3&H4) Hs.
refine (cv_trans _ _ _ (escape _ _ _ Hc H4) _).
pose proof (proj2 (proj2 H3) G hid r' (fun n => eqE_trans _ _ _ _ (rstE_id _ _ (Hr n)) (Hs n))) as K; rewrite Rh_id in K.
exact (escape _ _ _ (Q_rst _ _ _ _ _ _ hid Hc) K).
Qed.
Lemma tm_cv Γ t u A (e : ETm Γ set t u A) G (r r' : env G) : VE Γ r -> sim r r' -> cv G (inst r t) (inst r' u).
Proof. intros Hr; destruct (tm_ok e _ _ Hr) as [H1 H2]; exact (V2_cv _ _ _ _ _ _ _ _ (proj1 Hr) (LR_wf _ _ _ _ _ _ H1) H2). Qed.
Lemma ty_cv Γ s A B (e : ETy Γ s A B) G (r r' : env G) : VE Γ r -> sim r r' -> cv G (inst r A) (inst r' B).
Proof.
intros Hr Hs; destruct (ty_ok e _ _ Hr) as (_&H2&H3); refine (cv_trans _ _ _ H3 _).
pose proof (LR_escape _ _ _ _ _ _ H2 (proj1 Hr) G hid r' (fun n => eqE_trans _ _ _ _ (rstE_id _ _ (proj1 Hr n)) (Hs n))) as K; now rewrite Rh_id in K.
Qed.
(* a term which is convertible to another one, in all valid environments, is scoped *)
Lemma cvs_SC Γ t u : (forall G (r r' : env G), VE Γ r -> sim r r' -> cv G (inst r t) (inst r' u)) -> forall G (r : env G), VE Γ r -> SC r t.
Proof. intros H G r Hr D w r' Hs; exact (proj1 (H _ _ _ (VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) Hs) (sim_r _ _ _ Hs))). Qed.
Lemma tm_SC Γ t u A (e : ETm Γ set t u A) G (r : env G) : VE Γ r -> SC r t. Proof. exact (cvs_SC _ _ _ (tm_cv _ _ _ _ e) G r). Qed.
Lemma ty_SC Γ s A B (e : ETy Γ s A B) G (r : env G) : VE Γ r -> SC r A. Proof. exact (cvs_SC _ _ _ (ty_cv _ _ _ _ e) G r). Qed.
(* proofs only require the truth of their type *)
Definition tm_pf {Γ t u A} (c : cfam prop Γ) (H : LRf Γ prop A c) (K : forall G (r : env G) (Hr : VE Γ r), holds (cc (c G r Hr))) : ETm Γ prop t u A.
Proof.
refine {| tmc := fun G r Hr => mkPt (cc (c G r Hr)) (dv0 (cc (c G r Hr))) |}; intros G r Hr; split; [exact (H _ _ Hr)|].
exact (V2_holds _ _ _ _ _ (LR_wf _ _ _ _ _ _ (H _ _ Hr)) (K _ _ Hr)).
Defined.
Lemma pf_ok Γ t u A (e : ETm Γ prop t u A) G (r : env G) (Hr : VE Γ r) : holds (pc0 (tmc e G r Hr)).
Proof. exact (holds_V2 _ _ _ _ _ (proj2 (tm_ok e _ _ Hr))). Qed.
Lemma pf_LR Γ t u A (e : ETm Γ prop t u A) G (r : env G) V (c : bcode prop G V) : VE Γ r -> LR prop G r A _ c -> holds c.
Proof. intros Hr H; exact (holds_Q _ _ (proj1 irr _ _ _ _ _ _ (proj1 (tm_ok e _ _ Hr)) _ _ (proj1 Hr) H) (pf_ok _ _ _ _ e _ _ Hr)). Qed.
(* proof irrelevance *)
Definition tm_pi {Γ t t' u u' A} (e : ETm Γ prop t t' A) : ETm Γ prop u u' A :=
  tm_pf (fun G r Hr => mkCd (pc0 (tmc e G r Hr))) (fun G r Hr => proj1 (tm_ok e G r Hr)) (fun G r Hr => pf_ok _ _ _ _ e G r Hr).

(** * Products *)
Lemma sim_step X D G (u : X ⊑ D) (w : D ⊑ G) (r : env G) r' : okenv r -> sim (rste w r) r' -> sim (rste (u ∘ w) r) (rste u r').
Proof. intros Hr H n; exact (eqE_trans _ _ _ _ (eqE_sym _ _ _ (rstE_comp _ _ _ u w _ (Hr n))) (eqE_rst _ _ u _ _ (H n))). Qed.
Lemma beta_inst G (r : env G) D (w : D ⊑ G) A s t e : [tApp (Rh w (inst r (tLambda A s t))) (et e) s ⤳* inst (cons e (rste w r)) t].
Proof.
rewrite <- inst_rst; replace (inst (cons e (rste w r)) t) with ((subst_term (up_term_term (sub (rste w r))) t)[(et e)..]).
- apply redalg_one_step; constructor.
- unfold inst; rewrite substSubst_term; apply ext_term; intros [|n]; [reflexivity|].
  change ((shf (sub (rste w r) n))[(et e)..] = sub (rste w r) n); apply Basics.shf_one.
Qed.
Definition gnat {G G0} (w0 : G ⊑ G0) (so : sort) {Va} (a : bcode so G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)) t (g : forall X (u : X ⊑ G) b (v : Va X (u ∘ w0)) (k : Ka X (u ∘ w0) b v), Vf X (u ∘ w0) b v k X hid) : Prop :=
  forall X (u : X ⊑ G) b v Y (y : Y ⊑ X) k k1, okE (Ent b (rc (u ∘ w0) a) v) ->
  E (rl U_leaf (f X (u ∘ w0) b v k) _ _ (f Y (y ∘ u ∘ w0) (Rh y b) (rv U_leaf a X (u ∘ w0) Y y v) k1)) Y y hid
    (Rh y (tApp (Rh u t) b so)) (rv U_leaf (f X (u ∘ w0) b v k) X hid Y y (g X u b v k)) (Rh y (tApp (Rh u t) b so)) (g Y (y ∘ u) (Rh y b) (rv U_leaf a X (u ∘ w0) Y y v) k1).
Section Intro.
Context {G G0 : context} (w0 : G ⊑ G0) (so : sort) {Va} (a : bcode so G0 Va) {Ka : KT Va} {Vf : forall D (w : D ⊑ G0) (b : term) (v : Va D w) (k : Ka D w b v) X, X ⊑ D -> Type}
  (f : forall D (w : D ⊑ G0) b (v : Va D w) (k : Ka D w b v), bcode set D (Vf D w b v k)).
Context {G0' : context} (w0' : G ⊑ G0') {Va'} (a' : bcode so G0' Va') {Ka' : KT Va'} {Vf' : forall D (w : D ⊑ G0') (b : term) (v : Va' D w) (k : Ka' D w b v) X, X ⊑ D -> Type}
  (f' : forall D (w : D ⊑ G0') b (v : Va' D w) (k : Ka' D w b v), bcode set D (Vf' D w b v k)).
Notation P := (cPi G G0 w0 so a f). Notation P' := (cPi G G0' w0' so a' f').
Lemma pi_T_nat t g t' g' : Q P P' -> gnat w0 so a f t g -> gnat w0' so a' f' t' g' ->
  (forall X (u : X ⊑ G) b v b' v', T (rc (u ∘ w0) a) (rc (u ∘ w0') a') b v b' v' -> forall k k',
     T (f X (u ∘ w0) b v k) (f' X (u ∘ w0') b' v' k') (tApp (Rh u t) b so) (g X u b v k) (tApp (Rh u t') b' so) (g' X u b' v' k')) -> T P P' t g t' g'.
Proof.
intros HQ Hg Hg' H X u b v b' v' Hb Y y k k1 k' k1'; cbv zeta.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u (proj1 (proj2 HQ))) as Hu.
assert (O : okE (Ent b (rc (u ∘ w0) a) v)) by (split; [apply (Q_i a a); exact (q_l Hu)|apply (T_i a a); exact (e_l Hu Hb)]).
assert (O' : okE (Ent b' (rc (u ∘ w0') a') v')) by (split; [apply (Q_i a' a'); exact (q_r Hu)|apply (T_i a' a'); exact (e_r Hu Hb)]).
pose proof (pi_fnat _ _ _ _ (q_l HQ) _ _ _ _ O Y y k k1) as N; pose proof (pi_fnat _ _ _ _ (q_r HQ) _ _ _ _ O' Y y k' k1') as N'.
pose proof (Hg _ _ _ _ _ y k k1 O) as K; pose proof (Hg' _ _ _ _ _ y k' k1' O') as K'; pose proof (T_i a a' (w := u ∘ w0) (w' := u ∘ w0') Hb) as Hb'.
pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y (pi_Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ Hb' k k')) as M.
pose proof (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ (pi_Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ Hb' k k') (H X u _ _ _ _ Hb' k k')) as L.
split; [exact L|split; [exact (e_trans M N' L K')|split; [exact (e_trans (q_sym N) M (e_sym N K) L)|]]].
exact (e_trans (q_sym N) (q_trans M N') (e_sym N K) (e_trans M N' L K')).
Qed.
End Intro.

Section Pi.
Context {Γ : context} {sA : sort} {ca : cfam sA Γ} {A : term} (HA : LRf Γ sA A ca).
Definition bnd {G} {r : env G} (Hr : VE Γ r) D (w : D ⊑ G) b (v : cV (ca G r Hr) D w) : env D := cons (Ex b (ca G r Hr) w v) (rste w r).
Lemma bnd_VE G (r : env G) (Hr : VE Γ r) D (w : D ⊑ G) b v : okE (Ex b (ca G r Hr) w v) -> VE (Γ ,, A @ sA) (bnd Hr D w b v).
Proof. intros He; exact (VE_ext _ _ _ _ _ _ w _ _ b v Hr (HA _ _ Hr) He). Qed.
Lemma bnd_sim G (r : env G) D (w : D ⊑ G) r' (Hr : VE Γ r) (Hr' : VE Γ r') X (u : X ⊑ D) b v b' v' : sim (rste w r) r' ->
  T (rc (u ∘ w) (cc (ca G r Hr))) (rc u (cc (ca D r' Hr'))) b v b' v' -> eqE (Ex b (ca G r Hr) (u ∘ w) v) (Ex b' (ca D r' Hr') u v') /\ sim (bnd Hr X (u ∘ w) b v) (bnd Hr' X u b' v').
Proof.
intros Hs Hb; pose proof (fam_Q _ _ _ _ _ _ _ w _ Hr Hr' HA Hs) as Ha; pose proof (Q_e (cc (ca G r Hr)) (cc (ca D r' Hr')) (w := w) (w' := hid)) as K.
assert (Ha' : Q (rc (u ∘ w) (cc (ca G r Hr))) (rc u (cc (ca D r' Hr')))).
{ refine (Q_i _ _ (Eq_rst _ _ _ _ _ _ _ _ _ u (K _))); exact (q_trans Ha (q_sym (Q_hid _ _ _ (q_r Ha)))). }
assert (He : eqE (Ex b (ca G r Hr) (u ∘ w) v) (Ex b' (ca D r' Hr') u v')) by exact (conj Ha' Hb).
split; [exact He|]; apply sim_cons; [exact He|exact (sim_step _ _ _ u w _ _ (proj1 Hr) Hs)].
Qed.
Section Set_cod.
Context (cb : cfam set (Γ ,, A @ sA)).
(* the codomain is only defined on valid arguments, as they extend a valid environment *)
Definition Pi {G} {r : env G} (Hr : VE Γ r) :=
  cPi G G hid sA (cc (ca G r Hr)) (fun D w b v (k : okE (Ex b (ca G r Hr) w v)) => cc (cb D (bnd Hr D w b v) (bnd_VE _ _ Hr _ w b v k))).
Context {B : term} (HB : LRf (Γ ,, A @ sA) set B cb).
Lemma Pi_ok G (r : env G) (Hr : VE Γ r) : wf (Pi Hr) /\ LR set G r (tProd A sA B) _ (Pi Hr).
Proof.
refine (lrPi_free G r A sA B G hid _ (cc (ca G r Hr)) _ _ (fun D w b v (k : okE (Ex b (ca G r Hr) w v)) => cc (cb D (bnd Hr D w b v) (bnd_VE _ _ Hr _ w b v k))) (proj1 Hr) (fun X u b v => iff_refl _) _ _).
- exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (HA _ _ Hr) (q_sym (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HA _ _ Hr))))).
- intros D w b v k He; exact (HB _ _ (bnd_VE _ _ Hr _ w b v k)).
Qed.
(* the code of the product is natural in the environment; the case of the identity weakening gives independence from the proof *)
Lemma Pi_Q G (r : env G) D (w : D ⊑ G) r' (Hr : VE Γ r) (Hr' : VE Γ r') : sim (rste w r) r' -> Q (rc w (Pi Hr)) (Pi Hr').
Proof.
intros Hs; pose proof (proj1 (Pi_ok _ _ Hr)) as H1; pose proof (proj1 (Pi_ok _ _ Hr')) as H2; pose proof (Q_rst _ _ _ _ _ _ w H1) as H1w.
pose proof (fam_Q _ _ _ _ _ _ _ w _ Hr Hr' HA Hs) as Ha.
refine (pi_Q_intro w sA (cc (ca G r Hr)) (fun D w b v (k : okE (Ex b (ca G r Hr) w v)) => cc (cb D (bnd Hr D w b v) (bnd_VE _ _ Hr _ w b v k)))
  hid (cc (ca D r' Hr')) (fun X w b v (k : okE (Ex b (ca D r' Hr') w v)) => cc (cb X (bnd Hr' X w b v) (bnd_VE _ _ Hr' _ w b v k))) _ _ _ _ _ _).
- exact (q_trans Ha (q_sym (Q_hid _ _ _ (q_r Ha)))).
- exact (pi_K _ _ _ _ H1w).
- exact (pi_K _ _ _ _ H2).
- exact (pi_fnat _ _ _ _ H1w).
- exact (pi_fnat _ _ _ _ H2).
- intros X u b v b' v' Hb k k'; destruct (bnd_sim _ _ _ w _ Hr Hr' _ u _ _ _ _ Hs Hb) as [_ Hse].
  exact (irr_sim _ _ _ _ _ _ _ _ _ Hse (HB _ _ (bnd_VE _ _ Hr _ (u ∘ w) b v k)) (HB _ _ (bnd_VE _ _ Hr' _ u b' v' k'))).
Qed.
End Set_cod.
Lemma bnd_nat G (r : env G) (Hr : VE Γ r) X (u : X ⊑ G) b v Y (y : Y ⊑ X) : okE (Ex b (ca G r Hr) u v) ->
  okE (Ex (Rh y b) (ca G r Hr) (y ∘ u) (rv U_leaf (cc (ca G r Hr)) X u Y y v)) /\
  sim (rste y (bnd Hr X u b v)) (bnd Hr Y (y ∘ u) (Rh y b) (rv U_leaf (cc (ca G r Hr)) X u Y y v)).
Proof.
intros Hb; set (a := cc (ca G r Hr)) in *; pose proof (Q_e a a (proj1 Hb)) as Hq; pose proof (T_e a a (proj2 Hb)) as Hb1.
assert (Hb2 : okE (Ex (Rh y b) (ca G r Hr) (y ∘ u) (rv U_leaf a X u Y y v))).
{ split; [exact (Q_i a a (Eq_rst _ _ _ _ _ _ _ _ _ y Hq))|exact (T_i a a (E_rst _ _ _ _ _ _ _ _ _ y _ _ _ _ Hq Hb1))]. }
split; [exact Hb2|]; intros [|n]; [|exact (rstE_comp _ _ _ y u _ (proj1 Hr n))]; split; [exact (Q_rcc _ _ a _ u _ y (proj1 Hb))|].
apply (eq_ind _ (fun z : cV (ca G r Hr) Y (y ∘ u) => T (rc y (rc u a)) (rc (y ∘ u) a) (Rh y b) (res (rc u a) y v) (Rh y b) z)) with (2 := rv_rc _ _ a _ u _ hid _ y v).
exact (proj2 (EQ_rcc _ _ a _ u _ y b v (proj1 Hb) (proj2 Hb))).
Qed.
Lemma bnd_inst G (r : env G) (Hr : VE Γ r) X (u : X ⊑ G) b v Y (y : Y ⊑ X) v' t : inst (bnd Hr Y (y ∘ u) (Rh y b) v') t = Rh y (inst (bnd Hr X u b v) t).
Proof. rewrite <- inst_rst; unfold inst; apply ext_term; intros [|n]; [reflexivity|]; symmetry; exact (Rh_comp _ _ _ y u _). Qed.
(** *** Under a binder *)
Lemma inst_up G (r : env G) s e B : et e = tRel 0 -> inst (cons e (rste (of_wk (Basics.nxt s G)) r)) B = subst_term (up_term_term (sub r)) B.
Proof. intros H; unfold inst; apply ext_term; intros [|n]; [exact H|exact (Rh_nxt s G _)]. Qed.
Lemma bnd_cv t u : (forall G (r r' : env G), VE (Γ ,, A @ sA) r -> sim r r' -> cv G (inst r t) (inst r' u)) -> forall G (r r' : env G), VE Γ r -> sim r r' ->
  cv (G ,, tNat @ sA) (subst_term (up_term_term (sub r)) t) (subst_term (up_term_term (sub r')) u).
Proof.
intros H G r r' Hr Hs; set (w := of_wk (Basics.nxt sA G)).
pose proof (okE_var G sA G w _ (cc (ca G r Hr)) (Q_rst _ _ _ _ _ _ w (LR_wf _ _ _ _ _ _ (HA _ _ Hr)))) as He.
pose proof (H _ _ (cons (Ex (tRel 0) (ca G r Hr) w _) (rste w r')) (bnd_VE _ _ Hr _ w _ _ He) (sim_cons _ _ _ _ _ He (sim_rst _ _ w _ _ Hs))) as K.
unfold bnd in K; rewrite !inst_up in K by reflexivity; exact K.
Qed.
Lemma sc_lam D s A1 t : sc (D ,, tNat @ s) t -> sc D (tLambda A1 s t). Proof. intros H; exact (conj eq_refl H). Qed.
Lemma lam_SC' t A1 : (forall G (r r' : env G), VE (Γ ,, A @ sA) r -> sim r r' -> cv G (inst r t) (inst r' t)) -> forall G (r : env G), VE Γ r -> SC r (tLambda A1 sA t).
Proof. intros H G r Hr D w r' Hs; apply sc_lam; exact (proj1 (bnd_cv _ _ H _ _ _ (VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) Hs) (sim_r _ _ _ Hs))). Qed.
(** *** Impredicative products *)
Section Prop_cod.
Context (cb : cfam prop (Γ ,, A @ sA)).
Definition PiC {G} {r : env G} (Hr : VE Γ r) := cPP G hid (fun D w b v (k : okE (Ex b (ca G r Hr) w v)) => trv (cc (cb D (bnd Hr D w b v) (bnd_VE _ _ Hr _ w b v k)))).
Lemma PiC_ok {B : term} (HB : LRf (Γ ,, A @ sA) prop B cb) G (r : env G) (Hr : VE Γ r) : wf (PiC Hr) /\ LR prop G r (tProd A sA B) _ (PiC Hr).
Proof.
refine (lrPiP_free G r A sA B G hid _ (cc (ca G r Hr)) _ (fun D w b v (k : okE (Ex b (ca G r Hr) w v)) => trv (cc (cb D (bnd Hr D w b v) (bnd_VE _ _ Hr _ w b v k)))) (proj1 Hr) (fun X u b v => iff_refl _) _ _).
- exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) (HA _ _ Hr) (q_sym (Q_hid _ _ _ (LR_wf _ _ _ _ _ _ (HA _ _ Hr))))).
- intros D w b v k He; pose proof (HB _ _ (bnd_VE _ _ Hr _ w b v k)) as K.
  exact (LR_Q _ _ _ _ _ _ _ _ (proj1 (bnd_VE _ _ Hr _ w b v k)) K (proj2 (Q_trv _ (LR_wf _ _ _ _ _ _ K)))).
Qed.
Lemma PiC_holds G (r : env G) (Hr : VE Γ r) : holds (PiC Hr) <-> forall D (w : D ⊑ G) b v k, holds (cc (cb D (bnd Hr D w b v) (bnd_VE _ _ Hr _ w b v k))).
Proof. split; exact (fun H => H). Qed.
End Prop_cod.
End Pi.
Arguments bnd {Γ sA} ca {G r} Hr D w b v. Arguments bnd_VE {Γ sA ca A} HA {G r} Hr {D} w {b v} k. Arguments Pi {Γ sA ca A} HA cb {G r} Hr. Arguments PiC {Γ sA ca A} HA cb {G r} Hr.

(** ** Abstraction *)
Section Lam.
Context {Γ : context} {sA : sort} {ca : cfam sA Γ} {A : term} (HA : LRf Γ sA A ca) (mt : tfam set (Γ ,, A @ sA)) {B : term}.
Notation cb := (fun G r H => mkCd (pc0 (mt G r H))).
Context (HB : LRf (Γ ,, A @ sA) set B cb).
Definition lamv {G} {r : env G} (Hr : VE Γ r) := fun D (w : D ⊑ G) b (v : cV (ca G r Hr) D w) (k : okE (Ex b (ca G r Hr) w v)) => pv0 (mt D (bnd ca Hr D w b v) (bnd_VE HA Hr w k)).
Notation fc Hr := (fun D w b v k => cc (cb D (bnd ca Hr D w b v) (bnd_VE HA Hr w k))).
Definition ok2 t u := forall G (r : env G) (H : VE (Γ ,, A @ sA) r), V2 r t u (pc0 (mt G r H)) (pv0 (mt G r H)).
Lemma ok2_cv t u : ok2 t u -> forall G (r r' : env G), VE (Γ ,, A @ sA) r -> sim r r' -> cv G (inst r t) (inst r' u).
Proof. intros H G r r' Hr; exact (V2_cv _ _ _ _ _ _ _ _ (proj1 Hr) (LR_wf _ _ _ _ _ _ (HB _ _ Hr)) (H _ _ Hr)). Qed.
Lemma lam_SC t A1 : ok2 t t -> forall G (r : env G), VE Γ r -> SC r (tLambda A1 sA t).
Proof. intros H; exact (lam_SC' HA t A1 (ok2_cv _ _ H)). Qed.
Lemma beta_sc t A1 G (r : env G) D (w : D ⊑ G) V (c : bcode sA D V) b v : ok2 t t -> VE Γ r -> okE (Ent b c v) -> sc D (tApp (Rh w (inst r (tLambda A1 sA t))) b sA).
Proof. intros H Hr [K1 K2]; apply Basics.sc_app; [exact (sc_Rh _ _ w _ (SC_i _ _ _ (proj1 Hr) (lam_SC t A1 H _ _ Hr)))|intros e; exact (proj1 (sc_code _ _ _ _ _ _ _ e K1 K2))]. Qed.
Lemma lam_gnat t G (r : env G) (Hr : VE Γ r) D (w : D ⊑ G) A1 : ok2 t t ->
  gnat w sA (cc (ca G r Hr)) (fc Hr) (Rh w (inst r (tLambda A1 sA t))) (fun X u => lamv Hr X (u ∘ w)).
Proof.
intros Ht X u b v Y y k k1 Hb; pose (V1 := bnd_VE HA Hr (u ∘ w) k).
destruct (bnd_nat _ r Hr _ (u ∘ w) b v _ y Hb) as [Hb2 Hs]; pose (V3 := bnd_VE HA Hr (y ∘ u ∘ w) k1).
pose proof (HB _ _ V1) as L1; pose proof (irr_sim _ _ _ _ _ _ _ _ _ Hs (LR_rst _ _ _ _ _ _ _ y (proj1 V1) L1) (HB _ _ V3)) as HQ.
pose proof (Vd_rel _ _ _ _ _ _ _ _ _ _ Hs HQ (Vd_rst _ _ _ _ _ _ _ y (proj1 V1) (LR_wf _ _ _ _ _ _ L1) (proj1 (Ht _ _ V1))) (proj1 (Ht _ _ V3))) as K.
rewrite inst_rst, (bnd_inst _ _ Hr _ (u ∘ w) b v _ y) in K; rewrite Rh_comp.
pose proof (Rh_red _ _ y _ _ (beta_inst _ r _ (u ∘ w) A1 sA t (Ex b (ca G r Hr) (u ∘ w) v))) as R.
pose proof (sc_Rh _ _ y _ (beta_sc t A1 _ r _ (u ∘ w) _ _ b v Ht Hr Hb)) as Z.
refine (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (Q_l_iff _ _ (cc (cb X (bnd ca Hr X (u ∘ w) b v) V1)) _ _ _ y) HQ) (fun _ => conj Z Z) R R _).
exact (proj1 (T_l_iff _ _ (cc (cb X (bnd ca Hr X (u ∘ w) b v) V1)) _ _ _ y _ _ _ _) K).
Qed.
Lemma lam_T t u A1 A2 G (r : env G) D (w : D ⊑ G) r' (Hr : VE Γ r) (Hr' : VE Γ r') : ok2 t u -> ok2 t t -> ok2 u u -> sim (rste w r) r' ->
  T (rc w (Pi HA cb Hr)) (Pi HA cb Hr') (Rh w (inst r (tLambda A1 sA t))) (res (Pi HA cb Hr) w (lamv Hr)) (inst r' (tLambda A2 sA u)) (lamv Hr').
Proof.
intros H Ht Hu Hs.
pose proof (lam_gnat u _ r' Hr' _ hid A2 Hu) as N2; rewrite Rh_id in N2.
refine (pi_T_nat w sA (cc (ca G r Hr)) (fc Hr) hid (cc (ca D r' Hr')) (fc Hr') _ (fun X u => lamv Hr X (u ∘ w)) _ _ (Pi_Q HA _ HB _ _ _ w _ Hr Hr' Hs) (lam_gnat t _ r Hr _ w A1 Ht) N2 _).
intros X x b v b' v' Hb k k'; destruct (bnd_sim HA _ _ _ w _ Hr Hr' _ x _ _ _ _ Hs Hb) as [He Hse].
pose (V1 := bnd_VE HA Hr (x ∘ w) k); pose (V3 := bnd_VE HA Hr' x k').
pose proof (irr_sim _ _ _ _ _ _ _ _ _ Hse (HB _ _ V1) (HB _ _ V3)) as HQ; destruct (H _ _ V1) as (_&K2&K3).
pose proof (e_trans (q_l HQ) HQ K3 (Vd_rel _ _ _ _ _ _ _ _ _ _ Hse HQ K2 (proj1 (Hu _ _ V3)))) as K.
rewrite Rh_comp; exact (E_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ (fun _ => conj (beta_sc t A1 _ r _ (x ∘ w) _ _ b v Ht Hr (eqE_l _ _ _ He)) (beta_sc u A2 _ r' _ x _ _ b' v' Hu Hr' (eqE_r _ _ _ He))) (beta_inst _ r _ (x ∘ w) A1 sA t (Ex b (ca G r Hr) (x ∘ w) v)) (beta_inst _ r' _ x A2 sA u (Ex b' (ca D r' Hr') x v')) K).
Qed.
Lemma lam_Vd t A1 G (r : env G) (Hr : VE Γ r) : ok2 t t -> Vd r (tLambda A1 sA t) (Pi HA cb Hr) (lamv Hr).
Proof.
intros Ht; pose (Hh := VE_rst _ _ _ _ hid Hr); pose proof (sim_rst _ _ hid _ _ (proj1 Hr)) as Sh; split.
- refine (vlA G r _ G hid sA _ (cc (ca G r Hr)) _ _ (fc Hr) (lamv Hr) _); intros D w b v k Hb; pose (V1 := bnd_VE HA Hr w k).
  refine (VAL_red_gen _ _ _ _ _ _ _ (proj1 (proj1 (Ht _ _ V1))) (proj1 V1) _ _ None id (proj1 V1) (fun _ => SC_app _ _ _ _ _ (SC_ren _ _ w shift r _ _ (proj1 Hr) (REN_shift _ _ w (Ex b (ca G r Hr) w v) _ (proj1 Hr)) (lam_SC t A1 Ht _ _ Hr)) (fun e => SC_rel _ (bnd ca Hr D w b v) 0 e)) _ (sim_REN _ _ _ (proj1 V1) (proj1 V1))).
  rewrite rinstId'_term.
  assert (e : (ren_term (upRen_term_term shift) t)[(tRel 0)..] = t) by (rewrite renSubst_term; rewrite <- (instId'_term t) at 2; apply ext_term; now intros [|n]).
  refine (eq_ind _ (fun z => red _ _ None z) (rBeta _ _ sA _ (tRel 0)) _ e).
- split; [pose proof (lam_T t t A1 A1 _ r _ hid (rste hid r) Hr Hh Ht Ht Ht Sh) as K; rewrite Rh_id in K|].
  + exact (e_l (Pi_Q HA _ HB _ _ _ hid _ Hr Hh Sh) K).
  + intros D w r' Hs; pose (Hr' := VE_sim _ _ _ _ (VE_rst _ _ _ _ w Hr) Hs).
    exact (mix2 (Pi_Q HA _ HB _ _ _ w _ Hr Hr' Hs) (lam_T t t A1 A1 _ r _ w r' Hr Hr' Ht Ht Ht Hs)).
Qed.
Lemma lam_V2 t u A1 A2 G (r : env G) (Hr : VE Γ r) : ok2 t u -> V2 r (tLambda A1 sA t) (tLambda A2 sA u) (Pi HA cb Hr) (lamv Hr).
Proof.
intros H; assert (Ht : ok2 t t) by (intros X x Hx; exact (V2_l _ _ _ _ _ _ _ (H _ _ Hx))).
assert (Hu : ok2 u u) by (intros X x Hx; pose proof (LR_wf _ _ _ _ _ _ (HB _ _ Hx)) as Hc; exact (V2_l _ _ _ _ _ _ _ (V2_sym _ _ _ _ _ _ _ Hc (H _ _ Hx)))).
split; [now apply lam_Vd|split; [now apply lam_Vd|]].
pose (Hh := VE_rst _ _ _ _ hid Hr); pose proof (sim_rst _ _ hid _ _ (proj1 Hr)) as Sh.
pose proof (lam_T t u A1 A2 _ r _ hid (rste hid r) Hr Hh H Ht Hu Sh) as K; rewrite inst_rst, !Rh_id in K.
exact (mix2 (Pi_Q HA _ HB _ _ _ hid _ Hr Hh Sh) K).
Qed.
End Lam.
