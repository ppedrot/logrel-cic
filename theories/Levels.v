(* The two levels of codes: small ones, for the elements of U, and large ones. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Basics.
From ImpredToy Require Export Values Codes Escape.
Import Basics (cv, cv_sym, cv_trans, cv_l, cv_r, cv_ren, sc, bot, bot_dec).
Set Universe Polymorphism.
Set Primitive Projections.

(* the leaves are monomorphic: comparing two instances of them would compare the proofs of all the laws *)
Monomorphic Definition no_leaf : leaf.
Proof.
refine {| lf := Empty_set; LV := fun _ => unit; Ld := fun _ => tt; Lr := fun _ _ _ v => v; LE := fun D t _ t' _ => cv D t t' |}; try reflexivity.
- intros D t _ t' _; apply cv_sym.
- intros D t _ t' _ t'' _; apply cv_trans.
- intros D X u t _ t' _; apply cv_Rh.
- auto.
- intros D; apply Basics.N0_esc.
- intros D t [] t' [] _ H; exact (cv_r _ _ H).
- auto.
- intros D t t1 _ t' t1' _; apply Basics.cv_exp.
- auto.
Defined.
Notation scode := (code no_leaf).
(* restriction of a small code *)
Definition rc {L s D G} (u : D ⊑ G) {V} (c : code L s G V) : code L s D (fun X y => V X (y ∘ u)) := match c in code _ s G V return forall u : D ⊑ G, code L s D (fun X y => V X (y ∘ u)) with
| cE _ _ => fun _ => cE L D | cS _ _ P => fun u => cS L D (rst u P) | cN _ _ => fun _ => cN L D | cT _ _ => fun _ => cT L D | cL _ _ l => fun _ => cL L D l
| cP _ _ G0 w0 so Va a K Vf f => fun u => cP L D G0 (u ∘ w0) so Va a K Vf f
| cG _ _ G0 w0 Va a K Vf f => fun u => cG L D G0 (u ∘ w0) Va a K Vf f end u.
Lemma Eq_rc L s G V (c : code L s G V) s' G' V' (c' : code L s' G' V') D (w : D ⊑ G) X (y : X ⊑ D) X' (z : X ⊑ X') (z' : X' ⊑ G') : 
  c ≈[y ∘ w, z ∘ z'] c' -> rc w c ≈[y, z] rc z' c'.
Proof. destruct c, c'; intros H; exact H. Qed.
Lemma Eq_rcr L s G V (c : code L s G V) s' G' V' (c' : code L s' G' V') X (y : X ⊑ G) X' (z : X ⊑ X') (z' : X' ⊑ G') : 
  c ≈[y, z ∘ z'] c' -> c ≈[y, z] rc z' c'.
Proof. destruct c, c'; intros H; exact H. Qed.
Lemma Eq_rcl L s G V (c : code L s G V) s' G' V' (c' : code L s' G' V') D (w : D ⊑ G) X (y : X ⊑ D) (z : X ⊑ G') : 
  c ≈[y ∘ w, z] c' -> rc w c ≈[y, z] c'.
Proof. destruct c, c'; intros H; exact H. Qed.

(** * The types encoded by a small code *)
(* In open worlds, the value of an element of U must be determined by its normal form: so the relation at U ties
   types to their codes. *)
Definition sbs {X D} (u : X ⊑ D) B b := (ren_term (upRen_term_term (wk_to_ren (wk (act u X wk_id)))) B)[b..].
Lemma sbs_comp Y X D (y : Y ⊑ X) (u : X ⊑ D) B b : sbs y (ren_term (upRen_term_term (wk_to_ren (wk (act u X wk_id)))) B) b = sbs (y ∘ u) B b.
Proof.
unfold sbs; f_equal; rewrite renRen_term; apply extRen_term; intros [|n]; [reflexivity|]; cbn; unfold core.funcomp; cbn; f_equal.
pose proof (Rh_comp _ _ _ y u (tRel n)) as e; unfold Rh, Basics.R in e; cbn in e; injection e; auto.
Qed.
Lemma sbs_hid D B b : sbs (@hid D) B b = B[b..].
Proof.
unfold sbs; rewrite renSubst_term; apply ext_term; intros [|n]; [reflexivity|]; cbn; f_equal; exact (wk_to_ren_id _ n).
Qed.
Fixpoint Ty {s G V} (c : scode s G V) : forall D (w : D ⊑ G), term -> Prop := match c in code _ s G V return forall D (w : D ⊑ G), term -> Prop with
| cE _ G => fun D w t => cv D t t /\ (Basics.N0r D t t \/ inhabited ([t ⤳* tEmpty set]))
| cS _ G P => fun D w t => cv D t t
| cN _ G => fun D w t => cv D t t /\ inhabited ([t ⤳* tNat])
| cT _ G => fun D w t => cv D t t /\ inhabited ([t ⤳* tSort prop])
| cL _ G l => fun _ _ _ => False
| cP _ G G0 w0 so Va a K Vf f => fun D w t => cv D t t /\ exists F B, inhabited ([t ⤳* tProd F so B]) /\ Ty a D (w ∘ w0) F /\
    forall X (u : X ⊑ D) b v (k : K X (u ∘ w ∘ w0) b v), Ty (f X (u ∘ w ∘ w0) b v k) X hid (sbs u B b)
| cG _ G G0 w0 Va a K Vf f => fun D w t => cv D t t /\ exists F B, inhabited ([t ⤳* tSig F B]) /\ Ty a D (w ∘ w0) F /\
    forall X (u : X ⊑ D) b v (k : K X (u ∘ w ∘ w0) b v), Ty (f X (u ∘ w ∘ w0) b v k) X hid (sbs u B b) end.
Lemma Ty_cv {s G V} (c : scode s G V) D (w : D ⊑ G) t : Ty c D w t -> cv D t t.
Proof. destruct c; try (intros [H _]; exact H); [intros H; exact H|intros []]. Qed.
Lemma Ty_rst {s G V} (c : scode s G V) D (w : D ⊑ G) t X (u : X ⊑ D) : Ty c D w t -> Ty c X (u ∘ w) (Rh u t).
Proof.
revert D w t X u; induction c as [G|G P|G|G|G l|G G0 w0 so Va a IHa K Vf f _|G G0 w0 Va a IHa K Vf f _]; intros D w t X u.
- intros [H [K|[K]]]; (split; [now apply cv_Rh|]); [left; now apply Basics.N0_ren|right; constructor; exact (Rh_red _ _ u _ _ K)].
- apply cv_Rh.
- intros [H [K]]; split; [now apply cv_Rh|constructor; exact (Rh_red _ _ u _ _ K)].
- intros [H [K]]; split; [now apply cv_Rh|constructor; exact (Rh_red _ _ u _ _ K)].
- intros [].
- intros (H&F&B&[R]&HF&HB); split; [now apply cv_Rh|eexists _, _; split; [constructor; exact (Rh_red _ _ u _ _ R)|split; [exact (IHa _ _ _ _ u HF)|]]].
  intros Y y b v k; rewrite sbs_comp; exact (HB Y (y ∘ u) b v k).
- intros (H&F&B&[R]&HF&HB); split; [now apply cv_Rh|eexists _, _; split; [constructor; exact (Rh_red _ _ u _ _ R)|split; [exact (IHa _ _ _ _ u HF)|]]].
  intros Y y b v k; rewrite sbs_comp; exact (HB Y (y ∘ u) b v k).
Qed.
Lemma Ty_exp {s G V} (c : scode s G V) D (w : D ⊑ G) t t1 : sc D t -> [t ⤳* t1] -> Ty c D w t1 -> Ty c D w t.
Proof.
intros S R H; pose proof (Basics.cv_exp _ _ _ _ S S R R (Ty_cv _ _ _ _ H)) as H0; destruct c.
- split; [exact H0|]; destruct H as [_ [K|[K]]]; [left; exact (Basics.N0_exp _ _ _ _ _ S S R R K)|right; constructor; now etransitivity].
- exact H0.
- destruct H as [_ [K]]; split; [exact H0|constructor; now etransitivity].
- destruct H as [_ [K]]; split; [exact H0|constructor; now etransitivity].
- destruct H.
- destruct H as (_&F&B&[R1]&M); split; [exact H0|exists F, B; split; [constructor; now etransitivity|exact M]].
- destruct H as (_&F&B&[R1]&M); split; [exact H0|exists F, B; split; [constructor; now etransitivity|exact M]].
Qed.
(* transport along the equivalence of codes *)
Lemma Ty_eq {s G V} (c : scode s G V) : forall s' G' V' (c' : scode s' G' V') D (w : D ⊑ G) (w' : D ⊑ G') t, c ≈[w, w'] c' -> Ty c D w t -> Ty c' D w' t.
Proof.
induction c as [G|G P|G|G|G l|G G0 w0 so Va a IHa K Vf f IHf|G G0 w0 Va a IHa K Vf f IHf]; intros s' G' V' c' D w w' t He H;
  destruct c' as [G'|G' P'|G'|G'|G' l'|G' G0' w0' so' Va' a' K' Vf' f'|G' G0' w0' Va' a' K' Vf' f']; try contradiction; try exact H;
  destruct He as (e&Ha&S&Hf); destruct H as (H0&F&B&R&HF&HB); try subst so'; (split; [exact H0|exists F, B; split; [exact R|split; [exact (IHa _ _ _ _ _ _ _ _ Ha HF)|]]]);
  intros X u b' v' k'; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u Ha) as Ha'; destruct (proj1 (proj2 S X u b' v') k') as (b&v&Hb);
  destruct (e_from Ha' (e_r Ha' Hb)) as [x M]; destruct (Ks_get Ha S X u _ _ _ _ M X hid) as (k&ky&_&k1y);
  exact (IHf _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (Hf X u _ _ _ _ M X hid k ky k' k1y)) (HB X u b' x k)).
Qed.
(* in open worlds, the code is determined by the normal form *)
Definition heads {s G V} (c : scode s G V) n := match c with cE _ _ => n = 0 \/ n = 4 | cN _ _ => n = 2 | cT _ _ => n = 3 | cP _ _ _ _ _ _ _ _ _ _ => n = 1 | cG _ _ _ _ _ _ _ _ _ => n = 5 | _ => False end.
Lemma Ty_tag {G V} (c : scode set G V) D (w : D ⊑ G) t : Ty c D w t -> exists a n, inhabited ([t ⤳* a]) /\ Basics.tagw a n /\ heads c n.
Proof.
assert (A : forall s (c : scode s G V), s = set -> Ty c D w t -> exists a n, inhabited ([t ⤳* a]) /\ Basics.tagw a n /\ heads c n); [|exact (A _ c eq_refl)]; clear c.
intros s c es; destruct c; [| | | | | |]; try discriminate es; cbn.
- intros [_ [[n _ _ _ H _ W _]|H]]; [exists n, 0; split; [now constructor|split; [now constructor|now left]]|exists (tEmpty set), 4; split; [exact H|split; [exact (Basics.tgC (tEmpty set) ltac:(discriminate))|now right]]].
- intros [_ H]; exists tNat, 2; split; [exact H|split; [exact (Basics.tgC tNat ltac:(discriminate))|reflexivity]].
- intros [_ H]; exists (tSort prop), 3; split; [exact H|split; [exact (Basics.tgC (tSort prop) ltac:(discriminate))|reflexivity]].
- intros [].
- intros (_&F&B&H&_); exists (tProd F so B), 1; split; [exact H|split; [exact (Basics.tgC (tProd F so B) ltac:(discriminate))|reflexivity]].
- intros (_&F&B&H&_); exists (tSig F B), 5; split; [exact H|split; [exact (Basics.tgC (tSig F B) ltac:(discriminate))|reflexivity]].
Qed.
Lemma sbs_sc D X (u : X ⊑ D) s B : rscoped (List.cons s (ctx_sorts D)) B -> rscoped (List.cons s (ctx_sorts X)) (ren_term (upRen_term_term (wk_to_ren (wk (act u X wk_id)))) B).
Proof. apply rscoped_ren; intros [|n] H; [exact H|]; exact (ctx_sorts_wk (act u X wk_id) n set H). Qed.
Lemma sbs_cv D X (u : X ⊑ D) s B B' b b' : rscoped (List.cons s (ctx_sorts D)) B -> rscoped (List.cons s (ctx_sorts D)) B' -> inhabited (eqNf B B') -> (s = set -> cv X b b') ->
  cv X (sbs u B b) (sbs u B b) -> cv X (sbs u B' b') (sbs u B' b') -> cv X (sbs u B b) (sbs u B' b').
Proof.
intros S1 S2 [N] Hb; apply (Basics.cv_subst2 s); [now apply sbs_sc|now apply sbs_sc| |exact Hb].
constructor; destruct N as [B0 B0' [N1 D1] [N2 D2] e]; pose proof (upRen_term_term_inj _ (wk_inj (act u X wk_id))) as I.
eexists; [split; [apply gcredalg_wk; [exact I|exact N1]|now apply dnf_ren]|split; [apply gcredalg_wk; [exact I|exact N2]|now apply dnf_ren]|now apply eqnf_ren].
Qed.
Theorem Ty_cpl {s G V} (c : scode s G V) : forall G' V' (c' : scode s G' V') D (w : D ⊑ G) (w' : D ⊑ G') t t', bot D -> c ≈[w, w] c -> c' ≈[w', w'] c' ->
  Ty c D w t -> Ty c' D w' t' -> cv D t t' -> c ≈[w, w'] c'.
Proof.
assert (Q : forall s G V (c : scode s G V) s' G' V' (c' : scode s' G' V') D (w : D ⊑ G) (w' : D ⊑ G') t t', bot D -> s = s' -> c ≈[w, w] c -> c' ≈[w', w'] c' ->
  Ty c D w t -> Ty c' D w' t' -> cv D t t' -> c ≈[w, w'] c'); [|intros G' V' c' D w w' t t' B; exact (Q _ _ _ c _ _ _ c' D w w' t t' B eq_refl)].
clear s G V c; intros s G V c.
induction c as [G|G P|G|G|G l|G G0 w0 so Va a IHa K Vf f IHf|G G0 w0 Va a IHa K Vf f IHf]; intros s' G' V' c' D w w' t t' B es He He' H H' Hc.
all: assert (A : s' = set -> forall a n, inhabited ([t ⤳* a]) -> Basics.tagw a n -> exists c'' : scode s' G' V', c'' = c' /\ heads c'' n)
  by (intros -> a0 n [R] T; destruct (Ty_tag c' D w' t' H') as (a1&n1&[R1]&T1&h); exists c'; split; [reflexivity|]; now rewrite (Basics.cv_tag _ _ _ _ _ _ Hc R R1 T T1)).
- destruct H as [_ H]; assert (T : exists a n, inhabited ([t ⤳* a]) /\ Basics.tagw a n /\ (n = 0 \/ n = 4)).
  { destruct H as [[n _ _ _ H _ W _]|H]; [exists n, 0; split; [now constructor|split; [now constructor|now left]]|exists (tEmpty set), 4; split; [exact H|split; [exact (Basics.tgC (tEmpty set) ltac:(discriminate))|now right]]]. }
  destruct T as (a&n&R&T&h); destruct (A (eq_sym es) a n R T) as (c''&<-&h'); destruct c''; try discriminate es; try exact I; cbn in h'; try contradiction; destruct h; subst; discriminate.
- destruct c'; try discriminate es; destruct He as (T&_), He' as (T'&_); exact (conj T (conj T' (eqp_bot _ _ _ B T T'))).
- destruct H as [_ H]; destruct (A (eq_sym es) tNat 2 H (Basics.tgC tNat ltac:(discriminate))) as (c''&<-&h'); destruct c''; try discriminate es; try exact I; cbn in h'; try contradiction; try discriminate; destruct h'; discriminate.
- destruct H as [_ H]; destruct (A (eq_sym es) (tSort prop) 3 H (Basics.tgC (tSort prop) ltac:(discriminate))) as (c''&<-&h'); destruct c''; try discriminate es; try exact I; cbn in h'; try contradiction; try discriminate; destruct h'; discriminate.
- destruct H.
- destruct H as (_&F&C&R&HF&HC); assert (h' : exists c'' : scode s' G' V', c'' = c' /\ heads c'' 1) by exact (A (eq_sym es) (tProd F so C) 1 R (Basics.tgC (tProd F so C) ltac:(discriminate))).
  destruct h' as (c''&<-&h'); destruct c'' as [G'|G' P'|G'|G'|G' l'|G' G0' w0' so' Va' a' K' Vf' f'|G' G0' w0' Va' a' K' Vf' f']; try discriminate es; cbn in h'; try contradiction; try discriminate; try (destruct h'; discriminate).
  destruct H' as (_&F'&C'&R'&HF'&HC'); destruct R as [R], R' as [R']; destruct (Basics.cv_prod_inv _ _ _ _ _ _ (Basics.cv_red _ _ _ _ R R' Hc)) as (e&NF&S1&S2&NC); subst so'.
  destruct He as (_&Ha&S&Hf), He' as (_&Ha'&S'&Hf'); pose proof (IHa _ _ _ a' _ _ _ _ _ B eq_refl Ha Ha' HF HF' NF) as Q.
  split; [reflexivity|split; [exact Q|split]].
  { exact (Ks_of _ _ a (laws _ a) Ha Q (Kl _ _ a K (laws _ a) Ha S) (Kl _ _ a' K' (laws _ a') Ha' S')). }
  intros X u b v b' v' Hb Y y k k1 k' k1'; cbv zeta; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u Q) as Qu; pose proof (act_ne _ _ u B) as BX.
  assert (M : f X (u ∘ w ∘ w0) b v k ≈[hid, hid] f' X (u ∘ w' ∘ w0') b' v' k').
  { apply (IHf _ _ _ _ _ _ _ _ _ _ _ _ (sbs u C b) (sbs u C' b') BX eq_refl).
    - destruct (Ks_get Ha S X u _ _ _ _ (e_l Qu Hb) X hid) as (_&kh&_&_); exact (proj1 (Hf X u _ _ _ _ (e_l Qu Hb) X hid k kh k kh)).
    - destruct (Ks_get Ha' S' X u _ _ _ _ (e_r Qu Hb) X hid) as (_&kh&_&_); exact (proj1 (Hf' X u _ _ _ _ (e_r Qu Hb) X hid k' kh k' kh)).
    - exact (HC X u b v k).
    - exact (HC' X u b' v' k').
    - exact (sbs_cv _ _ u so _ _ _ _ S1 S2 NC (fun e => escape' _ _ _ Qu e Hb) (Ty_cv _ _ _ _ (HC X u b v k)) (Ty_cv _ _ _ _ (HC' X u b' v' k'))). }
  pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y M) as M'; change (y ∘ hid) with y in M'.
  destruct (Hf X u _ _ _ _ (e_l Qu Hb) Y y k k1 k k1) as (_&_&N&_), (Hf' X u _ _ _ _ (e_r Qu Hb) Y y k' k1' k' k1') as (_&N'&_&_); cbv zeta in *.
  split; [exact M'|split; [exact (q_trans M' N')|split; [exact (q_trans N M')|exact (q_trans N (q_trans M' N'))]]].
- destruct H as (_&F&C&R&HF&HC); assert (h' : exists c'' : scode s' G' V', c'' = c' /\ heads c'' 5) by exact (A (eq_sym es) (tSig F C) 5 R (Basics.tgC (tSig F C) ltac:(discriminate))).
  destruct h' as (c''&<-&h'); destruct c'' as [G'|G' P'|G'|G'|G' l'|G' G0' w0' so' Va' a' K' Vf' f'|G' G0' w0' Va' a' K' Vf' f']; try discriminate es; cbn in h'; try contradiction; try discriminate; try (destruct h'; discriminate).
  destruct H' as (_&F'&C'&R'&HF'&HC'); destruct R as [R], R' as [R']; destruct (Basics.cv_sig_inv _ _ _ _ (Basics.cv_red _ _ _ _ R R' Hc)) as (NF&S1&S2&NC).
  destruct He as (_&Ha&S&Hf), He' as (_&Ha'&S'&Hf'); pose proof (IHa _ _ _ a' _ _ _ _ _ B eq_refl Ha Ha' HF HF' NF) as Q.
  split; [reflexivity|split; [exact Q|split]].
  { exact (Ks_of _ _ a (laws _ a) Ha Q (Kl _ _ a K (laws _ a) Ha S) (Kl _ _ a' K' (laws _ a') Ha' S')). }
  intros X u b v b' v' Hb Y y k k1 k' k1'; cbv zeta; pose proof (Eq_rst _ _ _ _ _ _ _ _ _ u Q) as Qu; pose proof (act_ne _ _ u B) as BX.
  assert (M : f X (u ∘ w ∘ w0) b v k ≈[hid, hid] f' X (u ∘ w' ∘ w0') b' v' k').
  { apply (IHf _ _ _ _ _ _ _ _ _ _ _ _ (sbs u C b) (sbs u C' b') BX eq_refl).
    - destruct (Ks_get Ha S X u _ _ _ _ (e_l Qu Hb) X hid) as (_&kh&_&_); exact (proj1 (Hf X u _ _ _ _ (e_l Qu Hb) X hid k kh k kh)).
    - destruct (Ks_get Ha' S' X u _ _ _ _ (e_r Qu Hb) X hid) as (_&kh&_&_); exact (proj1 (Hf' X u _ _ _ _ (e_r Qu Hb) X hid k' kh k' kh)).
    - exact (HC X u b v k).
    - exact (HC' X u b' v' k').
    - exact (sbs_cv _ _ u set _ _ _ _ S1 S2 NC (fun e => escape' _ _ _ Qu e Hb) (Ty_cv _ _ _ _ (HC X u b v k)) (Ty_cv _ _ _ _ (HC' X u b' v' k'))). }
  pose proof (Eq_rst _ _ _ _ _ _ _ _ _ y M) as M'; change (y ∘ hid) with y in M'.
  destruct (Hf X u _ _ _ _ (e_l Qu Hb) Y y k k1 k k1) as (_&_&N&_), (Hf' X u _ _ _ _ (e_r Qu Hb) Y y k' k1' k' k1') as (_&N'&_&_); cbv zeta in *.
  split; [exact M'|split; [exact (q_trans M' N')|split; [exact (q_trans N M')|exact (q_trans N (q_trans M' N'))]]].
Qed.

(** * The universe *)
(* the values of U: small codes *)
Monomorphic Record Uval (D : context) := mkU { Uv : forall X, X ⊑ D -> Type; Uc : scode set D Uv }.
Arguments mkU {D Uv}. Arguments Uv {D}. Arguments Uc {D}.
Lemma Ty_rc {s G V} (c : scode s G V) D (w : D ⊑ G) X (u : X ⊑ D) t : Ty (rc w c) X u t <-> Ty c X (u ∘ w) t.
Proof. destruct c; reflexivity. Qed.
Lemma rc_id s G V (c : scode s G V) : rc hid c = c. Proof. destruct c; reflexivity. Qed.
Lemma rc_comp s G V (c : scode s G V) D X (u : D ⊑ G) (y : X ⊑ D) : rc y (rc u c) = rc (y ∘ u) c. Proof. destruct c; reflexivity. Qed.
Monomorphic Definition U_leaf : leaf.
Proof.
refine {| lf := unit; LV := Uval; Ld := fun D => mkU (cE no_leaf D);
  Lr := fun D X u v => mkU (rc u (Uc v));
  LE := fun D t S t' S' => cv D t t' /\ (Uc S ≈[hid, hid] Uc S') /\ Ty (Uc S) D hid t /\ Ty (Uc S') D hid t' |}.
- intros D [V c]; exact (f_equal (fun z => @mkU D V z) (rc_id _ _ _ c)).
- intros D X Y u y [V c]; exact (f_equal (fun z => @mkU Y (fun Z z0 => V Z (z0 ∘ (y ∘ u))) z) (rc_comp _ _ _ c _ _ u y)).
- intros D t S t' S' (H&K&T&T'); split; [now apply cv_sym|split; [exact (q_sym K)|auto]].
- intros D t S t' S' t'' S'' (H&K&T&_) (H'&K'&_&T'); split; [exact (cv_trans _ _ _ H H')|split; [exact (q_trans K K')|auto]].
- intros D X u t [V c] t' [V' c'] (H&K&T&T'); split; [now apply cv_Rh|]; cbn in *; split; [|exact (conj (proj2 (Ty_rc c X u X hid _) (Ty_rst c D hid t X u T)) (proj2 (Ty_rc c' X u X hid _) (Ty_rst c' D hid t' X u T')))].
  apply (Eq_rc _ _ _ _ _ _ _ _ _ _ u _ hid _ hid u); exact (Eq_rst _ _ _ _ _ _ _ _ _ u K).
- reflexivity.
- intros D t S t' S' H; exact (proj1 H).
- intros D t t' H; split; [now apply Basics.N0_esc|split; [exact I|]].
  pose proof (Basics.N0_trans _ _ _ _ H (Basics.N0_sym _ _ _ H)) as H1; pose proof (Basics.N0_trans _ _ _ _ (Basics.N0_sym _ _ _ H) H) as H2.
  split; (split; [now apply Basics.N0_esc|now left]).
- intros D t S t' S2 (_&K&_) (H&_&_&T'); exact (conj (cv_r _ _ H) (conj K (conj T' (Ty_eq _ _ _ _ _ _ _ _ _ K T')))).
- intros D t S t' S' (H&K&T&T'); exact (conj H (conj (q_l K) (conj T (Ty_eq _ _ _ _ _ _ _ _ _ (q_sym K) T')))).
- intros D t t1 S t' t1' S' Hs Hs' Hr Hr' (H&K&T&T'); exact (conj (Basics.cv_exp _ _ _ _ Hs Hs' Hr Hr' H) (conj K (conj (Ty_exp _ _ _ _ _ Hs Hr T) (Ty_exp _ _ _ _ _ Hs' Hr' T')))).
- intros D t S t' S' B (_&K&T&_) (_&K'&T'&_) H; exact (conj H (conj (Ty_cpl _ _ _ _ _ _ _ _ _ B K K' T T' H) (conj T T'))).
Defined.
Notation bcode := (code U_leaf).

(* decoding: a small code is a code, with the same values *)
Fixpoint El {s G V} (c : scode s G V) : bcode s G V := match c with
| cE _ G => cE _ G | cS _ G P => cS _ G P | cN _ G => cN _ G | cT _ G => cT _ G | cL _ G l => match l with end
| cP _ G G0 w0 so Va a K Vf f => cP _ G G0 w0 so Va (El a) K Vf (fun D w b v k => El (f D w b v k))
| cG _ G G0 w0 Va a K Vf f => cG _ G G0 w0 Va (El a) K Vf (fun D w b v k => El (f D w b v k)) end.
Lemma rv_El s G V (c : scode s G V) D w X u v : rv U_leaf (El c) D w X u v = rv no_leaf c D w X u v.
Proof. destruct c as [| | | |? []| |]; reflexivity. Qed.
Lemma rv_El_eq s G V (c : scode s G V) : rv U_leaf (El c) = rv no_leaf c.
Proof. destruct c as [| | | |? []| |]; reflexivity. Qed.
Theorem El_iff s G V (c : scode s G V) : forall s' G' V' (c' : scode s' G' V') D w w',
  (El c ≈[w, w'] El c' <-> c ≈[w, w'] c') /\
  (forall t v t' v', E (rl _ (El c) _ _ (El c')) D w w' t v t' v' <-> E (rl _ c _ _ c') D w w' t v t' v').
Proof.
induction c as [G|G P|G|G|G []|G G0 w0 so Va a IHa K Vf f IHf|G G0 w0 Va a IHa K Vf f IHf]; intros s' G' V' c' D w w'; destruct c' as [G'|G' P'|G'|G'|G' []|G' G0' w0' so' Va' a' K' Vf' f'|G' G0' w0' Va' a' K' Vf' f']; try (split; intros; reflexivity);
  assert (HE : forall X (u : X ⊑ G0) (u' : X ⊑ G0') b v b' v', E (rl _ (El a) _ _ (El a')) X u u' b v b' v' <-> E (rl _ a _ _ a') X u u' b v b' v') by (intros; apply (IHa _ _ _ a' X));
  assert (HS : Ks (rl _ (El a) _ _ (El a')) K K' D (w ∘ w0) (w' ∘ w0') <-> Ks (rl _ a _ _ a') K K' D (w ∘ w0) (w' ∘ w0'))
  by (split; intros [S1 S2]; (split; intros X u b v; [rewrite S1|rewrite S2]; split; intros (b'&v'&M); eexists _, _; apply HE; exact M));
  (split; [|intros t g t' g']); cbn [El rl Eq E]; rewrite (rv_El_eq _ _ _ a), (rv_El_eq _ _ _ a').
- split; intros (e&Ha&S&H); (split; [exact e|split; [now apply IHa|split; [now apply HS|]]]); intros X u b v b' v' Hb Y y k k1 k' k1'; apply HE in Hb;
    destruct (H X u b v b' v' Hb Y y k k1 k' k1') as (H1&H2&H3&H4); cbv zeta; (split; [now apply IHf|split; [now apply IHf|split; [now apply IHf|now apply IHf]]]).
- split; intros H X u b v b' v' Hb Y y k k1 k' k1'; apply HE in Hb;
    destruct (H X u b v b' v' Hb Y y k k1 k' k1') as (H1&H2&H3&H4); cbv zeta in *; rewrite ?rv_El in *; (split; [now apply IHf|split; [now apply IHf|split; [now apply IHf|now apply IHf]]]).
- split; intros (e&Ha&S&H); (split; [exact e|split; [now apply IHa|split; [now apply HS|]]]); intros X u b v b' v' Hb Y y k k1 k' k1'; apply HE in Hb;
    destruct (H X u b v b' v' Hb Y y k k1 k' k1') as (H1&H2&H3&H4); cbv zeta; (split; [now apply IHf|split; [now apply IHf|split; [now apply IHf|now apply IHf]]]).
- split; intros (A&B&B'&C); (split; [|split; [|split]]);
    [intros X u Y y; destruct (A X u Y y) as (A1&A2&A3&A4); cbv zeta; split; [now apply HE|split; [now apply HE|split; now apply HE]]
    |intros X u b Hb; apply B, HE, Hb|intros X u b Hb; apply B', HE, Hb
    |intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; apply HE in Hb, Hb'; destruct (C X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1') as (H1&H2&H3&H4); cbv zeta in *; rewrite ?rv_El in *;
      (split; [now apply IHf|split; [now apply IHf|split; [now apply IHf|now apply IHf]]])
    |intros X u Y y; destruct (A X u Y y) as (A1&A2&A3&A4); cbv zeta; split; [now apply HE|split; [now apply HE|split; now apply HE]]
    |intros X u b Hb; apply B, HE, Hb|intros X u b Hb; apply B', HE, Hb
    |intros X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1'; apply HE in Hb, Hb'; destruct (C X u b b' Hb Hb' Y y k k1 k' k1' q q1 q' q1') as (H1&H2&H3&H4); cbv zeta in *; rewrite ?rv_El in *;
      (split; [now apply IHf|split; [now apply IHf|split; [now apply IHf|now apply IHf]]])].
Qed.

(** * PROP : U *)
Notation ok L c := (Eq (rl L c _ _ c) _ hid hid).
Lemma PROP_U G : LE U_leaf G (tSort prop) (mkU (cT no_leaf G)) (tSort prop) (mkU (cT no_leaf G)).
Proof.
assert (H : cv G (tSort prop) (tSort prop)) by (apply Basics.cv_dnf; [exact I|constructor]).
split; [exact H|split; [exact I|]]; split; (split; [exact H|constructor; reflexivity]).
Qed.
(* products whose domain is, by definition, validity *)
Definition vK {L s G V} (a : code L s G V) D (w : D ⊑ G) b v : Prop := E (rl L a _ _ a) D w w b v b v.
Lemma Ks_v {L s G V} (a : code L s G V) {s' G' V'} (a' : code L s' G' V') D (w : D ⊑ G) (w' : D ⊑ G') : a ≈[w, w'] a' -> Ks (rl L a _ _ a') (vK a) (vK a') D w w'.
Proof. intros H; exact (Ks_of L s a (laws L a) (q_l H) H (fun X u b v => iff_refl _) (fun X u b v => iff_refl _)). Qed.
