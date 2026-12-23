(* LR as a Prop-valued graph over presheaves, with reduction; the substitution lemma.
   Semantic kinds, binary relations, normalizing candidates, neutral types.
   Syntax, weakenings and weak-head reduction are those of the project. *)
From Stdlib Require Import Eqdep_dec Lia Arith.
From LogRel Require Import Utils Syntax.All.
Set Universe Polymorphism.

(** * Syntax glue *)
Definition R {D G} (w : D ≤ G) (t : term) := ren_term (wk_to_ren (wk w)) t.
Definition comp {X D G} (u : X ≤ D) (w : D ≤ G) : X ≤ G := wk_well_wk_compose u w.
Infix "@@" := comp (at level 40, left associativity).
Notation idw := (@wk_id _).
Notation shf t := (ren_term shift t).

Lemma cid_l r G D : well_weakening r G D -> wk_compose (_wk_id G) r = r.
Proof. induction 1; cbn; f_equal; try easy. Qed.
Lemma cid_r r G D : well_weakening r G D -> wk_compose r (_wk_id D) = r.
Proof. induction 1; cbn; f_equal; try easy. Qed.
Lemma cassoc r : forall s t, wk_compose r (wk_compose s t) = wk_compose (wk_compose r s) t.
Proof.
induction r as [|r IH|r IH]; intros s t; [reflexivity|cbn; f_equal; apply IH|].
destruct s as [|s|s]; [reflexivity|cbn; f_equal; apply IH|].
destruct t as [|t|t]; [reflexivity|cbn; f_equal; apply IH|cbn; f_equal; apply IH].
Qed.
Lemma idl D G (w : D ≤ G) : idw @@ w = w.
Proof. apply wk_well_wk_wk_eq; eapply cid_l, well_wk. Qed.
Lemma idr D G (w : D ≤ G) : w @@ idw = w.
Proof. apply wk_well_wk_wk_eq; eapply cid_r, well_wk. Qed.
Lemma assoc Y X D G (u : Y ≤ X) (v : X ≤ D) (w : D ≤ G) : u @@ (v @@ w) = u @@ v @@ w.
Proof. apply wk_well_wk_wk_eq, cassoc. Qed.
Lemma R_comp X D G (u : X ≤ D) (w : D ≤ G) t : R u (R w t) = R (u @@ w) t.
Proof. unfold R; rewrite renRen_term; apply extRen_term; intros n; symmetry; apply (wk_compose_compose (wk u) (wk w)). Qed.
Lemma R_id G t : R (@wk_id G) t = t.
Proof. unfold R; transitivity (ren_term id t); [apply extRen_term, wk_to_ren_id|apply rinstId'_term]. Qed.

(** * Skeletons, values, semantic kinds *)
Inductive kind := kS | kT (so : sort) | kA (so : sort) (k k' : kind).
Lemma kind_dec (k k' : kind) : {k = k'} + {k <> k'}. Proof. decide equality; decide equality. Defined.
Fixpoint size k := match k with kA _ k k' => S (size k + size k') | _ => 0 end.


(** * Convertibility: equality of deep normal forms, truncated *)
Definition cv t u : Prop := inhabited (eqNf t u).
Lemma cv_sym t u : cv t u -> cv u t. Proof. intros [H]; constructor; now symmetry. Qed.
Lemma cv_trans t u v : cv t u -> cv u v -> cv t v. Proof. intros [H] [H']; constructor; now etransitivity. Qed.
Lemma cv_l t u : cv t u -> cv t t. Proof. intros H; exact (cv_trans _ _ _ H (cv_sym _ _ H)). Qed.
Lemma cv_ren D G (w : D ≤ G) t u : cv t u -> cv (R w t) (R w u). Proof. intros [H]; constructor; exact (eqNf_wk _ _ w H). Qed.
Lemma cv_exp t t' u u' : [t ⤳* t'] -> [u ⤳* u'] -> cv t' u' -> cv t u. Proof. intros ? ? [H]; constructor; now eapply eqNf_exp. Qed.
Lemma cv_red t t' u u' : [t ⤳* t'] -> [u ⤳* u'] -> cv t u -> cv t' u'. Proof. intros ? ? [H]; constructor; now eapply eqNf_red. Qed.
Lemma cv_app s t t' u u' : whne t -> whne t' -> cv t t' -> cv u u' -> cv (tApp t u s) (tApp t' u' s).
Proof. intros ? ? [H] [H']; constructor; now apply eqNf_tApp. Qed.
Lemma cv_dnf t : dnf t -> cv t t. Proof. intros H; constructor; apply isNf_eqNf, dnf_isNf, H. Qed.
Lemma R_red D G (w : D ≤ G) t u : [t ⤳* u] -> [R w t ⤳* R w u].
Proof. intros H; apply gcredalg_wk; [apply wk_inj|exact H]. Qed.
Lemma wh_det t u u' : [t ⤳* u] -> [t ⤳* u'] -> whnf u -> whnf u' -> u = u'.
Proof. intros H H' Hu Hu'; eapply red_whnf; [|exact Hu]; now eapply whred_red_det. Qed.
Definition nxt G : (G ,, tNat @ set) ≤ G := @wk1 G set tNat.
Lemma R_nxt G t : R (nxt G) t = shf t.
Proof. unfold R; apply extRen_term; intros n; apply wk1_ren. Qed.

Inductive N0r t t' : Prop := N0i n n' : [t ⤳* n] -> [t' ⤳* n'] -> whne n -> whne n' -> cv n n' -> N0r t t'.
Lemma N0_ren D G (w : D ≤ G) t t' : N0r t t' -> N0r (R w t) (R w t').
Proof. intros [n n' H H' K K' E]; exists (R w n) (R w n'); [now apply R_red|now apply R_red|now apply whne_ren_wl|now apply whne_ren_wl|now apply cv_ren]. Qed.
Lemma N0_sym t t' : N0r t t' -> N0r t' t.
Proof. intros [n n' H H' K K' E]; exists n' n; auto; now apply cv_sym. Qed.
Lemma N0_trans t t' t'' : N0r t t' -> N0r t' t'' -> N0r t t''.
Proof.
intros [n n' H H' K K' E] [m m' L L' M M' F]; exists n m'; auto.
assert (n' = m) by (eapply wh_det; [exact H'|exact L|now constructor|now constructor]); subst; now eapply cv_trans.
Qed.
Lemma N0_exp t t1 t' t1' : [t ⤳* t1] -> [t' ⤳* t1'] -> N0r t1 t1' -> N0r t t'.
Proof. intros L L' [n n' H H' K K' E]; exists n n'; auto; now etransitivity. Qed.
Lemma N0_esc t t' : N0r t t' -> cv t t'. Proof. intros [n n' H H' K K' E]; now eapply cv_exp. Qed.

Definition rel (G : context) := forall D, D ≤ G -> term -> term -> Prop.
Definition eqr {G} (P Q : rel G) := forall D w t t', P D w t t' <-> Q D w t t'.
Definition rst {D G} (w : D ≤ G) (P : rel G) : rel D := fun X u => P X (u @@ w).
Fixpoint val (G : context) (k : kind) : Type := match k with
| kS => unit | kT _ => rel G | kA _ k k' => forall D, D ≤ G -> term -> val D k -> val D k' end.
Fixpoint rstv {k D G} (w : D ≤ G) : val G k -> val D k := match k with
| kS => fun v => v | kT _ => rst w | kA _ k k' => fun f X u => f X (u @@ w) end.
#[projections(primitive)] Record SP (A B : Type) := mkSP { p1 : A; p2 : B }.
Arguments mkSP {A B}. Arguments p1 {A B}. Arguments p2 {A B}.
(* a small type is its relation; PROP has nothing to record; a product records its domain and codomain *)
Fixpoint sem (k : kind) (G : context) : Type := match k with
| kS => rel G | kT _ => unit
| kA _ k k' => SP (sem k G) (forall D, D ≤ G -> term -> val D k -> sem k' D) end.
Definition dm {so k k' G} (s : sem (kA so k k') G) : sem k G := p1 s.
Definition cd {so k k' G} (s : sem (kA so k k') G) : forall D, D ≤ G -> term -> val D k -> sem k' D := p2 s.
Fixpoint rstS {k D G} (w : D ≤ G) : sem k G -> sem k D := match k return sem k G -> sem k D with
| kS => rst w | kT _ => fun s => s | kA _ k k' => fun s => mkSP (rstS w (dm s)) (fun X u => cd s X (u @@ w)) end.

(** * Candidates *)
Record isCand G (P : rel G) : Prop := {
  c_sym : forall D (w : D ≤ G) t t', P D w t t' -> P D w t' t;
  c_trans : forall D (w : D ≤ G) t t' t'', P D w t t' -> P D w t' t'' -> P D w t t'';
  c_mono : forall D (w : D ≤ G) X (u : X ≤ D) t t', P D w t t' -> P X (u @@ w) (R u t) (R u t');
  c_ne : forall D (w : D ≤ G) t t', whne t -> whne t' -> cv t t' -> P D w t t';
  c_exp : forall D (w : D ≤ G) t t1 t' t1', [t ⤳* t1] -> [t' ⤳* t1'] -> P D w t1 t1' -> P D w t t';
  c_esc : forall D (w : D ≤ G) t t', P D w t t' -> cv t t' }.
Arguments c_sym {G P} _ {D} w {t t'}. Arguments c_trans {G P} _ {D} w {t} t' {t''}. Arguments c_mono {G P} _ {D} w {X} u {t t'}.
Arguments c_ne {G P} _ {D} w {t t'}. Arguments c_exp {G P} _ {D} w {t t1 t' t1'}. Arguments c_esc {G P} _ {D} w {t t'}.
Lemma isCand_ext G (P Q : rel G) : eqr P Q -> isCand G P -> isCand G Q.
Proof.
intros H C; constructor.
- intros D w t t' Ht; apply H, (c_sym C), H, Ht.
- intros D w t t' t'' Ht Ht'; apply H, (c_trans C _ t'); now apply H.
- intros D w X u t t' Ht; apply H, (c_mono C), H, Ht.
- intros D w t t' Ht Ht' E; now apply H, (c_ne C).
- intros D w t t1 t' t1' Ht Ht' E; apply H; eapply (c_exp C); [exact Ht|exact Ht'|now apply H].
- intros D w t t' Ht; apply (c_esc C w), H, Ht.
Qed.
Lemma isCand_rst D G (w : D ≤ G) P : isCand G P -> isCand D (rst w P).
Proof.
intros C; constructor; unfold rst.
- intros X x t t'; apply (c_sym C).
- intros X x t t' t''; apply (c_trans C).
- intros X x Y u t t' Ht; rewrite <- assoc; now apply (c_mono C).
- intros X x t t'; apply (c_ne C).
- intros X x t t1 t' t1'; apply (c_exp C).
- intros X x t t'; apply (c_esc C).
Qed.
Definition N0 {G} : rel G := fun _ _ t t' => N0r t t'.
Definition Cv {G} : rel G := fun _ _ t t' => cv t t'.
Lemma N0_cand G : isCand G N0.
Proof.
constructor; intros D w; [apply N0_sym|apply N0_trans|intros; now apply N0_ren| |apply N0_exp|apply N0_esc].
intros t t' H H' E; exists t t'; auto; reflexivity.
Qed.
Lemma Cv_cand G : isCand G Cv.
Proof. constructor; intros D w; [apply cv_sym|apply cv_trans|intros; now apply cv_ren|auto|apply cv_exp|auto]. Qed.

Lemma N0_app so t t' b b' : N0r t t' -> cv b b' -> N0r (tApp t b so) (tApp t' b' so).
Proof.
intros [n n' H H' K K' L] Hb; exists (tApp n b so) (tApp n' b' so); [now apply redalg_app|now apply redalg_app|now constructor|now constructor|now apply cv_app].
Qed.
Lemma N0_whne t t' : whne t -> whne t' -> cv t t' -> N0r t t'. Proof. intros; exists t t'; auto; reflexivity. Qed.
Lemma N0_var n : N0r (tRel n) (tRel n). Proof. apply N0_whne; [constructor|constructor|apply cv_dnf; do 2 constructor]. Qed.
(** * Numerals *)
Inductive natr : term -> term -> Prop :=
| nZ t t' : [t ⤳* tZero] -> [t' ⤳* tZero] -> natr t t'
| nS t t' m m' : [t ⤳* tSucc m] -> [t' ⤳* tSucc m'] -> natr m m' -> natr t t'
| nNe t t' : N0r t t' -> natr t t'.
Definition Nr {G} : rel G := fun D _ t t' => natr t t'.
Ltac whd := match goal with K : [?x ⤳* ?a], K' : [?x ⤳* ?b] |- _ => assert_fails (constr_eq a b);
  let e := fresh in pose proof (wh_det _ _ _ K K' ltac:(now constructor) ltac:(now constructor)) as e;
  first [discriminate e|injection e; intros; subst; clear K'|subst; match goal with H : whne (tSucc _) |- _ => inversion H | H : whne tZero |- _ => inversion H end] end.
Lemma N0_whd t t' : N0r t t' -> exists n n', inhabited ([t ⤳* n]) /\ inhabited ([t' ⤳* n']) /\ inhabited (whne n) /\ inhabited (whne n').
Proof. intros [n n']; exists n, n'; auto. Qed.
Lemma natr_sym t t' : natr t t' -> natr t' t.
Proof. induction 1; [now apply nZ|now eapply nS|now apply nNe, N0_sym]. Qed.
Lemma natr_trans t t' : natr t t' -> forall t'', natr t' t'' -> natr t t''.
Proof.
induction 1 as [t t' H H'|t t' m m' H H' Hm IH|t t' H]; intros t'' K; inversion K as [? ? L L'|? ? n n' L L' Hn|? ? L]; subst.
- now apply nZ.
- whd.
- destruct L as [n n' L L' M M' _]; whd.
- whd.
- whd; eapply nS; eauto.
- destruct L as [n n' L L' M M' _]; whd.
- destruct H as [n n' H H' M M' _]; whd.
- destruct H as [? ? H H' M M' _]; whd.
- apply nNe; now eapply N0_trans.
Qed.
Lemma natr_exp t t1 t' t1' : [t ⤳* t1] -> [t' ⤳* t1'] -> natr t1 t1' -> natr t t'.
Proof.
intros H H' K; inversion K; subst; [apply nZ|eapply nS; [| |eassumption]|apply nNe; now eapply N0_exp]; now etransitivity.
Qed.
Lemma natr_esc t t' : natr t t' -> cv t t'.
Proof.
induction 1 as [t t' H H'|t t' m m' H H' Hm IH|t t' H]; [| |now apply N0_esc].
- apply (cv_exp _ _ _ _ H H'), cv_dnf; constructor.
- apply (cv_exp _ _ _ _ H H'); destruct IH as [IH]; constructor; now apply eqNf_tSucc.
Qed.
Lemma natr_ren D G (w : D ≤ G) t t' : natr t t' -> natr (R w t) (R w t').
Proof.
induction 1 as [t t' H H'|t t' m m' H H' Hm IH|t t' H].
- apply nZ; now apply (R_red _ _ w _ tZero).
- eapply nS; [now apply (R_red _ _ w _ (tSucc m))|now apply (R_red _ _ w _ (tSucc m'))|exact IH].
- now apply nNe, N0_ren.
Qed.
Lemma Nr_wf G : isCand G (@Nr G).
Proof.
constructor; unfold Nr; intros D w; [exact natr_sym|intros t t' t'' H; now apply natr_trans|intros X u; apply natr_ren| |exact natr_exp|exact natr_esc].
intros; now apply nNe, N0_whne.
Qed.
Lemma natr_Z t t' : natr t t' -> [t ⤳* tZero] -> inhabited ([t' ⤳* tZero]).
Proof. intros H K; destruct H as [? ? L L'|? ? n n' L L' Hn|? ? L]; [now constructor|whd|destruct L as [n n' L L' M M' _]; whd]. Qed.
Lemma natr_S t t' m : natr t t' -> [t ⤳* tSucc m] -> exists m', inhabited ([t' ⤳* tSucc m']) /\ natr m m'.
Proof.
intros H K; destruct H as [? ? L L'|? ? n n' L L' Hn|? ? L]; [whd|exists n'; split; [now constructor|]|destruct L as [n n' L L' M M' _]; whd].
pose proof (wh_det _ _ _ K L ltac:(constructor) ltac:(constructor)) as e; injection e; intros; now subst.
Qed.
Lemma natr_N t t' m : natr t t' -> [t ⤳* m] -> whne m -> N0r t t'.
Proof. intros H K Hm; destruct H as [? ? L L'|? ? n n' L L' Hn|? ? L]; [whd|whd|exact L]. Qed.

(** * Small types: the elements of [U]. This does not mention [U], nor any universe. *)
Definition PiS {G} (P : rel G) (Q : forall D, D ≤ G -> term -> rel D) (so : sort) : rel G := fun D w t t' =>
  forall X (u : X ≤ D) b b', P X (u @@ w) b b' -> Q X (u @@ w) b X idw (tApp (R u t) b so) (tApp (R u t') b' so).
Definition ap {D G} (w : D ≤ G) (B b : term) : term := (ren_term (upRen_term_term (wk_to_ren (wk w))) B)[b..].
Inductive small : forall G, term -> rel G -> Prop :=
| smNe G t n (C : rel G) : [t ⤳* n] -> whne n -> eqr N0 C -> small G t C
| smNat G t (C : rel G) : [t ⤳* tNat] -> eqr Nr C -> small G t C
| smPi G t F so B (P : rel G) (Q : forall D, D ≤ G -> term -> rel D) C : [t ⤳* tProd F so B] -> (so = set -> small G F P) ->
    (forall D (w : D ≤ G) b, P D w b b -> small D (ap w B b) (Q D w b)) -> eqr (PiS P Q so) C -> small G t C.
Lemma eqr_tr G (P Q S : rel G) : eqr P Q -> eqr Q S -> eqr P S.
Proof. intros H H' D w t t'; split; intros K; [apply H', H, K|apply H, H', K]. Qed.
Lemma small_eqr G t C C' : small G t C -> eqr C C' -> small G t C'.
Proof. intros H He; destruct H; [eapply smNe|eapply smNat|eapply smPi]; eauto using eqr_tr. Qed.
Lemma small_exp G t t' C : [t ⤳* t'] -> small G t' C -> small G t C.
Proof.
intros Hr H; destruct H as [G t' n C H Hn HC|G t' C H HC|G t' F so B P Q C H HP HQ HC];
  [apply (smNe _ _ n)|apply smNat|apply (smPi _ _ F so B P Q)]; auto; now etransitivity.
Qed.
Lemma small_ren G t C : small G t C -> forall D (w : D ≤ G), small D (R w t) (rst w C).
Proof.
induction 1 as [G t n C H Hn HC|G t C H HC|G t F so B P Q C H HP IHP HQ IHQ HC]; intros D w.
- apply (smNe _ _ (R w n)); [now apply R_red|now apply whne_ren_wl|intros X u a a'; apply HC].
- apply smNat; [now apply (R_red _ _ w _ tNat)|intros X u a a'; apply HC].
- apply (smPi _ _ (R w F) so (ren_term (upRen_term_term (wk_to_ren (wk w))) B) (rst w P) (fun X u => Q X (u @@ w)));
    [exact (R_red _ _ w _ (tProd F so B) H)|intros e; now apply IHP| |].
  + intros X u b Hb.
    replace (ap u (ren_term (upRen_term_term (wk_to_ren (wk w))) B) b) with (ap (u @@ w) B b); [now apply HQ|].
    unfold ap; f_equal; rewrite renRen_term; apply extRen_term; intros [|n]; [reflexivity|].
    cbn; unfold funcomp; f_equal; exact (wk_compose_compose (wk u) (wk w) n).
  + eapply eqr_tr; [|intros X u a a'; apply HC]; intros X u a a'; unfold PiS, rst; split; intros K Y y b b' Hb; specialize (K Y y b b');
      rewrite assoc in *; auto.
Qed.
Definition tyv so G t (C : rel G) := isCand G C /\ (so = set -> small G t C).
Lemma tyv_ext so G t C C' : eqr C C' -> tyv so G t C -> tyv so G t C'.
Proof. intros He [H H']; split; [exact (isCand_ext _ _ _ He H)|intros e; exact (small_eqr _ _ _ _ (H' e) He)]. Qed.
Lemma tyv_rst so D G (w : D ≤ G) t C : tyv so G t C -> tyv so D (R w t) (rst w C).
Proof. intros [H H']; split; [now apply isCand_rst|intros e; now apply small_ren, H']. Qed.
Lemma tyv_exp so G t t' C : [t ⤳* t'] -> tyv so G t' C -> tyv so G t C.
Proof. intros Hr [H H']; split; [exact H|intros e; exact (small_exp _ _ _ _ Hr (H' e))]. Qed.
Lemma tyv_N0 so G t t' : N0r t t' -> tyv so G t N0.
Proof. intros [n n' H _ Hn _ _]; split; [apply N0_cand|intros _; apply (smNe _ _ n); auto; split; auto]. Qed.

(** * Semantics of kinds: a partial equivalence on pairs (term, value) *)
Record SK (k : kind) := {
  Ek : forall G, sem k G -> term -> val G k -> term -> val G k -> Prop;
  Vk : forall G, sem k G -> val G k -> val G k -> Prop;
  eSk : forall G, sem k G -> sem k G -> Prop;
  wfk : forall G, sem k G -> Prop }.
Fixpoint SEM (k : kind) : SK k := match k with
| kS => Build_SK kS (fun G P t _ t' _ => P G wk_id t t') (fun _ _ _ _ => True) (fun G P Q => eqr P Q) (fun G P => isCand G P)
| kT so => Build_SK (kT so) (fun G _ X C X' C' => cv X X' /\ tyv so G X C /\ tyv so G X' C' /\ eqr C C') (fun G _ C C' => isCand G C /\ isCand G C' /\ eqr C C') (fun _ _ _ => True) (fun _ _ => True)
| kA so k k' =>
  let E := Ek k (SEM k) in let E' := Ek k' (SEM k') in
  let eS := eSk k (SEM k) in let eS' := eSk k' (SEM k') in let wf := wfk k (SEM k) in let wf' := wfk k' (SEM k') in
  let nat := fun G (s : sem (kA so k k') G) t (f : val G (kA so k k')) => forall D (w : D ≤ G) X (u : X ≤ D) b v, E D (rstS w (dm s)) b v b v ->
    E' X (rstS u (cd s D w b v)) (R u (tApp (R w t) b so)) (rstv u (f D w b v)) (R u (tApp (R w t) b so)) (f X (u @@ w) (R u b) (rstv u v)) in
  Build_SK (kA so k k')
  (fun G s t f t' f' =>
     (forall D (w : D ≤ G) b v b' v', E D (rstS w (dm s)) b v b' v' ->
        E' D (cd s D w b v) (tApp (R w t) b so) (f D w b v) (tApp (R w t') b' so) (f' D w b' v'))
     /\ nat G s t f /\ nat G s t' f')
  (fun G s f f' => forall D (w : D ≤ G) b v b' v', E D (rstS w (dm s)) b v b' v' -> Vk k' (SEM k') D (cd s D w b v) (f D w b v) (f' D w b' v'))
  (fun G s s' => eS G (dm s) (dm s') /\ forall D (w : D ≤ G) b v b' v',
    E D (rstS w (dm s)) b v b' v' -> eS' D (cd s D w b v) (cd s' D w b' v'))
  (fun G s => wf G (dm s)
     /\ (forall D (w : D ≤ G) b v, E D (rstS w (dm s)) b v b v -> wf' D (cd s D w b v))
     /\ (forall D (w : D ≤ G) b v b' v', E D (rstS w (dm s)) b v b' v' -> eS' D (cd s D w b v) (cd s D w b' v'))
     /\ (forall D (w : D ≤ G) X (u : X ≤ D) b v, E D (rstS w (dm s)) b v b v ->
          eS' X (rstS u (cd s D w b v)) (cd s X (u @@ w) (R u b) (rstv u v))))
end.
Definition E {k G} : sem k G -> term -> val G k -> term -> val G k -> Prop := Ek k (SEM k) G.
(* equivalence of values, whatever the terms *)
Definition V {k G} : sem k G -> val G k -> val G k -> Prop := Vk k (SEM k) G.
Definition eqS {k G} : sem k G -> sem k G -> Prop := eSk k (SEM k) G.
Definition wf {k G} : sem k G -> Prop := wfk k (SEM k) G.
Notation Ok s t v := (E s t v t v).

Lemma eqr_refl G (P : rel G) : eqr P P. Proof. split; auto. Qed.
Lemma eqr_sym G (P Q : rel G) : eqr P Q -> eqr Q P. Proof. intros H D w t t'; split; apply H. Qed.
Lemma eqr_trans G (P Q S : rel G) : eqr P Q -> eqr Q S -> eqr P S.
Proof. intros H H' D w t t'; split; intros K; [apply H', H, K|apply H, H', K]. Qed.

Record Good k := {
  g_refl : forall G (s : sem k G), wf s -> eqS s s;
  g_sym : forall G (s s' : sem k G), wf s -> wf s' -> eqS s s' -> eqS s' s;
  g_trans : forall G (s s' s'' : sem k G), wf s -> wf s' -> wf s'' -> eqS s s' -> eqS s' s'' -> eqS s s'';
  g_teq : forall G (s s' : sem k G) t v t' v', wf s -> wf s' -> eqS s s' -> E s t v t' v' -> E s' t v t' v';
  g_Esym : forall G (s : sem k G) t v t' v', wf s -> E s t v t' v' -> E s t' v' t v;
  g_Etrans : forall G (s : sem k G) t v t' v' t'' v'', wf s -> E s t v t' v' -> E s t' v' t'' v'' -> E s t v t'' v'';
  g_wfr : forall D G (w : D ≤ G) (s : sem k G), wf s -> wf (rstS w s);
  g_eqr : forall D G (w : D ≤ G) (s s' : sem k G), wf s -> wf s' -> eqS s s' -> eqS (rstS w s) (rstS w s');
  g_comp : forall X D G (u : X ≤ D) (w : D ≤ G) (s : sem k G), wf s -> eqS (rstS u (rstS w s)) (rstS (u @@ w) s);
  g_id : forall G (s : sem k G), wf s -> eqS (rstS idw s) s;
  g_Er : forall D G (w : D ≤ G) (s : sem k G) t v t' v', wf s -> E s t v t' v' -> E (rstS w s) (R w t) (rstv w v) (R w t') (rstv w v');
  g_vcomp : forall X D G (u : X ≤ D) (w : D ≤ G) (s : sem k G) t v, wf s -> Ok s t v ->
    E (rstS (u @@ w) s) (R (u @@ w) t) (rstv u (rstv w v)) (R (u @@ w) t) (rstv (u @@ w) v);
  g_vid : forall G (s : sem k G) t v, wf s -> Ok s t v -> E s t (rstv idw v) t v }.
Arguments g_refl {k} _ {G s}. Arguments g_sym {k} _ {G s s'}. Arguments g_trans {k} _ {G} s s' s''.
Arguments g_teq {k} _ {G} s s' {t v t' v'}. Arguments g_Esym {k} _ {G s t v t' v'}. Arguments g_Etrans {k} _ {G s} t v t' v' t'' v''.
Arguments g_wfr {k} _ {D G} w {s}. Arguments g_eqr {k} _ {D G} w {s s'}. Arguments g_comp {k} _ {X D G} u w {s}. Arguments g_id {k} _ {G s}.
Arguments g_Er {k} _ {D G} w {s t v t' v'}. Arguments g_vcomp {k} _ {X D G} u w {s t v}. Arguments g_vid {k} _ {G s t v}.
Lemma g_El {k} (G0 : Good k) {G} {s : sem k G} {t v t' v'} : wf s -> E s t v t' v' -> Ok s t v.
Proof. intros H H'; exact (g_Etrans G0 _ _ _ _ _ _ H H' (g_Esym G0 H H')). Qed.
Lemma g_Err {k} (G0 : Good k) {G} {s : sem k G} {t v t' v'} : wf s -> E s t v t' v' -> Ok s t' v'.
Proof. intros H H'; exact (g_Etrans G0 _ _ _ _ _ _ H (g_Esym G0 H H') H'). Qed.

Lemma good_S : Good kS.
Proof.
constructor.
- intros; apply eqr_refl.
- intros G s s' _ _; now apply eqr_sym.
- intros G s s' s'' _ _ _; now apply eqr_trans.
- intros G s s' t v t' v' _ _ H; apply H.
- intros G s t v t' v' H; exact (c_sym H _).
- intros G s t v t' v' t'' v'' H; exact (c_trans H _ _).
- intros D G w s; apply isCand_rst.
- intros D G w s s' _ _ H X u t t'; apply H.
- intros X D G u w s _ Y y t t'; cbn; unfold rst; now rewrite assoc.
- intros G s _ Y y t t'; cbn; unfold rst; now rewrite idr.
- intros D G w s t v t' v' H K; pose proof (c_mono H _ w K) as L; rewrite idr in L; cbn; unfold rst; now rewrite idl.
- intros X D G u w s t v H K; pose proof (c_mono H _ (u @@ w) K) as L; rewrite idr in L; cbn; unfold rst; now rewrite idl.
- intros G s t v _ H; exact H.
Qed.
Lemma good_P so : Good (kT so).
Proof.
constructor; try (intros; exact I).
- intros G s s' t v t' v' _ _ _ H; exact H.
- intros G s t v t' v' _ (H1&H2&H3&H4); split; [now apply cv_sym|split; [exact H3|split; [exact H2|now apply eqr_sym]]].
- intros G s t v t' v' t'' v'' _ (H1&H2&H3&H4) (K1&K2&K3&K4); split; [exact (cv_trans _ _ _ H1 K1)|split; [exact H2|split; [exact K3|exact (eqr_trans _ _ _ _ H4 K4)]]].
- intros D G w s t v t' v' _ (H1&H2&H3&H4); split; [now apply cv_ren|split; [now apply tyv_rst|split; [now apply tyv_rst|intros X u a a'; apply H4]]].
- intros X D G u w s t v _ (H1&H2&H3&H4); split; [now apply cv_ren|split; [rewrite <- R_comp; now do 2 apply tyv_rst|split; [now apply tyv_rst|]]].
  intros Y y a a'; cbn; unfold rst; now rewrite assoc.
- intros G s t v _ (H1&H2&H3&H4); split; [exact H1|split; [|split; [exact H2|]]].
  + refine (tyv_ext _ _ _ _ _ _ H2); intros Y y a a'; cbn; unfold rst; now rewrite idr.
  + intros Y y a a'; cbn; unfold rst; now rewrite idr.
Qed.

Section GA.
Context (so : sort) (k1 k2 : kind) (G1 : Good k1) (G2 : Good k2).
Lemma Ec X D G (u : X ≤ D) (w : D ≤ G) (d : sem k1 G) b v b' v' : wf d -> E (rstS u (rstS w d)) b v b' v' <-> E (rstS (u @@ w) d) b v b' v'.
Proof.
intros H; assert (wf (rstS u (rstS w d))) by now do 2 apply (g_wfr G1).
assert (wf (rstS (u @@ w) d)) by now apply (g_wfr G1).
assert (eqS (rstS u (rstS w d)) (rstS (u @@ w) d)) by now apply (g_comp G1).
split; apply (g_teq G1); auto; now apply (g_sym G1).
Qed.
Lemma Et D G (w : D ≤ G) (d d' : sem k1 G) b v b' v' : wf d -> wf d' -> eqS d d' -> E (rstS w d) b v b' v' <-> E (rstS w d') b v b' v'.
Proof.
intros H H' He; pose proof (g_eqr G1 w H H' He); split; apply (g_teq G1); auto using (g_wfr G1); apply (g_sym G1); auto using (g_wfr G1).
Qed.
Lemma Ei G (d : sem k1 G) b v b' v' : wf d -> E (rstS idw d) b v b' v' <-> E d b v b' v'.
Proof. intros H; pose proof (g_id G1 H); split; apply (g_teq G1); auto using (g_wfr G1); apply (g_sym G1); auto using (g_wfr G1). Qed.
Lemma Er' X D G (u : X ≤ D) (w : D ≤ G) (d : sem k1 G) b v b' v' : wf d -> E (rstS w d) b v b' v' -> E (rstS (u @@ w) d) (R u b) (rstv u v) (R u b') (rstv u v').
Proof. intros H Hb; apply Ec; [exact H|]; apply (g_Er G1); auto using (g_wfr G1). Qed.
Lemma EcF X D G (u : X ≤ D) (w : D ≤ G) (d : sem k1 G) b v b' v' : E (rstS u (rstS w d)) b v b' v' -> wf d -> E (rstS (u @@ w) d) b v b' v'.
Proof. intros H Hd; now apply Ec. Qed.

Notation K := (kA so k1 k2).
Lemma A_teq G (s s' : sem K G) t f t' f' : wf s -> wf s' -> eqS s s' -> E s t f t' f' -> E s' t f t' f'.
Proof.
intros (W1&W2&W3&W4) (W1'&W2'&W3'&W4') [E1 E2] (H1&H2&H3).
assert (N : forall D (w : D ≤ G) X (u : X ≤ D) b v, E (rstS w (dm s)) b v b v -> E (rstS w (dm s')) b v b v ->
  wf (rstS u (cd s D w b v)) /\ wf (rstS u (cd s' D w b v)) /\ eqS (rstS u (cd s D w b v)) (rstS u (cd s' D w b v))).
{ intros D w X u b v Hv Hv'; split; [now apply (g_wfr G2), W2|split; [now apply (g_wfr G2), W2'|]].
  apply (g_eqr G2); [now apply W2|now apply W2'|now apply E2]. }
split; [|split].
- intros D w b v b' v' Hv; pose proof (proj2 (Et _ _ w _ _ _ _ _ _ W1 W1' E1) Hv) as Kv.
  pose proof (g_El G1 (g_wfr G1 w W1) Kv) as Kl; pose proof (g_El G1 (g_wfr G1 w W1') Hv) as Hl.
  apply (g_teq G2 (cd s D w b v)); [now apply W2|now apply W2'|now apply E2|now apply H1].
- intros D w X u b v Hv; pose proof (proj2 (Et _ _ w _ _ _ _ _ _ W1 W1' E1) Hv) as Kv; destruct (N D w X u b v Kv Hv) as (N1&N2&N3).
  apply (g_teq G2 _ _ N1 N2 N3); now apply H2.
- intros D w X u b v Hv; pose proof (proj2 (Et _ _ w _ _ _ _ _ _ W1 W1' E1) Hv) as Kv; destruct (N D w X u b v Kv Hv) as (N1&N2&N3).
  apply (g_teq G2 _ _ N1 N2 N3); now apply H3.
Qed.
Lemma A_sym G (s : sem K G) t f t' f' : wf s -> E s t f t' f' -> E s t' f' t f.
Proof.
intros (W1&W2&W3&W4) (H1&H2&H3); split; [|split; [exact H3|exact H2]].
intros D w b v b' v' Hv; pose proof (g_Esym G1 (g_wfr G1 w W1) Hv) as Hv'.
pose proof (g_El G1 (g_wfr G1 w W1) Hv) as L; pose proof (g_El G1 (g_wfr G1 w W1) Hv') as L'.
apply (g_teq G2 (cd s D w b' v')); [now apply W2|now apply W2|now apply W3|].
apply (g_Esym G2); [now apply W2|now apply H1].
Qed.
Lemma A_trans G (s : sem K G) t f t' f' t'' f'' : wf s -> E s t f t' f' -> E s t' f' t'' f'' -> E s t f t'' f''.
Proof.
intros (W1&W2&W3&W4) (H1&H2&H3) (H1'&H2'&H3'); split; [|split; [exact H2|exact H3']].
intros D w b v b' v' Hv; pose proof (g_El G1 (g_wfr G1 w W1) Hv) as L.
apply (g_Etrans G2 _ _ (tApp (R w t') b so) (f' D w b v)); [now apply W2|now apply H1|now apply H1'].
Qed.

Lemma good_A : Good K.
Proof.
constructor.
- intros G s (W1&W2&W3&W4); split; [now apply (g_refl G1)|exact W3].
- intros G s s' (W1&W2&W3&W4) (W1'&W2'&W3'&W4') [E1 E2]; split; [now apply (g_sym G1)|].
  intros D w b v b' v' Hv; pose proof (proj2 (Et _ _ w _ _ _ _ _ _ W1 W1' E1) Hv) as Kv.
  pose proof (g_Esym G1 (g_wfr G1 w W1) Kv) as Kv'.
  pose proof (g_El G1 (g_wfr G1 w W1) Kv') as L; pose proof (g_El G1 (g_wfr G1 w W1') Hv) as L'.
  apply (g_sym G2); [now apply W2|now apply W2'|now apply E2].
- intros G s s' s'' (W1&W2&W3&W4) (W1'&W2'&W3'&W4') (W1''&W2''&W3''&W4'') [E1 E2] [E1' E2']; split; [now apply (g_trans G1 _ (dm s'))|].
  intros D w b v b' v' Hv; pose proof (proj1 (Et _ _ w _ _ _ _ _ _ W1 W1' E1) Hv) as Kv.
  pose proof (proj1 (Et _ _ w _ _ _ _ _ _ W1' W1'' E1') Kv) as Lv.
  pose proof (g_El G1 (g_wfr G1 w W1) Hv) as L; pose proof (g_Err G1 (g_wfr G1 w W1') Kv) as L'; pose proof (g_Err G1 (g_wfr G1 w W1'') Lv) as L''.
  apply (g_trans G2 _ (cd s' D w b' v')); [now apply W2|now apply W2'|now apply W2''|now apply E2|now apply E2'].
- exact A_teq.
- exact A_sym.
- exact A_trans.
- intros D G w s (W1&W2&W3&W4); split; [now apply (g_wfr G1)|split; [|split]]; cbn [rstS dm cd p1 p2].
  + intros X u b v Hv; apply EcF in Hv; [now apply W2|exact W1].
  + intros X u b v b' v' Hv; apply EcF in Hv; [now apply W3|exact W1].
  + intros X u Y y b v Hv; apply EcF in Hv; [|exact W1]; rewrite <- assoc; now apply W4.
- intros D G w s s' (W1&_) (W1'&_) [E1 E2]; split; [now apply (g_eqr G1)|]; cbn [rstS dm cd p1 p2].
  intros X u b v b' v' Hv; apply EcF in Hv; [now apply E2|exact W1].
- intros X D G u w s (W1&W2&W3&W4); split; [now apply (g_comp G1)|]; cbn [rstS dm cd p1 p2].
  intros Y y b v b' v' Hv; rewrite assoc; pose proof (g_wfr G1 w W1) as W1w.
  apply EcF in Hv; [|exact W1w]; apply EcF in Hv; [|exact W1]; now apply W3.
- intros G s (W1&W2&W3&W4); split; [now apply (g_id G1)|]; cbn [rstS dm cd p1 p2].
  intros Y y b v b' v' Hv; apply EcF in Hv; [|exact W1]; rewrite idr in *; now apply W3.
- intros D G w s t f t' f' (W1&_) (H1&H2&H3); split; [|split]; cbn [rstS rstv dm cd p1 p2].
  + intros X u b v b' v' Hv; apply EcF in Hv; [|exact W1]; rewrite !R_comp; now apply H1.
  + intros X u Y y b v Hv; apply EcF in Hv; [|exact W1]; rewrite !(R_comp _ _ _ u w t), <- assoc; now apply H2.
  + intros X u Y y b v Hv; apply EcF in Hv; [|exact W1]; rewrite !(R_comp _ _ _ u w t'), <- assoc; now apply H3.
- intros X D G u w s t f (W1&_) (H1&H2&H3); split; [|split]; cbn [rstS rstv dm cd p1 p2].
  + intros Y y b v b' v' Hv; apply EcF in Hv; [|exact W1]; rewrite !R_comp, <- assoc; now apply H1.
  + intros Y y Z z b v Hv; apply EcF in Hv; [|exact W1]; rewrite !(R_comp _ _ _ y (u @@ w) t), <- !assoc; now apply H2.
  + intros Y y Z z b v Hv; apply EcF in Hv; [|exact W1]; rewrite !(R_comp _ _ _ y (u @@ w) t), <- !assoc; now apply H2.
- intros G s t f (W1&_) (H1&H2&H3); split; [|split; [|exact H2]]; cbn [rstv].
  + intros D w b v b' v' Hv; rewrite idr; now apply H1.
  + intros D w X u b v Hv; rewrite !idr; now apply H2.
Qed.
End GA.
Theorem good k : Good k.
Proof. induction k; [apply good_S|apply good_P|now apply good_A]. Qed.



(** values up to equivalence: a partial equivalence, under which validity is closed *)
Record GoodV k := {
  v_E : forall G (s : sem k G) t v t' v', wf s -> E s t v t' v' -> V s v v';
  v_sym : forall G (s : sem k G) v v', wf s -> V s v v' -> V s v' v;
  v_trans : forall G (s : sem k G) v v' v'', wf s -> V s v v' -> V s v' v'' -> V s v v'';
  v_teq : forall G (s s' : sem k G) v v', wf s -> wf s' -> eqS s s' -> V s v v' -> V s' v v';
  v_rst : forall D G (w : D ≤ G) (s : sem k G) v v', wf s -> V s v v' -> V (rstS w s) (rstv w v) (rstv w v');
  v_comp : forall X D G (u : X ≤ D) (w : D ≤ G) (s : sem k G) v, wf s -> V s v v -> V (rstS (u @@ w) s) (rstv u (rstv w v)) (rstv (u @@ w) v);
  v_id : forall G (s : sem k G) v, wf s -> V s v v -> V s (rstv idw v) v;
  v_conv : forall G (s : sem k G) a b v w v' w', wf s -> E s a v b w -> V s v v' -> V s w w' -> E s a v' b w' }.
Theorem goodV k : GoodV k.
Proof.
induction k as [|st|so k1 _ k2 IH].
- constructor; try (intros; exact I); intros G s a b v w v' w' _ H _ _; exact H.
- constructor.
  + intros G s t v t' v' _ (_&[H _]&[H' _]&He); exact (conj H (conj H' He)).
  + intros G s v v' _ (H&H'&He); split; [exact H'|split; [exact H|now apply eqr_sym]].
  + intros G s v v' v'' _ (H&H'&He) (K&K'&Ke); split; [exact H|split; [exact K'|exact (eqr_trans _ _ _ _ He Ke)]].
  + intros G s s' v v' _ _ _ H; exact H.
  + intros D G w s v v' _ (H&H'&He); split; [now apply isCand_rst|split; [now apply isCand_rst|intros X u a a'; apply He]].
  + intros X D G u w s v _ (H&_&_); split; [now do 2 apply isCand_rst|split; [now apply isCand_rst|]]; intros Y y a a'; cbn; unfold rst; now rewrite assoc.
  + intros G s v _ (H&_&_); split; [now apply isCand_rst|split; [exact H|]]; intros Y y a a'; cbn; unfold rst; now rewrite idr.
  + intros G s a b v w v' w' _ (H1&H2&H3&H4) (_&_&K) (_&_&K'); split; [exact H1|split; [exact (tyv_ext _ _ _ _ _ K H2)|split; [exact (tyv_ext _ _ _ _ _ K' H3)|]]].
    exact (eqr_trans _ _ _ _ (eqr_sym _ _ _ K) (eqr_trans _ _ _ _ H4 K')).
- pose proof (good k1) as G1; pose proof (good k2) as G2.
  assert (T3 : forall G (s : sem (kA so k1 k2) G), wf s -> forall D (w : D ≤ G) b x b' x' v v', E (rstS w (dm s)) b x b' x' -> V (cd s D w b' x') v v' -> V (cd s D w b x) v v').
  { intros G s (W1&W2&W3&W4) D w b x b' x' v v' Hb H; pose proof (g_El G1 (g_wfr G1 w W1) Hb) as Hl; pose proof (g_Err G1 (g_wfr G1 w W1) Hb) as Hr.
    apply (v_teq _ IH _ (cd s D w b' x')); [now apply W2|now apply W2|apply (g_sym G2); [now apply W2|now apply W2|now apply W3]|exact H]. }
  assert (CV : forall G (s : sem (kA so k1 k2) G), wf s -> forall f f', V s f f' -> forall D (w : D ≤ G) X (u : X ≤ D) b x, E (rstS w (dm s)) b x b x ->
    V (rstS u (cd s D w b x)) (f X (u @@ w) (R u b) (rstv u x)) (f' X (u @@ w) (R u b) (rstv u x))).
  { intros G s (W1&W2&W3&W4) f f' H D w X u b x Hb; pose proof (Er' _ G1 _ _ _ u w _ _ _ _ _ W1 Hb) as Hb2.
    apply (v_teq _ IH _ (cd s X (u @@ w) (R u b) (rstv u x))); [now apply W2|apply (g_wfr G2); now apply W2| |now apply H].
    apply (g_sym G2); [apply (g_wfr G2); now apply W2|now apply W2|now apply W4]. }
  constructor.
  + intros G s t f t' f' (W1&W2&_) (H&_) D w b x b' x' Hb; apply (v_E _ IH) with (2 := H _ _ _ _ _ _ Hb); apply W2; exact (g_El G1 (g_wfr G1 w W1) Hb).
  + intros G s f f' Hs H D w b x b' x' Hb; pose proof Hs as (W1&W2&_); pose proof (g_El G1 (g_wfr G1 w W1) Hb) as Hl; pose proof (g_Esym G1 (g_wfr G1 w W1) Hb) as Hb'.
    apply (v_sym _ IH); [now apply W2|]; exact (T3 _ _ Hs _ _ _ _ _ _ _ _ Hb (H _ _ _ _ _ _ Hb')).
  + intros G s f f' f'' (W1&W2&_) H H' D w b x b' x' Hb; pose proof (g_El G1 (g_wfr G1 w W1) Hb) as Hl.
    apply (v_trans _ IH) with (2 := H _ _ _ _ _ _ Hl); [now apply W2|exact (H' _ _ _ _ _ _ Hb)].
  + intros G s s' f f' (W1&W2&_) (W1'&W2'&_) [E1 E2] H D w b x b' x' Hb; pose proof (proj2 (Et _ G1 _ _ w _ _ _ _ _ _ W1 W1' E1) Hb) as Kb.
    pose proof (g_El G1 (g_wfr G1 w W1) Kb) as Kl; pose proof (g_El G1 (g_wfr G1 w W1') Hb) as Hl.
    apply (v_teq _ IH _ (cd s D w b x)); [now apply W2|now apply W2'|now apply E2|now apply H].
  + intros D G w s f f' (W1&_) H X u b x b' x' Hb; apply (EcF _ G1) in Hb; [|exact W1]; exact (H _ _ _ _ _ _ Hb).
  + intros X D G u w s f (W1&_) H Y y b x b' x' Hb; apply (EcF _ G1) in Hb; [|exact W1]; cbn [rstv rstS cd p2]; rewrite <- assoc; exact (H _ _ _ _ _ _ Hb).
  + intros G s f _ H D w b x b' x' Hb; cbn [rstv]; rewrite idr; exact (H _ _ _ _ _ _ Hb).
  + intros G s a c f g f' g' Hs (H1&H2&H3) Hf Hg; pose proof Hs as (W1&W2&_); split; [|split].
    * intros D w b x b' x' Hb; pose proof (g_El G1 (g_wfr G1 w W1) Hb) as Hl; pose proof (g_Err G1 (g_wfr G1 w W1) Hb) as Hr.
      apply (v_conv _ IH) with (2 := H1 _ _ _ _ _ _ Hb); [now apply W2|now apply Hf|exact (T3 _ _ Hs _ _ _ _ _ _ _ _ Hb (Hg _ _ _ _ _ _ Hr))].
    * intros D w X u b x Hb; apply (v_conv _ IH) with (2 := H2 _ _ _ u _ _ Hb); [apply (g_wfr G2); now apply W2|apply (v_rst _ IH); [now apply W2|now apply Hf]|exact (CV _ _ Hs _ _ Hf _ _ _ u _ _ Hb)].
    * intros D w X u b x Hb; apply (v_conv _ IH) with (2 := H3 _ _ _ u _ _ Hb); [apply (g_wfr G2); now apply W2|apply (v_rst _ IH); [now apply W2|now apply Hg]|exact (CV _ _ Hs _ _ Hg _ _ _ u _ _ Hb)].
Qed.
Arguments v_E {k} _ {G s t v t' v'}. Arguments v_sym {k} _ {G s v v'}. Arguments v_trans {k} _ {G s} v v' v''. Arguments v_teq {k} _ {G} s s' {v v'}.
Arguments v_rst {k} _ {D G} w {s v v'}. Arguments v_comp {k} _ {X D G} u w {s v}. Arguments v_id {k} _ {G s v}. Arguments v_conv {k} _ {G s a b v w} v' w'.
Lemma E_ll k G (s : sem k G) a v b w : wf s -> E s a v b w -> E s a v b v.
Proof.
intros Hs H; pose proof (v_E (goodV _) Hs H) as K; pose proof (v_sym (goodV _) Hs K) as K'.
exact (v_conv (goodV _) v v Hs H (v_trans (goodV _) _ _ _ Hs K K') K').
Qed.
Lemma E_exp k : forall G (s : sem k G) t t1 v t' t1' v', wf s -> [t ⤳* t1] -> [t' ⤳* t1'] -> E s t1 v t1' v' -> E s t v t' v'.
Proof.
induction k as [|st|so k1 IH1 k2 IH2]; intros G s t t1 v t' t1' v' Hs Hr Hr' H; [exact (c_exp Hs _ Hr Hr' H)|split; [exact (cv_exp _ _ _ _ Hr Hr' (proj1 H))|split; [exact (tyv_exp _ _ _ _ _ Hr (proj1 (proj2 H)))|split; [exact (tyv_exp _ _ _ _ _ Hr' (proj1 (proj2 (proj2 H))))|apply H]]]|].
destruct Hs as (W1&W2&W3&W4), H as (H1&H2&H3); split; [|split].
- intros D w b x b' x' Hb; pose proof (g_El (good _) (g_wfr (good _) w W1) Hb) as Hl.
  exact (IH2 _ _ _ _ _ _ _ _ (W2 _ _ _ _ Hl) (redalg_app (R_red _ _ w _ _ Hr)) (redalg_app (R_red _ _ w _ _ Hr')) (H1 _ _ _ _ _ _ Hb)).
- intros D w X u b x Hb; pose proof (R_red _ _ u _ _ (redalg_app (s := so) (u := b) (R_red _ _ w _ _ Hr))) as Q.
  exact (IH2 _ _ _ _ _ _ _ _ (g_wfr (good _) u (W2 _ _ _ _ Hb)) Q Q (H2 _ _ _ _ _ _ Hb)).
- intros D w X u b x Hb; pose proof (R_red _ _ u _ _ (redalg_app (s := so) (u := b) (R_red _ _ w _ _ Hr'))) as Q.
  exact (IH2 _ _ _ _ _ _ _ _ (g_wfr (good _) u (W2 _ _ _ _ Hb)) Q Q (H3 _ _ _ _ _ _ Hb)).
Qed.

(** * Escape and reflection *)
Fixpoint dv k G : val G k := match k with kS => tt | kT _ => @N0 G | kA _ _ k' => fun D _ _ _ => dv k' D end.
Lemma dv_rst k D G (w : D ≤ G) : rstv w (dv k G) = dv k D. Proof. destruct k; reflexivity. Qed.
Lemma esc_neu k : (forall G (s : sem k G) t v t' v', wf s -> E s t v t' v' -> cv t t') /\
  (forall G (s : sem k G) n n', wf s -> N0r n n' -> E s n (dv k G) n' (dv k G)).
Proof.
induction k as [|st|so k1 [IE1 IN1] k2 [IE2 IN2]].
- split; [intros G s t v t' v' H K; exact (c_esc H _ K)|intros G s n n' H [m m' L L' M M' N]; exact (c_exp H _ L L' (c_ne H _ M M' N))].
- split; [intros G s t v t' v' _ H; exact (proj1 H)|intros G s n n' _ H; split; [now apply N0_esc|split; [exact (tyv_N0 _ _ _ _ H)|split; [exact (tyv_N0 _ _ _ _ (N0_sym _ _ H))|apply eqr_refl]]]].
- split.
  + intros G s t f t' f' (W1&W2&_) (H&_).
    assert (H0 : Ok (rstS (nxt G) (dm s)) (tRel 0) (dv k1 _)) by (apply IN1; [now apply (g_wfr (good _))|apply N0_var]).
    specialize (H _ (nxt G) _ _ _ _ H0); apply IE2 in H; [|now apply W2].
    rewrite !R_nxt in H; destruct H as [H]; constructor; exact (eqNf_eta_tLambda _ _ _ H).
  + intros G s n n' (W1&W2&W3&W4) Hn.
    assert (A : forall D (w : D ≤ G) b v b' v' m m', N0r m m' -> E (rstS w (dm s)) b v b' v' -> N0r (tApp (R w m) b so) (tApp (R w m') b' so)).
    { intros D w b v b' v' m m' Hm Hv; apply N0_app; [now apply N0_ren|exact (IE1 _ _ _ _ _ _ (g_wfr (good _) w W1) Hv)]. }
    split; [|split].
    * intros D w b v b' v' Hv; pose proof (g_El (good _) (g_wfr (good _) w W1) Hv) as Hl.
      apply IN2; [now apply W2|now apply (A D w b v b' v')].
    * intros D w X u b v Hv; cbn [dv]; rewrite dv_rst; apply IN2; [apply (g_wfr (good _)); now apply W2|].
      apply N0_ren, (A D w b v b v); [exact (N0_trans _ _ _ Hn (N0_sym _ _ Hn))|exact Hv].
    * intros D w X u b v Hv; cbn [dv]; rewrite dv_rst; apply IN2; [apply (g_wfr (good _)); now apply W2|].
      apply N0_ren, (A D w b v b v); [exact (N0_trans _ _ _ (N0_sym _ _ Hn) Hn)|exact Hv].
Qed.
Definition esc {k G} s t v t' v' := proj1 (esc_neu k) G s t v t' v'.
Definition neu {k G} s n n' := proj2 (esc_neu k) G s n n'.
Lemma okv0 {k G} (s : sem k G) n : wf s -> Ok s (tRel n) (dv k G). Proof. intros H; apply neu; [exact H|apply N0_var]. Qed.

(** * Values up to equivalence, and pairs (term, value) up to equivalence *)
Inductive eqs {G k} (s : sem k G) (v : val G k) : forall k', sem k' G -> val G k' -> Prop :=
  eqsI s' v' : wf s -> wf s' -> eqS s s' -> V s v v' -> eqs s v k s' v'.
Inductive eqp {G k} (s : sem k G) t (v : val G k) : forall k', sem k' G -> term -> val G k' -> Prop :=
  eqpI s' t' v' : wf s -> wf s' -> eqS s s' -> E s t v t' v' -> eqp s t v k s' t' v'.
Lemma eqs_kind G k k' s (v : val G k) s' (v' : val G k') : eqs s v k' s' v' -> k = k'. Proof. now destruct 1. Qed.
Lemma eqs_inv G k (s s' : sem k G) v v' : eqs s v k s' v' -> wf s /\ wf s' /\ eqS s s' /\ V s v v'.
Proof.
intros H.
refine (match H in eqs _ _ k' s0 v0 return forall p : k' = k, wf s /\ wf (eq_rect k' (fun k => sem k G) s0 k p) /\
  eqS s (eq_rect k' (fun k => sem k G) s0 k p) /\ V s v (eq_rect k' (val G) v0 k p) with eqsI _ _ s0 v0 H1 H2 H3 H4 => fun p => _ end eq_refl).
rewrite (UIP_dec kind_dec p eq_refl); cbn; auto.
Qed.
Lemma eqs_v G k (s s' : sem k G) v v' a b : eqs s v k s' v' -> E s a v b v -> E s a v b v'.
Proof. intros H Hb; apply eqs_inv in H as (Hs&_&_&H); exact (v_conv (goodV _) _ _ Hs Hb (v_E (goodV _) Hs Hb) H). Qed.
Lemma eqs_eqp G k k' s (v : val G k) s' (v' : val G k') a b : eqs s v k' s' v' -> E s a v b v -> eqp s a v k' s' b v'.
Proof. intros H Hb; pose proof (eqs_kind _ _ _ _ _ _ _ H); subst k'; pose proof (eqs_v _ _ _ _ _ _ _ _ H Hb) as K; apply eqs_inv in H as (H1&H2&H3&_); now constructor. Qed.
Lemma eqs_E G k k' s (v : val G k) s' (v' : val G k') a b : eqs s v k' s' v' -> E s a v b v -> E s' a v' b v'.
Proof.
intros H Hb; destruct H as [s' v' H1 H2 H3 H4]; apply (g_teq (good _) s); auto; exact (v_conv (goodV _) _ _ H1 Hb H4 H4).
Qed.
Lemma eqs_refl G k (s : sem k G) t v : wf s -> Ok s t v -> eqs s v k s v.
Proof. intros H H'; constructor; auto; [now apply (g_refl (good _))|exact (v_E (goodV _) H H')]. Qed.
Lemma eqs_sym G k k' s (v : val G k) s' (v' : val G k') : eqs s v k' s' v' -> eqs s' v' k s v.
Proof.
destruct 1 as [s' v' H1 H2 H3 H4]; constructor; auto; [now apply (g_sym (good _))|].
apply (v_teq (goodV _) s); auto; now apply (v_sym (goodV _)).
Qed.
Lemma eqs_trans G k k' k'' s (v : val G k) s' (v' : val G k') s'' (v'' : val G k'') : eqs s v k' s' v' -> eqs s' v' k'' s'' v'' -> eqs s v k'' s'' v''.
Proof.
destruct 1 as [s' v' H1 H2 H3 H4]; destruct 1 as [s'' v'' K1 K2 K3 K4]; constructor; auto; [now apply (g_trans (good _) _ s')|].
apply (v_trans (goodV _) _ v'); auto; apply (v_teq (goodV _) s'); auto; now apply (g_sym (good _)).
Qed.
Lemma eqs_l G k k' s (v : val G k) s' (v' : val G k') : eqs s v k' s' v' -> eqs s v k s v.
Proof. intros H; eapply eqs_trans; [exact H|now apply eqs_sym]. Qed.
Lemma eqs_r G k k' s (v : val G k) s' (v' : val G k') : eqs s v k' s' v' -> eqs s' v' k' s' v'.
Proof. intros H; exact (eqs_l _ _ _ _ _ _ _ (eqs_sym _ _ _ _ _ _ _ H)). Qed.
Lemma eqs_rst D G (w : D ≤ G) k k' s (v : val G k) s' (v' : val G k') : eqs s v k' s' v' -> eqs (rstS w s) (rstv w v) k' (rstS w s') (rstv w v').
Proof. destruct 1; constructor; auto using (g_wfr (good k)); [now apply (g_eqr (good _))|now apply (v_rst (goodV _))]. Qed.
Lemma eqs_comp X D G (u : X ≤ D) (w : D ≤ G) k (s : sem k G) v : eqs s v k s v -> eqs (rstS u (rstS w s)) (rstv u (rstv w v)) k (rstS (u @@ w) s) (rstv (u @@ w) v).
Proof.
intros H; apply eqs_inv in H as (H&_&_&H'); constructor; auto using (g_wfr (good k)), (g_comp (good k)).
apply (v_teq (goodV _) (rstS (u @@ w) s)); auto using (g_wfr (good k)), (v_comp (goodV k)).
apply (g_sym (good _)); auto using (g_wfr (good k)), (g_comp (good k)).
Qed.
Lemma eqs_id G k (s : sem k G) v : eqs s v k s v -> eqs (rstS idw s) (rstv idw v) k s v.
Proof.
intros H; apply eqs_inv in H as (H&_&_&H'); constructor; auto using (g_wfr (good k)), (g_id (good k)).
apply (v_teq (goodV _) s); auto using (g_wfr (good k)), (v_id (goodV k)).
apply (g_sym (good _)); auto using (g_wfr (good k)), (g_id (good k)).
Qed.
Lemma eqs_dv G k (s s' : sem k G) : wf s -> wf s' -> eqS s s' -> eqs s (dv k G) k s' (dv k G).
Proof. intros H H' He; constructor; auto; exact (v_E (goodV _) H (okv0 s 0 H)). Qed.

Lemma eqp_eqs G k k' s t (v : val G k) s' t' (v' : val G k') : eqp s t v k' s' t' v' -> eqs s v k' s' v'.
Proof. destruct 1 as [s' t' v' H1 H2 H3 H4]; constructor; auto; exact (v_E (goodV _) H1 H4). Qed.
Lemma eqp_E G k k' s t (v : val G k) s' t' (v' : val G k') : eqp s t v k' s' t' v' -> E s t v t' v.
Proof. destruct 1 as [s' t' v' H1 H2 H3 H4]; exact (E_ll _ _ _ _ _ _ _ H1 H4). Qed.
Lemma eqp_kind G k k' s t (v : val G k) s' t' (v' : val G k') : eqp s t v k' s' t' v' -> k = k'. Proof. now destruct 1. Qed.
Lemma eqp_refl G k (s : sem k G) t v : wf s -> Ok s t v -> eqp s t v k s t v.
Proof. intros H H'; constructor; auto; now apply (g_refl (good _)). Qed.
Lemma eqp_sym G k k' s t (v : val G k) s' t' (v' : val G k') : eqp s t v k' s' t' v' -> eqp s' t' v' k s t v.
Proof. destruct 1; constructor; auto; [now apply (g_sym (good _))|]; apply (g_teq (good _) s); auto; now apply (g_Esym (good _)). Qed.
Lemma eqp_trans G k k' k'' s t (v : val G k) s' t' (v' : val G k') s'' t'' (v'' : val G k'') :
  eqp s t v k' s' t' v' -> eqp s' t' v' k'' s'' t'' v'' -> eqp s t v k'' s'' t'' v''.
Proof.
destruct 1 as [s' t' v' H1 H2 H3 H4]; destruct 1 as [s'' t'' v'' K1 K2 K3 K4]; constructor; auto; [now apply (g_trans (good _) _ s')|].
apply (g_Etrans (good _) _ _ t' v'); auto; apply (g_teq (good _) s'); auto; now apply (g_sym (good _)).
Qed.
Lemma eqp_rst D G (w : D ≤ G) k k' s t (v : val G k) s' t' (v' : val G k') : eqp s t v k' s' t' v' -> eqp (rstS w s) (R w t) (rstv w v) k' (rstS w s') (R w t') (rstv w v').
Proof. destruct 1; constructor; auto using (g_wfr (good k)); [now apply (g_eqr (good _))|now apply (g_Er (good _))]. Qed.

(** semantic kinds up to equivalence *)
Inductive eqI {G k} (s : sem k G) : forall k', sem k' G -> Prop := eqIi s' : wf s -> wf s' -> eqS s s' -> eqI s k s'.
Lemma eqI_refl G k (s : sem k G) : wf s -> eqI s k s.
Proof. intros H; constructor; auto; now apply (g_refl (good _)). Qed.
Lemma eqI_sym G k k' (s : sem k G) (s' : sem k' G) : eqI s k' s' -> eqI s' k s.
Proof. destruct 1; constructor; auto; now apply (g_sym (good _)). Qed.
Lemma eqI_trans G k k' k'' (s : sem k G) (s' : sem k' G) (s'' : sem k'' G) : eqI s k' s' -> eqI s' k'' s'' -> eqI s k'' s''.
Proof. destruct 1 as [s' H1 H2 H3]; destruct 1 as [s'' K1 K2 K3]; constructor; auto; now apply (g_trans (good _) _ s'). Qed.
Lemma eqI_inv G k (s s' : sem k G) : eqI s k s' -> wf s /\ wf s' /\ eqS s s'.
Proof.
intros H.
refine (match H in eqI _ k' s0 return forall p : k' = k, wf s /\ wf (eq_rect k' (fun k => sem k G) s0 k p) /\
  eqS s (eq_rect k' (fun k => sem k G) s0 k p) with eqIi _ s0 H1 H2 H3 => fun p => _ end eq_refl).
rewrite (UIP_dec kind_dec p eq_refl); cbn; auto.
Qed.
Lemma eqI_kind G k k' (s : sem k G) (s' : sem k' G) : eqI s k' s' -> k = k'. Proof. now destruct 1. Qed.
Lemma eqI_wr G k k' (s : sem k G) (s' : sem k' G) : eqI s k' s' -> wf s'. Proof. now destruct 1. Qed.
Lemma eqI_rst D G (w : D ≤ G) k k' (s : sem k G) (s' : sem k' G) : eqI s k' s' -> eqI (rstS w s) k' (rstS w s').
Proof. destruct 1; constructor; auto using (g_wfr (good k)); now apply (g_eqr (good _)). Qed.

(** application of values *)
Section App.
Context {G so k k'} (s : sem (kA so k k') G) (Hs : wf s).
Lemma dm_wf : wf (dm s). Proof. exact (proj1 Hs). Qed.
Lemma E_id b v b' v' : E (dm s) b v b' v' -> E (rstS idw (dm s)) b v b' v'. Proof. apply (Ei _ (good k)), dm_wf. Qed.
Lemma app_wf b v : Ok (dm s) b v -> wf (cd s G idw b v). Proof. intros H; now apply Hs, E_id. Qed.
Lemma app_E t f t' f' b v b' v' : E s t f t' f' -> E (dm s) b v b' v' -> E (cd s G idw b v) (tApp t b so) (f G idw b v) (tApp t' b' so) (f' G idw b' v').
Proof. intros (H&_) Hb; rewrite <- (R_id G t), <- (R_id G t'); now apply H, E_id. Qed.
Lemma app_nat t f D (w : D ≤ G) b v : Ok s t f -> Ok (dm s) b v ->
  eqs (rstS w (cd s G idw b v)) (rstv w (f G idw b v)) k' (cd s D w (R w b) (rstv w v)) (f D w (R w b) (rstv w v)).
Proof.
intros (H1&H2&H3) Hb; pose proof (E_id _ _ _ _ Hb) as Hb'.
pose proof (Er' _ (good k) _ _ _ w idw _ _ _ _ _ dm_wf Hb') as Hb2; rewrite idr in Hb2.
destruct Hs as (W1&W2&W3&W4).
pose proof (W4 G idw D w b v Hb') as K; pose proof (H2 G idw D w b v Hb') as K'; rewrite idr in K, K'.
apply eqsI; [apply (g_wfr (good _)); now apply W2|now apply W2|exact K|apply (v_E (goodV _)) with (2 := K'); apply (g_wfr (good _)); now apply W2].
Qed.
Lemma app_eq s' f f' b v b' v' : eqs s f (kA so k k') s' f' -> E (dm s) b v b' v' ->
  eqs (cd s G idw b v) (f G idw b v) k' (cd s' G idw b' v') (f' G idw b' v').
Proof.
intros H Hb; apply eqs_inv in H as (_&H2&(E1&E2)&E3).
pose proof (E_id _ _ _ _ Hb) as Kb; pose proof (g_El (good _) dm_wf Hb) as Hl.
assert (Hr : Ok (rstS idw (dm s')) b' v').
{ apply (Et _ (good _) _ _ idw (dm s) (dm s')); [exact dm_wf|exact (proj1 H2)|exact E1|exact (g_Err (good _) (g_wfr (good _) idw dm_wf) Kb)]. }
apply eqsI; [now apply app_wf|now apply H2|exact (E2 _ _ _ _ _ _ Kb)|exact (E3 _ _ _ _ _ _ Kb)].
Qed.
End App.


(** * Environments *)
Record ent (G : context) := Ent { et : term; ek : kind; es : sem ek G; ev : val G ek }.
Arguments Ent {G}. Arguments et {G}. Arguments ek {G}. Arguments es {G}. Arguments ev {G}.
Definition okE {G} (e : ent G) := wf (es e) /\ Ok (es e) (et e) (ev e).
Definition eqE {G} (e e' : ent G) := eqp (es e) (et e) (ev e) (ek e') (es e') (et e') (ev e').
Definition rstE {D G} (w : D ≤ G) (e : ent G) : ent D := Ent (R w (et e)) (ek e) (rstS w (es e)) (rstv w (ev e)).
Definition env G := nat -> ent G.
Definition cons {G} (e : ent G) (r : env G) : env G := fun n => match n with 0 => e | S n => r n end.
Definition rste {D G} (w : D ≤ G) (r : env G) : env D := fun n => rstE w (r n).
Definition sub {G} (r : env G) : nat -> term := fun n => et (r n).
Definition inst {G} (r : env G) (t : term) := subst_term (sub r) t.
Definition okenv {G} (r : env G) := forall n, okE (r n).
Definition numE {G} m : ent G := Ent m kS Nr tt.
Definition ext {G} (o : option term) (r : env G) : env G := match o with None => r | Some m => cons (numE m) r end.
Definition oko (o : option term) := match o with None => True | Some m => natr m m end.

Lemma okE_num G m : natr m m -> okE (@numE G m). Proof. intros H; split; [apply Nr_wf|exact H]. Qed.
Lemma eqE_refl G (e : ent G) : okE e -> eqE e e. Proof. intros [H H']; now apply eqp_refl. Qed.
Lemma eqE_sym G (e e' : ent G) : eqE e e' -> eqE e' e. Proof. apply eqp_sym. Qed.
Lemma eqE_trans G (e e' e'' : ent G) : eqE e e' -> eqE e' e'' -> eqE e e''. Proof. apply eqp_trans. Qed.
Lemma eqE_rst D G (w : D ≤ G) (e e' : ent G) : eqE e e' -> eqE (rstE w e) (rstE w e'). Proof. apply eqp_rst. Qed.
Lemma okE_rst D G (w : D ≤ G) (e : ent G) : okE e -> okE (rstE w e).
Proof. intros [H H']; split; [now apply (g_wfr (good _))|now apply (g_Er (good _))]. Qed.
Lemma rstE_comp X D G (u : X ≤ D) (w : D ≤ G) (e : ent G) : okE e -> eqE (rstE u (rstE w e)) (rstE (u @@ w) e).
Proof.
intros H; pose proof (proj2 (okE_rst _ _ u _ (okE_rst _ _ w _ H))) as K; destruct H as [H H']; unfold eqE; cbn in *; rewrite <- R_comp.
apply eqs_eqp; [|exact K]; apply eqs_comp; now apply (eqs_refl _ _ _ (et e)).
Qed.
Lemma rstE_id G (e : ent G) : okE e -> eqE (rstE idw e) e.
Proof.
intros H; pose proof (proj2 (okE_rst _ _ idw _ H)) as K; destruct H as [H H']; unfold eqE; cbn in *; rewrite R_id in *.
apply eqs_eqp; [|exact K]; apply eqs_id; now apply (eqs_refl _ _ _ (et e)).
Qed.
Lemma okenv_rst D G (w : D ≤ G) (r : env G) : okenv r -> okenv (rste w r). Proof. intros H n; apply okE_rst, H. Qed.
Lemma okenv_cons G e (r : env G) : okE e -> okenv r -> okenv (cons e r). Proof. intros H Hr [|n]; [exact H|apply Hr]. Qed.
Lemma okenv_ext G o (r : env G) : oko o -> okenv r -> okenv (ext o r).
Proof. intros Ho H; destruct o; [apply okenv_cons; [now apply okE_num|exact H]|exact H]. Qed.
Lemma okE_ent D G (w : D ≤ G) k (d : sem k G) b v : wf d -> Ok (rstS w d) b v -> okE (Ent b k (rstS w d) v).
Proof. intros H H'; split; [now apply (g_wfr (good _))|exact H']. Qed.

(** related environments; [REN]: up to a weakening and a renaming *)
Definition sim {G} (r r' : env G) := forall n, eqE (r n) (r' n).
Definition REN {D G} (w : D ≤ G) (x : nat -> nat) (r : env G) (r' : env D) := forall n, eqE (rstE w (r n)) (r' (x n)).
Lemma sim_refl G (r : env G) : okenv r -> sim r r. Proof. intros H n; apply eqE_refl, H. Qed.
Lemma sim_REN G (r r' : env G) : okenv r -> sim r r' -> REN idw id r r'. Proof. intros H H' n; exact (eqE_trans _ _ _ _ (rstE_id _ _ (H n)) (H' n)). Qed.
Lemma sim_cons G e e' (r r' : env G) : eqE e e' -> sim r r' -> sim (cons e r) (cons e' r'). Proof. intros H H' [|n]; [exact H|apply H']. Qed.
Lemma sim_rst D G (w : D ≤ G) (r r' : env G) : sim r r' -> sim (rste w r) (rste w r'). Proof. intros H n; apply eqE_rst, H. Qed.
Lemma inst_x D x (r' : env D) t : inst r' (ren_term x t) = inst (fun n => r' (x n)) t.
Proof. unfold inst; rewrite renSubst_term; now apply ext_term. Qed.
Lemma inst_rst D G (w : D ≤ G) (r : env G) t : inst (rste w r) t = R w (inst r t).
Proof. unfold inst, R; rewrite substRen_term; now apply ext_term. Qed.

(** a term whose instances are related in all related environments *)
Definition STB {k G} (r : env G) t (s : sem k G) (v : val G k) := Ok s (inst r t) v /\
  forall D (w : D ≤ G) r', sim (rste w r) r' -> E (rstS w s) (R w (inst r t)) (rstv w v) (inst r' t) (rstv w v).
Lemma STB_eqs G (r : env G) t k s v k' s' v' : STB (k := k) r t s v -> eqs s v k' s' v' -> STB r t s' v'.
Proof.
intros [H1 H2] He; split; [exact (eqs_E _ _ _ _ _ _ _ _ _ He H1)|]; intros D w r' Hr.
exact (eqs_E _ _ _ _ _ _ _ _ _ (eqs_rst _ _ w _ _ _ _ _ _ He) (H2 _ _ _ Hr)).
Qed.
Lemma REN_step X D G (u : X ≤ D) (w : D ≤ G) x (r : env G) r' r1 : okenv r -> REN w x r r' -> sim (rste u r') r1 -> sim (rste (u @@ w) r) (fun n => r1 (x n)).
Proof. intros Hr H H1 n; exact (eqE_trans _ _ _ _ (eqE_sym _ _ _ (rstE_comp _ _ _ u w _ (Hr n))) (eqE_trans _ _ _ _ (eqE_rst _ _ u _ _ (H n)) (H1 (x n)))). Qed.
(* the same with an arbitrary map between environments *)
Lemma STB_gen D G (w : D ≤ G) r r' t t' k s v : okenv r -> wf s -> STB (k := k) r t s v ->
  (forall X (u : X ≤ D) r1, sim (rste u r') r1 -> exists r2, sim (rste (u @@ w) r) r2 /\ inst r1 t' = inst r2 t) -> okenv r' ->
  STB r' t' (rstS w s) (rstv w v).
Proof.
intros Hr Hs [H1 H2] Hm Hr'; pose proof (g_wfr (good _) w Hs) as Hsw.
pose proof (eqs_refl _ _ _ _ _ Hs H1) as Hv.
assert (B : forall X (u : X ≤ D) r1, sim (rste u r') r1 -> E (rstS u (rstS w s)) (R u (R w (inst r t))) (rstv u (rstv w v)) (inst r1 t') (rstv u (rstv w v))).
{ intros X u r1 Hu; destruct (Hm X u r1 Hu) as (r2&K1&K2); rewrite K2, R_comp.
  exact (eqs_E _ _ _ _ _ _ _ _ _ (eqs_sym _ _ _ _ _ _ _ (eqs_comp _ _ _ u w _ _ _ Hv)) (H2 _ _ _ K1)). }
assert (A : E (rstS w s) (R w (inst r t)) (rstv w v) (inst r' t') (rstv w v)).
{ pose proof (B D idw (rste idw r') (sim_refl _ _ (okenv_rst _ _ idw _ Hr'))) as K; rewrite R_id, inst_rst, R_id in K.
  exact (eqs_E _ _ _ _ _ _ _ _ _ (eqs_id _ _ _ _ (eqs_rst _ _ w _ _ _ _ _ _ Hv)) K). }
split; [exact (g_Err (good _) Hsw A)|]; intros X u r1 Hu; pose proof (g_wfr (good _) u Hsw) as Hsu.
exact (g_Etrans (good _) _ _ _ _ _ _ Hsu (g_Esym (good _) Hsu (g_Er (good _) u Hsw A)) (B X u r1 Hu)).
Qed.
Lemma STB_ren D G (w : D ≤ G) x r r' t k s v k' s' v' : okenv r -> okenv r' -> wf s -> REN w x r r' -> STB (k := k) r t s v ->
  eqs (rstS w s) (rstv w v) k' s' v' -> STB r' (ren_term x t) s' v'.
Proof.
intros Hr Hr' Hs H Ht He; refine (STB_eqs _ _ _ _ _ _ _ _ _ _ He); apply (STB_gen _ _ w r _ t); auto.
intros X u r1 Hu; exists (fun n => r1 (x n)); split; [now apply (REN_step _ _ _ u w x r r')|apply inst_x].
Qed.
Definition NRS {G} (r : env G) n := STB (k := kS) r n (@Nr G) tt.
Definition CVS {G} (r : env G) t := STB (k := kS) r t (@Cv G) tt.
Lemma sem_eqs G (s : sem kS G) : wf s -> eqs s tt kS s tt.
Proof. intros H; constructor; [exact H|exact H|apply eqr_refl|exact I]. Qed.
Lemma NRS_ren D G (w : D ≤ G) x r r' t : okenv r -> okenv r' -> REN w x r r' -> NRS r t -> NRS r' (ren_term x t).
Proof. intros Hr Hr' H Ht; apply (STB_ren _ _ w x r r' t kS _ _ kS _ _ Hr Hr' (Nr_wf G) H Ht), (sem_eqs _ (@Nr D)), Nr_wf. Qed.
Lemma CVS_ren D G (w : D ≤ G) x r r' t : okenv r -> okenv r' -> REN w x r r' -> CVS r t -> CVS r' (ren_term x t).
Proof. intros Hr Hr' H Ht; apply (STB_ren _ _ w x r r' t kS _ _ kS _ _ Hr Hr' (Cv_cand G) H Ht), (sem_eqs _ (@Cv D)), Cv_cand. Qed.

(** * Reduction of closures *)
Definition sh (o : option term) (t : term) := match o with None => t | Some _ => shf t end.
Inductive red {G} (r : env G) : term -> option term -> term -> Prop :=
| rBeta A s t a : red r (tApp (tLambda A s t) a s) None (t[a..])
| rApp f o f' u s : red r f o f' -> red r (tApp f u s) o (tApp f' (sh o u) s)
| rZ P a b n : NRS r n -> [inst r n ⤳* tZero] -> red r (tNatElim set P a b n) None a
| rS P a b n m : NRS r n -> [inst r n ⤳* tSucc m] -> red r (tNatElim set P a b n) (Some m)
    (tApp (tApp (shf b) (tRel 0) set) (tNatElim set (ren_term (upRen_term_term shift) P) (shf a) (shf b) (tRel 0)) set).
Lemma red_det G (r : env G) A o A' : red r A o A' -> forall o' A'', red r A o' A'' -> o = o' /\ A' = A''.
Proof.
induction 1; intros o' A'' H'; inversion H'; subst; try (split; reflexivity).
all: try match goal with H : red _ (tLambda _ _ _) _ _ |- _ => solve [inversion H] end.
1: match goal with K : red _ f _ _ |- _ => destruct (IHred _ _ K); now subst end.
all: match goal with K : [inst _ _ ⤳* ?a], K' : [inst _ _ ⤳* ?b] |- _ => assert_fails (constr_eq a b);
  pose proof (wh_det _ _ _ K K' ltac:(constructor) ltac:(constructor)) as e; inversion e; now subst | _ => now split end.
Qed.
Lemma red_ok G (r : env G) A o A' : red r A o A' -> oko o.
Proof.
induction 1 as [| |P a b n Hn H|P a b n m Hn H]; cbn; auto.
destruct Hn as [Hn _]; destruct (natr_S _ _ _ Hn H) as (m'&[K]&Hm).
pose proof (wh_det _ _ _ H K ltac:(constructor) ltac:(constructor)) as e; injection e; intros; now subst.
Qed.
(* reduction of closures is weak-head reduction of the instances *)
Lemma red_inst G (r : env G) A o A' : red r A o A' -> inhabited ([inst r A ⤳* inst (ext o r) A']).
Proof.
induction 1 as [A s t a|f o f' u s H [IH]|P a b n Hn H|P a b n m Hn H]; constructor.
- replace (inst (ext None r) t[a..]) with ((subst_term (up_term_term (sub r)) t)[(inst r a)..]) by (unfold inst; now asimpl).
  apply redalg_one_step; constructor.
- replace (inst (ext o r) (tApp f' (sh o u) s)) with (tApp (inst (ext o r) f') (inst r u) s); [now apply (redalg_app (s := s) (u := inst r u))|].
  destruct o; [|reflexivity]; cbn; f_equal; unfold inst; rewrite renSubst_term; now apply ext_term.
- etransitivity; [exact (redalg_natElim H)|]; apply redalg_one_step; constructor.
- etransitivity; [exact (redalg_natElim H)|].
  replace (inst (ext (Some m) r) _) with (tApp (tApp (inst r b) m set) (tNatElim set (subst_term (up_term_term (sub r)) P) (inst r a) (inst r b) m) set).
  + apply redalg_one_step; constructor.
  + unfold inst; cbn; rewrite !renSubst_term; f_equal; f_equal; apply ext_term; intros [|q]; reflexivity.
Qed.

Definition shr (o : option term) x := match o with None => x | Some _ => upRen_term_term x end.
Inductive orel {D G} (w : D ≤ G) : option term -> option term -> Prop :=
| oN : orel w None None | oS m m' : natr (R w m) m' -> orel w (Some m) (Some m').
Lemma REN_cons D G (w : D ≤ G) x r r' e e' : REN w x r r' -> eqE (rstE w e) e' -> REN w (upRen_term_term x) (cons e r) (cons e' r').
Proof. intros H He [|n]; [exact He|exact (H n)]. Qed.
Lemma REN_ext D G (w : D ≤ G) x r r' o o' : REN w x r r' -> orel w o o' -> REN w (shr o x) (ext o r) (ext o' r').
Proof.
intros H [|m m' Hm]; [exact H|]; apply REN_cons; [exact H|].
unfold eqE; cbn; constructor; [apply (g_wfr (good kS) w (s := Nr)), Nr_wf|apply Nr_wf|apply eqr_refl|exact Hm].
Qed.
Lemma shf_ren x t : ren_term (upRen_term_term x) (shf t) = shf (ren_term x t).
Proof. rewrite !renRen_term; now apply extRen_term. Qed.
Lemma shf_up_ren x t : ren_term (upRen_term_term (upRen_term_term x)) (ren_term (upRen_term_term shift) t) = ren_term (upRen_term_term shift) (ren_term (upRen_term_term x) t).
Proof. rewrite !renRen_term; apply extRen_term; now intros [|?]. Qed.
Lemma shf_up2_ren x t : ren_term (upRen_term_term (upRen_term_term (upRen_term_term x))) (ren_term (upRen_term_term (upRen_term_term shift)) t) =
  ren_term (upRen_term_term (upRen_term_term shift)) (ren_term (upRen_term_term (upRen_term_term x)) t).
Proof. rewrite !renRen_term; apply extRen_term; now intros [|[|n]]. Qed.
Lemma STB_rel D G (w : D ≤ G) x r r' t : okenv r -> REN w x r r' -> NRS r t -> natr (R w (inst r t)) (inst r' (ren_term x t)).
Proof. intros Hr H [_ Ht]; rewrite inst_x; exact (Ht D w (fun n => r' (x n)) H). Qed.
Lemma red_ren D G (w : D ≤ G) x r r' A o A' : okenv r -> okenv r' -> REN w x r r' -> red r A o A' ->
  exists o', orel w o o' /\ red r' (ren_term x A) o' (ren_term (shr o x) A').
Proof.
intros Hr Hr' H; induction 1 as [A s t a|f o f' u s Hf (o'&IH1&IH2)|P a b n Hn K|P a b n m Hn K].
- exists None; split; [constructor|]; cbn [shr].
  replace (ren_term x t[a..]) with ((ren_term (upRen_term_term x) t)[(ren_term x a)..]) by now asimpl.
  constructor.
- exists o'; split; [exact IH1|].
  replace (ren_term (shr o x) (tApp f' (sh o u) s)) with (tApp (ren_term (shr o x) f') (sh o' (ren_term x u)) s); [now constructor|].
  destruct IH1; cbn; now rewrite ?shf_ren.
- exists None; split; [constructor|].
  destruct (natr_Z _ _ (STB_rel _ _ w x r r' n Hr H Hn) (R_red _ _ w _ tZero K)) as [L]; constructor; [now apply (NRS_ren _ _ w x r)|exact L].
- destruct (natr_S _ _ _ (STB_rel _ _ w x r r' n Hr H Hn) (R_red _ _ w _ (tSucc m) K)) as (m'&[L]&Hm).
  exists (Some m'); split; [now constructor|]; cbn [shr].
  replace (ren_term (upRen_term_term x) (tApp (tApp (shf b) (tRel 0) set) (tNatElim set (ren_term (upRen_term_term shift) P) (shf a) (shf b) (tRel 0)) set))
  with (tApp (tApp (shf (ren_term x b)) (tRel 0) set) (tNatElim set (ren_term (upRen_term_term shift) (ren_term (upRen_term_term x) P)) (shf (ren_term x a)) (shf (ren_term x b)) (tRel 0)) set).
  + constructor; [now apply (NRS_ren _ _ w x r)|exact L].
  + cbn; now rewrite !shf_ren, shf_up_ren.
Qed.

(** * Products *)
Definition PiR {so k G} (s : sem (kA so k kS) G) : sem kS G := fun D w t t' => E (rstS w s) t (dv (kA so k kS) D) t' (dv (kA so k kS) D).
Definition pk so k k' := match k' with kS => kS | _ => kA so k k' end.
Definition ps {so k k' G} : sem (kA so k k') G -> sem (pk so k k') G := match k' return sem (kA so k k') G -> sem (pk so k k') G with
| kS => fun s => PiR s | kT _ => fun s => s | kA _ _ _ => fun s => s end.
Lemma PiR_wf so k G (s : sem (kA so k kS) G) : wf s -> wf (PiR s).
Proof.
intros Hs; pose proof (fun D (w : D ≤ G) => g_wfr (good _) w Hs) as Hw.
constructor; unfold PiR.
- intros D w t t'; exact (g_Esym (good _) (Hw D w)).
- intros D w t t' t''; exact (g_Etrans (good _) _ _ _ _ _ _ (Hw D w)).
- intros D w X u t t' H; apply (Ec _ (good _)); [exact Hs|]; pose proof (g_Er (good _) u (Hw D w) H) as K; now rewrite dv_rst in K.
- intros D w t t' H H' Hc; apply neu; [exact (Hw D w)|now apply N0_whne].
- intros D w t t1 t' t1'; exact (E_exp _ _ _ _ _ _ _ _ _ (Hw D w)).
- intros D w t t'; exact (esc _ _ _ _ _ (Hw D w)).
Qed.
(* the usual formulation *)
Lemma PiR_spec so k G (s : sem (kA so k kS) G) : wf s -> forall D (w : D ≤ G) t t', PiR s D w t t' <->
  forall X (u : X ≤ D) b v b' v', E (rstS (u @@ w) (dm s)) b v b' v' -> cd s X (u @@ w) b v X idw (tApp (R u t) b so) (tApp (R u t') b' so).
Proof.
intros Hs D w t t'; pose proof (dm_wf _ Hs) as Hd; split.
- intros [H _] X u b v b' v' Hb; apply (Ec _ (good _)) in Hb; [|exact Hd]; exact (H X u b v b' v' Hb).
- intros H.
  assert (N : forall X (u : X ≤ D) Y (y : Y ≤ X) b v b' v', E (rstS u (dm (rstS w s))) b v b' v' -> E (rstS u (dm (rstS w s))) b v b v ->
    cd s X (u @@ w) b v Y y (R y (tApp (R u t) b so)) (R y (tApp (R u t') b' so))).
  { intros X u Y y b v b' v' Hb Hl; apply (EcF _ (good _)) in Hb; [|exact Hd]; apply (EcF _ (good _)) in Hl; [|exact Hd].
    pose proof (c_mono (proj1 (proj2 Hs) _ _ _ _ Hl) _ y (H X u b v b' v' Hb)) as K; now rewrite idr in K. }
  split; [|split].
  + intros X u b v b' v' Hb; apply (EcF _ (good _)) in Hb; [|exact Hd]; exact (H X u b v b' v' Hb).
  + intros X u Y y b v Hb; pose proof (N X u Y y b v b v Hb Hb) as K; apply (EcF _ (good _)) in Hb; [|exact Hd].
    pose proof (c_sym (proj1 (proj2 Hs) _ _ _ _ Hb) _ K) as K'; pose proof (c_trans (proj1 (proj2 Hs) _ _ _ _ Hb) _ _ K K') as K2.
    red; cbn; unfold rst; rewrite idl; exact K2.
  + intros X u Y y b v Hb; pose proof (N X u Y y b v b v Hb Hb) as K; apply (EcF _ (good _)) in Hb; [|exact Hd].
    pose proof (c_sym (proj1 (proj2 Hs) _ _ _ _ Hb) _ K) as K'; pose proof (c_trans (proj1 (proj2 Hs) _ _ _ _ Hb) _ _ K' K) as K2.
    red; cbn; unfold rst; rewrite idl; exact K2.
Qed.
Lemma ps_wf so k k' G (s : sem (kA so k k') G) : wf s -> wf (ps s).
Proof. destruct k'; [apply PiR_wf|auto|auto]. Qed.
Lemma ps_I so k k' G (s s' : sem (kA so k k') G) : eqI s _ s' -> eqI (ps s) _ (ps s').
Proof.
intros H; destruct k'; try exact H; apply eqI_inv in H as (H1&H2&H3); constructor; [now apply PiR_wf|now apply PiR_wf|].
intros D w t t'; exact (Et _ (good _) _ _ w _ _ _ _ _ _ H1 H2 H3).
Qed.
Lemma ps_rst so k k' D G (w : D ≤ G) (s : sem (kA so k k') G) : wf s -> eqI (rstS w (ps s)) _ (ps (rstS w s)).
Proof.
intros H; pose proof (g_wfr (good _) w H) as Hw; destruct k'; try (now apply eqI_refl).
constructor; [apply (g_wfr (good kS)); now apply PiR_wf|now apply PiR_wf|].
intros X u t t'; symmetry; exact (Ec _ (good _) _ _ _ u w s _ _ _ _ H).
Qed.

(** * The logical relation *)
Inductive LR : forall G, env G -> term -> forall k, sem k G -> Prop :=
| lrRed G r A o A' k (s : sem k G) : red r A o A' -> LR G (ext o r) A' k s -> LR G r A k s
| lrSort G r so (s : sem (kT so) G) : LR G r (tSort so) (kT so) s
| lrNat G r (P : sem kS G) : eqr Nr P -> LR G r tNat kS P
| lrPi G r F so B k k' (s : sem (kA so k k') G) k1 (s1 : sem k1 G) : LR G r F k (dm s) ->
    (forall D (w : D ≤ G) b v, Ok (rstS w (dm s)) b v -> LR D (cons (Ent b k (rstS w (dm s)) v) (rste w r)) B k' (cd s D w b v)) ->
    wf s -> eqI (ps s) k1 s1 -> LR G r (tProd F so B) k1 s1
| lrNe G r A so (C : val G (kT so)) (P : sem kS G) : NE G r A (kT so) tt C -> eqr C P -> LR G r A kS P
with NE : forall G, env G -> term -> forall k, sem k G -> val G k -> Prop :=
| neVar G r n k s v : eqs (es (r n)) (ev (r n)) k s v -> NE G r (tRel n) k s v
| neApp G r n u so k k' (s : sem (kA so k k') G) f v s' v' : NE G r n (kA so k k') s f -> VAL G r u k (dm s) v -> STB r u (dm s) v ->
    eqs (cd s G idw (inst r u) v) (f G idw (inst r u) v) k' s' v' -> NE G r (tApp n u so) k' s' v'
| neStk G r P a b n m k (s : sem k G) k' s' v' : NRS r n -> [inst r n ⤳* m] -> whne m -> LR G r P[n..] k s -> CVS r (tNatElim set P a b n) ->
    eqs s (dv k G) k' s' v' -> NE G r (tNatElim set P a b n) k' s' v'
with VAL : forall G, env G -> term -> forall k, sem k G -> val G k -> Prop :=
| vS G r u s v : VAL G r u kS s v
| vP G r u so s (C : val G (kT so)) : LR G r u kS C -> VAL G r u (kT so) s C
| vA G r u so k k' (s : sem (kA so k k') G) (f : val G (kA so k k')) :
    (forall D (w : D ≤ G) b v, Ok (rstS w (dm s)) b v ->
       VAL D (cons (Ent b k (rstS w (dm s)) v) (rste w r)) (tApp (shf u) (tRel 0) so) k' (cd s D w b v) (f D w b v)) ->
    VAL G r u (kA so k k') s f.
Scheme LR_i := Induction for LR Sort Prop with NE_i := Induction for NE Sort Prop with VAL_i := Induction for VAL Sort Prop.
Combined Scheme LR_mut from LR_i, NE_i, VAL_i.

Lemma R_whne D G (w : D ≤ G) t : whne t -> whne (R w t). Proof. intros H; now apply whne_ren_wl. Qed.
Lemma N0_elim s P a b n P' a' b' n' : N0r n n' -> cv (tNatElim s P a b n) (tNatElim s P' a' b' n') -> N0r (tNatElim s P a b n) (tNatElim s P' a' b' n').
Proof.
intros [m m' H H' K K' _] Hc; exists (tNatElim s P a b m) (tNatElim s P' a' b' m');
  [now apply redalg_natElim|now apply redalg_natElim|now constructor|now constructor|].
exact (cv_red _ _ _ _ (redalg_natElim H) (redalg_natElim H') Hc).
Qed.
Lemma STB_stk G (r : env G) P a b n m k (s : sem k G) : wf s -> NRS r n -> [inst r n ⤳* m] -> whne m -> CVS r (tNatElim set P a b n) -> STB r (tNatElim set P a b n) s (dv k G).
Proof.
intros Hs [Hn1 Hn2] Hm Hw [Hc1 Hc2]; split.
- apply neu; [exact Hs|]; apply N0_elim; [exact (natr_N _ _ _ Hn1 Hm Hw)|exact Hc1].
- intros D w r' Hr; rewrite dv_rst; apply neu; [now apply (g_wfr (good _))|].
  apply (N0_elim _ _ _ _ (R w (inst r n)) _ _ _ (inst r' n)); [exact (natr_N _ _ _ (Hn2 D w r' Hr) (R_red _ _ w _ _ Hm) (R_whne _ _ w _ Hw))|exact (Hc2 D w r' Hr)].
Qed.
Lemma STB_var G (r : env G) n : okenv r -> STB r (tRel n) (es (r n)) (ev (r n)).
Proof. intros Hr; split; [apply Hr|]; intros D w r' H; exact (eqp_E _ _ _ _ _ _ _ _ _ (H n)). Qed.
Lemma STB_app G (r : env G) n u so k k' (s : sem (kA so k k') G) f v : wf s -> STB r n s f -> STB r u (dm s) v ->
  STB r (tApp n u so) (cd s G idw (inst r u) v) (f G idw (inst r u) v).
Proof.
intros Hs [Hn1 Hn2] [Hu1 Hu2]; split; [exact (app_E s Hs _ _ _ _ _ _ _ _ Hn1 Hu1)|]; intros D w r' Hr.
pose proof (g_wfr (good _) w Hs) as Hsw; pose proof (g_Er (good _) w (dm_wf _ Hs) Hu1) as Hl.
pose proof (app_E (rstS w s) Hsw _ _ _ _ _ _ _ _ (Hn2 D w r' Hr) (Hu2 D w r' Hr)) as K.
pose proof (app_nat s Hs _ _ _ w _ _ Hn1 Hu1) as He.
cbn [rstS rstv cd p2] in K; rewrite idl in K.
refine (eqs_E _ _ _ _ _ _ _ _ _ (eqs_sym _ _ _ _ _ _ _ He) _).
refine (E_ll _ _ _ _ _ _ _ _ K); now apply Hs.
Qed.

Theorem LR_NE_wf :
  (forall G r A k s, LR G r A k s -> okenv r -> wf s) /\
  (forall G r t k s v, NE G r t k s v -> okenv r -> wf s /\ STB r t s v) /\
  (forall G r t k s v, VAL G r t k s v -> True).
Proof.
apply LR_mut; try easy.
- intros G r A o A' k s H _ IH Hr; apply IH, okenv_ext; [now apply (red_ok _ _ _ _ _ H)|exact Hr].
- intros; exact I.
- intros G r P HP _; apply (isCand_ext _ _ _ HP), Nr_wf.
- intros G r F so B k k' s k1 s1 _ _ _ _ _ He _; exact (eqI_wr _ _ _ _ _ He).
- intros G r A so C P _ IH HC Hr; destruct (IH Hr) as [_ [K _]]; exact (isCand_ext _ _ _ HC (proj1 (proj1 (proj2 K)))).
- intros G r n k s v H Hr; destruct (Hr n) as [H1 H2]; split; [now destruct H|].
  exact (STB_eqs _ _ _ _ _ _ _ _ _ (STB_var _ _ _ Hr) H).
- intros G r n u so k k' s f v s' v' _ IH _ _ Hu H Hr; destruct (IH Hr) as [H1 H2]; split; [now destruct H|].
  exact (STB_eqs _ _ _ _ _ _ _ _ _ (STB_app _ _ _ _ _ _ _ _ _ _ H1 H2 Hu) H).
- intros G r P a b n m k s k' s' v' Hn Hm Hw _ IH Hc H Hr; split; [now destruct H|].
  exact (STB_eqs _ _ _ _ _ _ _ _ _ (STB_stk _ _ _ _ _ _ _ _ _ (IH Hr) Hn Hm Hw Hc) H).
Qed.
Definition LR_wf G r A k s H := proj1 LR_NE_wf G r A k s H.
Definition NE_ok G r t k s v H := proj1 (proj2 LR_NE_wf) G r t k s v H.

(** * Transport: renaming, restriction, equivalence, and passing to a related environment, all at once *)
Lemma eqE_ent G k (d d' : sem k G) b v b' v' : wf d -> wf d' -> eqS d d' -> E d b v b' v' -> eqE (Ent b k d v) (Ent b' k d' v').
Proof. intros H H' He Hb; now constructor. Qed.
Lemma REN_under D G (w : D ≤ G) x r r' X (u : X ≤ D) k (d : sem k G) d' b v :
  okenv r -> REN w x r r' -> wf d -> wf d' -> eqS (rstS w d) d' -> Ok (rstS (u @@ w) d) b v ->
  REN idw (upRen_term_term x) (cons (Ent b k (rstS (u @@ w) d) v) (rste (u @@ w) r)) (cons (Ent b k (rstS u d') v) (rste u r')).
Proof.
intros Hr H Hd Hd' Hdd Hb; apply REN_cons.
- intros n; eapply eqE_trans; [apply rstE_id, okE_rst, Hr|].
  eapply eqE_trans; [apply eqE_sym, rstE_comp, Hr|apply eqE_rst, H].
- eapply eqE_trans; [apply rstE_id; now apply okE_ent|].
  apply eqE_ent; [now apply (g_wfr (good _))|now apply (g_wfr (good _))| |exact Hb].
  apply (g_trans (good _) _ (rstS u (rstS w d))); auto using (g_wfr (good k)).
  + apply (g_sym (good _)); auto using (g_wfr (good k)); now apply (g_comp (good _)).
  + apply (g_eqr (good _)); auto using (g_wfr (good k)).
Qed.
Lemma ok_back k D G (w : D ≤ G) X (u : X ≤ D) (d : sem k G) d' b v : wf d -> wf d' -> eqS (rstS w d) d' -> Ok (rstS u d') b v -> Ok (rstS (u @@ w) d) b v.
Proof.
intros Hd Hd' He Hb; apply (EcF _ (good _)); [|exact Hd].
apply (Et _ (good _) _ _ u (rstS w d) d'); auto using (g_wfr (good k)).
Qed.

Theorem renaming :
  (forall G r A k s, LR G r A k s -> forall D (w : D ≤ G) x r' s', okenv r -> okenv r' -> REN w x r r' -> eqS (rstS w s) s' -> wf s' -> LR D r' (ren_term x A) k s') /\
  (forall G r t k s v, NE G r t k s v -> forall D (w : D ≤ G) x r' k' s' v', okenv r -> okenv r' -> REN w x r r' ->
     eqs (rstS w s) (rstv w v) k' s' v' -> NE D r' (ren_term x t) k' s' v') /\
  (forall G r t k s v, VAL G r t k s v -> forall D (w : D ≤ G) x r' s' v', okenv r -> okenv r' -> REN w x r r' -> wf s ->
     eqs (rstS w s) (rstv w v) k s' v' -> VAL D r' (ren_term x t) k s' v').
Proof.
apply LR_mut.
- intros G r A o A' k s Hred _ IH D w x r' s' Hr Hr' H Hs Hw.
  destruct (red_ren _ _ w x r r' _ _ _ Hr Hr' H Hred) as (o'&Ho&Hred').
  eapply lrRed; [exact Hred'|].
  apply (IH _ w); [exact (okenv_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr)|exact (okenv_ext _ _ _ (red_ok _ _ _ _ _ Hred') Hr')|now apply REN_ext|exact Hs|exact Hw].
- intros; constructor.
- intros G r P HP D w x r' P' _ _ _ Hs _; constructor; eapply eqr_trans; [|exact Hs]; intros X u t t'; exact (HP X (u @@ w) t t').
- intros G r F so B k k' s k1 s1 HF IHF HB IHB Hs He D w x r' s' Hr Hr' H Hs' Hw'.
  pose proof (LR_wf _ _ _ _ _ HF Hr) as Hd.
  pose proof (g_wfr (good _) w Hs) as Hsw; pose proof (g_wfr (good _) w Hd) as Hdw.
  apply (lrPi _ _ _ _ _ _ _ (rstS w s)); [| |exact Hsw|].
  + apply (IHF _ w); auto; now apply (g_refl (good _)).
  + intros X u b v Hb; pose proof (ok_back _ _ _ w _ u (dm s) (rstS w (dm s)) b v Hd Hdw (g_refl (good _) Hdw) Hb) as Hb'.
    assert (Hc : wf (cd s X (u @@ w) b v)) by now apply Hs.
    apply (IHB _ _ _ _ Hb' _ idw); [apply okenv_cons, okenv_rst, Hr; now apply okE_ent|apply okenv_cons, okenv_rst, Hr'; now apply okE_ent| | |exact Hc].
    * apply REN_under; auto; now apply (g_refl (good _)).
    * now apply (g_id (good _)).
  + eapply eqI_trans; [apply eqI_sym, ps_rst, Hs|]; eapply eqI_trans; [apply eqI_rst, He|].
    constructor; [apply (g_wfr (good _)), (eqI_wr _ _ _ _ _ He)|exact Hw'|exact Hs'].
- intros G r A so C P HN IH HC D w x r' Q Hr Hr' H Hs Hw.
  apply (lrNe _ _ _ so (rst w C)); [|eapply eqr_trans; [|exact Hs]; intros X u t t'; apply HC].
  destruct (NE_ok _ _ _ _ _ _ HN Hr) as [H1 [H2 _]].
  apply (IH _ w); auto; apply (eqs_rst _ _ w _ _ _ _ _ _ (eqs_refl _ _ _ _ _ H1 H2)).
- intros G r n k s v Hv D w x r' k' s' v' Hr Hr' H Hv'; cbn; constructor.
  eapply eqs_trans; [apply eqs_sym; exact (eqp_eqs _ _ _ _ _ _ _ _ _ (H n))|]; eapply eqs_trans; [apply eqs_rst, Hv|exact Hv'].
- intros G r n u so k k' s f v s1 v1 Hn IHn _ IHu Hu He D w x r' k2 s2 v2 Hr Hr' H Hv'; cbn.
  pose proof (eqs_kind _ _ _ _ _ _ _ Hv'); subst k2.
  destruct (NE_ok _ _ _ _ _ _ Hn Hr) as [Hs [Hf _]].
  pose proof (dm_wf _ Hs) as Hd; pose proof (g_wfr (good _) w Hs) as Hsw; pose proof (g_wfr (good _) w Hd) as Hdw.
  pose proof (eqs_refl _ _ _ _ _ Hdw (g_Er (good _) w Hd (proj1 Hu))) as Hvv.
  pose proof (eqs_refl _ _ _ _ _ Hsw (g_Er (good _) w Hs Hf)) as Hff.
  assert (Hu' : STB r' (ren_term x u) (dm (rstS w s)) (rstv w v)) by exact (STB_ren _ _ w x r r' u _ _ _ _ _ _ Hr Hr' Hd H Hu Hvv).
  apply (neApp _ _ _ _ _ k k' (rstS w s) (rstv w f) (rstv w v)); [| |exact Hu'|].
  + apply (IHn _ w); auto.
  + apply (IHu _ w); auto.
  + eapply eqs_trans; [|exact Hv']; eapply eqs_trans; [|apply eqs_rst, He].
    eapply eqs_trans; [|apply eqs_sym; exact (app_nat s Hs _ _ _ w _ _ Hf (proj1 Hu))].
    assert (Hb : E (dm (rstS w s)) (inst r' (ren_term x u)) (rstv w v) (R w (inst r u)) (rstv w v)).
    { apply (g_Esym (good _)); [exact Hdw|]; rewrite inst_x; exact (proj2 Hu D w (fun n => r' (x n)) H). }
    pose proof (app_eq (rstS w s) Hsw _ _ _ _ _ _ _ Hff Hb) as K.
    cbn [rstS rstv cd p2] in K |- *; rewrite idl in K |- *; exact K.
- intros G r P a b n m k s k1 s1 v1 Hn Hm Hw HL IH Hc He D w x r' k2 s2 v2 Hr Hr' H Hv'; cbn.
  pose proof (natr_N _ _ _ (STB_rel _ _ w x r r' n Hr H Hn) (R_red _ _ w _ _ Hm) (R_whne _ _ w _ Hw)) as [m1 m' _ K _ Hw' _].
  pose proof (LR_wf _ _ _ _ _ HL Hr) as Hs; pose proof (g_wfr (good _) w Hs) as Hsw.
  apply (neStk _ _ _ _ _ _ m' k (rstS w s)); [now apply (NRS_ren _ _ w x r)|exact K|exact Hw'| |exact (CVS_ren _ _ w x r r' _ Hr Hr' H Hc)|].
  + replace (ren_term (upRen_term_term x) P)[(ren_term x n)..] with (ren_term x P[n..]) by now asimpl.
    apply (IH _ w); auto; now apply (g_refl (good _)).
  + eapply eqs_trans; [|exact Hv']; rewrite <- (dv_rst k D G w); apply eqs_rst, He.
- intros; constructor.
- intros G r u so s C HC IH D w x r' s' C' Hr Hr' H _ Hv; apply eqs_inv in Hv as (_&_&_&H1&H2&Hv).
  constructor; apply (IH _ w); auto.
- intros G r u so k k' s f _ IH D w x r' s' f' Hr Hr' H Hs Hv; pose proof (eqs_inv _ _ _ _ _ _ Hv) as (Hsw&Hs'&(E1&E2)&E3).
  pose proof (dm_wf _ Hs) as Hd; pose proof (dm_wf _ Hs') as Hd'.
  constructor; intros X y b v Hb.
  pose proof (ok_back _ _ _ w _ y (dm s) (dm s') b v Hd Hd' E1 Hb) as Hb'.
  assert (Eq : ren_term (upRen_term_term x) (tApp (shf u) (tRel 0) so) = tApp (shf (ren_term x u)) (tRel 0) so) by (cbn; now rewrite shf_ren).
  refine (eq_ind _ (fun t => VAL X _ t k' _ _) _ _ Eq).
  assert (Hc : wf (cd s X (y @@ w) b v)) by now apply Hs.
  apply (IH _ _ _ _ Hb' _ idw); [apply okenv_cons, okenv_rst, Hr; now apply okE_ent|apply okenv_cons, okenv_rst, Hr'; now apply okE_ent|now apply REN_under|exact Hc|].
  assert (Hb2 : Ok (rstS y (rstS w (dm s))) b v) by now apply (Ec _ (good _)).
  assert (K : eqs (cd s X (y @@ w) b v) (f X (y @@ w) b v) k' (cd s' X y b v) (f' X y b v)).
  { apply eqsI; [exact Hc|now apply Hs'|exact (E2 X y b v b v Hb2)|exact (E3 X y b v b v Hb2)]. }
  eapply eqs_trans; [|exact K]; apply eqs_id; exact (eqs_l _ _ _ _ _ _ _ K).
Qed.

Lemma LR_eqS G r A k (s s' : sem k G) : okenv r -> LR G r A k s -> eqS s s' -> wf s' -> LR G r A k s'.
Proof.
intros Hr H He Hs'; pose proof (LR_wf _ _ _ _ _ H Hr) as Hs; rewrite <- (rinstId'_term A); eapply (proj1 renaming); eauto using sim_REN, sim_refl.
apply (g_trans (good _) _ s); auto using (g_wfr (good k)), (g_id (good k)).
Qed.
(** reducibility only depends on the environment up to relatedness *)
Theorem LR_sim G (r r' : env G) A k s : okenv r -> okenv r' -> sim r r' -> LR G r A k s -> LR G r' A k s.
Proof.
intros Hr Hr' H HA; pose proof (LR_wf _ _ _ _ _ HA Hr) as Hs; rewrite <- (rinstId'_term A); eapply (proj1 renaming); eauto using sim_REN.
now apply (g_id (good _)).
Qed.
Lemma VAL_eqs G r t k s v s' v' : okenv r -> VAL G r t k s v -> eqs s v k s' v' -> VAL G r t k s' v'.
Proof.
intros Hr H He; pose proof (eqs_inv _ _ _ _ _ _ He) as (Hs&_&_).
rewrite <- (rinstId'_term t); eapply (proj2 (proj2 renaming)); eauto using sim_REN, sim_refl.
eapply eqs_trans; [apply eqs_id; exact (eqs_l _ _ _ _ _ _ _ He)|exact He].
Qed.
Lemma VAL_sim G r r' t k s v : okenv r -> okenv r' -> sim r r' -> eqs s v k s v -> VAL G r t k s v -> VAL G r' t k s v.
Proof.
intros Hr Hr' H He Ht; pose proof (eqs_inv _ _ _ _ _ _ He) as (Hs&_&_).
rewrite <- (rinstId'_term t); eapply (proj2 (proj2 renaming)); eauto using sim_REN; now apply eqs_id.
Qed.
Lemma REN_wk_shift D G (w : D ≤ G) e (r : env G) : okenv r -> REN w shift r (cons e (rste w r)).
Proof. intros H n; apply eqE_refl, okE_rst, H. Qed.
Lemma REN_shift G e (r : env G) : okenv r -> REN idw shift r (cons e r). Proof. intros H n; apply rstE_id, H. Qed.
Lemma VAL_wk D G (w : D ≤ G) e r t k s v : okenv r -> okE e -> eqs s v k s v -> VAL G r t k s v -> VAL D (cons e (rste w r)) (shf t) k (rstS w s) (rstv w v).
Proof.
intros Hr He Hv Ht; pose proof (eqs_inv _ _ _ _ _ _ Hv) as (Hs&_&_).
apply (proj2 (proj2 renaming) _ _ _ _ _ _ Ht _ w); [exact Hr|now apply okenv_cons, okenv_rst|now apply REN_wk_shift|exact Hs|now apply eqs_rst].
Qed.

(** neutrals reflect *)
Lemma reflect k : forall G r t s v, okenv r -> NE G r t k s v -> VAL G r t k s v.
Proof.
induction k; intros G r t s v Hr H; [constructor|destruct s; constructor; eapply lrNe; [exact H|apply eqr_refl]|].
constructor; intros D w b x Hb; pose proof (NE_ok _ _ _ _ _ _ H Hr) as [Hs [Hok _]]; pose proof (dm_wf _ Hs) as Hd.
assert (He : okE (Ent b k1 (rstS w (dm s)) x)) by now apply okE_ent.
assert (Hr' : okenv (cons (Ent b k1 (rstS w (dm s)) x) (rste w r))) by now apply okenv_cons, okenv_rst.
assert (HN : NE D (cons (Ent b k1 (rstS w (dm s)) x) (rste w r)) (tRel 0) k1 (rstS w (dm s)) x) by (constructor; exact (eqs_refl _ _ _ _ _ (proj1 He) Hb)).
apply IHk2; [exact Hr'|].
apply (neApp _ _ _ _ _ k1 k2 (rstS w s) (rstv w v) x).
- apply (proj1 (proj2 renaming) _ _ _ _ _ _ H _ w); auto; [now apply REN_wk_shift|].
  apply eqs_rst; exact (eqs_refl _ _ _ _ _ Hs Hok).
- now apply IHk1.
- exact (proj2 (NE_ok _ _ _ _ _ _ HN Hr')).
- cbn [rstS rstv cd p2]; rewrite idl; destruct Hs as (W1&W2&W3&W4).
  apply (eqs_refl _ _ _ (tApp (R w (inst r t)) b so)); [now apply W2|exact (proj1 Hok _ _ _ _ _ _ Hb)].
Qed.

(** * Inversions *)
Lemma NE_inv G r t k s v : NE G r t k s v -> match t with
| tRel n => eqs (es (r n)) (ev (r n)) k s v
| tApp n u so => exists k0 (s0 : sem (kA so k0 k) G) f v0, NE G r n (kA so k0 k) s0 f /\ VAL G r u k0 (dm s0) v0 /\ STB r u (dm s0) v0 /\
    eqs (cd s0 G idw (inst r u) v0) (f G idw (inst r u) v0) k s v
| tNatElim set P a b n => exists m k0 (s0 : sem k0 G), inhabited ([inst r n ⤳* m]) /\ inhabited (whne m) /\ LR G r P[n..] k0 s0 /\ eqs s0 (dv k0 G) k s v
| _ => False end.
Proof. destruct 1; [assumption|now exists k, s, f, v|exists m, k, s; auto]. Qed.
Lemma VAL_inv G r t k s v : VAL G r t k s v -> match k return sem k G -> val G k -> Prop with
| kS => fun _ _ => True
| kT _ => fun _ C => LR G r t kS C
| kA so k k' => fun s f => forall D (w : D ≤ G) b v, Ok (rstS w (dm s)) b v ->
    VAL D (cons (Ent b k (rstS w (dm s)) v) (rste w r)) (tApp (shf t) (tRel 0) so) k' (cd s D w b v) (f D w b v) end s v.
Proof. destruct 1; auto. Qed.
Lemma NE_nored G r t k s v : NE G r t k s v -> forall o t', red r t o t' -> False.
Proof.
induction 1; intros o t' Hred; inversion Hred; subst; eauto.
- match goal with H : NE _ _ (tLambda _ _ _) _ _ _ |- _ => exact (NE_inv _ _ _ _ _ _ H) end.
- whd.
- whd.
Qed.
Lemma LR_inv G r A k (s : sem k G) : okenv r -> LR G r A k s -> (exists o A', red r A o A' /\ LR G (ext o r) A' k s) \/
  match A with
  | tSort so => eqI (tt : sem (kT so) G) k s
  | tNat => eqI (@Nr G : sem kS G) k s
  | tProd F so B => exists k0 k1 (s0 : sem (kA so k0 k1) G), LR G r F k0 (dm s0) /\
      (forall D (w : D ≤ G) b v, Ok (rstS w (dm s0)) b v -> LR D (cons (Ent b k0 (rstS w (dm s0)) v) (rste w r)) B k1 (cd s0 D w b v)) /\
      wf s0 /\ eqI (ps s0) k s
  | _ => exists so (C : val G (kT so)), NE G r A (kT so) tt C /\ eqI (C : sem kS G) k s end.
Proof.
intros Hr H; pose proof (LR_wf _ _ _ _ _ H Hr) as Hw; destruct H as [G r A o A' k s H H'|G r so s|G r P HP|G r F so B k k' s k1 s1 HF HB Hs He|G r A so C P H HP];
  [left; now exists o, A'|right..].
- destruct s; constructor; exact I.
- constructor; [apply Nr_wf|exact Hw|exact HP].
- now exists k, k', s.
- pose proof (NE_inv _ _ _ _ _ _ H) as K; destruct A; try (now destruct K);
    (exists so, C; split; [exact H|constructor; [apply (isCand_ext _ _ _ (eqr_sym _ _ _ HP) Hw)|exact Hw|exact HP]]).
Qed.

(** * Irrelevance *)
Lemma cod_sim D G (w : D ≤ G) k (d d' : sem k G) b v (r : env G) : okenv r -> wf d -> wf d' -> eqS d d' -> Ok (rstS w d) b v ->
  sim (cons (Ent b k (rstS w d') v) (rste w r)) (cons (Ent b k (rstS w d) v) (rste w r)).
Proof.
intros Hr Hd Hd' He Hb; apply sim_cons; [|now apply sim_refl, okenv_rst].
apply eqE_ent; [now apply (g_wfr (good _))|now apply (g_wfr (good _))|apply (g_sym (good _)); [now apply (g_wfr (good _))|now apply (g_wfr (good _))|now apply (g_eqr (good _))]|now apply (Et _ (good _) _ _ w d d')].
Qed.
Theorem irr :
  (forall G r A k s, LR G r A k s -> forall k' s', okenv r -> LR G r A k' s' -> eqI s k' s') /\
  (forall G r t k s v, NE G r t k s v -> forall k' s' v', okenv r -> NE G r t k' s' v' -> eqs s v k' s' v') /\
  (forall G r t k s v, VAL G r t k s v -> forall s' v', okenv r -> eqS s s' -> eqs s v k s v -> eqs s' v' k s' v' ->
     VAL G r t k s' v' -> eqs s v k s' v').
Proof.
apply LR_mut.
- intros G r A o A' k s Hred _ IH k' s' Hr Hj.
  destruct (LR_inv _ _ _ _ _ Hr Hj) as [(o'&A''&Hred'&Hj')|Hj'].
  + destruct (red_det _ _ _ _ _ Hred _ _ Hred'); subst.
    apply IH; [exact (okenv_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr)|exact Hj'].
  + exfalso; destruct A; try (now inversion Hred); destruct Hj' as (sx&C&HN&_); exact (NE_nored _ _ _ _ _ _ HN _ _ Hred).
- intros G r so s k' s' Hr Hj; destruct s, (LR_inv _ _ _ _ _ Hr Hj) as [(o'&A''&Hred'&Hj')|Hj']; [inversion Hred'|exact Hj'].
- intros G r P HP k' s' Hr Hj; destruct (LR_inv _ _ _ _ _ Hr Hj) as [(o'&A''&Hred'&Hj')|Hj']; [inversion Hred'|].
  eapply eqI_trans; [|exact Hj']; constructor; [apply (isCand_ext _ _ _ HP), Nr_wf|apply Nr_wf|now apply eqr_sym].
- intros G r F so B k k' s k2 s2 HF IHF HB IHB Hs He k3 s3 Hr Hj.
  pose proof (dm_wf _ Hs) as Hd.
  destruct (LR_inv _ _ _ _ _ Hr Hj) as [(o'&A''&Hred'&Hj')|(k0&k1&s0&HF0&HB0&Hs0&He0)]; [inversion Hred'|].
  eapply eqI_trans; [apply eqI_sym, He|]; eapply eqI_trans; [|exact He0].
  pose proof (IHF _ _ Hr HF0) as Hi; pose proof (eqI_kind _ _ _ _ _ Hi); subst k0.
  apply eqI_inv in Hi as (_&Hd0&Hdd).
  assert (eB : forall D (w : D ≤ G) b v, Ok (rstS w (dm s)) b v -> eqI (cd s D w b v) k1 (cd s0 D w b v)).
  { intros D w b v Hv; pose proof (proj1 (Et _ (good _) _ _ w _ _ b v b v Hd Hd0 Hdd) Hv) as Hv0.
    apply (IHB D w b v Hv); [apply okenv_cons, okenv_rst, Hr; now apply okE_ent|].
    apply (LR_sim _ _ _ _ _ _) with (4 := HB0 D w b v Hv0);
      [apply okenv_cons, okenv_rst, Hr; now apply okE_ent|apply okenv_cons, okenv_rst, Hr; now apply okE_ent|now apply cod_sim]. }
  assert (k' = k1); [|subst k1].
  { pose proof (okv0 (rstS idw (dm s)) 0 (g_wfr (good _) idw Hd)) as Hv; exact (eqI_kind _ _ _ _ _ (eB _ _ _ _ Hv)). }
  apply ps_I; constructor; [exact Hs|exact Hs0|]; split; [exact Hdd|].
  intros D w b v b' v' Hb; pose proof (g_El (good _) (g_wfr (good _) w Hd) Hb) as Hl; pose proof (g_Err (good _) (g_wfr (good _) w Hd) Hb) as Hr'.
  apply (eqI_inv _ k'); eapply eqI_trans; [|exact (eB _ _ _ _ Hr')].
  constructor; [now apply Hs|now apply Hs|now apply Hs].
- intros G r A so C P HN IH HC k' s' Hr Hj.
  destruct (NE_ok _ _ _ _ _ _ HN Hr) as [_ [(_&[HCw _]&_) _]].
  assert (E0 : eqI (P : sem kS G) kS (C : sem kS G)) by (constructor; [exact (isCand_ext _ _ _ HC HCw)|exact HCw|now apply eqr_sym]).
  destruct (LR_inv _ _ _ _ _ Hr Hj) as [(o'&A''&Hred'&Hj')|Hj']; [destruct (NE_nored _ _ _ _ _ _ HN _ _ Hred')|].
  pose proof (NE_inv _ _ _ _ _ _ HN) as K; destruct A; try (now destruct K); destruct Hj' as (so'&C'&HN'&HC');
    (eapply eqI_trans; [exact E0|]; eapply eqI_trans; [|exact HC']);
    pose proof (IH _ _ _ Hr HN') as Q; pose proof (eqs_kind _ _ _ _ _ _ _ Q) as e; injection e; intros; subst so'; clear e;
    pose proof (eqs_inv _ _ _ _ _ _ Q) as (_&_&_&_&K1&K2); (constructor; [exact HCw|exact K1|exact K2]).
- intros G r n k s v Hv k' s' v' Hr HN; apply NE_inv in HN.
  eapply eqs_trans; [apply eqs_sym, Hv|exact HN].
- intros G r n u so k k' s f v s1 v1 Hn IHn _ IHu Hu Hv k2 s2 v2 Hr HN; apply NE_inv in HN.
  destruct HN as (k0&s0&f0&v0&Hn0&Hu0&Hok0&Hv0).
  pose proof (IHn _ _ _ Hr Hn0) as Q; pose proof (eqs_kind _ _ _ _ _ _ _ Q) as e; injection e; intros; subst k0 k2; clear e.
  pose proof (eqs_inv _ _ _ _ _ _ Q) as (Hs&Hs0&(E1&E2)&_).
  pose proof (dm_wf _ Hs) as Hd; pose proof (dm_wf _ Hs0) as Hd0.
  pose proof (IHu _ _ Hr E1 (eqs_refl _ _ _ _ _ Hd (proj1 Hu)) (eqs_refl _ _ _ _ _ Hd0 (proj1 Hok0)) Hu0) as Eu.
  eapply eqs_trans; [apply eqs_sym, Hv|]; eapply eqs_trans; [|exact Hv0].
  apply (app_eq s Hs); [exact Q|exact (eqs_v _ _ _ _ _ _ _ _ Eu (proj1 Hu))].
- intros G r P a b n m k s k1 s1 v1 Hn Hm Hw HL IH _ He k2 s2 v2 Hr HN; apply NE_inv in HN.
  destruct HN as (m'&k0&s0&_&_&HL0&He0); pose proof (IH _ _ Hr HL0) as Hi; pose proof (eqI_kind _ _ _ _ _ Hi); subst k0.
  apply eqI_inv in Hi as (Hs&Hs0&Hss).
  eapply eqs_trans; [apply eqs_sym, He|]; eapply eqs_trans; [|exact He0]; now apply eqs_dv.
- intros G r u s v s' v' _ He H H' _; pose proof (eqs_inv _ _ _ _ _ _ H) as (Hs&_); pose proof (eqs_inv _ _ _ _ _ _ H') as (Hs'&_); exact (eqsI s v s' v' Hs Hs' He I).
- intros G r u so s C _ IH s' C' Hr _ _ _ H; apply VAL_inv in H.
  pose proof (eqI_inv _ kS _ _ (IH _ _ Hr H)) as (H1&H2&H3); exact (eqsI (k := kT so) s C s' C' I I I (conj H1 (conj H2 H3))).
- intros G r u so k k' s f _ IH s' f' Hr [E1 E2] Hf Hf' H; pose proof (VAL_inv _ _ _ _ _ _ H) as K; cbn beta iota in K.
  pose proof (eqs_inv _ _ _ _ _ _ Hf) as (Hs&_&_&Ht); pose proof (eqs_inv _ _ _ _ _ _ Hf') as (Hs'&_&_&Ht').
  pose proof (dm_wf _ Hs) as Hd; pose proof (dm_wf _ Hs') as Hd'.
  assert (Ess : eqS s' s) by (apply (g_sym (good (kA so k k'))); [exact Hs|exact Hs'|now split]).
  pose proof (v_teq (goodV _) _ _ Hs' Hs Ess Ht') as Kt.
  constructor; [exact Hs|exact Hs'|now split|].
  intros D w b v b' v' Hb; pose proof (g_El (good _) (g_wfr (good _) w Hd) Hb) as Hl.
  pose proof (proj1 (Et _ (good _) _ _ w _ _ b v b v Hd Hd' E1) Hl) as Hl'.
  assert (Ho : okenv (cons (Ent b k (rstS w (dm s)) v) (rste w r))) by (apply okenv_cons, okenv_rst, Hr; now apply okE_ent).
  assert (Ho' : okenv (cons (Ent b k (rstS w (dm s')) v) (rste w r))) by (apply okenv_cons, okenv_rst, Hr; now apply okE_ent).
  assert (V1 : eqs (cd s D w b v) (f D w b v) k' (cd s D w b v) (f D w b v)) by (pose proof (proj1 (proj2 Hs) _ _ _ _ Hl) as Hc; constructor; [exact Hc|exact Hc|now apply (g_refl (good _))|exact (Ht _ _ _ _ _ _ Hl)]).
  assert (V2 : eqs (cd s' D w b v) (f' D w b v) k' (cd s' D w b v) (f' D w b v)) by (pose proof (proj1 (proj2 Hs') _ _ _ _ Hl') as Hc; constructor; [exact Hc|exact Hc|now apply (g_refl (good _))|exact (Ht' _ _ _ _ _ _ Hl')]).
  pose proof (IH D w b v Hl _ _ Ho (E2 _ _ _ _ _ _ Hl) V1 V2 (VAL_sim _ _ _ _ _ _ _ Ho' Ho (cod_sim _ _ w _ _ _ _ _ r Hr Hd Hd' E1 Hl) V2 (K D w b v Hl'))) as Q.
  apply eqs_inv in Q as (Hc&_&_&Q); exact (v_trans (goodV _) _ _ _ Hc Q (Kt _ _ _ _ _ _ Hb)).
Qed.
(** two related environments give the same relation *)
Theorem irr_sim G (r r' : env G) A k s k' s' : okenv r -> okenv r' -> sim r r' -> LR G r A k s -> LR G r' A k' s' -> eqI s k' s'.
Proof. intros Hr Hr' H HA HA'; exact (proj1 irr _ _ _ _ _ (LR_sim _ _ _ _ _ _ Hr Hr' H HA) _ _ Hr' HA'). Qed.

(** the side condition [wf s] of [lrPi] is derivable *)
Theorem lrPi_free G r F so B k k' (s : sem (kA so k k') G) : okenv r -> LR G r F k (dm s) ->
  (forall D (w : D ≤ G) b v, Ok (rstS w (dm s)) b v -> LR D (cons (Ent b k (rstS w (dm s)) v) (rste w r)) B k' (cd s D w b v)) ->
  wf s /\ LR G r (tProd F so B) (pk so k k') (ps s).
Proof.
intros Hr HF HB; pose proof (LR_wf _ _ _ _ _ HF Hr) as Hd.
assert (Hc : forall D (w : D ≤ G) b v, Ok (rstS w (dm s)) b v -> wf (cd s D w b v)).
{ intros D w b v Hv; apply (LR_wf _ _ _ _ _ (HB _ _ _ _ Hv)), okenv_cons, okenv_rst, Hr; now apply okE_ent. }
assert (Hs : wf s).
{ split; [exact Hd|split; [exact Hc|split]].
  - intros D w b v b' v' Hb; pose proof (g_El (good _) (g_wfr (good _) w Hd) Hb) as Hl; pose proof (g_Err (good _) (g_wfr (good _) w Hd) Hb) as Hl'.
    apply (eqI_inv _ k'); eapply irr_sim with (4 := HB _ _ _ _ Hl) (5 := HB _ _ _ _ Hl');
      [apply okenv_cons, okenv_rst, Hr; now apply okE_ent|apply okenv_cons, okenv_rst, Hr; now apply okE_ent|].
    apply sim_cons; [|now apply sim_refl, okenv_rst]; pose proof (g_wfr (good _) w Hd); apply eqE_ent; auto; now apply (g_refl (good _)).
  - intros D w X u b v Hv; pose proof (Er' _ (good k) _ _ _ u w _ _ _ _ _ Hd Hv) as Hv2.
    pose proof (HB _ _ _ _ Hv2) as H2.
    assert (Ho : okenv (cons (Ent b k (rstS w (dm s)) v) (rste w r))) by (apply okenv_cons, okenv_rst, Hr; now apply okE_ent).
    assert (Hwu : wf (rstS u (cd s D w b v))) by (apply (g_wfr (good _)); now apply Hc).
    pose proof (proj1 renaming _ _ _ _ _ (HB _ _ _ _ Hv) _ u id _ _ Ho (okenv_rst _ _ u _ Ho) (fun n => eqE_refl _ _ (okE_rst _ _ u _ (Ho n))) (g_refl (good _) Hwu) Hwu) as H1.
    rewrite rinstId'_term in H1.
    apply (eqI_inv _ k'); eapply irr_sim with (4 := H1) (5 := H2);
      [apply okenv_rst, Ho|apply okenv_cons, okenv_rst, Hr; now apply okE_ent|].
    intros [|n]; [|apply rstE_comp, Hr]; unfold eqE; cbn.
    constructor; [do 2 apply (g_wfr (good _)); exact Hd|now apply (g_wfr (good _))|now apply (g_comp (good _))|].
    apply (g_Er (good _)); [now apply (g_wfr (good _))|exact Hv]. }
split; [exact Hs|]; apply (lrPi _ _ _ _ _ _ _ s); auto; now apply eqI_refl, ps_wf.
Qed.

(** * Escape: reducible types normalize, and related environments give convertible types *)
Lemma CVS_i G (r : env G) t : okenv r -> (forall D (w : D ≤ G) r', sim (rste w r) r' -> cv (R w (inst r t)) (inst r' t)) -> CVS r t.
Proof.
intros Hr H; split; [|exact H].
pose proof (H G idw _ (sim_refl _ _ (okenv_rst _ _ idw _ Hr))) as K; rewrite inst_rst, R_id in K; exact K.
Qed.
Lemma eqp_r G k k' s t (v : val G k) s' t' (v' : val G k') : eqp s t v k' s' t' v' -> wf s' /\ Ok s' t' v'.
Proof. destruct 1 as [s' t' v' H1 H2 H3 H4]; split; [exact H2|]; exact (g_teq (good _) _ _ H1 H2 H3 (g_Err (good _) H1 H4)). Qed.
Lemma sim_ok G (r r' : env G) : sim r r' -> okenv r'. Proof. intros H n; exact (eqp_r _ _ _ _ _ _ _ _ _ (H n)). Qed.
Theorem LR_cv_all :
  (forall G r A k s, LR G r A k s -> okenv r -> CVS r A) /\ (forall G r t k s v, NE G r t k s v -> True) /\ (forall G r t k s v, VAL G r t k s v -> True).
Proof.
apply LR_mut; auto.
- intros G r A o A' k s Hred _ IH Hr; pose proof (okenv_ext _ _ _ (red_ok _ _ _ _ _ Hred) Hr) as Hr2.
  apply CVS_i; [exact Hr|]; intros D w r' H; destruct (IH Hr2) as [_ IH2].
  assert (Hr' : okenv r') by exact (sim_ok _ _ _ H).
  destruct (red_ren _ _ w id r r' _ _ _ Hr Hr' H Hred) as (o'&Ho&Hred').
  pose proof (REN_ext _ _ w id r r' o o' H Ho) as H2.
  destruct (red_inst _ _ _ _ _ Hred) as [R1], (red_inst _ _ _ _ _ Hred') as [R2].
  rewrite rinstId'_term in R2.
  refine (cv_exp _ _ _ _ (R_red _ _ w _ _ R1) R2 _).
  assert (Q : cv (R w (inst (ext o r) A')) (inst (fun n => ext o' r' (shr o id n)) A')) by exact (IH2 D w (fun n => ext o' r' (shr o id n)) H2).
  now rewrite inst_x.
- intros G r so s Hr; apply CVS_i; [exact Hr|]; intros; apply cv_dnf; constructor.
- intros G r P HP Hr; apply CVS_i; [exact Hr|]; intros; apply cv_dnf; constructor.
- intros G r F so B k k' s k1 s1 HF IHF HB IHB Hs He Hr; apply CVS_i; [exact Hr|]; intros D w r' H.
  pose proof (dm_wf _ Hs) as Hd; destruct (IHF Hr) as [_ [Q1]%(fun K => K D w r' H)].
  pose proof (okv0 (rstS (nxt D @@ w) (dm s)) 0 (g_wfr (good _) _ Hd)) as Hv.
  assert (Ho : okenv (cons (Ent (tRel 0) k (rstS (nxt D @@ w) (dm s)) (dv k _)) (rste (nxt D @@ w) r))) by (apply okenv_cons, okenv_rst, Hr; now apply okE_ent).
  destruct (IHB _ _ _ _ Hv Ho) as [_ K].
  specialize (K _ idw (cons (Ent (tRel 0) k (rstS (nxt D @@ w) (dm s)) (dv k _)) (rste (nxt D) r'))).
  assert (K' : cv (inst (cons (Ent (tRel 0) k (rstS (nxt D @@ w) (dm s)) (dv k _)) (rste (nxt D @@ w) r)) B) (inst (cons (Ent (tRel 0) k (rstS (nxt D @@ w) (dm s)) (dv k _)) (rste (nxt D) r')) B)).
  { refine (eq_ind _ (fun t => cv t _) (K _) _ (R_id _ _)); intros [|n].
    - exact (rstE_id _ _ (Ho 0)).
    - eapply eqE_trans; [exact (rstE_id _ _ (Ho (S n)))|]; eapply eqE_trans; [apply eqE_sym, rstE_comp, Hr|apply eqE_rst, H]. }
  destruct K' as [Q2]; constructor.
  assert (U1 : R w (inst r (tProd F so B)) = tProd (R w (inst r F)) so (inst (cons (Ent (tRel 0) k (rstS (nxt D @@ w) (dm s)) (dv k _)) (rste (nxt D @@ w) r)) B)).
  { unfold inst, R; cbn; f_equal; rewrite substRen_term; apply ext_term; intros [|n]; [reflexivity|].
    change (ren_term (upRen_term_term (wk_to_ren (wk w))) (shf (et (r n))) = R (nxt D @@ w) (et (r n))); now rewrite shf_ren, <- R_comp, R_nxt. }
  assert (U2 : inst r' (tProd F so B) = tProd (inst r' F) so (inst (cons (Ent (tRel 0) k (rstS (nxt D @@ w) (dm s)) (dv k _)) (rste (nxt D) r')) B)).
  { unfold inst; cbn; f_equal; apply ext_term; intros [|n]; [reflexivity|]; symmetry; exact (R_nxt _ _). }
  rewrite U1, U2; now apply eqNf_tProd.
- intros G r A so C P HN _ _ Hr; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [_ [_ H]]; apply CVS_i; [exact Hr|].
  intros D w r' Hr'; exact (proj1 (H D w r' Hr')).
Qed.
Theorem LR_escape G r A k s : okenv r -> LR G r A k s -> CVS r A. Proof. intros Hr H; exact (proj1 LR_cv_all _ _ _ _ _ H Hr). Qed.

(** * Substitution *)
Definition shs (o : option term) s := match o with None => s | Some _ => up_term_term s end.
Lemma shf_sub s t : subst_term (up_term_term s) (shf t) = shf (subst_term s t).
Proof. rewrite renSubst_term, substRen_term; now apply ext_term. Qed.
Lemma shf_up_sub s t : subst_term (up_term_term (up_term_term s)) (ren_term (upRen_term_term shift) t) = ren_term (upRen_term_term shift) (subst_term (up_term_term s) t).
Proof.
rewrite renSubst_term, substRen_term; apply ext_term; intros [|n]; [reflexivity|].
change (shf (shf (s n)) = ren_term (upRen_term_term shift) (shf (s n))); now rewrite shf_ren.
Qed.
Lemma shf_up2_sub s t : subst_term (up_term_term (up_term_term (up_term_term s))) (ren_term (upRen_term_term (upRen_term_term shift)) t) =
  ren_term (upRen_term_term (upRen_term_term shift)) (subst_term (up_term_term (up_term_term s)) t).
Proof.
rewrite renSubst_term, substRen_term; apply ext_term; intros [|[|n]]; [reflexivity|reflexivity|]; unfold funcomp; cbn.
change (shf (shf (shf (s n))) = ren_term (upRen_term_term (upRen_term_term shift)) (shf (shf (s n)))); now rewrite !shf_ren.
Qed.
(* variables of kind of size < N may be replaced by terms having the same value; the others are only renamed *)
Definition SUBN N {G} (s : nat -> term) (r r' : env G) := forall n, inst r' (s n) = et (r n) /\
  ((exists m, s n = tRel m /\ eqE (r n) (r' m)) \/
   (size (ek (r n)) < N /\ VAL G r' (s n) (ek (r n)) (es (r n)) (ev (r n)) /\ STB r' (s n) (es (r n)) (ev (r n)))).
Lemma SUBN_inst N G s (r r' : env G) t : SUBN N s r r' -> inst r' (subst_term s t) = inst r t.
Proof. intros H; unfold inst; rewrite substSubst_term; apply ext_term; intros n; apply H. Qed.
Lemma STB_sub N G s (r r' : env G) t k (d : sem k G) v : okenv r -> okenv r' -> SUBN N s r r' -> wf d -> STB r t d v -> STB r' (subst_term s t) d v.
Proof.
intros Hr Hr' H Hd Ht; pose proof (eqs_refl _ _ _ _ _ Hd (proj1 Ht)) as Hv.
refine (STB_eqs _ _ _ _ _ _ _ _ _ (STB_gen _ _ idw r r' t _ _ _ _ Hr Hd Ht _ Hr') (eqs_id _ _ _ _ Hv)).
intros X u r1 Hu; rewrite idr.
exists (fun n => Ent (inst r1 (s n)) (ek (r n)) (rstS u (es (r n))) (rstv u (ev (r n)))); split; [|unfold inst; rewrite substSubst_term; now apply ext_term].
intros n; destruct (Hr n) as [Hw Ho]; pose proof (g_wfr (good _) u Hw) as Hwu.
unfold eqE; cbn; constructor; [exact Hwu|exact Hwu|now apply (g_refl (good _))|].
destruct (H n) as [E1 [(m&E2&E3)|(_&_&E3)]].
- rewrite E2; exact (eqp_E _ _ _ _ _ _ _ _ _ (eqE_trans _ _ _ _ (eqE_rst _ _ u _ _ E3) (Hu m))).
- rewrite <- E1; exact (proj2 E3 X u r1 Hu).
Qed.
Lemma red_sub N G (r r' : env G) s A o A' : okenv r -> okenv r' -> SUBN N s r r' -> red r A o A' -> red r' (subst_term s A) o (subst_term (shs o s) A').
Proof.
intros Hr Hr' Hs; assert (Hi := fun t => SUBN_inst N G s r r' t Hs).
assert (HN : forall n, NRS r n -> NRS r' (subst_term s n)) by (intros n Hn; exact (STB_sub _ _ _ _ _ _ kS _ _ Hr Hr' Hs (Nr_wf G) Hn)).
induction 1; cbn [shs].
- replace (subst_term s t[a..]) with ((subst_term (up_term_term s) t)[(subst_term s a)..]) by now asimpl.
  constructor.
- replace (subst_term (shs o s) (tApp f' (sh o u) s0)) with (tApp (subst_term (shs o s) f') (sh o (subst_term s u)) s0).
  + now constructor.
  + destruct o; cbn; now rewrite ?shf_sub.
- constructor; [now apply HN|now rewrite Hi].
- assert (Eq : subst_term (up_term_term s) (tApp (tApp (shf b) (tRel 0) set) (tNatElim set (ren_term (upRen_term_term shift) P) (shf a) (shf b) (tRel 0)) set)
  = tApp (tApp (shf (subst_term s b)) (tRel 0) set) (tNatElim set (ren_term (upRen_term_term shift) (subst_term (up_term_term s) P)) (shf (subst_term s a)) (shf (subst_term s b)) (tRel 0)) set).
  { cbn; now rewrite !shf_sub, shf_up_sub. }
  refine (eq_ind_r (fun t => red r' _ _ t) _ Eq); constructor; [now apply HN|now rewrite Hi].
Qed.

Lemma SUBN_up N D G (w : D ≤ G) s r r' e e' : okenv r -> okenv r' -> okE e -> okE e' -> SUBN N s r r' ->
  forall n, inst (cons e (rste w r')) (shf (s n)) = R w (et (r n)) /\
  ((exists m, s n = tRel m /\ eqE (rstE w (r n)) (rstE w (r' m))) \/
   (size (ek (r n)) < N /\ VAL D (cons e' (rste w r')) (shf (s n)) (ek (r n)) (rstS w (es (r n))) (rstv w (ev (r n))) /\
     STB (cons e' (rste w r')) (shf (s n)) (rstS w (es (r n))) (rstv w (ev (r n))))).
Proof.
intros Hr Hr' He He' H n; destruct (H n) as [H1 H2]; split; [rewrite inst_x; change (inst (rste w r') (s n) = R w (et (r n))); now rewrite inst_rst, H1|].
destruct (Hr n) as [Hw Ho]; pose proof (eqs_refl _ _ _ _ _ Hw Ho) as Hv.
destruct H2 as [(m&H2&H3)|(H2&H3&H4)].
- left; exists m; split; [exact H2|now apply eqE_rst].
- right; split; [exact H2|split; [now apply VAL_wk|]].
  apply (STB_ren _ _ w shift r' _ _ _ _ _ _ _ _ Hr' ltac:(now apply okenv_cons, okenv_rst) Hw ltac:(now apply REN_wk_shift) H4); now apply eqs_rst.
Qed.
Lemma SUBN_cons N D G (w : D ≤ G) s r r' e : okenv r -> okenv r' -> okE e -> SUBN N s r r' ->
  SUBN N (up_term_term s) (cons e (rste w r)) (cons e (rste w r')).
Proof.
intros Hr Hr' He H [|n]; [split; [reflexivity|left; exists 0; split; [reflexivity|now apply eqE_refl]]|].
destruct (SUBN_up N D G w s r r' e e Hr Hr' He He H n) as [H1 [(m&H2&H3)|H2]]; (split; [exact H1|]); [left|right; exact H2].
exists (S m); split; [change (up_term_term s (S n)) with (shf (s n)); now rewrite H2|exact H3].
Qed.
Lemma SUBN_ext N G o s (r r' : env G) : oko o -> okenv r -> okenv r' -> SUBN N s r r' -> SUBN N (shs o s) (ext o r) (ext o r').
Proof.
intros Ho Hr Hr' H; destruct o as [t|]; [|exact H]; pose proof (okE_num G _ Ho) as He; intros [|n]; [split; [reflexivity|left; exists 0; split; [reflexivity|now apply eqE_refl]]|].
destruct (H n) as [H1 H2]; change (shs (Some t) s (S n)) with (shf (s n)); split; [rewrite inst_x; exact H1|].
destruct (Hr n) as [Hw Hk]; pose proof (eqs_refl _ _ _ _ _ Hw Hk) as Hv; pose proof (okenv_cons _ _ _ He Hr') as Hr2; pose proof (REN_shift _ (numE t) r' Hr') as Hx.
destruct H2 as [(m&H2&H3)|(H2&H3&H4)].
- left; exists (S m); split; [now rewrite H2|exact H3].
- right; split; [exact H2|split].
  + apply (proj2 (proj2 renaming) _ _ _ _ _ _ H3 _ idw); [exact Hr'|exact Hr2|exact Hx|exact Hw|now apply eqs_id].
  + apply (STB_ren _ _ idw shift r' _ _ _ _ _ _ _ _ Hr' Hr2 Hw Hx H4); now apply eqs_id.
Qed.

Definition SUBST N :=
  (forall G r A k s, LR G r A k s -> forall σ r', okenv r -> okenv r' -> SUBN N σ r r' -> LR G r' (subst_term σ A) k s) /\
  (forall G r t k s v, NE G r t k s v -> forall σ r', okenv r -> okenv r' -> SUBN N σ r r' ->
     NE G r' (subst_term σ t) k s v \/ (size k < N /\ VAL G r' (subst_term σ t) k s v)) /\
  (forall G r t k s v, VAL G r t k s v -> forall σ r', okenv r -> okenv r' -> wf s -> SUBN N σ r r' -> VAL G r' (subst_term σ t) k s v).

Lemma SUBN_one N G (r : env G) u k (d : sem k G) v : okenv r -> wf d -> VAL G r u k d v -> STB r u d v -> size k < N ->
  SUBN N (u..) (cons (Ent (inst r u) k (rstS idw d) v) (rste idw r)) r.
Proof.
intros Hr Hd Hu Hs HN [|n].
- assert (Q : eqs d v k (rstS idw d) v).
  { constructor; [exact Hd|now apply (g_wfr (good _))| |exact (v_E (goodV _) Hd (proj1 Hs))].
    apply (g_sym (good _)); auto using (g_wfr (good k)); now apply (g_id (good _)). }
  split; [reflexivity|right; split; [exact HN|split]]; [exact (VAL_eqs _ _ _ _ _ _ _ _ Hr Hu Q)|exact (STB_eqs _ _ _ _ _ _ _ _ _ Hs Q)].
- split; [symmetry; apply R_id|left; exists n; split; [reflexivity|apply rstE_id, Hr]].
Qed.
Lemma apply_val N G r t u so k k' (s : sem (kA so k k') G) f v : SUBST N -> size k < N -> okenv r -> wf s ->
  VAL G r t (kA so k k') s f -> VAL G r u k (dm s) v -> STB r u (dm s) v ->
  VAL G r (tApp t u so) k' (cd s G idw (inst r u) v) (f G idw (inst r u) v).
Proof.
intros (_&_&HS) HN Hr Hs Ht Hu Hok; pose proof (E_id _ Hs _ _ _ _ (proj1 Hok)) as Hok'; pose proof (dm_wf _ Hs) as Hd.
pose proof (VAL_inv _ _ _ _ _ _ Ht G idw _ _ Hok') as K.
assert (K' := HS _ _ _ _ _ _ K (u..) r ltac:(apply okenv_cons, okenv_rst, Hr; now apply okE_ent) Hr ltac:(apply app_wf; [exact Hs|exact (proj1 Hok)]) ltac:(now apply SUBN_one)).
assert (Eq : subst_term (u..) (tApp (shf t) (tRel 0) so) = tApp t u so) by (cbn; f_equal; now asimpl).
exact (eq_ind _ (fun x => VAL G r x k' _ _) K' _ Eq).
Qed.

Theorem substitution_all N : SUBST N.
Proof.
induction N as [N IHN] using lt_wf_ind; apply LR_mut.
- intros G r A o A' k s Hred _ IH σ r' Hr Hr' H; pose proof (red_ok _ _ _ _ _ Hred) as Ho.
  eapply lrRed; [exact (red_sub _ _ _ _ _ _ _ _ Hr Hr' H Hred)|].
  apply IH; [now apply okenv_ext|now apply okenv_ext|now apply SUBN_ext].
- intros; constructor.
- intros; now constructor.
- intros G r F so B k k' s k1 s1 HF IHF _ IHB Hs He σ r' Hr Hr' H; pose proof (LR_wf _ _ _ _ _ HF Hr) as Hd.
  apply (lrPi _ _ _ _ _ _ _ s); auto.
  intros D w b v Hv; assert (okE (Ent b k (rstS w (dm s)) v)) by now apply okE_ent.
  apply (IHB D w b v Hv); [now apply okenv_cons, okenv_rst|now apply okenv_cons, okenv_rst|now apply SUBN_cons].
- intros G r A so C P HN IH HC σ r' Hr Hr' H; destruct (NE_ok _ _ _ _ _ _ HN Hr) as [_ [(_&[HCw _]&_) _]].
  destruct (IH σ r' Hr Hr' H) as [K|[_ K]]; [now apply (lrNe _ _ _ so C)|].
  apply VAL_inv in K; apply (LR_eqS _ _ _ _ _ _ Hr' K HC); exact (isCand_ext _ _ _ HC HCw).
- intros G r n k s v Hv σ r' Hr Hr' H; cbn; destruct (H n) as [_ [(m&H2&H3)|(H2&H3&_)]].
  + left; rewrite H2; constructor; eapply eqs_trans; [apply eqs_sym; exact (eqp_eqs _ _ _ _ _ _ _ _ _ H3)|exact Hv].
  + right; pose proof (eqs_kind _ _ _ _ _ _ _ Hv); subst k; split; [exact H2|exact (VAL_eqs _ _ _ _ _ _ _ _ Hr' H3 Hv)].
- intros G r n u so k k' s f v s' v' HN0 IHn _ IHu Hu Hv σ r' Hr Hr' H; cbn.
  destruct (NE_ok _ _ _ _ _ _ HN0 Hr) as [Hs _].
  assert (Hi := SUBN_inst _ _ _ _ _ u H).
  pose proof (STB_sub _ _ _ _ _ _ _ _ _ Hr Hr' H (dm_wf _ Hs) Hu) as Hu'.
  specialize (IHu _ _ Hr Hr' (dm_wf _ Hs) H).
  destruct (IHn _ _ Hr Hr' H) as [K|[HN K]].
  + left; apply (neApp _ _ _ _ _ k k' s f v); auto; now rewrite Hi.
  + right; cbn in HN; split; [lia|].
    refine (VAL_eqs _ _ _ _ _ _ _ _ Hr' (apply_val (S (size k)) _ _ _ _ so _ _ _ _ _ (IHN _ _) _ Hr' Hs K IHu Hu') _); [lia|lia|now rewrite Hi].
- intros G r P a b n m k s k1 s1 v1 Hn Hm Hw HL IH Hc He σ r' Hr Hr' H; left; cbn.
  apply (neStk _ _ _ _ _ _ m k s); [exact (STB_sub _ _ _ _ _ _ kS _ _ Hr Hr' H (Nr_wf G) Hn)|now rewrite (SUBN_inst _ _ _ _ _ n H)|exact Hw| |exact (STB_sub _ _ _ _ _ _ kS _ _ Hr Hr' H (Cv_cand G) Hc)|exact He].
  replace (subst_term (up_term_term σ) P)[(subst_term σ n)..] with (subst_term σ P[n..]) by now asimpl.
  now apply IH.
- intros; constructor.
- intros G r u so s C _ IH σ r' Hr Hr' _ H; constructor; now apply IH.
- intros G r u so k k' s f _ IH σ r' Hr Hr' Hs H; constructor; intros D w b v Hb; pose proof (dm_wf _ Hs) as Hd.
  assert (Eq : subst_term (up_term_term σ) (tApp (shf u) (tRel 0) so) = tApp (shf (subst_term σ u)) (tRel 0) so) by (cbn; now rewrite shf_sub).
  refine (eq_ind _ (fun t => VAL D _ t k' _ _) _ _ Eq).
  assert (okE (Ent b k (rstS w (dm s)) v)) by now apply okE_ent.
  apply (IH D w b v Hb); [now apply okenv_cons, okenv_rst|now apply okenv_cons, okenv_rst|now apply Hs|now apply SUBN_cons].
Qed.

Theorem substitution G (r : env G) B u k (d : sem k G) v k' (s : sem k' G) : okenv r -> wf d -> VAL G r u k d v -> STB r u d v ->
  LR G (cons (Ent (inst r u) k d v) r) B k' s -> LR G r B[u..] k' s.
Proof.
intros Hr Hd Hu Hok H; apply (proj1 (substitution_all (S (size k))) _ _ _ _ _ H); [apply okenv_cons; [split; [exact Hd|exact (proj1 Hok)]|exact Hr]|exact Hr|].
intros [|n]; [split; [reflexivity|right; split; [cbn; lia|now split]]|].
split; [reflexivity|left; exists n; split; [reflexivity|apply eqE_refl, Hr]].
Qed.
Theorem substitution_iff G (r : env G) B u k (d : sem k G) v k' (s : sem k' G) k0 (s0 : sem k0 G) :
  okenv r -> wf d -> VAL G r u k d v -> STB r u d v -> LR G (cons (Ent (inst r u) k d v) r) B k0 s0 ->
  (LR G (cons (Ent (inst r u) k d v) r) B k' s <-> LR G r B[u..] k' s).
Proof.
intros Hr Hd Hu Hok H0; split; [now apply substitution|intros Hi].
assert (Ho : okenv (cons (Ent (inst r u) k d v) r)) by (apply okenv_cons; [split; [exact Hd|exact (proj1 Hok)]|exact Hr]).
pose proof (proj1 irr _ _ _ _ _ (substitution _ _ _ _ _ _ _ _ _ Hr Hd Hu Hok H0) _ _ Hr Hi) as Q.
pose proof (eqI_kind _ _ _ _ _ Q); subst k0; apply eqI_inv in Q as (_&E1&E2); now apply (LR_eqS _ _ _ _ _ _ Ho H0).
Qed.

(** * Universes: [PROP] is impredicative, [U] is predicative *)
Theorem univ_El G (r : env G) A so (P : val G (kT so)) : VAL G r A (kT so) tt P -> LR G r A kS P.
Proof. exact (VAL_inv _ _ _ _ _ _). Qed.
(* the elements of PROP are exactly the reducible types of kind [kS] *)
Theorem prop_iff G (r : env G) A (P : val G (kT prop)) : okenv r ->
  (LR G r A kS P <-> VAL G r A (kT prop) tt P /\ STB r A (tt : sem (kT prop) G) P).
Proof.
intros Hr; split; [intros H|intros [H _]; exact (univ_El _ _ _ _ _ H)].
pose proof (LR_wf _ _ _ _ _ H Hr) as Hw; destruct (LR_escape _ _ _ _ _ Hr H) as [H1 H2].
assert (T : forall D t (C : rel D), isCand D C -> tyv prop D t C) by (intros D t C HC; split; [exact HC|discriminate]).
split; [now constructor|]; split.
- split; [exact H1|split; [now apply T|split; [now apply T|apply eqr_refl]]].
- intros D w r' H'; pose proof (isCand_rst _ _ w _ Hw) as Hw'; split; [exact (H2 D w r' H')|split; [now apply T|split; [now apply T|apply eqr_refl]]].
Qed.
(* those of U are the ones that are moreover small, in all related environments *)
Theorem set_iff G (r : env G) A (P : val G (kT set)) : okenv r ->
  (LR G r A kS P /\ (forall D (w : D ≤ G) r', sim (rste w r) r' -> small D (inst r' A) (rst w P)) <->
   VAL G r A (kT set) tt P /\ STB r A (tt : sem (kT set) G) P).
Proof.
intros Hr; split.
- intros [H Hsm]; pose proof (LR_wf _ _ _ _ _ H Hr) as Hw; destruct (LR_escape _ _ _ _ _ Hr H) as [H1 H2].
  assert (S1 : forall D (w : D ≤ G), small D (R w (inst r A)) (rst w P)).
  { intros D w; rewrite <- inst_rst; apply Hsm, sim_refl, okenv_rst, Hr. }
  assert (S0 : small G (inst r A) P).
  { pose proof (S1 G idw) as K; rewrite R_id in K; apply (small_eqr _ _ _ _ K); intros X u t t'; unfold rst; now rewrite idr. }
  split; [now constructor|]; split.
  + split; [exact H1|split; [now split|split; [now split|apply eqr_refl]]].
  + intros D w r' H'; pose proof (isCand_rst _ _ w _ Hw) as Hw'; split; [exact (H2 D w r' H')|split; [split; [exact Hw'|intros _; apply S1]|split; [split; [exact Hw'|intros _; now apply Hsm]|apply eqr_refl]]].
- intros [H [_ HS]]; split; [exact (univ_El _ _ _ _ _ H)|]; intros D w r' H'; exact (proj2 (proj1 (proj2 (proj2 (HS D w r' H')))) eq_refl).
Qed.
Theorem univ_sub G (r : env G) A B so (P : val G (kT so)) k (s : sem k G) : okenv r -> VAL G r A (kT so) tt P -> STB r A (tt : sem (kT so) G) P ->
  LR G (cons (Ent (inst r A) (kT so) tt P) r) B k s -> LR G r B[A..] k s.
Proof. intros Hr H1 H2; exact (substitution G r B A (kT so) tt P k s Hr I H1 H2). Qed.

Theorem univ_nat G (r : env G) : okenv r -> VAL G r tNat (kT set) tt Nr /\ STB r tNat (tt : sem (kT set) G) Nr.
Proof.
intros Hr; apply set_iff; [exact Hr|]; split; [constructor; apply eqr_refl|].
intros D w r' _; apply smNat; [change ([tNat ⤳* tNat]); reflexivity|intros X u t t'; split; auto].
Qed.
Lemma shf_one t b : (shf t)[b..] = t. Proof. now asimpl. Qed.
(* PROP: any domain. *)
Theorem prop_pi G (r : env G) F so B k (s : sem (kA so k kS) G) : okenv r -> LR G r F k (dm s) ->
  (forall D (w : D ≤ G) b v, Ok (rstS w (dm s)) b v ->
     VAL D (cons (Ent b k (rstS w (dm s)) v) (rste w r)) B (kT prop) tt (cd s D w b v)) ->
  VAL G r (tProd F so B) (kT prop) tt (PiR s) /\ STB r (tProd F so B) (tt : sem (kT prop) G) (PiR s).
Proof.
intros Hr HF HB; apply prop_iff; [exact Hr|]; apply (lrPi_free G r F so B k kS s Hr HF).
intros D w b v Hv; exact (univ_El _ _ _ _ _ (HB D w b v Hv)).
Qed.
(* U: the domain is itself in U or in PROP. *)
Theorem set_pi G (r : env G) F so B (s : sem (kA so kS kS) G) : okenv r ->
  VAL G r F (kT so) tt (dm s) -> STB r F (tt : sem (kT so) G) (dm s) ->
  (forall D (w : D ≤ G) b v, Ok (rstS w (dm s)) b v ->
     VAL D (cons (Ent b kS (rstS w (dm s)) v) (rste w r)) B (kT set) tt (cd s D w b v) /\
     STB (cons (Ent b kS (rstS w (dm s)) v) (rste w r)) B (tt : sem (kT set) D) (cd s D w b v)) ->
  VAL G r (tProd F so B) (kT set) tt (PiR s) /\ STB r (tProd F so B) (tt : sem (kT set) G) (PiR s).
Proof.
intros Hr HF HFs HB; destruct (lrPi_free G r F so B kS kS s Hr (univ_El _ _ _ _ _ HF) (fun D w b v Hv => univ_El _ _ _ _ _ (proj1 (HB D w b v Hv)))) as [Hs HL].
apply set_iff; [exact Hr|]; split; [exact HL|]; intros D w r' H'.
pose proof (dm_wf _ Hs) as Hd.
apply (smPi _ _ (inst r' F) so (subst_term (up_term_term (sub r')) B) (rst w (dm s : rel G)) (fun X u b => cd s X (u @@ w) b tt)); [change ([inst r' (tProd F so B) ⤳* inst r' (tProd F so B)]); reflexivity| | |].
- intros e; subst so; exact (proj2 (proj1 (proj2 (proj2 (proj2 HFs D w r' H')))) eq_refl).
- intros X u b Hb.
  assert (Hv : Ok (rstS (u @@ w) (dm s)) b tt) by (red; cbn; unfold rst in *; now rewrite idl).
  pose proof (okE_ent _ _ (u @@ w) _ _ _ _ Hd Hv) as He; pose proof (okenv_cons _ _ _ He (okenv_rst _ _ (u @@ w) _ Hr)) as Ho.
  destruct (HB X (u @@ w) b tt Hv) as [_ [_ K]].
  specialize (K X idw (cons (Ent b kS (rstS (u @@ w) (dm s)) tt) (rste u r'))).
  assert (Hsim : sim (rste idw (cons (Ent b kS (rstS (u @@ w) (dm s)) tt) (rste (u @@ w) r))) (cons (Ent b kS (rstS (u @@ w) (dm s)) tt) (rste u r'))).
  { intros [|n]; [exact (rstE_id _ _ (Ho 0))|].
    eapply eqE_trans; [exact (rstE_id _ _ (Ho (S n)))|]; eapply eqE_trans; [apply eqE_sym, rstE_comp, Hr|apply eqE_rst, H']. }
  pose proof (proj2 (proj1 (proj2 (proj2 (K Hsim)))) eq_refl) as Q.
  replace (ap u (subst_term (up_term_term (sub r')) B) b) with (inst (cons (Ent b kS (rstS (u @@ w) (dm s)) tt) (rste u r')) B).
  + apply (small_eqr _ _ _ _ Q); intros Y y t t'; cbn; unfold rst; now rewrite idr.
  + unfold ap, inst; rewrite substRen_term, substSubst_term; apply ext_term; intros [|n]; [reflexivity|].
    change (R u (et (r' n)) = (ren_term (upRen_term_term (wk_to_ren (wk u))) (shf (et (r' n))))[b..]); rewrite shf_ren, shf_one; reflexivity.
- intros X u t t'; unfold rst; rewrite (PiR_spec _ _ _ _ Hs X (u @@ w) t t'); unfold PiS; split; intros K Y y b.
  + intros v b' v' Hb; destruct v; specialize (K Y y b b'); rewrite <- assoc in K; apply K; red in Hb; cbn in Hb; unfold rst in Hb; now rewrite idl in Hb.
  + intros b' Hb; specialize (K Y y b tt b' tt); rewrite <- assoc in Hb |- *; apply K; red; cbn; unfold rst; now rewrite idl.
Qed.

(** the elements of U reduce to a small type former or to a neutral *)
Theorem set_inv G (r : env G) A (P : val G (kT set)) : STB r A (tt : sem (kT set) G) P ->
  (exists n, inhabited ([inst r A ⤳* n]) /\ inhabited (whne n)) \/ inhabited ([inst r A ⤳* tNat]) \/
  (exists F so B, inhabited ([inst r A ⤳* tProd F so B]) /\ (so = set -> exists Q, small G F Q)).
Proof.
intros [(_&[_ H]&_) _]; destruct (H eq_refl); [left; eexists; split; constructor; eassumption|right; left; now constructor|right; right].
do 3 eexists; split; [constructor; eassumption|]; eauto.
Qed.
(** [U] is not closed under quantification over a universe, nor does it contain one *)
Lemma small_whnf G t C : small G t C -> whnf t -> inhabited (whne t) \/ t = tNat \/ (exists F so B, t = tProd F so B /\ (so = set -> exists Q, small G F Q)).
Proof.
intros H Ht; destruct H as [G t n C H Hn _|G t C H _|G t F so B P Q C H HP _ _]; pose proof (red_whnf _ _ H Ht); subst; [left; now constructor|right; now left|right; right].
exists F, so, B; split; [reflexivity|]; eauto.
Qed.
Lemma small_sort G s C : ~ small G (tSort s) C.
Proof. intros H; destruct (small_whnf _ _ _ H ltac:(constructor)) as [[K]|[K|(F&so&B&K&_)]]; [inversion K|discriminate K|discriminate K]. Qed.
Theorem set_pred G (r : env G) s B C : ~ STB r (tProd (tSort s) set B) (tt : sem (kT set) G) C.
Proof.
intros [(_&[_ H]&_) _]; specialize (H eq_refl); destruct (small_whnf _ _ _ H ltac:(constructor)) as [[K]|[K|(F&so&B'&K&HF)]]; [inversion K|discriminate K|].
injection K; intros _ e e'; subst so F; destruct (HF eq_refl) as [Q HQ]; exact (small_sort _ _ _ HQ).
Qed.
Theorem set_no_sort G (r : env G) s C : ~ STB r (tSort s) (tt : sem (kT set) G) C.
Proof. intros [(_&[_ H]&_) _]; exact (small_sort _ _ _ (H eq_refl)). Qed.
