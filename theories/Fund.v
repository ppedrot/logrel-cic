(* The fundamental lemma, over any instance of the typing interface. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes AccRel IdRel LR Subst Irr Valid Sem Rules Nat Empty Id Prod Sig Acc AccElim Typing.
Section Gt.
Context {GT : GenTyping}.

(** * Universes *)
Definition ty_nat Γ : ETy Γ set tNat tNat.
Proof. refine {| tyc := caN |}; intros G r Hr; split; [exact (HN _ _ _ Hr)|split; [exact (HN _ _ _ Hr)|exact (Tcv_tm _ _ _ _ (tcv_nat _ (cwf G)))]]. Defined.
(* a type has a code in a universe when its instances are typed in it; [H] is the validity of the type itself *)
Definition tm_code {Γ A B} s (x : forall G (r : env G), VE Γ r -> uV s G) :
  (forall G (r : env G) (H : VE Γ r), LR s G r A _ (El (Uc (sm s (inst r A) (x G r H)))) /\ LR s G r B _ (El (Uc (sm s (inst r A) (x G r H)))) /\ Tcv G (inst r A) (inst r B)) ->
  (forall G (r r' : env G), VE Γ r -> sim r r' -> tcv G (tSort s) (inst r A) (inst r' B)) -> ETm Γ set A B (tSort s).
Proof.
intros H K; refine {| tmc := fun G r H => @mkPt _ G _ (ucd s G) (x G r H) |}; intros G r Hr; split; [apply ucd_LR|].
assert (KA : forall G (r r' : env G), VE Γ r -> sim r r' -> tcv G (tSort s) (inst r A) (inst r' A)).
{ intros D q q' Hq Hs; pose proof (VE_sim _ _ _ _ Hq Hs) as Hq'; exact (tcv_trans _ _ _ _ _ (K _ _ _ Hq Hs) (tcv_sym _ _ _ _ (K _ _ _ Hq' (proj1 Hq')))). }
assert (KB : forall G (r r' : env G), VE Γ r -> sim r r' -> tcv G (tSort s) (inst r B) (inst r' B)).
{ intros D q q' Hq Hs; exact (tcv_trans _ _ _ _ _ (tcv_sym _ _ _ _ (K _ _ _ Hq (proj1 Hq))) (K _ _ _ Hq Hs)). }
destruct (H _ _ Hr) as (H1&H2&H3); refine (u_V2 _ _ _ _ _ _ (proj1 Hr) _ _ (K _ _ _ Hr (proj1 Hr)) H1 H2);
  intros D w r' Hs; rewrite <- inst_rst; [apply KA|apply KB]; try exact Hs; exact (VE_rst _ _ _ _ w Hr).
Defined.
(* the code of a proposition, in PROP, has the proposition itself as its type *)
Lemma P_code G (r : env G) A B (F : fam G) (C : rel G) : okenv r -> LR prop G r A _ (cS U_leaf G F C) /\ LR prop G r B _ (cS U_leaf G F C) /\ Tcv G (inst r A) (inst r B) ->
  LR prop G r A _ (cS U_leaf G (tmf (inst r A)) C) /\ LR prop G r B _ (cS U_leaf G (tmf (inst r A)) C) /\ Tcv G (inst r A) (inst r B).
Proof.
intros Hr (H1&H2&H3); assert (HQ : Q (cS U_leaf G F C) (cS U_leaf G (tmf (inst r A)) C)).
{ pose proof (LR_wf _ _ _ _ _ _ H1) as (HC&_); assert (HC' : cand F C) by exact HC.
  refine (cS_Q _ _ _ _ _ HC' (fun _ _ _ _ => conj (fun q => q) (fun q => q)) _); change (Tcv G (F G hid) (Rh (@hid _ G) (inst r A))); rewrite Rh_id; exact (Tcv_sym _ _ _ (LR_Tcv _ _ _ _ _ _ Hr H1)). }
exact (conj (LR_Q _ _ _ _ _ _ _ _ Hr H1 HQ) (conj (LR_Q _ _ _ _ _ _ _ _ Hr H2 HQ) H3)).
Qed.
Lemma under_tm Γ sA A (ca : cfam Γ) s B C (HA : LRf Γ sA A ca) (e : ETm (Γ ,, A @ sA) set B C (tSort s)) G (r r' : env G) X : VE Γ r -> sim r r' -> Tcv G X (inst r A) ->
  tcv (ct G ,, X @ set) (tSort s) (upi r B) (upi r' C).
Proof.
intros Hr Hs HX; destruct (fresh _ _ _ _ _ _ _ X Hr (HA _ _ Hr) HX) as (KC&r1&V1&E1&E2).
destruct (fresh_sim _ _ _ _ _ _ (proj1 V1) (E2 (tRel 0)) E1 Hs) as (r1'&S1&_&E3); pose proof (tm_tcv _ _ _ _ _ e _ _ _ V1 S1) as K; rewrite (E2 B), (E3 C) in K; exact K.
Qed.
Definition tm_prop Γ : ETm Γ set (tSort prop) (tSort prop) (tSort set).
Proof. refine (tm_code set (fun G r _ => mkU (cT no_leaf G prop)) _ _); intros G r; [intros Hr; exact (ty_ok (ty_sort Γ prop) _ _ Hr)|intros r' _ _; exact (tcv_prop _ (cwf G))]. Defined.
Definition tm_nat Γ : ETm Γ set tNat tNat (tSort set).
Proof. refine (tm_code set (fun G r _ => mkU (cN no_leaf G)) _ _); intros G r; [intros Hr; exact (ty_ok (ty_nat Γ) _ _ Hr)|intros r' _ _; exact (tcv_nat _ (cwf G))]. Defined.
Definition tm_empty Γ s : ETm Γ set (tEmpty s) (tEmpty s) (tSort s).
Proof.
refine (tm_code s (fun G r _ => match s return uV s G with set => mkU (cS no_leaf G (emf set) (N0 (emf set))) | prop => N0 (emf prop) end) _ _); intros G r.
- intros Hr; pose proof (ty_ok (ty_empty Γ s) _ _ Hr) as H; destruct s; exact H.
- intros r' _ _; exact (tcv_empty _ s (cwf G)).
Defined.
Section Binders.
Context {Γ : context} {sA sB : sort} {A C B D : term}.
Lemma bnd_tcv (eA : ETy Γ sA A C) (eB : ETm (Γ ,, A @ sA) set B D (tSort sB)) G (r r' : env G) : VE Γ r -> sim r r' ->
  Tcv G (inst r A) (inst r' C) /\ tcv (ct G ,, inst r A @ set) (tSort sB) (upi r B) (upi r' D) /\ tcv (ct G ,, inst r' C @ set) (tSort sB) (upi r' D) (upi r' D).
Proof.
intros Hr Hs; pose proof (VE_sim _ _ _ _ Hr Hs) as Hr'; pose proof (fun G r H => proj1 (ty_ok eA G r H)) as HA; pose proof (ty_tcv _ _ _ _ eA _ _ _ Hr Hs) as K; split; [exact K|split].
- refine (under_tm _ _ _ _ _ _ _ HA eB _ _ _ _ Hr Hs _); exact (Tcv_l _ _ _ K).
- refine (under_tm _ _ _ _ _ _ _ HA (tm_trans (tm_sym eB) eB) _ _ _ _ Hr' (proj1 Hr') _); exact (Tcv_sym _ _ _ (ty_tcv _ _ _ _ eA _ _ _ Hr' (proj1 Hr'))).
Qed.
End Binders.
Definition tm_prod_set {Γ sA A C B D} (eA : ETm Γ set A C (tSort sA)) (eB : ETm (Γ ,, A @ sA) set B D (tSort set)) : ETm Γ set (tProd A B) (tProd C D) (tSort set).
Proof.
refine (tm_code set (fun G r Hr => mkU (cP no_leaf G (bdf (upi r B)) G hid _ (Uc (sm sA (inst r A) (smf eA G r Hr))) _ _ (fun X w b v (k : KX b (tyc (univ_ty eA) G r Hr) w v) =>
  Uc (sm set (inst (bnd (tyc (univ_ty eA)) Hr X w b v) B) (smf eB X (bnd (tyc (univ_ty eA)) Hr X w b v) (bnd_VE (fun G r H => proj1 (ty_ok (univ_ty eA) G r H)) Hr w k)))))) _ _); [|].
- intros G r Hr; exact (ty_ok (ty_pi (univ_ty eA) (univ_ty eB)) _ _ Hr).
- intros G r r' Hr Hs; destruct (bnd_tcv (univ_ty eA) eB _ _ _ Hr Hs) as (_&K2&K3); exact (tcv_prodU _ _ _ _ _ _ (tm_tcv _ _ _ _ _ eA _ _ _ Hr Hs) K2 K3).
Defined.
(* impredicativity: the domain is any type, as the code is only the relation of the product *)
Definition tm_prod_prop {Γ sA A C B D} (eA : ETy Γ sA A C) (eB : ETm (Γ ,, A @ sA) set B D (tSort prop)) : ETm Γ set (tProd A B) (tProd C D) (tSort prop).
Proof.
refine (tm_code prop (fun G r Hr => sqr (Pi (fun G r H => proj1 (ty_ok eA G r H)) (tyc (univ_ty eB)) B Hr)) _ _); [|].
- intros G r Hr; exact (P_code _ _ _ _ _ _ (proj1 Hr) (ty_ok (ty_pi eA (univ_ty eB)) _ _ Hr)).
- intros G r r' Hr Hs; destruct (bnd_tcv eA eB _ _ _ Hr Hs) as (K1&K2&K3); exact (tcv_prodP _ _ _ _ _ K1 K2 K3).
Defined.

Definition tm_sig_set {Γ sA sB A C B D} (eA : ETm Γ set A C (tSort sA)) (eB : ETm (Γ ,, A @ sA) set B D (tSort sB)) : ETm Γ set (tSig A B) (tSig C D) (tSort set).
Proof.
refine (tm_code set (fun G r Hr => mkU (cG no_leaf G (bdf (upi r B)) G hid _ (Uc (sm sA (inst r A) (smf eA G r Hr))) _ _ (fun X w b v (k : KX b (tyc (univ_ty eA) G r Hr) w v) =>
  Uc (sm sB (inst (bnd (tyc (univ_ty eA)) Hr X w b v) B) (smf eB X (bnd (tyc (univ_ty eA)) Hr X w b v) (bnd_VE (fun G r H => proj1 (ty_ok (univ_ty eA) G r H)) Hr w k)))))) _ _); [|].
- intros G r Hr; exact (ty_ok (ty_sig (univ_ty eA) (univ_ty eB)) _ _ Hr).
- intros G r r' Hr Hs; destruct (bnd_tcv (univ_ty eA) eB _ _ _ Hr Hs) as (_&K2&K3); exact (tcv_sig _ _ _ _ _ _ _ (tm_tcv _ _ _ _ _ eA _ _ _ Hr Hs) K2 K3).
Defined.
(* the type of the second projection of a pair mentions the first one *)
Definition tm_sndBeta {Γ sA sB A A' B B' a a' b b'} (eA : ETy Γ sA A A') (eB : ETy (Γ ,, A @ sA) sB B B') (ea : ETm Γ sA a a' A) (eb : ETm Γ sB b b' B[a..]) :
  ETm Γ sB (tSnd (tPair A B a b)) b B[(tFst (tPair A B a b))..].
Proof. exact (tm_conv (tm_sndBeta0 eA eB ea eb) (ty_subst eA (ty_l eB) (tm_sym (tm_fstBeta eA eB ea eb)))). Defined.

(* accessibility is in PROP, even on a large type *)
Definition tm_acc {Γ sA A A' R R' x x'} (eA : ETy Γ sA A A') (eR : ETm Γ set R R' (accRelTy A)) (ex : ETm Γ sA x x' A) : ETm Γ set (tAcc A R x) (tAcc A' R' x') (tSort prop).
Proof.
refine (tm_code prop (fun G r Hr => aW eA eR ex Hr) (fun G r Hr => P_code _ _ _ _ _ _ (proj1 Hr) (acc_ok eA eR ex Hr)) _); intros G r r' Hr Hs.
pose proof (tm_tcv _ _ _ _ _ eR _ _ _ Hr Hs) as K; rewrite inst_rel in K; exact (tcv_acc _ _ _ _ _ _ _ (ty_tcv _ _ _ _ eA _ _ _ Hr Hs) K (tm_tcv _ _ _ _ _ ex _ _ _ Hr Hs)).
Defined.

(* and so is equality *)
Definition tm_id {Γ sA A A' x x' y y'} (eA : ETy Γ sA A A') (ex : ETm Γ sA x x' A) (ey : ETm Γ sA y y' A) : ETm Γ set (tId A x y) (tId A' x' y') (tSort prop).
Proof.
refine (tm_code prop (fun G r Hr => iB eA Hr ex ey) (fun G r Hr => P_code _ _ _ _ _ _ (proj1 Hr) (id_ok eA Hr ex ey)) _); intros G r r' Hr Hs.
exact (tcv_id _ _ _ _ _ _ _ (ty_tcv _ _ _ _ eA _ _ _ Hr Hs) (tm_tcv _ _ _ _ _ ex _ _ _ Hr Hs) (tm_tcv _ _ _ _ _ ey _ _ _ Hr Hs)).
Defined.

(* numerals *)
Definition tm_zero Γ : ETm Γ set tZero tZero tNat.
Proof. refine {| tmc := fun G r _ => @mkPt _ G _ (cN U_leaf G) vZ |}; intros G r Hr; split; [exact (HN _ _ _ Hr)|apply V2_zero]. Defined.
Definition tm_succ {Γ n n'} (e : ETm Γ set n n' tNat) : ETm Γ set (tSucc n) (tSucc n') tNat.
Proof. refine {| tmc := fun G r Hr => @mkPt _ G _ (cN U_leaf G) (vS (nv e G r Hr)) |}; intros G r Hr; split; [exact (HN _ _ _ Hr)|apply V2_succ; exact (nv_V2 _ _ e _ _ Hr)]. Defined.

(** * Contexts: valid environments exist *)
(* their entries need not be variables: see [Main] for the identity *)
Definition IdE Γ : Prop := exists (G : con) (r : env G), VE Γ r.
Definition cnil : con := mkC ε wfc_nil.
Definition env0 : env cnil := fun _ => Ent tZero (cN U_leaf cnil) vZ.
Lemma env0_VE : VE ε env0. Proof. split; [|exact I]; intros n; exact (okN _ _ _ _ (proj2 (proj2 (proj2 (V2_zero cnil env0))))). Qed.
Lemma id_nil : IdE ε. Proof. exact (ex_intro _ cnil (ex_intro _ env0 env0_VE)). Qed.
Lemma id_cons {Γ A s} (H : IdE Γ) (e : ETy Γ s A A) : IdE (Γ ,, A @ s).
Proof.
destruct H as (G&r&Hr); pose proof (proj1 (ty_ok e _ _ Hr)) as HA; destruct (fresh _ _ _ _ _ _ _ _ Hr HA (Tcv_l _ _ _ (ty_tcv _ _ _ _ e _ _ _ Hr (proj1 Hr)))) as (KC&r1&V1&_).
exact (ex_intro _ _ (ex_intro _ r1 V1)).
Qed.

(** * Cumulativity *)
(* By cumulativity, a type of sort [prop] is also one of sort [set], with the same code. The judgements, which do not mention sorts,
   are interpreted at sort [set]; the rules which need the sort [prop] go back to it by irrelevance across sorts, [irr_sort]. *)
Definition ty_set {Γ s A B} (e : ETy Γ s A B) : ETy Γ set A B.
Proof. refine {| tyc := tyc e |}; intros G r Hr; destruct (ty_ok e _ _ Hr) as (H1&H2&H3); destruct s; [exact (conj H1 (conj H2 H3))|exact (conj (lrCum _ _ _ _ _ H1) (conj (lrCum _ _ _ _ _ H2) H3))]. Defined.
Definition tm_set {Γ s t u A} (e : ETm Γ s t u A) : ETm Γ set t u A.
Proof. refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2]; split; [destruct s; [exact H1|exact (lrCum _ _ _ _ _ H1)]|exact H2]. Defined.
(* the rule of cumulativity: the code of a proposition is a small code *)
Definition tm_cum {Γ s A B} (e : ETm Γ set A B (tSort s)) : ETm Γ set A B (tSort set).
Proof.
refine (tm_code set (fun G r Hr => sm s (inst r A) (smf e G r Hr)) (fun G r Hr => ty_ok (ty_set (univ_ty e)) G r Hr) _).
intros G r r' Hr Hs; pose proof (tm_tcv _ _ _ _ _ e _ _ _ Hr Hs) as K; destruct s; [exact K|exact (tcv_cum _ _ _ K)].
Defined.
Definition hs Δ s A : Prop := forall G (r : env G), VE Δ r -> exists V (c : bcode G V), LR s G r A _ c.
Lemma hs_l {Δ s A B} (e : ETy Δ s A B) : hs Δ s A. Proof. intros G r Hr; eexists _, _; exact (proj1 (ty_ok e _ _ Hr)). Qed.
Lemma hs_inv {Δ sA A A' R R' x x'} (eA : ETy Δ sA A A') (eR : ETm Δ set R R' (accRelTy A)) (ex : ETm Δ sA x x' A) : hs Δ prop (accInvTy A R x).
Proof. intros G r Hr; eexists _, _; exact (proj1 (inv_ok eA eR ex Hr)). Qed.
(* a type of two sorts has the same elements at both *)
Definition tm_at {Δ s s' t u A} (h : hs Δ s' A) (e : ETm Δ s t u A) : ETm Δ s' t u A.
Proof.
refine {| tmc := tmc e |}; intros G r Hr; destruct (tm_ok e _ _ Hr) as [H1 H2]; split; [|exact H2]; destruct (h _ _ Hr) as (V&c&K).
exact (LR_Q _ _ _ _ _ _ _ _ (proj1 Hr) K (irr_sort _ _ _ _ _ _ _ _ _ (proj1 Hr) K H1)).
Defined.
(* the last type of a context, when it has sort [s'] *)
Lemma VE_set {Γ A s G} {r : env G} : VE (Γ ,, A @ s) r -> VE (Γ ,, A @ set) r.
Proof. destruct s; [exact (fun H => H)|]; intros [Hr [H1 H2]]; exact (conj Hr (conj H1 (lrCum _ _ _ _ _ H2))). Qed.
Definition ctx_at {Γ A s B B'} s' (e : ETy (Γ ,, A @ set) s B B') : ETy (Γ ,, A @ s') s B B' :=
  {| tyc := fun G r Hr => tyc e G r (VE_set Hr); ty_ok := fun G r Hr => ty_ok e G r (VE_set Hr) |}.

(** ** Rules at sort [set] *)
Definition s_emptyElim {Γ s P P' e e'} (eP : ETy (Γ ,, tEmpty s @ set) set P P') (ee : ETm Γ set e e' (tEmpty s)) : ETm Γ set (tEmptyElim P e) (tEmptyElim P' e') P[e..] :=
  empty_elim (ctx_at s eP) _ _ (tm_at (hs_l (ty_empty Γ s)) ee).
Section Acc.
Context {Γ : context} {A A' R R' x x' : term} (eA : ETy Γ set A A') (eR : ETm Γ set R R' (accRelTy A)) (ex : ETm Γ set x x' A).
Definition s_accIntro {f f'} (ef : ETm Γ set f f' (accInvTy A R x)) : ETm Γ set (tAccIntro A R x f) (tAccIntro A' R' x' f') (tAcc A R x) :=
  tm_set (tm_accIntro eA eR ex (tm_at (hs_inv eA eR ex) ef)).
Context {P P' F F' : term} (eP : ETy (Γ ,, A @ set ,, accMotTy A R @ set) set P P') (eF : ETm Γ set F F' (elimAccHypTy A R P)).
Definition s_accElim {p p'} (ep : ETm Γ set p p' (tAcc A R x)) : ETm Γ set (tAccElim A R P F x p) (tAccElim A' R' P' F' x' p') P[p .: x..] :=
  tm_accElim eA eR (ctx_at prop eP) eF ex (tm_at (hs_l (ty_acc eA eR ex)) ep).
Definition s_accBeta {f} (ef : ETm Γ set f f (accInvTy A R x)) : ETm Γ set (tAccElim A R P F x (tAccIntro A R x f)) (accRed A R P F x f) P[(tAccIntro A R x f) .: x..] :=
  tm_accBeta eA eR (ctx_at prop eP) eF (tm_l ex) (tm_at (hs_inv eA eR ex) ef).
End Acc.
Definition s_idElim {Γ A A' x x' P P' hr hr' y y' e e'} (eA : ETy Γ set A A') (ex : ETm Γ set x x' A) (eP : ETy (Γ ,, A @ set ,, idMotTy A x @ set) set P P')
  (eh : ETm Γ set hr hr' P[(tRefl A x) .: x..]) (ey : ETm Γ set y y' A) (ee : ETm Γ set e e' (tId A x y)) : ETm Γ set (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e') P[e .: y..] :=
  tm_idElim eA ex (ctx_at prop eP) eh ey (tm_at (hs_l (ty_id eA ex ey)) ee).
Definition s_idBeta {Γ A x P hr} (eA : ETy Γ set A A) (ex : ETm Γ set x x A) (eP : ETy (Γ ,, A @ set ,, idMotTy A x @ set) set P P)
  (eh : ETm Γ set hr hr P[(tRefl A x) .: x..]) : ETm Γ set (tIdElim A x P hr x (tRefl A x)) hr P[(tRefl A x) .: x..] := tm_idBeta eA ex (ctx_at prop eP) eh.

(** * Fundamental lemma *)
Fixpoint lift (Γ : ctx) : context := match Γ with nil => ε | Datatypes.cons A Γ => lift Γ ,, A @ set end.
Definition SCx (Γ : ctx) : Type := IdE (lift Γ).
Definition STy (Γ : ctx) A B : Type := ETy (lift Γ) set A B.
Definition STm (Γ : ctx) t u A : Type := ETm (lift Γ) set t u A.
Lemma in_ct_lift Γ n A : in_ct Γ n A -> in_ctx (lift Γ) n A set.
Proof. induction 1; cbn; now constructor. Qed.
Theorem fundamental : (forall Γ, [ ⊢ Γ ] -> SCx Γ) * ((forall Γ A, [ Γ ⊢ A ] -> STy Γ A A) * ((forall Γ t A, [ Γ ⊢ t : A ] -> STm Γ t t A) *
  ((forall Γ A B, [ Γ ⊢ A ≡ B ] -> STy Γ A B) * (forall Γ t u A, [ Γ ⊢ t ≡ u : A ] -> STm Γ t u A)))).
Proof.
apply (typing_r SCx (fun Γ A => STy Γ A A) (fun Γ t A => STm Γ t t A) STy STm); intros; unfold SCx, STy, STm in *; cbn [lift cext] in *.
- exact id_nil.
- eapply id_cons; eassumption.
- apply ty_sort.
- apply ty_nat.
- exact (ty_set (ty_empty _ _)).
- eapply ty_pi; eassumption.
- eapply ty_sig; eassumption.
- eapply ty_set, univ_ty; eassumption.
- apply tm_var, in_ct_lift; assumption.
- apply tm_prop.
- apply tm_nat.
- eapply tm_prod_set; [eapply tm_cum|]; eassumption.
- eapply tm_prod_prop; eassumption.
- eapply tm_lam; eassumption.
- eapply tm_app; eassumption.
- apply tm_zero.
- now apply tm_succ.
- eapply elim_tm; eassumption.
- apply tm_empty.
- eapply s_emptyElim; eassumption.
- eapply tm_acc; eassumption.
- eapply s_accIntro; eassumption.
- eapply s_accElim; eassumption.
- eapply tm_id; eassumption.
- eapply tm_set, tm_refl; eassumption.
- eapply s_idElim; eassumption.
- eapply tm_sig_set; eapply tm_cum; eassumption.
- eapply tm_pair; eassumption.
- eapply tm_fst; eassumption.
- eapply tm_snd; eassumption.
- eapply tm_conv; eassumption.
- eapply tm_cum; eassumption.
- eapply ty_pi; eassumption.
- eapply ty_sig; eassumption.
- eassumption.
- eapply ty_set, univ_ty; eassumption.
- eapply ty_sym; eassumption.
- eapply ty_trans; eassumption.
- eapply tm_beta; eassumption.
- eapply tm_eta; eassumption.
- eapply tm_prod_set; [eapply tm_cum|]; eassumption.
- eapply tm_prod_prop; eassumption.
- eapply tm_app; eassumption.
- eapply tm_lam; eassumption.
- now apply tm_succ.
- eapply elim_tm; eassumption.
- eapply elim_zero; eassumption.
- eapply elim_succ; eassumption.
- eapply s_emptyElim; eassumption.
- eapply tm_acc; eassumption.
- eapply s_accIntro; eassumption.
- eapply s_accElim; eassumption.
- eapply s_accBeta; eassumption.
- eapply tm_id; eassumption.
- eapply tm_set, tm_refl; eassumption.
- eapply s_idElim; eassumption.
- eapply s_idBeta; eassumption.
- eapply tm_sig_set; eapply tm_cum; eassumption.
- match goal with eA : ETy ?G ?sA ?A _, eB : ETy (?G ,, ?A @ ?sA) _ ?B _ |- ETm _ _ _ _ (tSig ?A ?B) => eapply (tm_pair eA eB); eassumption end.
- eapply tm_fst; eassumption.
- eapply tm_snd; eassumption.
- eapply tm_sigEta; eassumption.
- eapply tm_fstBeta; eassumption.
- eapply tm_sndBeta; eassumption.
- eassumption.
- eapply tm_conv; eassumption.
- eapply tm_sym; eassumption.
- eapply tm_trans; eassumption.
- eapply tm_cum; eassumption.
Qed.
Print Assumptions fundamental.
End Gt.
