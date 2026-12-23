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
  refine (S_Q _ _ _ _ _ HC' (fun _ _ _ _ => conj (fun q => q) (fun q => q)) _); change (Tcv G (F G hid) (Rh (@hid _ G) (inst r A))); rewrite Rh_id; exact (Tcv_sym _ _ _ (LR_Tcv _ _ _ _ _ _ Hr H1)). }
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
refine (tm_code set (fun G r Hr => mkU (cP no_leaf G (bdf (upi r B)) G hid _ (Uc (sm sA (inst r A) (smf eA G r Hr))) _ _ (fun X w b v (k : okE (Ex b (tyc (univ_ty eA) G r Hr) w v)) =>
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
refine (tm_code set (fun G r Hr => mkU (cG no_leaf G (bdf (upi r B)) G hid _ (Uc (sm sA (inst r A) (smf eA G r Hr))) _ _ (fun X w b v (k : okE (Ex b (tyc (univ_ty eA) G r Hr) w v)) =>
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

(** * Sorts *)
(* Judgements do not mention sorts. Semantically, a context is given with a sort for each of its types; it is written
   [Δ], and [er Δ] is the context without them. In a valid one, a type has at most one sort. *)
Definition hs Δ s A : Prop := forall G (r : env G), VE Δ r -> exists V (c : bcode G V), LR s G r A _ c.
Lemma hs_uniq {Δ s s' A} : IdE Δ -> hs Δ s A -> hs Δ s' A -> s = s'.
Proof. intros (G&r&Hr) H H'; destruct (H _ _ Hr) as (V&c&K), (H' _ _ Hr) as (V'&c'&K'); exact (proj1 (irr_sort _ _ _ _ _ _ _ _ _ (proj1 Hr) K K')). Qed.
Lemma hs_l {Δ s A B} (e : ETy Δ s A B) : hs Δ s A. Proof. intros G r Hr; eexists _, _; exact (proj1 (ty_ok e _ _ Hr)). Qed.
Lemma hs_r {Δ s A B} (e : ETy Δ s A B) : hs Δ s B. Proof. intros G r Hr; eexists _, _; exact (proj1 (proj2 (ty_ok e _ _ Hr))). Qed.
Lemma hs_t {Δ s t u A} (e : ETm Δ s t u A) : hs Δ s A. Proof. intros G r Hr; eexists _, _; exact (proj1 (tm_ok e _ _ Hr)). Qed.
(* the types of the premises of eliminators *)
Lemma hs_succ {Δ s P P'} (eP : ETy (Δ ,, tNat @ set) s P P') : hs Δ s (elimSuccHypTy P).
Proof. intros G r Hr; eexists _, _; exact (proj2 (Pi_ok (HN Δ) _ _ (Hpi eP) _ _ Hr)). Qed.
Lemma hs_rel {Δ sA A A'} (eA : ETy Δ sA A A') : hs Δ set (accRelTy A).
Proof. intros G r Hr; eexists _, _; exact (cR_LR _ _ _ _ _ _ (proj1 Hr) (proj1 (ty_ok eA _ _ Hr))). Qed.
Lemma hs_inv {Δ sA A A' R R' x x'} (eA : ETy Δ sA A A') (eR : ETm Δ set R R' (accRelTy A)) (ex : ETm Δ sA x x' A) : hs Δ prop (accInvTy A R x).
Proof. intros G r Hr; eexists _, _; exact (proj1 (inv_ok eA eR ex Hr)). Qed.
Lemma hs_br {Δ sA s A A' R R' P P'} (eA : ETy Δ sA A A') (eR : ETm Δ set R R' (accRelTy A)) (eP : ETy (Δ ,, A @ sA ,, accMotTy A R @ prop) s P P') : hs Δ s (elimAccHypTy A R P).
Proof. rewrite hyp_eq; exact (hs_l (eH eA eR eP)). Qed.
Lemma hs_rfl {Δ sA s A A' x x' P P'} (eA : ETy Δ sA A A') (ex : ETm Δ sA x x' A) (eP : ETy (Δ ,, A @ sA ,, idMotTy A x @ prop) s P P') : hs Δ s P[(tRefl A x) .: x..].
Proof. intros G r Hr; eexists _, _; exact (J_LR eA ex eP Hr (tm_l ex) (tm_refl (ty_l eA) (tm_l ex))). Qed.
Lemma hs_sub {Δ sA s A A' B B' a a'} (eA : ETy Δ sA A A') (eB : ETy (Δ ,, A @ sA) s B B') (ea : ETm Δ sA a a' A) : hs Δ s B[a..].
Proof. exact (hs_l (ty_subst eA eB ea)). Qed.

(** * Fundamental lemma *)
(* a type has some sort for all sorts of the variables which make the context valid *)
Definition SCx (Γ : ctx) : Type := { Δ : context | er Δ = Γ /\ IdE Δ }.
Definition STy (Γ : ctx) A B : Type := forall Δ, er Δ = Γ -> IdE Δ -> { s & ETy Δ s A B }.
Definition STm (Γ : ctx) t u A : Type := forall Δ, er Δ = Γ -> IdE Δ -> { s & ETm Δ s t u A }.
(* two sorts of the same type are equal *)
Ltac uq I H H' := let e := fresh in pose proof (hs_uniq I H H') as e; lazymatch type of e with ?x = ?x => fail | _ => subst end.
Ltac sorts := match goal with
| I : IdE ?D, e : ETy ?D _ ?A _, e' : ETy ?D _ ?A _ |- _ => uq I (hs_l e) (hs_l e')
| I : IdE ?D, e : ETy ?D _ ?A _, e' : ETy ?D _ _ ?A |- _ => uq I (hs_l e) (hs_r e')
| I : IdE ?D, e : ETy ?D _ ?A _, e' : ETm ?D _ _ _ ?A |- _ => uq I (hs_l e) (hs_t e')
| I : IdE ?D, e : ETm ?D _ _ _ ?A, e' : ETm ?D _ _ _ ?A |- _ => uq I (hs_t e) (hs_t e')
| I : IdE ?D, e : ETm ?D _ _ _ (tSort ?s) |- _ => uq I (hs_l (ty_sort D s)) (hs_t e)
| I : IdE ?D, e : ETm ?D _ _ _ tNat |- _ => uq I (hs_l (ty_nat D)) (hs_t e)
| I : IdE ?D, e : ETm ?D _ _ _ (tEmpty ?s) |- _ => uq I (hs_l (ty_empty D s)) (hs_t e)
| I : IdE ?D, eA : ETy ?D ?sA ?A _, eB : ETy (?D ,, ?A @ ?sA) _ ?B _, e : ETm ?D _ _ _ (tProd ?A ?B) |- _ => uq I (hs_l (ty_pi (ty_l eA) (ty_l eB))) (hs_t e)
| I : IdE ?D, eA : ETy ?D ?sA ?A _, eB : ETy (?D ,, ?A @ ?sA) _ ?B _, e : ETm ?D _ _ _ (tSig ?A ?B) |- _ => uq I (hs_l (ty_sig (ty_l eA) (ty_l eB))) (hs_t e)
| I : IdE ?D, eA : ETy ?D ?sA ?A _, eB : ETy (?D ,, ?A @ ?sA) _ ?B _, ea : ETm ?D ?sA ?a _ ?A, e : ETm ?D _ _ _ ?B[?a..] |- _ => uq I (hs_sub eA eB ea) (hs_t e)
| I : IdE ?D, eP : ETy (?D ,, tNat @ set) _ ?P _, e : ETm ?D _ _ _ ?P[tZero..] |- _ => uq I (hs_sub (ty_nat D) eP (tm_zero D)) (hs_t e)
| I : IdE ?D, eP : ETy (?D ,, tNat @ set) _ ?P _, e : ETm ?D _ _ _ (elimSuccHypTy ?P) |- _ => uq I (hs_succ eP) (hs_t e)
| I : IdE ?D, eA : ETy ?D _ ?A _, e : ETm ?D _ _ _ (accRelTy ?A) |- _ => uq I (hs_rel eA) (hs_t e)
| I : IdE ?D, eA : ETy ?D ?sA ?A _, eR : ETm ?D set ?R _ (accRelTy ?A), ex : ETm ?D ?sA ?x _ ?A, e : ETm ?D _ _ _ (tAcc ?A ?R ?x) |- _ => uq I (hs_l (ty_acc eA eR ex)) (hs_t e)
| I : IdE ?D, eA : ETy ?D ?sA ?A _, eR : ETm ?D set ?R _ (accRelTy ?A), ex : ETm ?D ?sA ?x _ ?A, e : ETm ?D _ _ _ (accInvTy ?A ?R ?x) |- _ => uq I (hs_inv eA eR ex) (hs_t e)
| I : IdE ?D, eA : ETy ?D ?sA ?A _, eR : ETm ?D set ?R _ (accRelTy ?A), eP : ETy (?D ,, ?A @ ?sA ,, _ @ prop) _ ?P _, e : ETm ?D _ _ _ (elimAccHypTy ?A ?R ?P) |- _ =>
    uq I (hs_br eA eR eP) (hs_t e)
| I : IdE ?D, eA : ETy ?D ?sA ?A _, ex : ETm ?D ?sA ?x _ ?A, ey : ETm ?D ?sA ?y _ ?A, e : ETm ?D _ _ _ (tId ?A ?x ?y) |- _ => uq I (hs_l (ty_id eA ex ey)) (hs_t e)
| I : IdE ?D, eA : ETy ?D ?sA ?A _, ex : ETm ?D ?sA ?x _ ?A, eP : ETy (?D ,, ?A @ ?sA ,, _ @ prop) _ ?P _, e : ETm ?D _ _ _ ?P[(tRefl ?A ?x) .: ?x..] |- _ =>
    uq I (hs_rfl eA ex eP) (hs_t e)
end.
(* the semantic judgement given by a premise, once the last type of its context has a sort *)
Ltac open D I := match goal with
| X : STy ?G _ _ |- _ => unify G (er D); destruct (X D eq_refl I) as [? ?]; clear X
| X : STm ?G _ _ _ |- _ => unify G (er D); destruct (X D eq_refl I) as [? ?]; clear X
end.
Ltac prem := match goal with
| I : IdE ?D |- _ => progress (repeat open D I)
| I : IdE ?D, X : STy (cext (er ?D) tNat) _ _ |- _ => pose proof (id_cons I (ty_nat D)); open (D ,, tNat @ set) (id_cons I (ty_nat D))
| I : IdE ?D, X : STy (cext (er ?D) (tEmpty ?s)) _ _ |- _ => open (D ,, tEmpty s @ s) (id_cons I (ty_empty D s))
| I : IdE ?D, e : ETy ?D ?s ?A _, X : STy (cext (er ?D) ?A) _ _ |- _ => pose proof (id_cons I (ty_l e))
| I : IdE ?D, e : ETy ?D ?s ?A _, X : STm (cext (er ?D) ?A) _ _ _ |- _ => pose proof (id_cons I (ty_l e))
| I : IdE ?D, e : ETm ?D set ?A ?B (tSort ?s), X : STm (cext (er ?D) ?A) _ _ _ |- _ => pose proof (id_cons I (ty_l (univ_ty e)))
| I : IdE ?D, eA : ETy ?D _ ?A _, eR : ETm ?D set ?R _ (accRelTy ?A), X : STy (cext (cext (er ?D) ?A) (accMotTy ?A ?R)) _ _ |- _ =>
    pose proof (id_cons (id_cons I (ty_l eA)) (ty_l (AccElim.eI eA eR)))
| I : IdE ?D, eA : ETy ?D ?sA ?A _, ex : ETm ?D ?sA ?x _ ?A, X : STy (cext (cext (er ?D) ?A) (idMotTy ?A ?x)) _ _ |- _ =>
    pose proof (id_cons (id_cons I (ty_l eA)) (ty_l (Id.eI eA ex)))
end.
(* the common premises of the rules of accessibility *)
Ltac accr k := match goal with eA : ETy ?G ?sA ?A _, eR : ETm ?G set _ _ (accRelTy ?A), ex : ETm ?G ?sA _ _ ?A |- _ => k eA eR ex end.
Theorem fundamental : (forall Γ, [ ⊢ Γ ] -> SCx Γ) * ((forall Γ A, [ Γ ⊢ A ] -> STy Γ A A) * ((forall Γ t A, [ Γ ⊢ t : A ] -> STm Γ t t A) *
  ((forall Γ A B, [ Γ ⊢ A ≡ B ] -> STy Γ A B) * (forall Γ t u A, [ Γ ⊢ t ≡ u : A ] -> STm Γ t u A)))).
Proof.
apply (typing_r SCx (fun Γ A => STy Γ A A) (fun Γ t A => STm Γ t t A) STy STm); intros.
1: exists nil; exact (conj eq_refl id_nil).
1: match goal with X : SCx _, X' : STy _ _ _ |- _ => destruct X as (Δ&<-&I); destruct (X' Δ eq_refl I) as [s eA]; exists (Δ ,, A @ s); exact (conj eq_refl (id_cons I eA)) end.
all: intros Δ ? I; subst; repeat (first [progress (repeat sorts)|prem]).
all: try match goal with H : in_ct _ _ _ |- _ => destruct (in_ct_er _ _ _ H) end; eexists.
- apply ty_sort.
- apply ty_nat.
- apply ty_empty.
- eapply ty_pi; eassumption.
- eapply ty_sig; eassumption.
- eapply univ_ty; eassumption.
- apply tm_var; eassumption.
- apply tm_prop.
- apply tm_nat.
- eapply tm_prod_set; eassumption.
- eapply tm_prod_prop; eassumption.
- eapply tm_lam; eassumption.
- eapply tm_app; eassumption.
- apply tm_zero.
- now apply tm_succ.
- eapply elim_tm; eassumption.
- apply tm_empty.
- eapply empty_elim; eassumption.
- eapply tm_acc; eassumption.
- accr ltac:(fun eA eR ex => match goal with ef : ETm _ prop _ _ (accInvTy _ _ _) |- _ => exact (tm_accIntro eA eR ex ef) end).
- accr ltac:(fun eA eR ex => match goal with eP : ETy (_ ,, _ @ _ ,, _ @ prop) _ _ _, eF : ETm _ _ _ _ (elimAccHypTy _ _ _), ep : ETm _ prop _ _ (tAcc _ _ _) |- _ => exact (tm_accElim eA eR eP eF ex ep) end).
- eapply tm_id; eassumption.
- eapply tm_refl; eassumption.
- eapply tm_idElim; eassumption.
- eapply tm_sig_set; eassumption.
- eapply tm_pair; eassumption.
- eapply tm_fst; eassumption.
- eapply tm_snd; eassumption.
- eapply tm_conv; eassumption.
- eapply ty_pi; eassumption.
- eapply ty_sig; eassumption.
- eassumption.
- eapply univ_ty; eassumption.
- eapply ty_sym; eassumption.
- eapply ty_trans; eassumption.
- eapply tm_beta; eassumption.
- eapply tm_eta; eassumption.
- eapply tm_prod_set; eassumption.
- eapply tm_prod_prop; eassumption.
- eapply tm_app; eassumption.
- eapply tm_lam; eassumption.
- now apply tm_succ.
- eapply elim_tm; eassumption.
- eapply elim_zero; eassumption.
- eapply elim_succ; eassumption.
- eapply empty_elim; eassumption.
- eapply tm_acc; eassumption.
- accr ltac:(fun eA eR ex => match goal with ef : ETm _ prop _ _ (accInvTy _ _ _) |- _ => exact (tm_accIntro eA eR ex ef) end).
- accr ltac:(fun eA eR ex => match goal with eP : ETy (_ ,, _ @ _ ,, _ @ prop) _ _ _, eF : ETm _ _ _ _ (elimAccHypTy _ _ _), ep : ETm _ prop _ _ (tAcc _ _ _) |- _ => exact (tm_accElim eA eR eP eF ex ep) end).
- accr ltac:(fun eA eR ex => match goal with eP : ETy (_ ,, _ @ _ ,, _ @ prop) _ _ _, eF : ETm _ _ _ _ (elimAccHypTy _ _ _), ef : ETm _ prop _ _ (accInvTy _ _ _) |- _ => exact (tm_accBeta eA eR eP eF ex ef) end).
- eapply tm_id; eassumption.
- eapply tm_refl; eassumption.
- eapply tm_idElim; eassumption.
- eapply tm_idBeta; eassumption.
- eapply tm_sig_set; eassumption.
- eapply tm_pair; eassumption.
- eapply tm_fst; eassumption.
- eapply tm_snd; eassumption.
- eapply tm_sigEta; eassumption.
- eapply tm_fstBeta; eassumption.
- eapply tm_sndBeta; eassumption.
- eassumption.
- eapply tm_conv; eassumption.
- eapply tm_sym; eassumption.
- eapply tm_trans; eassumption.
Qed.
End Gt.
