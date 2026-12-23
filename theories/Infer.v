(* Decidability of typing. Types are inferred by structural recursion on terms, which have enough annotations for that, and
   they are compared with [conv_ty_iff]. Because of cumulativity a term may have several types which are not convertible, and no
   least one: this is [two_types] and [no_least] below.
   There are finitely many of them, though, hence inference returns a list of types of the term, which has all of its types up to
   conversion; it is empty when the term has no type. Contexts, types, and then conversion between arbitrary terms are decidable too. *)
From Stdlib Require Import Lia List.
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Pred.
From ImpredToy Require Import Gen Codes LR Valid Sem Rules Nat Empty Id Prod Sig Acc AccElim Typing Fund Decl Inj Main SubjRed Conv.
Import Pred (cv).
Notation inh := inhabited.
Notation dec P := ({P} + {~ P}).

(** * The types of a term *)
(* a term may have two types which are not convertible, and which are incomparable: a variable of the first type does not have the second one *)
Notation fam s := (tProd tNat (tSort s)).
Theorem two_types : inh ([ ε ⊢ tLambda tNat (tEmpty prop) : fam prop ]) /\ inh ([ ε ⊢ tLambda tNat (tEmpty prop) : fam set ]).
Proof.
assert (HN : [ ε ⊢ tNat ]) by (constructor; constructor); assert (HE : [ (ε ,, tNat)%ctx ⊢ tEmpty prop : PROP ]) by (constructor; constructor; [constructor|exact HN]).
split; constructor; apply tmLam; try exact HN; [exact HE|exact (tmCum _ _ HE)].
Qed.
Theorem no_least : inh ([ (ε ,, fam prop)%ctx ⊢ tRel 0 : fam prop ]) /\ ~ inh ([ (ε ,, fam prop)%ctx ⊢ tRel 0 : fam set ]).
Proof.
assert (HN : [ ε ⊢ tNat ]) by (constructor; constructor); assert (HF : [ ε ⊢ fam prop ]) by (constructor; [exact HN|constructor; constructor; [constructor|exact HN]]).
split; [constructor; exact (v0 HF)|]; intros [H]; destruct (tm_inv _ _ _ H) as (T&[K]&[E]); inversion K; subst; cbn in E; lcv E.
destruct (prod_inj _ _ _ _ _ E) as [(_&E')]; pose proof (whnf_sort _ _ _ whnf_tSort E') as e; discriminate e.
Qed.

(** * Formation of the types of branches *)
Notation csb := (closedn_subst _ _ _ _). Notation crn := (closedn_ren _ _ _ _).
Lemma closedn_succ n P : closedn (S n) P -> closedn n (elimSuccHypTy P).
Proof.
intros H; unfold elimSuccHypTy; apply closedn_prod; split; [reflexivity|]; apply closedn_prod; split; [exact H|]; apply closedn_shift.
refine (csb _ H); intros [|m] Hm; [reflexivity|]; cbn; apply closedn_var; unfold shift; lia.
Qed.
Lemma closedn_hyp n A R P : closedn n A -> closedn n R -> closedn (S (S n)) P -> closedn n (elimAccHypTy A R P).
Proof.
intros HA HR HP; pose proof (closedn_shift _ _ HA) as A1; pose proof (closedn_shift _ _ HR) as R1; pose proof (closedn_shift _ _ A1) as A2; pose proof (closedn_shift _ _ R1) as R2; pose proof (closedn_shift _ _ R2) as R3.
pose proof (closedn_shift _ _ A2) as A3.
rewrite hyp_eq; unfold hypT; apply closedn_prod; split; [exact HA|]; apply closedn_prod; split; [apply closedn_accInv; try assumption; apply closedn_var; lia|]; apply closedn_prod; split.
- unfold ihT; apply closedn_prod; split; [exact A2|]; apply closedn_prod; split.
  + unfold relT, closedn, is_true; cbn [is_closedn]; rewrite !Bool.andb_true_iff; split; [split; [exact R3|]|]; reflexivity.
  + refine (csb _ HP); intros [|[|m]] Hm; cbn; [reflexivity|reflexivity|apply closedn_var; lia].
- apply closedn_shift; refine (csb _ HP); intros [|[|m]] Hm; cbn; [|reflexivity|apply closedn_var; lia].
  unfold closedn, is_true in *; cbn [is_closedn]; rewrite !Bool.andb_true_iff; repeat split; first [exact A2|exact R2|reflexivity].
Qed.
Lemma succ_ty Γ P : [ Γ ⊢ tNat ] -> [ (Γ ,, tNat)%ctx ⊢ P ] -> inh ([ Γ ⊢ elimSuccHypTy P ]).
Proof.
intros HN HP; pose proof (closedn_succ _ _ (cl_ty HP)) as C.
assert (K : inh ([ Γ ⊢ elimSuccHypTy P ≡ elimSuccHypTy P ])); [|destruct K as [K]; destruct (boundary_ty _ _ _ K) as [(K'&_)]; now constructor].
apply (sem_ty _ _ _ (wf_T HN)); [|exact C|exact C].
exact (Hesh (GT := decl_typing) (f_ty HP)).
Qed.
Lemma hyp_ty Γ A R P : [ Γ ⊢ A ] -> [ Γ ⊢ R : accRelTy A ] -> [ (Γ ,, A ,, accMotTy A R)%ctx ⊢ P ] -> inh ([ Γ ⊢ elimAccHypTy A R P ]).
Proof.
intros HA HR HP; pose proof (closedn_hyp _ _ _ _ (cl_ty HA) (cl_tm HR) (cl_ty HP)) as C.
assert (K : inh ([ Γ ⊢ elimAccHypTy A R P ≡ elimAccHypTy A R P ])); [|destruct K as [K]; destruct (boundary_ty _ _ _ K) as [(K'&_)]; now constructor].
apply (sem_ty _ _ _ (wf_T HA)); [|exact C|exact C].
pose (GT := decl_typing); pose proof (f_ty HA : ETy (lift Γ) set A A) as eA; unfold STy; rewrite !hyp_eq; exact (eH eA (f_eq (cqRefl _ _ _ HR)) (ctx_at prop (f_ty HP))).
Qed.
Lemma rel_ty Γ A : [ Γ ⊢ A ] -> inh ([ Γ ⊢ accRelTy A ]).
Proof. intros HA; destruct (boundary_ty _ _ _ (cv_rel _ _ _ HA (ceRefl _ _ HA))) as [(K&_)]; now constructor. Qed.
Lemma invT_ty Γ A R x : [ Γ ⊢ A ] -> [ Γ ⊢ R : accRelTy A ] -> [ Γ ⊢ x : A ] -> inh ([ Γ ⊢ accInvTy A R x ]).
Proof. intros HA HR Hx; destruct (inv_cv _ _ _ _ _ _ _ (rT HA) (rE HR) (rE Hx)) as [((K&_)&_)]; now constructor. Qed.
Lemma sub_ty Γ A B a : [ (Γ ,, A)%ctx ⊢ B ] -> [ Γ ⊢ a : A ] -> inh ([ Γ ⊢ B[a..] ]).
Proof. intros HB Ha; destruct (sub1 _ _ _ _ _ _ (ceRefl _ _ HB) (cqRefl _ _ _ Ha)) as [K]; destruct (boundary_ty _ _ _ K) as [(K'&_)]; now constructor. Qed.
Lemma motid_ty Γ A x : [ Γ ⊢ A ] -> [ Γ ⊢ x : A ] -> [ (Γ ,, A)%ctx ⊢ idMotTy A x ].
Proof. intros HA Hx; exact (tyUniv _ _ prop (tmId _ _ _ _ (sh_ty _ _ _ HA HA) (sh_tm HA Hx) (v0 HA))). Qed.
Lemma motacc_ty Γ A R : [ Γ ⊢ A ] -> [ Γ ⊢ R : accRelTy A ] -> [ (Γ ,, A)%ctx ⊢ accMotTy A R ].
Proof. intros HA HR; pose proof (sh_tm HA HR) as HR1; rewrite rn_rel in HR1; exact (tyUniv _ _ prop (tmAcc _ _ _ _ (sh_ty _ _ _ HA HA) HR1 (v0 HA))). Qed.
Lemma refl_ty Γ A x P : [ Γ ⊢ A ] -> [ Γ ⊢ x : A ] -> [ (Γ ,, A ,, idMotTy A x)%ctx ⊢ P ] -> inh ([ Γ ⊢ P[(tRefl A x) .: x..] ]).
Proof.
intros HA Hx HP; destruct (sub_id _ _ _ _ _ _ _ _ _ (ceRefl _ _ HP) (cqRefl _ _ _ Hx) (cqRefl _ _ _ (tmRefl _ _ _ HA Hx))) as [K]; destruct (boundary_ty _ _ _ K) as [(K'&_)]; now constructor.
Qed.

(** * Deciding judgements from an inferred type *)
(* all of the types of a term *)
Definition infer Γ t : Type := { L : list term | (forall T : term, List.In T L -> inh ([ Γ ⊢ t : T ])) /\ forall S, inh ([ Γ ⊢ t : S ]) -> exists T, List.In T L /\ inh ([ Γ ⊢ T ≡ S ]) }.
(* a least type, for the terms which have one *)
Definition least Γ t : Type := { T | inh ([ Γ ⊢ t : T ]) /\ forall S, inh ([ Γ ⊢ t : S ]) -> inh (le Γ T S) } + {forall T, ~ inh ([ Γ ⊢ t : T ])}.
(* the same as [conv_ty_dec], for types whose derivations are only known to exist *)
Definition ty_dec Γ A B : inh ([ Γ ⊢ A ]) -> inh ([ Γ ⊢ B ]) -> dec (inh ([ Γ ⊢ A ≡ B ])).
Proof.
intros H H'; assert (N : forall T, inh ([ Γ ⊢ T ]) -> exists v, inh (isNf T v)) by (intros T [K]; exact (norm_ty _ _ K)).
destruct (cv_dec A B (N _ H) (N _ H')) as [K|K]; [left|right]; destruct H as [H], H' as [H']; rewrite (conv_ty_iff _ _ _ H H'); exact K.
Defined.
Definition tm_dec Γ t u A : inh ([ Γ ⊢ t : A ]) -> inh ([ Γ ⊢ u : A ]) -> dec (inh ([ Γ ⊢ t ≡ u : A ])).
Proof.
intros H H'; assert (N : forall t, inh ([ Γ ⊢ t : A ]) -> exists v, inh (isNf t v)) by (intros v [K]; exact (norm_tm _ _ _ K)).
destruct (cv_dec t u (N _ H) (N _ H')) as [K|K]; [left|right]; destruct H as [H], H' as [H']; rewrite (conv_iff _ _ _ _ H H'); exact K.
Defined.
(* a decidable property of one of the types, and the image of the types by a partial function *)
Fixpoint lex (L : list term) (P : term -> Prop) : (forall T, List.In T L -> dec (P T)) -> dec (exists T, List.In T L /\ P T).
Proof.
destruct L as [|T L]; intros H; [right; intros (T&[]&_)|].
destruct (H T (or_introl eq_refl)) as [K|K]; [left; exists T; split; [now left|exact K]|].
destruct (lex L P (fun T' i => H T' (or_intror i))) as [K'|K']; [left; destruct K' as (T'&i&K'); exists T'; split; [now right|exact K']|].
right; intros (T'&[e|i]&K1); [subst; exact (K K1)|apply K'; now exists T'].
Defined.
Fixpoint lmap (L : list term) (P : term -> term -> Prop) (N : term -> Prop) : (forall T, List.In T L -> { T' | P T T' } + {N T}) ->
  { L' : list term | (forall T', List.In T' L' -> exists T, List.In T L /\ P T T') /\ forall T, List.In T L -> N T \/ exists T', List.In T' L' /\ P T T' }.
Proof.
destruct L as [|T L]; intros H; [exists nil; split; intros ? []|].
destruct (lmap L P N (fun T' i => H T' (or_intror i))) as [L' [H1 H2]]; destruct (H T (or_introl eq_refl)) as [[T' K]|K]; [exists (Datatypes.cons T' L')|exists L']; split.
- intros S [e|i]; [subst; exists T; split; [now left|exact K]|destruct (H1 _ i) as (S'&i'&K'); exists S'; split; [now right|exact K']].
- intros S [e|i]; [subst; right; exists T'; split; [now left|exact K]|destruct (H2 _ i) as [K'|(S'&i'&K')]; [now left|right; exists S'; split; [now right|exact K']]].
- intros S i; destruct (H1 _ i) as (S'&i'&K'); exists S'; split; [now right|exact K'].
- intros S [e|i]; [subst; now left|exact (H2 _ i)].
Defined.
Lemma typ_ty {Γ t T} : inh ([ Γ ⊢ t : T ]) -> inh ([ Γ ⊢ T ]). Proof. intros [H]; exact (boundary_tm _ _ _ H). Qed.
Lemma srt_ty {Γ t T} s : inh ([ Γ ⊢ t : T ]) -> inh ([ Γ ⊢ tSort s ]). Proof. intros [H]; constructor; exact (tySort _ _ (wf_E H)). Qed.
(* closure by cumulativity: U is added when there is PROP *)
Definition close Γ t L : (forall T, List.In T L -> inh ([ Γ ⊢ t : T ])) -> (forall S, inh ([ Γ ⊢ t : S ]) -> exists T, List.In T L /\ inh (le Γ T S)) -> infer Γ t.
Proof.
intros H K; destruct (lex L (fun T => inh ([ Γ ⊢ T ≡ PROP ])) (fun T i => ty_dec Γ T PROP (typ_ty (H T i)) (srt_ty prop (H T i)))) as [E|N]; [exists (Datatypes.cons U L)|exists L]; split.
- intros T [e|i]; [subst; destruct E as (T'&i&[E]); destruct (H _ i) as [HT]; constructor; exact (tmCum _ _ (tmConv _ _ _ _ HT E))|exact (H _ i)].
- intros S HS; destruct (K S HS) as (T&i&[[E'|[_ E']]]); [exists T; split; [now right|now constructor]|exists U; split; [now left|now constructor]].
- exact H.
- intros S HS; destruct (K S HS) as (T&i&[[E'|[E' _]]]); [exists T; split; [exact i|now constructor]|exfalso; apply N; exists T; split; [exact i|now constructor]].
Defined.
Definition one {Γ t} : least Γ t -> infer Γ t.
Proof.
intros [[T [H K]]|N].
- apply (close Γ t (Datatypes.cons T nil)); [intros T' [e|[]]; now subst|intros S HS; exists T; split; [now left|exact (K S HS)]].
- exists nil; split; [intros T []|intros S HS; destruct (N S HS)].
Defined.
(* checking against a type *)
Definition check Γ t A : infer Γ t -> inh ([ Γ ⊢ A ]) -> dec (inh ([ Γ ⊢ t : A ])).
Proof.
intros [L [H K]] HA; destruct (lex L (fun T => inh ([ Γ ⊢ T ≡ A ])) (fun T i => ty_dec Γ T A (typ_ty (H T i)) HA)) as [E|N]; [left|right].
- destruct E as (T&i&[E]); destruct (H T i) as [HT]; constructor; exact (tmConv _ _ _ _ HT E).
- intros HT; exact (N (K _ HT)).
Defined.
(* the normal form of a type *)
Definition nfT Γ T : inh ([ Γ ⊢ T ]) -> { v & (whnf v * inh ([ Γ ⊢ T ≡ v ] * [ Γ ⊢ v ]))%type }.
Proof.
intros H; destruct (nf_of T) as [v [R D]]; [destruct H as [H]; exact (norm_ty _ _ H)|]; exists v; split; [exact (dnf_whnf _ D)|].
destruct H as [H]; exact (subject_reduction_ty _ _ _ _ H R).
Defined.
Definition prodT Γ T : inh ([ Γ ⊢ T ]) -> { p | inh ([ Γ ⊢ T ≡ tProd (fst p) (snd p) ] * [ Γ ⊢ tProd (fst p) (snd p) ]) } + {forall A B, ~ inh ([ Γ ⊢ T ≡ tProd A B ])}.
Proof.
intros H; destruct (nfT _ _ H) as [v [W E]]; assert (K : forall A B, inh ([ Γ ⊢ T ≡ tProd A B ]) -> exists A' B', v = tProd A' B').
{ intros A B [K]; destruct E as [(E&_)]; destruct (prod_inv _ _ _ _ (ceTrans _ _ _ _ (ceSym _ _ _ K) E)) as (A'&B'&R&_); exists A', B'; exact (rd_eq _ _ W R). }
destruct v; try (right; intros A B L; destruct (K _ _ L) as (?&?&?); discriminate); left; match type of E with context [tProd ?A ?B] => exists (A, B) end; exact E.
Defined.
Definition sigT' Γ T : inh ([ Γ ⊢ T ]) -> { p | inh ([ Γ ⊢ T ≡ tSig (fst p) (snd p) ] * [ Γ ⊢ tSig (fst p) (snd p) ]) } + {forall A B, ~ inh ([ Γ ⊢ T ≡ tSig A B ])}.
Proof.
intros H; destruct (nfT _ _ H) as [v [W E]]; assert (K : forall A B, inh ([ Γ ⊢ T ≡ tSig A B ]) -> exists A' B', v = tSig A' B').
{ intros A B [K]; destruct E as [(E&_)]; destruct (sig_inv _ _ _ _ (ceTrans _ _ _ _ (ceSym _ _ _ K) E)) as (A'&B'&R&_); exists A', B'; exact (rd_eq _ _ W R). }
destruct v; try (right; intros A B L; destruct (K _ _ L) as (?&?&?); discriminate); left; match type of E with context [tSig ?A ?B] => exists (A, B) end; exact E.
Defined.
Definition small_dec Γ A : inh ([ ⊢ Γ ]) -> infer Γ A -> (inh ([ Γ ⊢ A ]) -> exists s, inh ([ Γ ⊢ A : tSort s ])) -> dec (inh ([ Γ ⊢ A ])).
Proof.
intros HG I K; destruct (check Γ A U I ltac:(destruct HG as [HG]; constructor; exact (tySort _ _ HG))) as [H|N]; [left; destruct H as [H]; constructor; exact (tyUniv _ _ _ H)|right].
intros H; destruct (K H) as [s [H']]; apply N; constructor; exact (up_tm H').
Defined.
Fixpoint lookup Γ n : { A | inh (in_ct Γ n A) } + {forall A, ~ inh (in_ct Γ n A)}.
Proof.
destruct Γ as [|A Γ]; [right; intros A [H]; inversion H|]; destruct n as [|n]; [left; eexists; constructor; constructor|].
destruct (lookup Γ n) as [[B H]|N]; [left; exists (B⟨↑⟩); destruct H as [H]; constructor; now constructor|right; intros B [H]; inversion H; subst; eapply N; constructor; eassumption].
Defined.

(** * Inference *)
Definition D t : Type := forall Γ, inh ([ ⊢ Γ ]) -> infer Γ t * dec (inh ([ Γ ⊢ t ])).
Lemma ext_wf {Γ A} : inh ([ Γ ⊢ A ]) -> inh ([ ⊢ (Γ ,, A)%ctx ]). Proof. intros [H]; constructor; exact (cCons _ _ (wf_T H) H). Qed.
Definition chk {Γ t} (H : D t) (HG : inh ([ ⊢ Γ ])) A (HA : inh ([ Γ ⊢ A ])) : dec (inh ([ Γ ⊢ t : A ])) := check Γ t A (Datatypes.fst (H Γ HG)) HA.
(* the term has no type, since a premise of its rule fails *)
Ltac no := let K := fresh in let Q := fresh in right; intros ? [K]; destruct (tm_inv _ _ _ K) as (?&Q&_); cbn in Q; op;
  match goal with N : ~ inh _ |- _ => apply N; constructor; eassumption | N : forall _, _ |- _ => eapply N; constructor; eassumption end.
Tactic Notation "yes" constr(T) := left; exists T; split;
  [|let S := fresh in let K := fresh in let Q := fresh in let E := fresh in intros S [K]; destruct (tm_inv _ _ _ K) as (?&Q&[E]); cbn in Q; op; constructor; exact E]; op; constructor.
(* the formation of a type, from hypotheses which are only known to exist *)
Ltac fm := op; first [assumption|constructor; assumption|eapply succ_ty; eassumption|eapply hyp_ty; eassumption|eapply rel_ty; eassumption|eapply invT_ty; eassumption|eapply sub_ty; eassumption|eapply refl_ty; eassumption
  |constructor; eapply motid_ty; eassumption|constructor; eapply motacc_ty; eassumption|constructor; eapply tyUniv; first [eapply tmAcc|eapply tmId]; eassumption].
Tactic Notation "ck" constr(d) constr(A) "as" ident(H) := let HA := fresh in
  match goal with HG : inh ([ ⊢ ?Γ ]) |- least ?Γ _ => assert (HA : inh ([ Γ ⊢ A ])) by fm; destruct (chk d HG A HA) as [H|H]; clear HA; [|no] end.
Tactic Notation "ct" constr(d) constr(HG) "as" ident(H) := destruct (Datatypes.snd (d _ HG)) as [H|H]; [|no].
(* terms which are types only when they belong to a universe *)
Ltac small I := split; [exact I|match goal with HG : inh ([ ⊢ _ ]) |- _ => refine (small_dec _ _ HG I _) end; intros [H]; exact (ty_inv' _ _ H)].

Lemma D_rel n : D (tRel n).
Proof.
intros Γ HG; assert (I : infer Γ (tRel n)); [|small I]; apply one; destruct (lookup Γ n) as [[A H]|N]; [|no]; left; exists A; destruct H as [H]; destruct HG as [HG]; split; [constructor; now constructor|].
intros S [K]; destruct (tm_inv _ _ _ K) as (T&[Q]&[E]); rewrite (in_ct_det _ _ _ _ H Q); now constructor.
Defined.
Lemma D_sort s : D (tSort s).
Proof.
intros Γ HG; split; [apply one|left; op; constructor; now constructor]; destruct s; [right; intros T [K]; destruct (tm_inv _ _ _ K) as (?&(e&_)&_); discriminate|yes U; now constructor].
Defined.
Lemma D_prod A B : D A -> D B -> D (tProd A B).
Proof.
intros dA dB Γ HG; destruct (dA Γ HG) as [IA [HA|NA]].
2: { split; [apply one; right; intros T [K]; destruct (tm_inv _ _ _ K) as (?&P&_); cbn in P; destruct P as [P|P]; op; apply NA; constructor; [eapply tyUniv; eassumption|assumption]|].
     right; intros [K]; pose proof (ty_inv' _ _ K) as P; cbn in P; op; apply NA; now constructor. }
destruct (dB _ (ext_wf HA)) as [IB TB]; split.
2: { destruct TB as [HB|NB]; [left; op; constructor; now constructor|right; intros [K]; pose proof (ty_inv' _ _ K) as P; cbn in P; op; apply NB; now constructor]. }
apply one; assert (srt : forall s, inh ([ (Γ ,, A)%ctx ⊢ tSort s ])) by (intros s; destruct (ext_wf HA) as [W]; constructor; exact (tySort _ _ W)).
(* PROP is below U, hence it is tried first *)
destruct (check _ _ PROP IB (srt prop)) as [HB|NB].
{ left; exists PROP; split; [op; constructor; now apply tmProdProp|]; intros S [K]; destruct (tm_inv _ _ _ K) as (T&Q&[E]); destruct Q as [Q|[_ ->]]; [|now constructor]; op.
  destruct E as [E|[E _]]; constructor; [|apply whnf_sort in E; [discriminate|constructor]]; pose proof (wf_E K) as W; right; exact (pr (ceRefl _ _ (tySort _ _ W)) E). }
assert (NP : forall S, [ Γ ⊢ tProd A B : S ] -> (exists sA, inh ([ Γ ⊢ A : tSort sA ] * [ (Γ ,, A)%ctx ⊢ B : U ])) /\ inh (le Γ U S)).
{ intros S K; destruct (tm_inv _ _ _ K) as (T&Q&[E]); destruct Q as [(sA&Q&->)|[[(_&Q)] _]]; [split; [now exists sA|now constructor]|destruct NB; now constructor]. }
destruct (check _ _ U IB (srt set)) as [HB|NB']; [|right; intros S [K]; destruct (NP _ K) as ((sA&[(_&Q)])&_); apply NB'; now constructor].
destruct (check _ _ U IA ltac:(destruct HG as [W]; constructor; exact (tySort _ _ W))) as [H|N]; [|right; intros S [K]; destruct (NP _ K) as ((sA&[(Q&_)])&_); apply N; constructor; exact (up_tm Q)].
left; exists U; split; [op; constructor; eapply tmProdSet; eassumption|intros S [K]; exact (proj2 (NP _ K))].
Defined.
Lemma D_sig A B : D A -> D B -> D (tSig A B).
Proof.
intros dA dB Γ HG; destruct (dA Γ HG) as [IA [HA|NA]].
2: { split; [apply one; right; intros T [K]; destruct (tm_inv _ _ _ K) as (?&P&_); cbn in P; op; apply NA; constructor; eapply tyUniv; eassumption|].
     right; intros [K]; pose proof (ty_inv' _ _ K) as P; cbn in P; op; apply NA; now constructor. }
destruct (dB _ (ext_wf HA)) as [IB TB]; split.
2: { destruct TB as [HB|NB]; [left; op; constructor; now constructor|right; intros [K]; pose proof (ty_inv' _ _ K) as P; cbn in P; op; apply NB; now constructor]. }
apply one; destruct (check _ _ U IA ltac:(destruct HG as [W]; constructor; exact (tySort _ _ W))) as [H1|N].
2: { right; intros T [K]; destruct (tm_inv _ _ _ K) as (?&P&_); cbn in P; op; apply N; constructor; eapply up_tm; eassumption. }
destruct (check _ _ U IB ltac:(destruct (ext_wf HA) as [W]; constructor; exact (tySort _ _ W))) as [H2|N].
2: { right; intros T [K]; destruct (tm_inv _ _ _ K) as (?&P&_); cbn in P; op; apply N; constructor; eapply up_tm; eassumption. }
yes U; eapply tmSig; eassumption.
Defined.
Lemma D_lam A t : D A -> D t -> D (tLambda A t).
Proof.
intros dA dt Γ HG; split; [|right; intros [K]; destruct (ty_inv' _ _ K)].
destruct (Datatypes.snd (dA Γ HG)) as [HA|N]; [|apply one; no]; destruct (Datatypes.fst (dt _ (ext_wf HA))) as [L [H C]].
destruct (lmap L (fun B T => T = tProd A B) (fun _ => False) (fun B _ => inleft (exist _ (tProd A B) eq_refl))) as [L' [H1 H2]]; apply (close Γ _ L').
- intros T i; destruct (H1 _ i) as (B&i'&->); destruct (H _ i') as [HB], HA as [HA]; constructor; now constructor.
- intros S [K]; destruct (tm_inv _ _ _ K) as (T&(B&[(KA&Kt)]&->)&[E]); destruct (C _ (inhabits Kt)) as (B'&i&[EB]); destruct (H2 _ i) as [[]|(T&i'&->)]; exists (tProd A B'); split; [exact i'|].
  constructor; exact (le_trans _ _ _ _ (inl (ceProd _ _ _ _ _ KA (ceRefl _ _ KA) EB)) E).
Defined.
Lemma D_app f a : D f -> D a -> D (tApp f a).
Proof.
intros df da Γ HG; assert (I : infer Γ (tApp f a)); [|small I].
destruct (Datatypes.fst (df Γ HG)) as [L [H C]].
destruct (lmap L (fun T T' => exists A B, inh ([ Γ ⊢ T ≡ tProd A B ] * [ Γ ⊢ tProd A B ] * [ Γ ⊢ a : A ]) /\ T' = B[a..]) (fun T => forall A B, [ Γ ⊢ T ≡ tProd A B ] -> [ Γ ⊢ a : A ] -> False)) as [L' [H1 H2]].
{ intros T i; destruct (prodT Γ T (typ_ty (H T i))) as [[[A B] E]|N]; cbn [fst snd] in *; [|right; intros A B E _; exact (N _ _ (inhabits E))].
  assert (F : inh ([ Γ ⊢ A ])) by (destruct E as [(_&E)]; destruct (ty_inv' _ _ E) as [(F&_)]; now constructor).
  destruct (chk da HG A F) as [Ha|Na]; [left; exists (B[a..]); exists A, B; split; [op; constructor; repeat split; assumption|reflexivity]|right].
  intros A1 B1 E1 Ha; destruct E as [(E&_)]; destruct (prod_inj _ _ _ _ _ (ceTrans _ _ _ _ (ceSym _ _ _ E1) E)) as [(EA&_)]; apply Na; constructor; exact (tmConv _ _ _ _ Ha EA). }
apply (close Γ _ L').
- intros T' i; destruct (H1 _ i) as (T&i'&A&B&[((E&F)&Ha)]&->); destruct (H _ i') as [Hf]; destruct (ty_inv' _ _ F) as [(HA&HB)]; constructor; exact (tmApp _ _ _ _ _ HA HB (tmConv _ _ _ _ Hf E) Ha).
- intros S [K]; destruct (tm_inv _ _ _ K) as (T0&(A&B&[(((KA&KB)&Kf)&Ka)]&->)&[E]); destruct (C _ (inhabits Kf)) as (T&i&[ET]); destruct (H2 _ i) as [N|(T'&i'&A1&B1&[((E1&_)&_)]&->)]; [destruct (N _ _ ET Ka)|].
  exists (B1[a..]); split; [exact i'|]; destruct (prod_inj _ _ _ _ _ (ceTrans _ _ _ _ (ceSym _ _ _ ET) E1)) as [(_&EB)]; destruct (sub1 _ _ _ _ _ _ EB (cqRefl _ _ _ Ka)) as [E2].
  constructor; exact (le_trans _ _ _ _ (inl (ceSym _ _ _ E2)) E).
Defined.
Lemma D_nat : D tNat.
Proof. intros Γ HG; split; [apply one; yes U; now constructor|left; op; constructor; now constructor]. Defined.
Lemma D_zero : D tZero.
Proof. intros Γ HG; split; [apply one; yes tNat; now constructor|right; intros [K]; destruct (ty_inv' _ _ K)]. Defined.
Lemma nat_ty {Γ} : inh ([ ⊢ Γ ]) -> inh ([ Γ ⊢ tNat ]). Proof. intros [H]; constructor; now constructor. Qed.
Lemma empty_ty {Γ} s : inh ([ ⊢ Γ ]) -> inh ([ Γ ⊢ tEmpty s ]). Proof. intros [H]; constructor; now constructor. Qed.
Lemma D_succ n : D n -> D (tSucc n).
Proof.
intros dn Γ HG; split; [apply one|right; intros [K]; destruct (ty_inv' _ _ K)]; pose proof (nat_ty HG) as HN; ck dn tNat as Hn; yes tNat; now constructor.
Defined.
Lemma D_natElim P a b n : D P -> D a -> D b -> D n -> D (tNatElim P a b n).
Proof.
intros dP da db dn Γ HG; assert (I : infer Γ (tNatElim P a b n)); [|small I]; apply one; pose proof (nat_ty HG) as HN; pose proof (ext_wf HN) as HG'.
assert (HZ : inh ([ Γ ⊢ tZero : tNat ])) by (op; constructor; now constructor).
ct dP HG' as HP; ck da (P[tZero..]) as Ha; ck db (elimSuccHypTy P) as Hb; ck dn tNat as Hn; yes (P[n..]); now constructor.
Defined.
Lemma D_empty s : D (tEmpty s).
Proof. intros Γ HG; split; [apply one; yes (tSort s); now constructor|left; op; constructor; now constructor]. Defined.
Lemma D_emptyElim P e : D P -> D e -> D (tEmptyElim P e).
Proof.
intros dP de Γ HG; assert (I : infer Γ (tEmptyElim P e)); [|small I].
assert (Q : forall s, dec (inh ([ Γ ⊢ e : tEmpty s ] * [ (Γ ,, tEmpty s)%ctx ⊢ P ]))).
{ intros s; destruct (chk de HG _ (empty_ty s HG)) as [H|N]; [|right; intros [(H&_)]; apply N; now constructor].
  destruct (Datatypes.snd (dP _ (ext_wf (empty_ty s HG)))) as [H'|N]; [left; op; now constructor|right; intros [(_&H')]; apply N; now constructor]. }
apply one; destruct (Q set) as [H|N]; [yes (P[e..]); econstructor; eassumption|]; destruct (Q prop) as [H|N']; [yes (P[e..]); econstructor; eassumption|].
right; intros T [K]; destruct (tm_inv _ _ _ K) as (?&W&_); cbn in W; op; match goal with s : sort |- _ => destruct s end; [apply N|apply N']; now constructor.
Defined.
Lemma D_id A x y : D A -> D x -> D y -> D (tId A x y).
Proof.
intros dA dx dy Γ HG; assert (I : infer Γ (tId A x y)); [|small I]; apply one; ct dA HG as HA; ck dx A as Hx; ck dy A as Hy; yes PROP; now constructor.
Defined.
Lemma D_refl A x : D A -> D x -> D (tRefl A x).
Proof.
intros dA dx Γ HG; split; [apply one|right; intros [K]; destruct (ty_inv' _ _ K)]; ct dA HG as HA; ck dx A as Hx; yes (tId A x x); now constructor.
Defined.
Lemma D_idElim A x P h y e : D A -> D x -> D P -> D h -> D y -> D e -> D (tIdElim A x P h y e).
Proof.
intros dA dx dP dh dy de Γ HG; assert (I : infer Γ (tIdElim A x P h y e)); [|small I]; apply one; ct dA HG as HA; ck dx A as Hx.
assert (HG2 : inh ([ ⊢ (Γ ,, A ,, idMotTy A x)%ctx ])) by (apply ext_wf; fm).
ct dP HG2 as HP; ck dh (P[(tRefl A x) .: x..]) as Hh; ck dy A as Hy; ck de (tId A x y) as He; yes (P[e .: y..]); now constructor.
Defined.
Lemma D_acc A R x : D A -> D R -> D x -> D (tAcc A R x).
Proof.
intros dA dR dx Γ HG; assert (I : infer Γ (tAcc A R x)); [|small I]; apply one; ct dA HG as HA; ck dR (accRelTy A) as HR; ck dx A as Hx; yes PROP; now constructor.
Defined.
Lemma D_accIntro A R x f : D A -> D R -> D x -> D f -> D (tAccIntro A R x f).
Proof.
intros dA dR dx df Γ HG; split; [apply one|right; intros [K]; destruct (ty_inv' _ _ K)]; ct dA HG as HA; ck dR (accRelTy A) as HR; ck dx A as Hx; ck df (accInvTy A R x) as Hf; yes (tAcc A R x); now constructor.
Defined.
Lemma D_accElim A R P F x p : D A -> D R -> D P -> D F -> D x -> D p -> D (tAccElim A R P F x p).
Proof.
intros dA dR dP dF dx dp Γ HG; assert (I : infer Γ (tAccElim A R P F x p)); [|small I]; apply one; ct dA HG as HA; ck dR (accRelTy A) as HR.
assert (HG2 : inh ([ ⊢ (Γ ,, A ,, accMotTy A R)%ctx ])) by (apply ext_wf; fm).
ct dP HG2 as HP; ck dF (elimAccHypTy A R P) as HF; ck dx A as Hx; ck dp (tAcc A R x) as Hp; yes (P[p .: x..]); now constructor.
Defined.
Lemma D_pair A B a b : D A -> D B -> D a -> D b -> D (tPair A B a b).
Proof.
intros dA dB da db Γ HG; split; [apply one|right; intros [K]; destruct (ty_inv' _ _ K)]; ct dA HG as HA; pose proof (ext_wf HA) as HG'; ct dB HG' as HB; ck da A as Ha; ck db (B[a..]) as Hb; yes (tSig A B); now constructor.
Defined.
(* both projections *)
Lemma sig_map p Γ (F : term -> term -> term) : D p -> inh ([ ⊢ Γ ]) -> { L : list term | (forall T, List.In T L -> exists A B, inh ([ Γ ⊢ A ] * [ (Γ ,, A)%ctx ⊢ B ] * [ Γ ⊢ p : tSig A B ]) /\ T = F A B) /\
  forall A B, [ Γ ⊢ p : tSig A B ] -> exists A' B', List.In (F A' B') L /\ inh ([ Γ ⊢ A' ≡ A ] * [ (Γ ,, A')%ctx ⊢ B' ≡ B ]) }.
Proof.
intros dp HG; destruct (Datatypes.fst (dp Γ HG)) as [L [H C]].
destruct (lmap L (fun T T' => exists A B, inh ([ Γ ⊢ T ≡ tSig A B ] * [ Γ ⊢ tSig A B ]) /\ T' = F A B) (fun T => forall A B, ~ inh ([ Γ ⊢ T ≡ tSig A B ]))) as [L' [H1 H2]].
{ intros T i; destruct (sigT' Γ T (typ_ty (H T i))) as [[[A B] E]|N]; cbn [fst snd] in *; [left; exists (F A B); now exists A, B|now right]. }
exists L'; split.
- intros T' i; destruct (H1 _ i) as (T&i'&A&B&[(E&K)]&->); destruct (H _ i') as [Hp]; destruct (ty_inv' _ _ K) as [G]; exists A, B; split; [constructor; exact (pr G (tmConv _ _ _ _ Hp E))|reflexivity].
- intros A B Hp; destruct (C _ (inhabits Hp)) as (T&i&[E]); destruct (H2 _ i) as [N|(T'&i'&A'&B'&[(E'&_)]&->)]; [destruct (N _ _ (inhabits E))|].
  exists A', B'; split; [exact i'|exact (sig_inj _ _ _ _ _ (ceTrans _ _ _ _ (ceSym _ _ _ E') E))].
Defined.
Lemma D_fst p : D p -> D (tFst p).
Proof.
intros dp Γ HG; assert (I : infer Γ (tFst p)); [|small I]; destruct (sig_map p Γ (fun A _ => A) dp HG) as [L [H C]]; apply (close Γ _ L).
- intros T i; destruct (H _ i) as (A&B&[((HA&HB)&Hp)]&->); constructor; exact (tmFst _ _ _ _ HA HB Hp).
- intros S [K]; destruct (tm_inv _ _ _ K) as (T&(A&B&[(_&Hp)]&->)&[E]); destruct (C _ _ Hp) as (A'&B'&i&[(EA&_)]); exists A'; split; [exact i|constructor; exact (le_trans _ _ _ _ (inl EA) E)].
Defined.
Lemma D_snd p : D p -> D (tSnd p).
Proof.
intros dp Γ HG; assert (I : infer Γ (tSnd p)); [|small I]; destruct (sig_map p Γ (fun _ B => B[(tFst p)..]) dp HG) as [L [H C]]; apply (close Γ _ L).
- intros T i; destruct (H _ i) as (A&B&[((HA&HB)&Hp)]&->); constructor; exact (tmSnd _ _ _ _ HA HB Hp).
- intros S [K]; destruct (tm_inv _ _ _ K) as (T&(A&B&[((HA&HB)&Hp)]&->)&[E]); destruct (C _ _ Hp) as (A'&B'&i&[(EA&EB)]); exists (B'[(tFst p)..]); split; [exact i|].
  destruct (sub1 _ _ _ _ _ _ EB (cqRefl _ _ _ (tmConv _ _ _ _ (tmFst _ _ _ _ HA HB Hp) (ceSym _ _ _ EA)))) as [E1]; constructor; exact (le_trans _ _ _ _ (inl E1) E).
Defined.
Ltac none := intros Γ HG; split; [apply one; right; intros T [K]; destruct (tm_inv _ _ _ K) as (?&[]&_)|right; intros [K]; destruct (ty_inv' _ _ K)].
Definition typing t : D t.
Proof.
induction t.
all: first [apply D_rel|apply D_sort|now apply D_prod|now apply D_lam|now apply D_app|apply D_nat|apply D_zero|now apply D_succ|now apply D_natElim|apply D_empty|now apply D_emptyElim|now apply D_sig|now apply D_pair|now apply D_fst|now apply D_snd
  |now apply D_id|now apply D_refl|now apply D_idElim|now apply D_acc|now apply D_accIntro|now apply D_accElim|none].
Defined.

(** * Decidability of all judgements *)
Fixpoint ctx_dec Γ : dec (inh ([ ⊢ Γ ])).
Proof.
destruct Γ as [|A Γ]; [left; constructor; constructor|]; destruct (ctx_dec Γ) as [HG|N]; [|right; intros [H]; inversion H; subst; apply N; now constructor].
destruct (Datatypes.snd (typing A Γ HG)) as [HA|N]; [left; exact (ext_wf HA)|right; intros [H]; inversion H; subst; apply N; now constructor].
Defined.
(* the types of a term *)
Theorem type_infer Γ t : infer Γ t.
Proof.
destruct (ctx_dec Γ) as [HG|N]; [exact (Datatypes.fst (typing t Γ HG))|apply one; right; intros T [H]; apply N; constructor; exact (wf_E H)].
Defined.
Theorem type_dec Γ A : dec (inh ([ Γ ⊢ A ])).
Proof.
destruct (ctx_dec Γ) as [HG|N]; [exact (Datatypes.snd (typing A Γ HG))|right; intros [H]; apply N; constructor; exact (wf_T H)].
Defined.
Theorem typing_dec Γ t A : dec (inh ([ Γ ⊢ t : A ])).
Proof.
destruct (type_dec Γ A) as [HA|N]; [exact (check _ _ _ (type_infer Γ t) HA)|right; intros [H]; exact (N (boundary_tm _ _ _ H))].
Defined.
(* conversion, without assuming that both sides are well typed *)
Theorem convT_dec Γ A B : dec (inh ([ Γ ⊢ A ≡ B ])).
Proof.
destruct (type_dec Γ A) as [HA|N]; [|right; intros [H]; destruct (boundary_ty _ _ _ H) as [(K&_)]; apply N; now constructor].
destruct (type_dec Γ B) as [HB|N]; [exact (ty_dec _ _ _ HA HB)|right; intros [H]; destruct (boundary_ty _ _ _ H) as [(_&K)]; apply N; now constructor].
Defined.
Theorem convE_dec Γ t u A : dec (inh ([ Γ ⊢ t ≡ u : A ])).
Proof.
destruct (typing_dec Γ t A) as [Ht|N]; [|right; intros [H]; destruct (boundary_cv _ _ _ _ H) as [(K&_)]; apply N; now constructor].
destruct (typing_dec Γ u A) as [Hu|N]; [exact (tm_dec _ _ _ _ Ht Hu)|right; intros [H]; destruct (boundary_cv _ _ _ _ H) as [(_&K)]; apply N; now constructor].
Defined.
Definition results := (@two_types, @no_least, @ctx_dec, @type_infer, @type_dec, @typing_dec, @convT_dec, @convE_dec).
Print Assumptions results.
