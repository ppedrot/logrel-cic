(* Decidability of typing. The sort and the type of a term are inferred by structural recursion on it, as it has enough annotations for that,
   and types are compared by their normal forms (Conv.v). A failure of inference is a proof that the term has no type: sorts are unique,
   types are unique up to conversion, and the shape of a type is that of its normal form. Contexts, types, and then conversion between
   arbitrary terms are decidable too. *)
From LogRel Require Import Utils Syntax.All.
From ImpredToy Require Import Normalize Typing Decl Strong Presup TypedFund Main SubjRed Conv.
Import Basics (tag, tagw, tgN, tgC).
Notation dec P := ({P} + {~ P}).
Ltac op := repeat match goal with
  | H : inhabited _ |- _ => destruct H as [H] | H : _ /\ _ |- _ => destruct H | H : exists _, _ |- _ => destruct H | H : (_ * _)%type |- _ => destruct H end; subst.
Ltac un := unfold cT, cE, ty, tm in *; op.

(** * Inversion of typing *)
(* [T] is the type of [t] given by its rule, before any conversion *)
Definition tmI Γ s t T : Prop := match t with
  | tRel n => inhabited ([ ⊢ Γ ] * in_ctx Γ n T s)
  | tSort s0 => s = set /\ s0 = prop /\ T = tSort set
  | tNat => s = set /\ T = tSort set
  | tEmpty s0 => s = set /\ T = tSort s0
  | tProd A sA B => s = set /\ ((T = tSort set /\ tm Γ set (tSort sA) A /\ tm (Γ ,, A @ sA) set (tSort set) B) \/ (T = tSort prop /\ ty Γ sA A /\ tm (Γ ,, A @ sA) set (tSort prop) B))
  | tLambda A sA t => exists B, T = tProd A sA B /\ ty Γ sA A /\ tm (Γ ,, A @ sA) s B t
  | tApp f a sA => exists A B, T = B[a..] /\ ty Γ sA A /\ ty (Γ ,, A @ sA) s B /\ tm Γ s (tProd A sA B) f /\ tm Γ sA A a
  | tZero => s = set /\ T = tNat
  | tSucc n => s = set /\ T = tNat /\ tm Γ set tNat n
  | tNatElim s0 P a b n => s = s0 /\ T = P[n..] /\ ty (Γ ,, tNat @ set) s0 P /\ tm Γ s0 P[tZero..] a /\ tm Γ s0 (elimSuccHypTy s0 P) b /\ tm Γ set tNat n
  | tEmptyElim s0 P e => T = P[e..] /\ ty (Γ ,, tEmpty s0 @ s0) s P /\ tm Γ s0 (tEmpty s0) e
  | tId A x y => s = set /\ T = tSort prop /\ ty Γ set A /\ tm Γ set A x /\ tm Γ set A y
  | tRefl A x => s = prop /\ T = tId A x x /\ ty Γ set A /\ tm Γ set A x
  | tIdElim A x P h y e => T = P[e .: y..] /\ ty Γ set A /\ tm Γ set A x /\ ty (Γ ,, A @ set ,, idMotTy A x @ prop) s P /\ tm Γ s P[(tRefl A x) .: x..] h /\ tm Γ set A y /\ tm Γ prop (tId A x y) e
  | tSig A B => s = set /\ T = tSort set /\ tm Γ set (tSort set) A /\ tm (Γ ,, A @ set) set (tSort set) B
  | tPair A B a b => s = set /\ T = tSig A B /\ ty Γ set A /\ ty (Γ ,, A @ set) set B /\ tm Γ set A a /\ tm Γ set B[a..] b
  | tFst p => s = set /\ exists B, ty Γ set T /\ ty (Γ ,, T @ set) set B /\ tm Γ set (tSig T B) p
  | tSnd p => s = set /\ exists A B, T = B[(tFst p)..] /\ ty Γ set A /\ ty (Γ ,, A @ set) set B /\ tm Γ set (tSig A B) p
  | tBox _ | tReturn _ _ | tBoxElim _ _ _ _ => False end.
Lemma tm_inv {Γ s t T} : tm Γ s T t -> exists T0, tmI Γ s t T0 /\ cT Γ s T0 T.
Proof.
intros [H]; induction H; try (match goal with |- exists _, tmI ?G ?s ?t _ /\ cT _ _ _ ?T => assert_fails (is_var t); exists T; split; [|apply cT_refl, (tm_ty (t := t)); econstructor; eassumption] end; cbn; unfold ty, tm; repeat match goal with |- _ /\ _ => split | |- exists _, _ => eexists end;
  try reflexivity; try (constructor; eassumption); try (constructor; split; eassumption)).
- left; repeat split; assumption.
- right; repeat split; assumption.
- destruct IHwfE as (T0&K&E); exists T0; split; [exact K|exact (cT_trans E (cv_cT c))].
Qed.
Lemma conv_tag {Γ s A B} : cT Γ s A B -> tag A <> 0 -> tag B <> 0 -> tag A = tag B.
Proof. intros [(_&E)] H K; exact (tg_eq (conv_ty _ _ _ _ E) (tg_c _ _ H eq_refl) (tg_c _ _ K eq_refl)). Qed.
Lemma sort_conv {Γ s0 s s'} : cT Γ s0 (tSort s) (tSort s') -> s = s'.
Proof.
intros [(_&E)]; destruct (conv_ty _ _ _ _ E) as [[v w Hv Hw e]]; assert (N : forall s, isNf (tSort s) (tSort s)) by (intros s1; split; [reflexivity|constructor]).
rewrite <- (isNf_irr _ _ _ (N _) Hv), <- (isNf_irr _ _ _ (N _) Hw) in e; now injection e.
Qed.
(* types are formed by the rules for types, or are elements of a universe *)
Definition tyI Γ s A : Prop := match A with
  | tSort _ | tNat => s = set
  | tEmpty s0 => s = s0
  | tProd A sA B => ty Γ sA A /\ ty (Γ ,, A @ sA) s B
  | tSig A B => s = set /\ ty Γ set A /\ ty (Γ ,, A @ set) set B
  | tId A x y => s = prop /\ ty Γ set A /\ tm Γ set A x /\ tm Γ set A y
  | tRel _ | tApp _ _ _ | tNatElim _ _ _ _ _ | tEmptyElim _ _ _ | tFst _ | tSnd _ | tIdElim _ _ _ _ _ _ => tm Γ set (tSort s) A
  | _ => False end.
Lemma ty_inv {Γ s A} : ty Γ s A -> tyI Γ s A.
Proof.
intros [H]; destruct H as [| | | | |Γ A s H]; cbn; try reflexivity; try (repeat split; first [reflexivity|assumption]).
destruct (tm_inv (inhabits H)) as (T&K&E); destruct A; cbn in K |- *; try exact (inhabits H); try contradiction; op; try (pose proof (conv_tag E ltac:(discriminate) ltac:(discriminate)); discriminate);
  try (apply sort_conv in E; subst; un; repeat split; first [assumption|now apply tyUniv]).
destruct H1 as [K|K]; op; apply sort_conv in E; subst; un; repeat split; first [assumption|now apply tyUniv].
Qed.

(** * Uniqueness of sorts, and of types up to conversion *)
Definition TU t : Prop := forall Γ s s' T T', tm Γ s T t -> tm Γ s' T' t -> s = s' /\ cT Γ s T T'.
Definition SU A : Prop := forall Γ s s', ty Γ s A -> ty Γ s' A -> s = s'.
Lemma uniq t : TU t /\ SU t.
Proof.
assert (U : forall t, TU t -> forall Γ s s', tm Γ set (tSort s) t -> tm Γ set (tSort s') t -> s = s') by (intros u Hu Γ s s' H K; exact (sort_conv (proj2 (Hu _ _ _ _ _ H K)))).
induction t; repeat match goal with H : TU _ /\ SU _ |- _ => let I := fresh "IT" in let J := fresh "IS" in destruct H as [I J] end.
all: match goal with |- TU ?t /\ _ => assert (G : TU t) end; [|split; [exact G|]].
all: try (intros Γ s1 s2 T T' H H'; destruct (tm_inv H) as (T0&K&E), (tm_inv H') as (T0'&K'&E');
  assert (G : s1 = s2 /\ cT Γ s1 T0 T0'); [|destruct G as [<- G]; split; [reflexivity|exact (cT_trans (cT_sym E) (cT_trans G E'))]];
  pose proof (cT_refl (cT_l E)) as W; cbn in K, K'; try contradiction; clear H H' E E'; try solve [op; split; [congruence|exact W]]).
all: try (intros Γ s1 s2 H H'; pose proof (ty_inv H) as K; pose proof (ty_inv H') as K'; cbn in K, K'; try contradiction; clear H H'; try solve [op; congruence|exact (U _ G _ _ _ K K')]).
- destruct K as [(_&i)], K' as [(_&i')]; destruct (in_ctx_inj _ _ _ _ _ _ i i') as [-> ->]; split; [reflexivity|exact W].
- destruct K as [-> K], K' as [-> K']; split; [reflexivity|]; destruct K as [K|K], K' as [K'|K']; destruct K as (->&_&K), K' as (->&_&K'); try exact W; discriminate (U _ IT _ _ _ K K').
- destruct K as [_ K], K' as [_ K']; exact (IS _ _ _ K K').
- destruct K as (B&->&HA&Ht), K' as (B'&->&_&Ht'); destruct (IT _ _ _ _ _ Ht Ht') as [<- E]; split; [reflexivity|exact (cT_prod (cT_refl HA) E)].
- destruct K as (A&B&->&HA&HB&Hf&Ha), K' as (A'&B'&->&_&_&Hf'&_); destruct (IT0 _ _ _ _ _ Hf Hf') as [<- [(_&E)]]; split; [reflexivity|]; destruct (injectivity_prod E) as (_&_&EB); exact (cT_one EB (cE_refl Ha)).
- destruct K as (->&HP&_), K' as (->&HP'&_); split; [exact (IS0 _ _ _ HP HP')|exact W].
- destruct K as (->&B&_&_&Hp), K' as (->&B'&_&_&Hp'); destruct (IT _ _ _ _ _ Hp Hp') as [_ [(_&E)]]; split; [reflexivity|exact (proj1 (injectivity_sig E))].
- destruct K as (->&A&B&->&HA&HB&Hp), K' as (->&A'&B'&->&_&_&Hp'); destruct (IT _ _ _ _ _ Hp Hp') as [_ [(_&E)]]; split; [reflexivity|]; refine (cT_one (proj2 (injectivity_sig E)) (cE_refl _)); un; constructor; eapply tmFst; eassumption.
- destruct K as (->&_&_&HP&_), K' as (->&_&_&HP'&_); split; [match goal with I : SU t3 |- _ => exact (I _ _ _ HP HP') end|exact W].
Qed.
Theorem type_uniq {Γ s s' t T T'} : tm Γ s T t -> tm Γ s' T' t -> s = s' /\ cT Γ s T T'. Proof. exact (proj1 (uniq t) Γ s s' T T'). Qed.
Theorem sort_uniq {Γ s s' A} : ty Γ s A -> ty Γ s' A -> s = s'. Proof. exact (proj2 (uniq A) Γ s s'). Qed.

(** * Deciding judgements from an inferred type *)
Inductive infer Γ t : Type := has s T (H : tm Γ s T t) | none (N : forall s T, ~ tm Γ s T t).
Inductive inferT Γ A : Type := isT s (H : ty Γ s A) | noT (N : forall s, ~ ty Γ s A).
Arguments has {_ _}. Arguments none {_ _}. Arguments isT {_ _}. Arguments noT {_ _}.
(* the same as in Conv.v, for judgements whose derivations are only known to exist *)
Definition ty_dec Γ s A B : ty Γ s A -> ty Γ s B -> dec (inhabited ([ Γ ⊢ A ≡ B @ s ])).
Proof.
intros H H'; assert (N : forall T, ty Γ s T -> exists v, inhabited (isNf T v)) by (intros T [K]; exact (norm_ty _ _ _ K)).
destruct (eqN_dec A B (N _ H) (N _ H')) as [K|K]; [left|right]; destruct H as [H], H' as [H']; rewrite (complete_ty _ _ _ _ H H'); exact K.
Defined.
Definition tm_dec Γ s t u A : tm Γ s A t -> tm Γ s A u -> dec (inhabited ([ Γ ⊢ t ≡ u : A @ s ])).
Proof.
destruct s; intros H H'; [|left; destruct H as [H], H' as [H']; exact (ex (cqIrr _ _ _ _ H H'))].
assert (N : forall t, tm Γ set A t -> exists v, inhabited (isNf t v)) by (intros v [K]; exact (norm_tm _ _ _ K)).
destruct (eqN_dec t u (N _ H) (N _ H')) as [K|K]; [left|right]; destruct H as [H], H' as [H']; rewrite (complete_tm _ _ _ _ H H'); exact K.
Defined.
(* checking against a type, or a sort *)
Definition check Γ s t A : infer Γ t -> ty Γ s A -> dec (tm Γ s A t).
Proof.
intros [s' T HT|N] HA; [|right; exact (N s A)]; destruct (sort_EqDec s' s) as [->|n]; [|right; intros H; exact (n (proj1 (type_uniq HT H)))].
assert (KT : ty Γ s T) by (destruct HT as [HT]; exact (tm_ty HT)); destruct (ty_dec Γ s T A KT HA) as [E|E]; [left|right].
- destruct HT as [HT], E as [E]; constructor; exact (tmConv _ _ _ _ _ HT E).
- intros H; destruct (type_uniq HT H) as [_ [(_&K)]]; exact (E (ex K)).
Defined.
Definition checkT Γ s A : inferT Γ A -> dec (ty Γ s A).
Proof. intros [s' H|N]; [|right; exact (N s)]; destruct (sort_EqDec s' s) as [->|n]; [now left|right; intros K; exact (n (sort_uniq H K))]. Defined.
(* the normal form of a type *)
Definition nfT Γ s T : ty Γ s T -> { v & (dnf v * inhabited ([ Γ ⊢ T ≡ v @ s ] * [ Γ ⊢ v @ s ]))%type }.
Proof.
intros H; destruct (nf_of T) as [v [R D]]; [destruct H as [H]; exact (norm_ty _ _ _ H)|]; exists v; split; [exact D|].
destruct H as [H]; exact (subject_reduction_ty _ _ _ _ _ H R).
Defined.
Lemma nf_tag {Γ s v C} : dnf v -> cT Γ s v C -> tag C <> 0 -> tag v = tag C.
Proof.
intros D E HC; pose proof (ty_inv (cT_l E)) as K; destruct D; cbn in K; try contradiction; try (apply (conv_tag E); [discriminate|exact HC]).
destruct E as [(_&E)]; destruct (HC (eq_sym (tg_eq (conv_ty _ _ _ _ E) (tgi _ _ _ (ex redIdAlg) (tgN _ (dne_whne _ d))) (tg_c _ _ HC eq_refl)))).
Qed.
Definition sortT Γ s T : ty Γ s T -> { s0 | cT Γ s T (tSort s0) } + {forall s0, ~ cT Γ s T (tSort s0)}.
Proof.
intros H; destruct (nfT _ _ _ H) as [v [D E]]; assert (E' : cT Γ s T v) by (un; constructor; repeat split; assumption); clear E.
assert (K : forall s0, cT Γ s T (tSort s0) -> tag v = 3) by (intros s0 K; exact (nf_tag D (cT_trans (cT_sym E') K) ltac:(discriminate))).
destruct v; try (right; intros s' L; discriminate (K _ L)); left; eexists; exact E'.
Defined.
Definition prodT Γ s T : ty Γ s T -> { A & { sA & { B | cT Γ s T (tProd A sA B) } } } + {forall A sA B, ~ cT Γ s T (tProd A sA B)}.
Proof.
intros H; destruct (nfT _ _ _ H) as [v [D E]]; assert (E' : cT Γ s T v) by (un; constructor; repeat split; assumption); clear E.
assert (K : forall A sA B, cT Γ s T (tProd A sA B) -> tag v = 1) by (intros A sA B K; exact (nf_tag D (cT_trans (cT_sym E') K) ltac:(discriminate))).
destruct v; try (right; intros A sA B L; discriminate (K _ _ _ L)); left; do 3 eexists; exact E'.
Defined.
Definition sigmaT Γ s T : ty Γ s T -> { A & { B | cT Γ s T (tSig A B) } } + {forall A B, ~ cT Γ s T (tSig A B)}.
Proof.
intros H; destruct (nfT _ _ _ H) as [v [D E]]; assert (E' : cT Γ s T v) by (un; constructor; repeat split; assumption); clear E.
assert (K : forall A B, cT Γ s T (tSig A B) -> tag v = 5) by (intros A B K; exact (nf_tag D (cT_trans (cT_sym E') K) ltac:(discriminate))).
destruct v; try (right; intros A B L; discriminate (K _ _ L)); left; do 2 eexists; exact E'.
Defined.
Lemma tmT {Γ s T t} : tm Γ s T t -> ty Γ s T. Proof. intros [H]; exact (tm_ty H). Qed.
(* inference of a universe *)
Definition inferU Γ A : infer Γ A -> { s | tm Γ set (tSort s) A } + {forall s, ~ tm Γ set (tSort s) A}.
Proof.
intros [s T HT|N]; [|right; intros s; exact (N _ _)]; destruct (sort_EqDec s set) as [->|n]; [|right; intros s0 K; exact (n (proj1 (type_uniq HT K)))].
destruct (sortT Γ set T (tmT HT)) as [[s E]|N]; [left; exists s; exact (tm_conv HT E)|right; intros s H; exact (N s (proj2 (type_uniq HT H)))].
Defined.
Fixpoint lookup Γ n : { A & { s | inhabited (in_ctx Γ n A s) } } + {forall A s, ~ inhabited (in_ctx Γ n A s)}.
Proof.
destruct Γ as [|[A s] Γ]; [right; intros A s [H]; inversion H|]; destruct n as [|n]; [left; do 2 eexists; constructor; constructor|].
destruct (lookup Γ n) as [[B [s' H]]|N]; [left; exists (B⟨↑⟩), s'; destruct H as [H]; constructor; now constructor|right; intros B s' [H]; inversion H; subst; eapply N; constructor; eassumption].
Defined.

(** * Formation of the types of branches *)
Notation wfc Γ := (inhabited ([ ⊢ Γ ])).
Lemma ext_wf {Γ s A} : ty Γ s A -> wfc (Γ ,, A @ s). Proof. intros [H]; exact (ex (ext_C H)). Qed.
Lemma sort_ty {Γ} s : wfc Γ -> ty Γ set (tSort s). Proof. intros [H]; exact (ex (tySort _ s H)). Qed.
Lemma nat_ty {Γ} : wfc Γ -> ty Γ set tNat. Proof. intros [H]; exact (ex (tyNat _ H)). Qed.
Lemma empty_ty {Γ} s : wfc Γ -> ty Γ s (tEmpty s). Proof. intros [H]; exact (ex (tyEmpty _ s H)). Qed.
Lemma sub_ty {Γ s A s' B a} : ty (Γ ,, A @ s) s' B -> tm Γ s A a -> ty Γ s' B[a..]. Proof. intros HB Ha; exact (cT_l (cT_one (cT_refl HB) (cE_refl Ha))). Qed.
Lemma zero_ty {Γ s P} : wfc Γ -> ty (Γ ,, tNat @ set) s P -> ty Γ s P[tZero..]. Proof. intros [H] HP; exact (sub_ty HP (ex (tmZero _ H))). Qed.
Lemma succ_ty {Γ s P} : ty (Γ ,, tNat @ set) s P -> ty Γ s (elimSuccHypTy s P). Proof. intros HP; exact (cT_l (cT_succ (cT_refl HP))). Qed.
Lemma id_ty {Γ A x y} : ty Γ set A -> tm Γ set A x -> tm Γ set A y -> ty Γ prop (tId A x y). Proof. intros [HA] [Hx] [Hy]; exact (ex (tyUniv _ _ _ (tmId _ _ _ _ HA Hx Hy))). Qed.
Lemma mot_wf {Γ A x} : ty Γ set A -> tm Γ set A x -> wfc (Γ ,, A @ set ,, idMotTy A x @ prop).
Proof. intros [HA] [Hx]; refine (ext_wf (id_ty (ex (sh_T HA HA)) (ex (sh_E HA Hx)) (ex (tmVar _ 0 _ _ (ext_C HA) (in_here _ _ _))))). Qed.
Lemma refl_ty {Γ A x s P} : ty Γ set A -> tm Γ set A x -> ty (Γ ,, A @ set ,, idMotTy A x @ prop) s P -> ty Γ s P[(tRefl A x) .: x..].
Proof. intros HA Hx HP; assert (Hr : tm Γ prop (tId A x x) (tRefl A x)) by (un; constructor; now apply tmRefl); exact (cT_l (cT_two HA Hx (cT_refl HP) (cE_refl Hx) Hr Hr)). Qed.

(** * Inference *)
Definition D t : Type := forall Γ, wfc Γ -> infer Γ t * inferT Γ t.
Definition chk {Γ t} (d : D t) (HG : wfc Γ) s A : ty Γ s A -> dec (tm Γ s A t) := check Γ s t A (Datatypes.fst (d Γ HG)).
Definition chkT {Γ t} (d : D t) (HG : wfc Γ) s : dec (ty Γ s t) := checkT Γ s t (Datatypes.snd (d Γ HG)).
(* a premise of the rule fails *)
Ltac fails := op; try contradiction; match goal with N : ~ _ |- False => apply N; eassumption | N : forall _, _ |- False => eapply N; first [eassumption|constructor; eassumption] end.
Ltac no := let K := fresh in let Q := fresh in apply none; intros ? ? K; destruct (tm_inv K) as (?&Q&_); cbn in Q; fails.
Ltac noty := apply noT; let K := fresh in intros ? K; apply ty_inv in K; cbn in K; try contradiction; fails.
Ltac yes s T := apply (has s T); un; constructor.
Tactic Notation "need" constr(d) "as" ident(H) := destruct d as [H|H]; [|no].
(* neutral terms are types only when they belong to a universe *)
Definition small Γ A : infer Γ A -> (forall s, ty Γ s A -> tm Γ set (tSort s) A) -> infer Γ A * inferT Γ A.
Proof.
intros I K; split; [exact I|]; destruct (inferU _ _ I) as [[s H]|N]; [exact (isT s ltac:(destruct H as [H]; exact (ex (tyUniv _ _ _ H))))|apply noT; intros s H; exact (N s (K s H))].
Defined.
Ltac ne := apply small; [|exact (fun s H => ty_inv H)].

Lemma D_rel n : D (tRel n).
Proof. intros Γ HG; ne; destruct (lookup Γ n) as [[A [s H]]|N]; [yes s A; now apply tmVar|no]. Defined.
Lemma D_sort s : D (tSort s).
Proof. intros Γ HG; split; [|exact (isT set (sort_ty s HG))]; destruct s; [apply none; intros s T K; destruct (tm_inv K) as (?&(_&e&_)&_); discriminate|yes set (tSort set); now apply tmProp]. Defined.
Lemma D_prod A sA B : D A -> D B -> D (tProd A sA B).
Proof.
intros dA dB Γ HG; destruct (chkT dA HG sA) as [HA|N].
2: { split; [|noty]; apply none; intros s T K; destruct (tm_inv K) as (?&(_&[Q|Q])&_); apply N; op; [un; constructor; now apply tyUniv|assumption]. }
destruct (dB _ (ext_wf HA)) as [IB TB]; split.
2: { destruct TB as [s HB|N]; [|noty]; apply (isT s); un; constructor; now apply tyProd. }
destruct (inferU _ _ IB) as [[[|] HB]|N].
- destruct (chk dA HG set (tSort sA) (sort_ty sA HG)) as [H|N]; [yes set (tSort set); now apply tmProdSet|].
  apply none; intros s T K; destruct (tm_inv K) as (?&(_&[Q|Q])&_); op; [exact (N H0)|]; discriminate (sort_conv (proj2 (type_uniq HB H1))).
- yes set (tSort prop); now apply tmProdProp.
- apply none; intros s T K; destruct (tm_inv K) as (?&(_&[Q|Q])&_); op; eapply N; eassumption.
Defined.
Lemma D_lam A sA t : D A -> D t -> D (tLambda A sA t).
Proof.
intros dA dt Γ HG; split; [|noty]; need (chkT dA HG sA) as HA; destruct (Datatypes.fst (dt _ (ext_wf HA))) as [s B Ht|N]; [yes s (tProd A sA B); now apply tmLam|no].
Defined.
Lemma D_app f a sA : D f -> D a -> D (tApp f a sA).
Proof.
intros df da Γ HG; ne; destruct (Datatypes.fst (df Γ HG)) as [s T Hf|N]; [|no].
destruct (prodT Γ s T (tmT Hf)) as [[A [sF [B E]]]|N].
2: { apply none; intros s' T' K; destruct (tm_inv K) as (?&(A&B&_&_&_&Hf'&_)&_); exact (N _ _ _ (proj2 (type_uniq Hf Hf'))). }
assert (U : forall s' A' B', tm Γ s' (tProd A' sA B') f -> sF = sA /\ cT Γ sF A A').
{ intros s' A' B' Hf'; destruct (cT_trans (cT_sym E) (proj2 (type_uniq Hf Hf'))) as [(_&K)]; destruct (injectivity_prod K) as (e&K1&_); now split. }
destruct (sort_EqDec sF sA) as [->|n]; [|apply none; intros s' T' K; destruct (tm_inv K) as (?&(A'&B'&_&_&_&Hf'&_)&_); exact (n (proj1 (U _ _ _ Hf')))].
destruct (ty_inv (cT_r E)) as [HA HB]; destruct (chk da HG sA A HA) as [Ha|N].
- pose proof (tm_conv Hf E) as Hf'; clear U E; yes s (B[a..]); eapply tmApp; eassumption.
- apply none; intros s' T' K; destruct (tm_inv K) as (?&(A'&B'&_&_&_&Hf'&Ha)&_); exact (N (tm_conv Ha (cT_sym (proj2 (U _ _ _ Hf'))))).
Defined.
Lemma D_nat : D tNat.
Proof. intros Γ HG; split; [yes set (tSort set); now apply tmNat|exact (isT set (nat_ty HG))]. Defined.
Lemma D_zero : D tZero. Proof. intros Γ HG; split; [yes set tNat; now apply tmZero|noty]. Defined.
Lemma D_succ n : D n -> D (tSucc n).
Proof. intros dn Γ HG; split; [|noty]; need (chk dn HG set tNat (nat_ty HG)) as Hn; yes set tNat; now apply tmSucc. Defined.
Lemma D_natElim s P a b n : D P -> D a -> D b -> D n -> D (tNatElim s P a b n).
Proof.
intros dP da db dn Γ HG; ne; need (chkT dP (ext_wf (nat_ty HG)) s) as HP; need (chk da HG s _ (zero_ty HG HP)) as Ha; need (chk db HG s _ (succ_ty HP)) as Hb; need (chk dn HG set tNat (nat_ty HG)) as Hn.
yes s (P[n..]); now apply tmElim.
Defined.
Lemma D_empty s : D (tEmpty s).
Proof. intros Γ HG; split; [yes set (tSort s); now apply tmEmpty|exact (isT s (empty_ty s HG))]. Defined.
Lemma D_emptyElim s P e : D P -> D e -> D (tEmptyElim s P e).
Proof.
intros dP de Γ HG; ne; destruct (Datatypes.snd (dP _ (ext_wf (empty_ty s HG)))) as [s' HP|N]; [|no]; need (chk de HG s _ (empty_ty s HG)) as He; yes s' (P[e..]); now apply tmEmptyElim.
Defined.
Lemma D_sig A B : D A -> D B -> D (tSig A B).
Proof.
intros dA dB Γ HG; destruct (chkT dA HG set) as [HA|N].
2: { split; [|noty]; apply none; intros s T K; destruct (tm_inv K) as (?&Q&_); cbn in Q; apply N; op; un; constructor; now apply tyUniv. }
pose proof (ext_wf HA) as HG'; split.
- need (chk dA HG set _ (sort_ty set HG)) as H1; need (chk dB HG' set _ (sort_ty set HG')) as H2; yes set (tSort set); now apply tmSig.
- destruct (chkT dB HG' set) as [HB|N]; [|noty]; apply (isT set); un; constructor; now apply tySig.
Defined.
Lemma D_pair A B a b : D A -> D B -> D a -> D b -> D (tPair A B a b).
Proof.
intros dA dB da db Γ HG; split; [|noty]; need (chkT dA HG set) as HA; need (chkT dB (ext_wf HA) set) as HB; need (chk da HG set A HA) as Ha; need (chk db HG set _ (sub_ty HB Ha)) as Hb.
yes set (tSig A B); now apply tmPair.
Defined.
(* for both projections *)
Lemma sig_of p Γ : D p -> wfc Γ -> { A & { B | ty Γ set A /\ ty (Γ ,, A @ set) set B /\ tm Γ set (tSig A B) p } } + {forall A B, ~ tm Γ set (tSig A B) p}.
Proof.
intros dp HG; destruct (Datatypes.fst (dp Γ HG)) as [s T Hp|N]; [|right; intros A B; exact (N _ _)].
destruct (sigmaT Γ s T (tmT Hp)) as [[A [B E]]|N]; [|right; intros A B H; exact (N _ _ (proj2 (type_uniq Hp H)))].
left; exists A, B; destruct (ty_inv (cT_r E)) as (->&HA&HB); exact (conj HA (conj HB (tm_conv Hp E))).
Defined.
Lemma D_fst p : D p -> D (tFst p).
Proof. intros dp Γ HG; ne; destruct (sig_of p Γ dp HG) as [[A [B H]]|N]; [|no]; yes set A; eapply tmFst; eassumption. Defined.
Lemma D_snd p : D p -> D (tSnd p).
Proof. intros dp Γ HG; ne; destruct (sig_of p Γ dp HG) as [[A [B H]]|N]; [|no]; yes set (B[(tFst p)..]); eapply tmSnd; eassumption. Defined.
Lemma D_id A x y : D A -> D x -> D y -> D (tId A x y).
Proof.
intros dA dx dy Γ HG; destruct (chkT dA HG set) as [HA|N]; [|split; [no|noty]]; destruct (chk dx HG set A HA) as [Hx|N]; [|split; [no|noty]]; destruct (chk dy HG set A HA) as [Hy|N]; [|split; [no|noty]].
split; [yes set (tSort prop); now apply tmId|exact (isT prop (id_ty HA Hx Hy))].
Defined.
Lemma D_refl A x : D A -> D x -> D (tRefl A x).
Proof. intros dA dx Γ HG; split; [|noty]; need (chkT dA HG set) as HA; need (chk dx HG set A HA) as Hx; yes prop (tId A x x); now apply tmRefl. Defined.
Lemma D_idElim A x P h y e : D A -> D x -> D P -> D h -> D y -> D e -> D (tIdElim A x P h y e).
Proof.
intros dA dx dP dh dy de Γ HG; ne; need (chkT dA HG set) as HA; need (chk dx HG set A HA) as Hx; destruct (Datatypes.snd (dP _ (mot_wf HA Hx))) as [s HP|N]; [|no].
destruct (chk dh HG s _ (refl_ty HA Hx HP)) as [Hh|N].
2: { apply none; intros s' T K; destruct (tm_inv K) as (?&(_&_&_&HP'&Hh&_)&_); destruct (sort_uniq HP HP'); exact (N Hh). }
need (chk dy HG set A HA) as Hy; need (chk de HG prop _ (id_ty HA Hx Hy)) as He; yes s (P[e .: y..]); now apply tmIdElim.
Defined.
Ltac nobox := intros Γ HG; split; [apply none; intros s T K; destruct (tm_inv K) as (?&[]&_)|noty].
Definition typing t : D t.
Proof.
induction t.
all: first [apply D_rel|apply D_sort|now apply D_prod|now apply D_lam|now apply D_app|apply D_nat|apply D_zero|now apply D_succ|now apply D_natElim|apply D_empty|now apply D_emptyElim|now apply D_sig|now apply D_pair
  |now apply D_fst|now apply D_snd|now apply D_id|now apply D_refl|now apply D_idElim|nobox].
Defined.

(** * Decidability of all judgements *)
Fixpoint ctx_dec Γ : dec (wfc Γ).
Proof.
destruct Γ as [|[A s] Γ]; [left; constructor; constructor|]; destruct (ctx_dec Γ) as [HG|N]; [|right; intros [H]; exact (N (ex (wf_T (ctx_hd H))))].
destruct (chkT (typing A) HG s) as [HA|N]; [left; exact (ext_wf HA)|right; intros [H]; exact (N (ex (ctx_hd H)))].
Defined.
(* the sort and the type of a term, unique by [type_uniq], or the proof that it has none *)
Theorem type_infer Γ t : infer Γ t.
Proof. destruct (ctx_dec Γ) as [HG|N]; [exact (Datatypes.fst (typing t Γ HG))|apply none; intros s T [H]; exact (N (ex (wf_E H)))]. Defined.
Theorem sort_infer Γ A : inferT Γ A.
Proof. destruct (ctx_dec Γ) as [HG|N]; [exact (Datatypes.snd (typing A Γ HG))|apply noT; intros s [H]; exact (N (ex (wf_T H)))]. Defined.
Theorem type_dec Γ s A : dec (inhabited ([ Γ ⊢ A @ s ])). Proof. exact (checkT Γ s A (sort_infer Γ A)). Defined.
Theorem typing_dec Γ s t A : dec (inhabited ([ Γ ⊢ t : A @ s ])).
Proof. destruct (type_dec Γ s A) as [HA|N]; [exact (check _ _ _ _ (type_infer Γ t) HA)|right; intros [H]; exact (N (tm_ty H))]. Defined.
(* conversion, without assuming that both sides are well typed *)
Theorem convT_dec Γ s A B : dec (inhabited ([ Γ ⊢ A ≡ B @ s ])).
Proof.
destruct (type_dec Γ s A) as [HA|N]; [|right; intros [H]; exact (N (cT_l (cv_cT H)))]; destruct (type_dec Γ s B) as [HB|N]; [exact (ty_dec _ _ _ _ HA HB)|right; intros [H]; exact (N (cT_r (cv_cT H)))].
Defined.
Theorem convE_dec Γ s t u A : dec (inhabited ([ Γ ⊢ t ≡ u : A @ s ])).
Proof.
destruct (typing_dec Γ s t A) as [Ht|N]; [|right; intros [H]; exact (N (cE_l (cv_cE H)))]; destruct (typing_dec Γ s u A) as [Hu|N]; [exact (tm_dec _ _ _ _ _ Ht Hu)|right; intros [H]; exact (N (cE_r (cv_cE H)))].
Defined.
Definition results := (@type_uniq, @sort_uniq, @ctx_dec, @type_infer, @sort_infer, @type_dec, @typing_dec, @convT_dec, @convE_dec).
Print Assumptions results.
