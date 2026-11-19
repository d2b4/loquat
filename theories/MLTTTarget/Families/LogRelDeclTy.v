(** The motive's and branches' types of D5-Ind's eliminator at related
    parameters of a valid declaration, for the logical relation of
    D5-Ind, generic over the terms and over a Prop-valued reducibility
    relation at numbered levels in D5's form ([L], D5's LogRel), whose
    irrelevance across levels and right-hand types is a hypothesis (D5's
    LogRel_irrel) and whose symmetry, weakening and the other laws of
    LibLogRel's RedRelPER and RedRelWkVar are classes. Two terms related
    at an entry's left instance are related at its canonical relation
    (LogRelIndRed.v's [teleRel]), the two instances being reducibly
    convertible ([tm_right]); the canonical relations of a scoped
    telescope are stable under weakening ([teleRel_wk]). With a valid
    declaration ([DeclValid]) and its formers at related indices
    ([decl_ind_red]), they meet the hypotheses of LogRelMotive.v's
    [motive_ty_red] and the premises of LogRelBranchEnt.v's
    [BranchRedAdequate] ([branch_adequate]), so LogRelBranchTy.v's
    [branch_ty_red] applies: the motive's types at the two parameters
    are reducibly convertible ([motive_ty_valid]), and so are the branch
    types at related motives ([branch_ty_valid]), given the constructor
    applied to related arguments related at the family. Part (i6d1) of
    docs/plans/d5-families.md.

    Source: Written here, instantiating LogRelMotive.v's motive_ty_red
    and LogRelBranchTy.v's branch_ty_red at the canonical relations of
    LogRelIndRed.v.

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  LogRelPreludeProp LogRelPropLaws RedTypeProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  Lifts RawWeakening WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws LogRelTele LogRelInd
  LogRelIndWk LogRelIndRed LogRelMotive LogRelBranch LogRelBranchEnt LogRelBranchTy MotiveInst.
Import UnscopedNotations.

Section DeclTy.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term} {red : term -> term -> Set}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
  `{App : HasApp term} `{Sort : HasSort term} `{El : HasEl term}
  `{Lift : HasLift term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {SoLaws : FormerLaws (Sort := Sort)} {ElLaws : LiftLaws (Lift := Lift) (El := El)}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}
  `{ta : tag}
  `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  `{!RedType term ta} `{!RedTerm term ta}
  `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
  (Σ : fsig term).

(** The reducibility relation, its irrelevance and its laws. *)
Variable L : nat -> RedRel term.

Hypothesis L_equiv : forall l Γ A B R R', L l Γ A B R -> RelEquiv R R' -> L l Γ A B R'.
Hypothesis L_irr : forall l l' Γ A B B' R R', L l Γ A B R -> L l' Γ A B' R' -> RelEquiv R R'.

Local Notation RedTyEq := (RedTyEqL L).
Local Notation RedTmEq := (RedTmEqL L).

Context {RP : RedRelPER RedTyEq RedTmEq} {RW : RedRelWkVar RedTyEq RedTmEq}.

(** * Terms at two reducibly convertible types *)

(** Terms related at the left type are related at it and any type
    reducibly convertible to it, and conversely. *)
Lemma tm_right {l l' Δ a b A B} :
  RedTyEq l Δ A B -> RedTmEq l' Δ a b A A -> RedTmEq l Δ a b A B.
Proof.
  intros [R h] (R' & h' & r); exists R; split; [exact h|].
  exact (proj1 (L_irr _ _ _ _ _ _ _ _ h' h a b) r).
Qed.

Lemma tm_left {l Δ a b A B} : RedTmEq l Δ a b A B -> RedTmEq l Δ a b A A.
Proof.
  intros (R & h & r); destruct (rr_ty_refl_l (ex_intro _ R h)) as [R0 h0].
  exists R0; split; [exact h0|exact (proj1 (L_irr _ _ _ _ _ _ _ _ h h0 a b) r)].
Qed.

Lemma tm_ty {l Δ a b A B} : RedTmEq l Δ a b A B -> RedTyEq l Δ A B.
Proof. intros (R & h & _); exists R; exact h. Qed.

(** * The canonical relations of a telescope *)

Section Tele.

Variables (l : nat) (Γ : list term) (Ts psL psR : list term).

Hypothesis lenR : length psR = length psL.
Hypothesis scT : tele_scoped (length psL) Ts.

(** Terms related at an entry's left instance are related at its
    canonical relation, the entry's two instances being reducibly
    convertible. *)
Lemma teleRel_of_left Δ (ρ : Δ ≤ Γ) xs xs' T a b :
  nth_error Ts (length xs) = Some T ->
  RedTyEq l Δ (subst1 (inst_at ρ psL xs) T) (subst1 (inst_at ρ psR xs') T) ->
  RedTmEq l Δ a b (subst1 (inst_at ρ psL xs) T) (subst1 (inst_at ρ psL xs) T) ->
  teleRel L l Ts psL psR Δ ρ xs xs' a b.
Proof.
  intros hT hTy hab; unfold teleRel, optRel; rewrite hT; exact (tm_right hTy hab).
Qed.

(** Related terms at an entry's canonical relation are related at its
    left instance. *)
Lemma teleRel_left Δ (ρ : Δ ≤ Γ) xs xs' T a b :
  nth_error Ts (length xs) = Some T -> teleRel L l Ts psL psR Δ ρ xs xs' a b ->
  RedTmEq l Δ a b (subst1 (inst_at ρ psL xs) T) (subst1 (inst_at ρ psL xs) T).
Proof. intros hT h; unfold teleRel, optRel in h; rewrite hT in h; exact (tm_left h). Qed.

(** Related lists stay related along a weakening. *)
Lemma teleRel_wk Δ Δ' (ρ : Δ ≤ Γ) (ρ' : Δ' ≤ Δ) xs xs' : [|- Δ'] ->
  PreRel (teleRel L l Ts psL psR) ρ xs xs' ->
  PreRel (teleRel L l Ts psL psR) (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs').
Proof.
  intros wfΔ'; apply PreRel_map; intros ts us t u hp h.
  pose proof (PreRel_length _ ρ ts us hp) as e.
  unfold teleRel, optRel in h |- *; rewrite length_map.
  destruct (nth_error Ts (length ts)) as [T|] eqn:hT; [|contradiction].
  pose proof (tele_scoped_nth _ _ _ _ scT hT) as sT.
  assert (sT' : scoped (length us + length psR) T) by (rewrite <- e, lenR; exact sT).
  pose proof (tm_right (rr_ty_wk ρ' wfΔ' (tm_ty h)) (rr_tm_wk ρ' wfΔ' (tm_left h))) as h'.
  rewrite (ent_at Γ psL ρ ρ' psL ts T _ sT eq_refl (fun _ _ => eq_refl)),
    (ent_at Γ psR ρ ρ' psR us T _ sT' eq_refl (fun _ _ => eq_refl)) in h'.
  exact h'.
Qed.

End Tele.

(** * The motive's and branches' types *)

Section Decl.

Variables (l : nat) (Γ : list term) (d : nat) (D : decl term) (psL psR : list term).

Local Notation np := (length (d_pars D)).
Local Notation RI := (teleRel L l (d_idx D) psL psR).

(** The declaration of the family [d], valid at [psL] and [psR], its
    parameters of the declared number, its index telescope scoped, and
    the family's case of the relation. *)
Hypothesis hD : nth_error Σ d = Some D.
Hypothesis hV : DeclValid L l Γ d D psL psR.
Hypothesis lenL : length psL = np.
Hypothesis lenR : length psR = np.
Hypothesis scIdx : tele_scoped np (d_idx D).
Hypothesis ind_case : forall Δ A B (IA : IndRedTy Σ Δ A B) RI RA RD,
  IndRedAdequate IA RI RA RD (L l) -> RedTyEq l Δ A B.

(** The relation's rule for Π types, as LogRelMotive.v asks. *)
Hypothesis ty_prod : forall {l Γ F F' G G'}, [|- Γ] ->
  (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩) ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]) ->
  RedTyEq l Γ (Prod F G) (Prod F' G').

(** The family's formers at related indices. *)
Lemma decl_ind_at : IndRedAt L l Γ d D psL psR.
Proof.
  exact (decl_ind_red Σ L L_equiv (fun l Γ A B R R' => L_irr l l Γ A B B R R') l Γ d D psL psR
    hD ind_case hV).
Qed.

Lemma idx_wk Δ Δ' (ρ : Δ ≤ Γ) (ρ' : Δ' ≤ Δ) is is' : [|- Δ'] ->
  PreRel RI ρ is is' -> PreRel RI (ρ' ∘w ρ) (map (ren1 ρ') is) (map (ren1 ρ') is').
Proof. apply teleRel_wk; [congruence|rewrite lenL; exact scIdx]. Qed.

(** The motive's types at [psL] and [psR] are reducibly convertible. *)
Theorem motive_ty_valid m : (forall Δ, [|- Δ] -> RedTyEq l Δ (Sort m) (Sort m)) -> [|- Γ] ->
  RedTyEq l Γ (motive_ty d D psL m) (motive_ty d D psR m).
Proof.
  intros univRed wfΓ.
  refine (motive_ty_red RedTyEq RedTmEq (@ty_prod) Γ l m d D psL psR RI lenL lenR scIdx
    _ _ idx_wk decl_ind_at univRed wfΓ).
  - intros Δ ρ is is' T wfΔ hp hT; eapply idxValid; eassumption.
  - intros Δ ρ is is' T a b wfΔ hp hT hab.
    apply (teleRel_of_left l Γ (d_idx D) psL psR Δ ρ is is' T a b hT); [|exact hab].
    eapply idxValid; eassumption.
Qed.

(** The constructor [k], its scoping and the lengths of its index
    lists, as the declaration's check gives; the relation's rules for
    application and the decoding of the motive's universe [U um]. *)
Variables (um k : nat) (c : ctor term) (PL PR : term).

Hypothesis hk : nth_error (d_ctors D) k = Some c.
Hypothesis hc : ctor_scoped np c.
Hypothesis recLen : forall r o ix, nth_error (c_recs c) r = Some (o, ix) ->
  length ix = length (d_idx D).
Hypothesis retLen : length (c_ret c) = length (d_idx D).

Hypothesis tm_app : forall {l Γ F G t t' u u'},
  RedTmEq l Γ t t' (Prod F G) (Prod F G) -> RedTmEq l Γ u u' F F ->
  RedTmEq l Γ (App t u) (App t' u') G[u..] G[u..].
Hypothesis tm_el : forall Δ t t', [|- Δ] ->
  RedTmEq l Δ t t' (Sort um) (Sort um) -> RedTyEq l Δ (El t) (El t').

(** Related motives, and the constructor applied to related arguments
    related at the family, which the term relation of the family's
    case is to give. *)
Hypothesis motRel : RedTmEq l Γ PL PR (motive_ty d D psL um) (motive_ty d D psL um).

Local Notation BR := (branch_rel RedTmEq l d D c Γ psL PL).

Hypothesis conRel : forall Δ (ρ : Δ ≤ Γ) xs xs', [|- Δ] -> PreRel BR ρ xs xs' ->
  length xs = length (c_args c) + length (c_recs c) ->
  RedTmEq l Δ (Con d k (map (ren1 ρ) psL) xs) (Con d k (map (ren1 ρ) psR) xs')
    (Ind d (map (ren1 ρ) psL) (con_ret c (map (ren1 ρ) psL) xs))
    (Ind d (map (ren1 ρ) psL) (con_ret c (map (ren1 ρ) psL) xs)).

(** The canonical relation of the domain of the [r]-th recursive
    argument, if infinitary. *)
Definition domRel (r : nat) : TeleRel Γ :=
  fun Δ ρ xs xs' => optRel L l
    (match nth_error (c_recs c) r with Some (o, _) => o | None => None end) psL psR Δ ρ xs xs'.

(** The canonical relations meet LogRelBranchEnt.v's premises on a
    branch. *)
Lemma branch_adequate : BranchRedAdequate RedTyEq RedTmEq l um d D c Γ psL psR PL PR RI
  (teleRel L l (c_args c) psL psR) domRel.
Proof.
  split; [| exact motRel | exact recLen | | | | exact decl_ind_at | | |].
  - intros Δ ρ is is' T a b _ _ hT h; exact (teleRel_left l Γ _ psL psR Δ ρ is is' T a b hT h).
  - intros Δ ρ xs xs' T a b wfΔ hp hT hab.
    apply (teleRel_of_left l Γ _ psL psR Δ ρ xs xs' T a b hT); [|exact hab].
    eapply argValid; eassumption.
  - intros Δ ρ xs xs' T wfΔ hp hT; eapply argValid; eassumption.
  - intros r ix Δ ρ xs xs' hr wfΔ hp hl; eapply finValid; eassumption.
  - intros r A ix Δ ρ xs xs' hr wfΔ hp hl; eapply domValid; eassumption.
  - intros r A ix Δ ρ xs xs' a b hr wfΔ hp hl hab; unfold domRel, optRel; rewrite hr.
    apply (tm_right (l' := l)); [eapply domValid; eassumption|exact hab].
  - intros r A ix Δ ρ xs xs' a a' hr wfΔ hp hl h; unfold domRel, optRel in h; rewrite hr in h.
    eapply infValid; eassumption.
Qed.

(** The branch types at [psL] and [psR] and related motives are
    reducibly convertible. *)
Theorem branch_ty_valid : [|- Γ] ->
  RedTyEq l Γ (branch_ty d D psL PL k c) (branch_ty d D psR PR k c).
Proof.
  refine (branch_ty_red RedTyEq RedTmEq l um (fun Γ Δ ρ t t' A wfΔ h => rr_tm_wk ρ wfΔ h)
    (@tm_app) tm_el d D c hc scIdx Γ psL psR PL PR lenL lenR RI _ domRel branch_adequate
    (@ty_prod) k retLen _ conRel).
  intros Δ ρ xs xs' wfΔ hp hl; eapply retValid; eassumption.
Qed.

End Decl.

End DeclTy.
