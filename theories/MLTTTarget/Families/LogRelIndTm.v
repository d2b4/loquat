(** The term relation of an inductive family, for the case of families
    in the logical relation of D5-Ind, generic over the terms, in the
    form of D5's cases: over the data [IndRedTy] of Families/LogRelInd.v
    and the relations the case takes as arguments, two terms are
    related in a context that weakens the family's, at an index list,
    when both reduce to normal forms that are convertible and are
    either the same constructor, its parameters convertible to the
    family's, its non-recursive arguments related along their
    telescope, there and in every weaker context (as LibLogRel's
    SigRedTmEq relates first projections, so that an infinitary
    argument's domain relation is met only at related prefixes), the
    index list related to its return indices, its
    finitary recursive arguments related again at their indices, and
    its infinitary ones, applied, at every weaker context and every two
    points related at the domain's relation; or two convertible
    neutrals. The relation is indexed by the weaker context, since an
    infinitary argument's hypothesis is Kripke; at the identity
    weakening and the family's own indices it is the relation of the
    family's case.

    Source: Written here, following LibLogRel's IdPropEq and IdRedTmEq
    (LibLogRel/LogRelIdProp.v), PiRedTmEq (LibLogRel/LogRelPiProp.v)
    and SigRedTmEq (LibLogRel/LogRelSigProp.v),
    all adapted from LogRel-Coq at commit 9ca549d, for the form of a
    term relation over relations given as arguments, and the relations
    IndRel and RecRel of the scratch Model.v of the experiment
    "Inductive families on a small system"
    (docs/experiments/inductive-families.md, its batch 3) for what a
    constructor's case relates, made Kripke and typed
    (docs/plans/d5-families.md, part (i4c)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening WellWeakeningLemmas.
From Loquat.MLTTTarget.Families Require Import Schema Congruence LogRelTele LogRelInd.

Section IndTm.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {Ind : HasInd term} {Con : HasCon term}
  {App : HasApp term}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!RedType term ta}
  `{!ConvType term ta} `{!Typing term ta} `{!ConvNeuConv term ta}
  `{!ConvTerm term ta} `{!RedTerm term ta}
  {Γ : list term}.

Section Rel.

(** The family [d], declared by [D], at the parameters [psL] of [Γ],
    and the relations of its case. *)
Variables (d : nat) (D : decl term) (psL : list term)
  (RI : TeleRel Γ) (RA : nat -> TeleRel Γ) (RD : nat -> nat -> TeleRel Γ).

(** The family in [Δ], at the parameters weakened by [ρ] and the
    indices [is]. *)
Definition tyAt {Δ} (ρ : Δ ≤ Γ) (is : list term) : term :=
  Ind (d) (map (ren1 ρ) psL) is.

(** [IndRedTmEq Δ ρ is t u]: [t] and [u] are related in [Δ] at the
    family weakened by [ρ], at the indices [is]; [IndPropEq], their
    normal forms are. *)
Inductive IndRedTmEq : forall Δ, Δ ≤ Γ -> list term -> term -> term -> Prop :=
| Build_IndRedTmEq Δ (ρ : Δ ≤ Γ) is t u (nfL nfR : term)
    (redL : [Δ |- t :⤳*: nfL : tyAt ρ is])
    (redR : [Δ |- u :⤳*: nfR : tyAt ρ is])
    (eq : [Δ |- nfL ≅ nfR : tyAt ρ is])
    (prop : IndPropEq Δ ρ is nfL nfR) : IndRedTmEq Δ ρ is t u

with IndPropEq : forall Δ, Δ ≤ Γ -> list term -> term -> term -> Prop :=
| conReq Δ (ρ : Δ ≤ Γ) is k c ps ps' xs xs' ys ys'
    (hc : nth_error (d_ctors D) k = Some c)
    (parConvL : tele_conv Δ nil ps (map (ren1 ρ) psL)
      (d_pars D))
    (parConvR : tele_conv Δ nil ps' (map (ren1 ρ) psL)
      (d_pars D))
    (argRel : PreRel (RA k) ρ xs xs')
    (argRelWk : forall Δ' (ρ' : Δ' ≤ Δ), [ |- Δ' ] ->
      PreRel (RA k) (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs'))
    (argLen : length xs = length (c_args c))
    (retRelL : PreRel RI ρ is
      (map (subst1 (inst_at ρ psL xs)) (c_ret c)))
    (retRelR : PreRel RI ρ is
      (map (subst1 (inst_at ρ psL xs')) (c_ret c)))
    (recLenL : length ys = length (c_recs c))
    (recLenR : length ys' = length (c_recs c))
    (finRel : forall r ix, nth_error (c_recs c) r = Some (None, ix) ->
      IndRedTmEq Δ ρ (map (subst1 (inst_at ρ psL xs)) ix)
        (nth r ys fam_dflt) (nth r ys' fam_dflt))
    (infRel : forall r T ix, nth_error (c_recs c) r = Some (Some T, ix) ->
      forall Δ' (ρ' : Δ' ≤ Δ) a a', [ |- Δ' ] ->
      RD k r Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs') a a' ->
      IndRedTmEq Δ' (ρ' ∘w ρ)
        (map (subst1 (inst_at (ρ' ∘w ρ) psL (map (ren1 ρ') xs ++ a :: nil))) ix)
        (App (ren1 ρ' (nth r ys fam_dflt)) a) (App (ren1 ρ' (nth r ys' fam_dflt)) a')) :
    IndPropEq Δ ρ is (Con (d) k ps (xs ++ ys))
      (Con (d) k ps' (xs' ++ ys'))
| neReq Δ (ρ : Δ ≤ Γ) is n n' :
    [Δ |- n : tyAt ρ is] ->
    [Δ |- n' : tyAt ρ is] ->
    [Δ |- n ~ n' : tyAt ρ is] ->
    IndPropEq Δ ρ is n n'.

Scheme IndRedTmEq_mut_ind := Induction for IndRedTmEq Sort Prop with
    IndPropEq_mut_ind := Induction for IndPropEq Sort Prop.

Combined Scheme IndRedTmEq_IndPropEq_ind from IndRedTmEq_mut_ind, IndPropEq_mut_ind.

End Rel.

Section Top.

Context {Σ : fsig term} {A B : term} (IA : IndRedTy Σ Γ A B)
  (RI : TeleRel Γ) (RA : nat -> TeleRel Γ) (RD : nat -> nat -> TeleRel Γ).

(** The relation of the family's case: at the identity weakening and
    the family's own indices. *)
Definition IndRedTmEqTop (t u : term) : Prop :=
  IndRedTmEq (IndRedTy_dec IA) (IndRedTy_decl IA) (IndRedTy_parsL IA) RI RA RD
    Γ wk_id (IndRedTy_idxL IA) t u.

(** There, the type is the family's former the left type reduces to. *)
Lemma tyAt_id :
  tyAt (IndRedTy_dec IA) (IndRedTy_parsL IA) wk_id (IndRedTy_idxL IA) = IndRedTy_outTy IA.
Proof.
  unfold tyAt, IndRedTy_outTy; f_equal.
  induction (IndRedTy_parsL IA) as [|p ps IH]; cbn; [reflexivity|].
  now rewrite wk_id_ren_on, IH.
Qed.

(** Two convertible neutrals of the family's former are related at the
    family's case. *)
Example IndRedTmEqTop_ne t u n n' :
  [Γ |- t :⤳*: n : IndRedTy_outTy IA] -> [Γ |- u :⤳*: n' : IndRedTy_outTy IA] ->
  [Γ |- n ≅ n' : IndRedTy_outTy IA] ->
  [Γ |- n : IndRedTy_outTy IA] -> [Γ |- n' : IndRedTy_outTy IA] ->
  [Γ |- n ~ n' : IndRedTy_outTy IA] ->
  IndRedTmEqTop t u.
Proof.
  rewrite <- tyAt_id; intros rt ru e tn tn' c.
  econstructor; [exact rt|exact ru|exact e|].
  apply neReq; assumption.
Qed.

End Top.

End IndTm.
