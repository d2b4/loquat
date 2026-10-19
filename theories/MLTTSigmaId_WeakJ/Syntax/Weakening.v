(** Weakenings of D2-W: the order-preserving renamings, well-formed
    between two contexts, with identity, lifting and composition, are
    generic over the terms and come from LibLogRel.Syntax.WellWeakening,
    which this file re-exports. Here the terms are shown to satisfy the
    renaming laws they assume and the substitution laws of
    LibLogRel.Syntax.SubstitutionLaws, the weakening by one variable
    is named for these terms, and renamings by weakenings are folded back.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/Weakening.v at commit 9ca549d: fold_wk_ren to
    wk_up_ren. The rest of that file is in
    MLTTSigmaId_WeakJ.Syntax.WeakeningSimpl and
    MLTTSigmaId_WeakJ.Syntax.WeakeningLemmas.

    System: MLTTSigmaId_WeakJ. Layer: syntax.
    Dependencies: LibLogRel.Syntax.RawWeakening,
    LibLogRel.Syntax.RenamingSections, LibLogRel.Syntax.RenamingLaws,
    LibLogRel.Syntax.WellWeakening, LibLogRel.Syntax.SubstitutionLaws,
    LibLogRel.Utils, LibLogRel.Tactics,
    MLTTSigmaId_WeakJ.Notations, MLTTSigmaId_WeakJ.AutoSubst.Extra,
    LibLogRel.Syntax.BasicAst, MLTTSigmaId_WeakJ.Syntax.Context,
    MLTTSigmaId_WeakJ.Syntax.NormalForms,
    MLTTSigmaId_WeakJ.Syntax.NormalFormsCanonical,
    MLTTSigmaId_WeakJ.Syntax.NormalFormsRen, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import Lia ssrbool.
From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.MLTTSigmaId_WeakJ Require Import Notations.
From Loquat.MLTTSigmaId_WeakJ.AutoSubst Require Import Extra.
From Loquat.LibLogRel.Syntax Require Import BasicAst.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import Context NormalForms
  NormalFormsCanonical NormalFormsRen.
From Loquat.LibLogRel.Syntax Require Export RawWeakening RenamingSections
  RenamingLaws WellWeakening.
From Loquat.LibLogRel.Syntax Require Import SubstitutionLaws.

(** The well-formed weakenings are generic over the terms
    (LibLogRel.Syntax.WellWeakening); these terms satisfy the renaming
    laws they assume. *)

#[global] Instance RenamingLaws_term : RenamingLaws term :=
  {| ren_ext := extRen_term ; ren_id := rinstId'_term ;
     ren_comp := renRen_term |}.

(** These terms also satisfy the substitution laws that
    LibLogRel.Syntax.WeakeningSubstLemmas assumes. *)

#[global] Instance SubstitutionLaws_term : SubstitutionLaws term :=
  {| subst_ext := ext_term ; subst_var := varL'_term ;
     subst_ids := instId'_term ; ren_as_subst := rinstInst'_term ;
     subst_comp := substSubst_term |}.

(** The weakening by one variable, with these terms filled in, so that
    [@wk1 Γ A] names it as before. *)
Notation wk1 :=
  (@Loquat.LibLogRel.Syntax.WellWeakening.wk1 term Ren_term RenamingLaws_term).

Ltac fold_wk_ren :=
  change (@ren1 _ _ _ Ren_term (wk_to_ren (@wk _ _ _ _ ?ρ)))
    with (@ren1 _ _ _ (@Ren1_well_wk _ _ _ _ _ _ _) ρ);
  change (@ren1 _ _ _ (@Ren1_wk _ _ _) (@wk _ _ _ _ ?ρ))
    with (@ren1 _ _ _ (@Ren1_well_wk _ _ _ _ _ _ _) ρ).

Ltac change_well_wk :=
    change ren_term with (@ren1 _ _ _ Ren1_well_wk) in *.

Ltac refold_step ::= first
  [ progress change_well_wk | progress fold_wk_ren
  | progress change_autosubst | progress fold_autosubst ].

Lemma wk_up_ren {Γ Δ A} (ρ : Δ ≤ Γ) :
  wk_up A ρ =1 upRen_term_term ρ.
Proof.
  intros; cbn; now asimpl.
Qed.
