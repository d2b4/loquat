(** Weakenings of D5-Ind: the order-preserving renamings, well-formed
    between two contexts, with identity, lifting and composition, are
    generic over the terms and come from LibLogRel.Syntax.WellWeakening,
    which this file re-exports. Here the terms are shown to satisfy the
    renaming laws they assume, the weakening by one variable is named
    for these terms, renamings by weakenings are folded back, the normal
    forms are stable under weakenings, and [bsimpl] is [asimpl]
    extended to weakenings. What stays names this system's terms and
    the renaming and its laws that Autosubst generated for them.

    Source: Adapted from D5's files MLTTTarget/Syntax/Weakening.v and
    MLTTTarget/Syntax/WeakeningSimpl.v, themselves adapted from
    LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet,
    Martin-Löf à la Coq, CPP 2024), file theories/Syntax/Weakening.v at
    commit 9ca549d, as D5's files' headers and ledger rows record; in
    one file, as either alone would be identical to D5's. [bsimpl]
    rewrites with LibLogRel/Syntax/AsimplLaws.v's [asimpl_with], as
    this system's [asimpl] does, which also fuses the [List.map]s of
    the family's forms, with D5's rewrites and unfoldings of
    weakenings.

    System: MLTTTarget_Ind. Layer: syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.MLTTTarget_Ind.AutoSubst Require Import Extra.
From Loquat.MLTTTarget_Ind.Syntax Require Import NormalForms NormalFormsCanonical.
From Loquat.LibLogRel.Syntax Require Export RawWeakening RenamingSections
  RenamingLaws WellWeakening.

(** The well-formed weakenings are generic over the terms
    (LibLogRel.Syntax.WellWeakening); these terms satisfy the renaming
    laws they assume. *)

#[global] Instance RenamingLaws_term : RenamingLaws term :=
  {| ren_ext := extRen_term ; ren_id := rinstId'_term ;
     ren_comp := renRen_term |}.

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

Section RenWlWhnf.

  Context {Γ Δ} (ρ : Δ ≤ Γ).

  Lemma whne_ren_wl t : whne t -> whne (t⟨ρ⟩).
  Proof.
    apply whne_ren.
  Qed.

  Lemma whnf_ren_wl t : whnf t -> whnf (t⟨ρ⟩).
  Proof.
    apply whnf_ren.
  Qed.

  Lemma isType_ren_wl A : isType A -> isType (A⟨ρ⟩).
  Proof.
    apply isType_ren.
  Qed.

  Lemma isPosType_ren_wl A : isPosType A -> isPosType (A⟨ρ⟩).
  Proof.
    apply isPosType_ren.
  Qed.

  Lemma isFun_ren_wl f : isFun f -> isFun (f⟨ρ⟩).
  Proof.
    apply isFun_ren.
  Qed.

  Lemma isCanonical_ren_wl t : isCanonical t <~> isCanonical (t⟨ρ⟩).
  Proof.
    symmetry.
    apply isCanonical_ren.
  Qed.

End RenWlWhnf.

#[global] Hint Resolve whne_ren_wl whnf_ren_wl isType_ren_wl isPosType_ren_wl isFun_ren_wl isCanonical_ren_wl : gen_typing.

(** ** Adaptation of AutoSubst's asimpl to well typed weakenings *)

Ltac bsimpl' := asimpl_with AsimplLaws_term
  ltac:(first
    [ progress setoid_rewrite wk_to_ren_id
    | progress setoid_rewrite wk_compose_compose
    | progress setoid_rewrite id_ren
    | progress setoid_rewrite wk1_ren
    | progress setoid_rewrite scons_eta'
    | progress unfold
        up_term_term, upRen_term_term, up_ren, wk_well_wk_compose,
        wk_id, wk_step, wk_up, wk_empty ])
  ltac:(cbn [subst_term ren_term wk wk_to_ren]).

Ltac bsimpl := check_no_evars;
                repeat
                 unfold VarInstance_term, Var, ids, Ren_term, Ren1, ren1,
                  Up_term_term, Up_term, up_term, Subst_term, Subst1, subst1,
                  Ren1_subst, Ren1_wk, Ren1_well_wk
                  in *; bsimpl'; minimize.
