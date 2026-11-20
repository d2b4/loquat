(** Laws of the substitution of terms of the feature pilot's product of
    booleans and binary sums with their codes: extensionality, how it
    commutes with renaming and with the substitution of dimension terms,
    identity and composition.
    Each is proved by the product's induction, every case taken from the
    laws of the former it belongs to, given the laws proved before it.

    Source: Written here, following C5's [SubstLaws.v]
    (CartesianTarget), whose six laws these are at this product's
    formers; the consequences C5 takes from LibCubical's [TermSubst.v]
    are left out. Part (p4) of the reuse plan, version (ii): one module
    type per former.

    System: FeaturePilot_Modules. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.Features Require Import Kan Bool Sum Univ BoolCode SumCode.
From Loquat.FeaturePilot_Modules Require Import Intervals BoolSumU.Syntax BoolSumU.SyntaxLaws.

Module BoolSumU.
Import C1aConj Syntax.BoolSumU SyntaxLaws.BoolSumU.
Import SyntaxLaws.BoolSumU.Preds.

(** * Each former's cases *)

Module KanS := KanSubstLaws C1aConj BaseRow KanRow Preds.
Module BoolS := BoolSubstLaws C1aConj BaseRow BoolRow Preds.
Module SumS := SumSubstLaws C1aConj BaseRow SumRow Preds.
Module UnivS := UnivSubstLaws C1aConj BaseRow UnivRow Preds.
Module BoolCodeS := BoolCodeSubstLaws C1aConj BaseRow BoolCodeRow Preds.
Module SumCodeS := SumCodeSubstLaws C1aConj BaseRow SumCodeRow Preds.

(** * The laws *)

Lemma subst_ext_all : (forall A, subst_ext_ty A) /\ (forall t, subst_ext_tm t).
Proof. apply ty_tm_mut; eauto with feature_cases. Qed.

Definition ty_subst_ext A := proj1 subst_ext_all A.
Definition tm_subst_ext t := proj2 subst_ext_all t.

Lemma subst_ren_all : (forall A, subst_ren_ty A) /\ (forall t, subst_ren_tm t).
Proof.
  apply ty_tm_mut; eauto using ty_subst_ext, tm_subst_ext with feature_cases.
Qed.

Definition ty_subst_ren A := proj1 subst_ren_all A.
Definition tm_subst_ren t := proj2 subst_ren_all t.

Lemma ren_subst_all : (forall A, ren_subst_ty A) /\ (forall t, ren_subst_tm t).
Proof.
  apply ty_tm_mut; eauto using ty_subst_ext, tm_subst_ext, tm_ren_ext, tm_ren_comp,
    tm_dsubst_ren with feature_cases.
Qed.

Definition ty_ren_subst A := proj1 ren_subst_all A.
Definition tm_ren_subst t := proj2 ren_subst_all t.

(** The substitution of dimension terms commutes with that of terms. *)
Lemma dsubst_subst_all :
  (forall A, dsubst_subst_ty A) /\ (forall t, dsubst_subst_tm t).
Proof.
  apply ty_tm_mut; eauto using ty_subst_ext, tm_subst_ext, tm_dsubst_ext,
    tm_dsubst_comp, tm_dsubst_ren with feature_cases.
Qed.

Definition ty_dsubst_subst A := proj1 dsubst_subst_all A.
Definition tm_dsubst_subst t := proj2 dsubst_subst_all t.

Lemma subst_id_all : (forall A, subst_id_ty A) /\ (forall t, subst_id_tm t).
Proof.
  apply ty_tm_mut; eauto using ty_subst_ext, tm_subst_ext with feature_cases.
Qed.

Definition ty_subst_id A := proj1 subst_id_all A.
Definition tm_subst_id t := proj2 subst_id_all t.

Lemma subst_comp_all : (forall A, subst_comp_ty A) /\ (forall t, subst_comp_tm t).
Proof.
  apply ty_tm_mut; eauto using ty_subst_ext, tm_subst_ext, tm_subst_ren, tm_ren_subst,
    tm_dsubst_subst with feature_cases.
Qed.

Definition ty_subst_comp A := proj1 subst_comp_all A.
Definition tm_subst_comp t := proj2 subst_comp_all t.

(** The laws rewrite as equations. *)
Example subst_id_rewrites A : ty_subst var (TSum A A) = TSum A A.
Proof. rewrite ty_subst_id; reflexivity. Qed.

End BoolSumU.
