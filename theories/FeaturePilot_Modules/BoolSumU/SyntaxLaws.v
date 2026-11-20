(** Laws of the substitution of dimension terms and of the renaming of
    term variables of the feature pilot's product of booleans and binary
    sums with their codes: extensionality, identity and composition of
    each, and how they commute. Each is proved by the product's induction, every
    case taken from the laws of the former it belongs to.

    Source: Written here, following C5's [SyntaxLaws.v]
    (CartesianTarget), whose laws these are at this product's formers,
    and Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.3
    (dimension substitution and its composition law, p. 436). Part (p4)
    of the reuse plan, version (ii): one module type per former.

    System: FeaturePilot_Modules. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.Features Require Import Kan Bool Sum Univ BoolCode SumCode.
From Loquat.FeaturePilot_Modules Require Import Intervals BoolSumU.Syntax.

Module BoolSumU.
Import C1aConj Syntax.BoolSumU.

(** * The laws' predicates and each former's cases *)

Module Import Preds := BasePreds C1aConj BaseRow.
Module BaseL := BaseLaws C1aConj BaseRow Preds.
Module KanL := KanLaws C1aConj BaseRow KanRow Preds.
Module BoolL := BoolLaws C1aConj BaseRow BoolRow Preds.
Module SumL := SumLaws C1aConj BaseRow SumRow Preds.
Module UnivL := UnivLaws C1aConj BaseRow UnivRow Preds.
Module BoolCodeL := BoolCodeLaws C1aConj BaseRow BoolCodeRow Preds.
Module SumCodeL := SumCodeLaws C1aConj BaseRow SumCodeRow Preds.

Scheme ty_mut := Induction for ty Sort Prop
  with tm_mut := Induction for tm Sort Prop.
Combined Scheme ty_tm_mut from ty_mut, tm_mut.

(** * Substitution of dimension terms *)

Lemma dsubst_ext_all :
  (forall A, dsubst_ext_ty A) /\ (forall t, dsubst_ext_tm t).
Proof. apply ty_tm_mut; eauto with feature_cases. Qed.

Definition ty_dsubst_ext A := proj1 dsubst_ext_all A.
Definition tm_dsubst_ext t := proj2 dsubst_ext_all t.

Lemma dsubst_id_all : (forall A, dsubst_id_ty A) /\ (forall t, dsubst_id_tm t).
Proof.
  apply ty_tm_mut; eauto using ty_dsubst_ext, tm_dsubst_ext with feature_cases.
Qed.

Definition ty_dsubst_id A := proj1 dsubst_id_all A.
Definition tm_dsubst_id t := proj2 dsubst_id_all t.

Lemma dsubst_comp_all :
  (forall A, dsubst_comp_ty A) /\ (forall t, dsubst_comp_tm t).
Proof.
  apply ty_tm_mut; eauto using ty_dsubst_ext, tm_dsubst_ext with feature_cases.
Qed.

Definition ty_dsubst_comp A := proj1 dsubst_comp_all A.
Definition tm_dsubst_comp t := proj2 dsubst_comp_all t.

(** * Renaming of term variables *)

Lemma ren_ext_all : (forall A, ren_ext_ty A) /\ (forall t, ren_ext_tm t).
Proof. apply ty_tm_mut; eauto with feature_cases. Qed.

Definition ty_ren_ext A := proj1 ren_ext_all A.
Definition tm_ren_ext t := proj2 ren_ext_all t.

Lemma ren_comp_all : (forall A, ren_comp_ty A) /\ (forall t, ren_comp_tm t).
Proof.
  apply ty_tm_mut; eauto using ty_ren_ext, tm_ren_ext with feature_cases.
Qed.

Definition ty_ren_comp A := proj1 ren_comp_all A.
Definition tm_ren_comp t := proj2 ren_comp_all t.

(** Renaming commutes with the substitution of dimension terms. *)
Lemma dsubst_ren_all :
  (forall A, dsubst_ren_ty A) /\ (forall t, dsubst_ren_tm t).
Proof. apply ty_tm_mut; eauto with feature_cases. Qed.

Definition ty_dsubst_ren A := proj1 dsubst_ren_all A.
Definition tm_dsubst_ren t := proj2 dsubst_ren_all t.

(** The laws rewrite as equations. *)
Example dsubst_id_rewrites A : ty_dsubst dvar (TSum A A) = TSum A A.
Proof. rewrite ty_dsubst_id; reflexivity. Qed.

End BoolSumU.
