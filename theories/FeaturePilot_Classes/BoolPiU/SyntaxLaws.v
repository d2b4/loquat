(** Laws of the substitution of dimension terms and of the renaming of
    term variables of the feature pilot's product of booleans and Π with
    their codes: extensionality, identity and composition of each, and
    how they commute. Each is proved by the product's induction, every
    case taken from the laws of the former it belongs to.

    Source: Written here, following C5's [SyntaxLaws.v]
    (CartesianTarget), whose laws these are at this product's formers,
    and Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.3
    (dimension substitution and its composition law, p. 436). Part (p4)
    of the reuse plan, version (i): one class per former.

    System: FeaturePilot_Classes. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.FeatureClasses Require Import Kan Bool Pi Univ BoolCode PiCode.
From Loquat.FeaturePilot_Classes Require Import Intervals BoolPiU.Syntax.

Module BoolPiU.
Import C1aConj Syntax.BoolPiU.

Scheme ty_mut := Induction for S.ty Sort Prop
  with tm_mut := Induction for S.tm Sort Prop.
Combined Scheme ty_tm_mut from ty_mut, tm_mut.

(** * Substitution of dimension terms *)

Lemma dsubst_ext_all :
  (forall A : S.ty, dsubst_ext_ty A) /\ (forall t : S.tm, dsubst_ext_tm t).
Proof. apply ty_tm_mut; eauto with feature_cases. Qed.

Definition ty_dsubst_ext A := proj1 dsubst_ext_all A.
Definition tm_dsubst_ext t := proj2 dsubst_ext_all t.

Lemma dsubst_id_all : (forall A : S.ty, dsubst_id_ty A) /\ (forall t : S.tm, dsubst_id_tm t).
Proof.
  apply ty_tm_mut; eauto using ty_dsubst_ext, tm_dsubst_ext with feature_cases.
Qed.

Definition ty_dsubst_id A := proj1 dsubst_id_all A.
Definition tm_dsubst_id t := proj2 dsubst_id_all t.

Lemma dsubst_comp_all :
  (forall A : S.ty, dsubst_comp_ty A) /\ (forall t : S.tm, dsubst_comp_tm t).
Proof.
  apply ty_tm_mut; eauto using ty_dsubst_ext, tm_dsubst_ext with feature_cases.
Qed.

Definition ty_dsubst_comp A := proj1 dsubst_comp_all A.
Definition tm_dsubst_comp t := proj2 dsubst_comp_all t.

(** * Renaming of term variables *)

Lemma ren_ext_all : (forall A : S.ty, ren_ext_ty A) /\ (forall t : S.tm, ren_ext_tm t).
Proof. apply ty_tm_mut; eauto with feature_cases. Qed.

Definition ty_ren_ext A := proj1 ren_ext_all A.
Definition tm_ren_ext t := proj2 ren_ext_all t.

Lemma ren_comp_all : (forall A : S.ty, ren_comp_ty A) /\ (forall t : S.tm, ren_comp_tm t).
Proof.
  apply ty_tm_mut; eauto using ty_ren_ext, tm_ren_ext with feature_cases.
Qed.

Definition ty_ren_comp A := proj1 ren_comp_all A.
Definition tm_ren_comp t := proj2 ren_comp_all t.

(** Renaming commutes with the substitution of dimension terms. *)
Lemma dsubst_ren_all :
  (forall A : S.ty, dsubst_ren_ty A) /\ (forall t : S.tm, dsubst_ren_tm t).
Proof. apply ty_tm_mut; eauto with feature_cases. Qed.

Definition ty_dsubst_ren A := proj1 dsubst_ren_all A.
Definition tm_dsubst_ren t := proj2 dsubst_ren_all t.

(** The laws rewrite as equations. *)
Example dsubst_id_rewrites A : ty_dsubst dvar (TPi A A) = TPi A A.
Proof. rewrite ty_dsubst_id; reflexivity. Qed.

End BoolPiU.
