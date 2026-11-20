(** Stability of the judgments of the feature pilot's product of
    booleans and Π with their codes in the universes under a change of
    the context of cofibrations and under the substitution of dimension
    terms: the instance of the laws that the latter's cases read, and by
    induction over the judgments, each rule's case taken from its
    former's section of each stability. Its two instances that the renaming
    takes as hypotheses, a context well formed under one more
    cofibration and past a dimension binder, and with them the
    renaming's example without those hypotheses.

    Source: Written here, following C5's [CofStability.v] and
    [DimStability.v] (CartesianTarget), their [judg_cof_le] and
    [judg_dsubst] at these formers and the latter's [wf_ctx_dshift];
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.3 (p. 436) and
    §2.4 (p. 439). Part (p4) of the reuse plan, version (i): one class
    per former.

    System: FeaturePilot_Classes. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.FeatureClasses Require Import RenamingBase CofStability DimStability.
From Loquat.FeaturePilot_Classes Require Import Intervals IntervalLaws BoolPiU.Syntax
  BoolPiU.SyntaxLaws BoolPiU.SubstLaws BoolPiU.Typing BoolPiU.Renaming.
Import ListNotations.

Module BoolPiU.
Import C1aConj C1aConjLaws Syntax.BoolPiU SyntaxLaws.BoolPiU SubstLaws.BoolPiU Typing.BoolPiU
  Renaming.BoolPiU ClassCof ClassDim.

(** * Stability under cofibrations

    The cases take the instances of the laws and of the formers' rules,
    which no goal names, so [eauto] finds them among the instances. *)

Theorem judg_cof_le :
  (forall phi Gamma, J.wf_ctx phi Gamma -> cle_wf_ctx phi Gamma) /\
  (forall phi Gamma A, J.wf_ty phi Gamma A -> cle_wf_ty phi Gamma A) /\
  (forall phi Gamma t A, J.has_ty phi Gamma t A -> cle_has_ty phi Gamma t A) /\
  (forall phi Gamma A B, J.ty_eq phi Gamma A B -> cle_ty_eq phi Gamma A B) /\
  (forall phi Gamma t u A, J.tm_eq phi Gamma t u A -> cle_tm_eq phi Gamma t u A).
Proof. apply judg_mut; intros; eauto 2 with cle_cases typeclass_instances. Qed.

Corollary wf_ctx_cof_cons : ClassRen.cof_stable.
Proof. intros phi a Delta H; exact (proj1 judg_cof_le _ _ H _ (cof_le_tl phi a)). Qed.

(** * Stability under dimension substitutions *)

#[export] Instance dimLaws : DimLaws dim cof S.ty S.tm := {|
  law_ty_dsubst_ext := ty_dsubst_ext; law_tm_dsubst_ext := tm_dsubst_ext;
  law_ty_dsubst_comp := ty_dsubst_comp; law_tm_dsubst_comp := tm_dsubst_comp;
  law_ty_dsubst_ren := ty_dsubst_ren; law_tm_dsubst_ren := tm_dsubst_ren;
  law_ty_subst_ext := ty_subst_ext; law_tm_subst_ext := tm_subst_ext;
  law_ty_dsubst_subst := ty_dsubst_subst; law_tm_dsubst_subst := tm_dsubst_subst |}.

Theorem judg_dsubst :
  (forall phi Gamma, J.wf_ctx phi Gamma -> ds_wf_ctx phi Gamma) /\
  (forall phi Gamma A, J.wf_ty phi Gamma A -> ds_wf_ty phi Gamma A) /\
  (forall phi Gamma t A, J.has_ty phi Gamma t A -> ds_has_ty phi Gamma t A) /\
  (forall phi Gamma A B, J.ty_eq phi Gamma A B -> ds_ty_eq phi Gamma A B) /\
  (forall phi Gamma t u A, J.tm_eq phi Gamma t u A -> ds_tm_eq phi Gamma t u A).
Proof. apply judg_mut; intros; eauto 2 with ds_cases typeclass_instances. Qed.

Corollary wf_ctx_dshift : ClassRen.dshift_stable.
Proof. intros phi Delta H; exact (proj1 judg_dsubst _ _ H dshift). Qed.

(** The renaming's example, without its hypotheses. *)
Example lam_id_weakened_unconditional :
  J.has_ty [] [TU 0] (lam (var 0)) (TPi (TU 0) (TU 0)).
Proof. exact (lam_id_weakened wf_ctx_cof_cons wf_ctx_dshift). Qed.

End BoolPiU.
