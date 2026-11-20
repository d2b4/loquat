(** Stability of the judgments of the feature pilot's product of
    booleans and Π with their codes in the universes under the renaming
    of term variables, given the two facts of well-formed contexts that
    Kan composition's cases take: by induction over the judgments, each
    rule's case taken from its former's section of renaming; and
    weakening by a term variable.

    Source: Written here, following C5's [Renaming.v] (CartesianTarget),
    its [judg_ren] and [has_ty_weaken] at these formers. Part (p4) of the
    reuse plan, version (i): one class per former.

    System: FeaturePilot_Classes. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.FeatureClasses Require Import Renaming.
From Loquat.FeaturePilot_Classes Require Import Intervals BoolPiU.Syntax BoolPiU.SyntaxLaws
  BoolPiU.SubstLaws BoolPiU.Typing.

Import ListNotations.

Module BoolPiU.
Import C1aConj Syntax.BoolPiU SyntaxLaws.BoolPiU SubstLaws.BoolPiU Typing.BoolPiU ClassRen.

(** * The laws' instance *)

#[export] Instance renLaws : RenLaws dim cof S.ty S.tm := {|
  law_ty_ren_ext := ty_ren_ext; law_tm_ren_ext := tm_ren_ext;
  law_ty_ren_comp := ty_ren_comp; law_tm_ren_comp := tm_ren_comp;
  law_ty_dsubst_ren := ty_dsubst_ren; law_tm_dsubst_ren := tm_dsubst_ren;
  law_ty_subst_ext := ty_subst_ext; law_tm_subst_ext := tm_subst_ext;
  law_ty_subst_ren := ty_subst_ren; law_tm_subst_ren := tm_subst_ren;
  law_ty_ren_subst := ty_ren_subst; law_tm_ren_subst := tm_ren_subst |}.

(** * Stability under renaming *)

Scheme wf_ctx_mut := Induction for J.wf_ctx Sort Prop
  with wf_ty_mut := Induction for J.wf_ty Sort Prop
  with has_ty_mut := Induction for J.has_ty Sort Prop
  with ty_eq_mut := Induction for J.ty_eq Sort Prop
  with tm_eq_mut := Induction for J.tm_eq Sort Prop.
Combined Scheme judg_mut from wf_ctx_mut, wf_ty_mut, has_ty_mut, ty_eq_mut, tm_eq_mut.

Section Renaming.
Hypotheses (Hcof : cof_stable) (Hdsh : dshift_stable).

(** The cases take the laws' instance, which no goal names, so
    [eauto] finds it among the instances. *)
Theorem judg_ren :
  (forall phi Gamma, J.wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, J.wf_ty phi Gamma A -> ren_wf_ty phi Gamma A) /\
  (forall phi Gamma t A, J.has_ty phi Gamma t A -> ren_has_ty phi Gamma t A) /\
  (forall phi Gamma A B, J.ty_eq phi Gamma A B -> ren_ty_eq phi Gamma A B) /\
  (forall phi Gamma t u A, J.tm_eq phi Gamma t u A -> ren_tm_eq phi Gamma t u A).
Proof. apply judg_mut; intros; eauto 2 with ren_cases typeclass_instances. Qed.

Corollary has_ty_weaken phi Gamma t A B :
  J.has_ty phi Gamma t A -> J.wf_ctx phi (B :: Gamma) ->
  J.has_ty phi (B :: Gamma) (tm_ren S t) (ty_ren S A).
Proof. intros H HB; exact (proj1 (proj2 (proj2 judg_ren)) _ _ _ _ H _ _ (ren_ok_shift _ _) HB). Qed.
End Renaming.

(** The identity of the universe's elements, weakened by a variable of
    the universe. *)
Example lam_id_weakened : cof_stable -> dshift_stable ->
  J.has_ty [] [TU 0] (lam (var 0)) (TPi (TU 0) (TU 0)).
Proof.
  intros Hcof Hdsh; apply (has_ty_weaken Hcof Hdsh _ [] _ _ (TU 0) lam_id).
  repeat first [apply J.C_cons | apply J.C_nil | apply J.W_U].
Qed.

End BoolPiU.
