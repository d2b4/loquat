(** C3's row of the term clause of the fundamental lemma of open terms
    for the formation of booleans and path types, variables, booleans,
    conversion and systems: the row of `RowOpenTypeEqGlue.v`, with
    C3's booleans and [if], the computations of substitution through
    them and through systems, and the laws, rules and lemmas that
    `LibCubical/OpenTermsRow.v`'s [OpenTermsJudgments] takes, each
    bound to C3's own; the computability of open terms, C1a's
    consistency and disjunction property, and the fields of
    `RowOpenIntro.v` the functor also takes move here from
    `RowOpenIntro.v`, `RowOpenKanPath.v`, `RowOpenKanPi.v` and
    `RowOpenTermsGlue.v`, which take them from it. `RowOpenIntro.v`
    extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Decision Semantics.
From Loquat.CartesianCircle Require ContextLaws NormalForms OpenComputability
  OpenConversion OpenIf OpenInstances OpenSubst OpenTypeEqGlue Presupposition
  RowOpenTypeEqGlue Shapes SubstLaws Syntax Typing.
From Loquat.LibCubical Require OpenTermsRow.

Module R <: Loquat.LibCubical.OpenTermsRow.OpenTermsJudgments.
  Include Loquat.CartesianCircle.RowOpenTypeEqGlue.R.
  Definition tif := Loquat.CartesianCircle.Syntax.tif.
  Definition nf_bool := Loquat.CartesianCircle.NormalForms.nf_tm Loquat.CartesianCircle.Shapes.SBool.
  Definition tm_dsubst_split sigma a t b u := eq_refl (tm_dsubst sigma (tsplit a t b u)).
  Definition tm_subst_split tau a t b u := eq_refl (tm_subst tau (tsplit a t b u)).
  Definition ty_dsubst_bool sigma := eq_refl (ty_dsubst sigma TBool).
  Definition ty_subst_bool tau := eq_refl (ty_subst tau TBool).
  Definition tm_dsubst_true sigma := eq_refl (tm_dsubst sigma ttrue).
  Definition tm_subst_true tau := eq_refl (tm_subst tau ttrue).
  Definition tm_dsubst_false sigma := eq_refl (tm_dsubst sigma tfalse).
  Definition tm_subst_false tau := eq_refl (tm_subst tau tfalse).
  Definition tm_dsubst_if sigma C u v1 v2 := eq_refl (tm_dsubst sigma (tif C u v1 v2)).
  Definition tm_subst_if tau C u v1 v2 := eq_refl (tm_subst tau (tif C u v1 v2)).
  Definition in_ctx_dsubst := Loquat.CartesianCircle.ContextLaws.in_ctx_dsubst.
  Definition ty_subst_subst1 := Loquat.CartesianCircle.SubstLaws.ty_subst_subst1.
  Definition tm_eq_os := Loquat.CartesianCircle.OpenSubst.tm_eq_os.
  Definition has_ty_os := Loquat.CartesianCircle.OpenSubst.has_ty_os.
  Definition osub_up := Loquat.CartesianCircle.OpenSubst.osub_up.
  Definition nf_true := Loquat.CartesianCircle.NormalForms.nf_true.
  Definition nf_false := Loquat.CartesianCircle.NormalForms.nf_false.
  Definition T_true := Loquat.CartesianCircle.Typing.T_true.
  Definition T_false := Loquat.CartesianCircle.Typing.T_false.
  Definition ocompty_bool_wf := Loquat.CartesianCircle.OpenInstances.ocompty_bool_wf.
  Definition ocomp_bool := Loquat.CartesianCircle.OpenComputability.ocomp_bool.
  Definition ocomp_if := Loquat.CartesianCircle.OpenIf.ocomp_if.
  Definition ofund_tm := Loquat.CartesianCircle.OpenTypeEqGlue.ofund_tm.
  Definition ofund_tm_def phi Gamma t A := eq_refl (ofund_tm phi Gamma t A).
  Definition csubst_cbot sigma := eq_refl (csubst sigma cbot).
  Definition consistent := Loquat.CartesianInterval.Semantics.consistent.
  Definition entails_nil_or := Loquat.CartesianInterval.Decision.entails_nil_or.
  Definition tm_eq_has_ty := Loquat.CartesianCircle.Presupposition.tm_eq_has_ty.
  Definition ocomp_tm_eq := Loquat.CartesianCircle.OpenConversion.ocomp_tm_eq.
  Definition ty_dsubst_subst1 := Loquat.CartesianCircle.SubstLaws.ty_dsubst_subst1.
End R.
