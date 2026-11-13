(** C3's row of the formation and equality of Π and Σ types: the row
    of `RowOpenInstances.v`, with C3's statement of the fundamental
    lemma for types, its computations through Σ types, and the laws,
    rules and lemmas that `LibCubical/OpenTypeEqRow.v`'s
    [OpenTypeEqJudgments] takes, each bound to C3's own.
    `RowOpenIntro.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require OpenConversion OpenInstances OpenSubst OpenTypes
  Presupposition RowOpenInstances TypingInversion.
From Loquat.LibCubical Require OpenTypeEqRow.

Module R <: Loquat.LibCubical.OpenTypeEqRow.OpenTypeEqJudgments.
  Include Loquat.CartesianCircle.RowOpenInstances.R.
  Definition ofund_ty := Loquat.CartesianCircle.OpenInstances.ofund_ty.
  Definition ty_dsubst_sigma sigma A B := eq_refl (ty_dsubst sigma (TSigma A B)).
  Definition ty_subst_sigma tau A B := eq_refl (ty_subst tau (TSigma A B)).
  Definition ofund_ty_def phi Gamma A := eq_refl (ofund_ty phi Gamma A).
  Definition ocompty_pi := Loquat.CartesianCircle.OpenTypes.ocompty_pi.
  Definition ocompty_sigma := Loquat.CartesianCircle.OpenTypes.ocompty_sigma.
  Definition ocomp_conv := Loquat.CartesianCircle.OpenConversion.ocomp_conv.
  Definition osub_tail := Loquat.CartesianCircle.OpenInstances.osub_tail.
  Definition ty_eq_os := Loquat.CartesianCircle.OpenSubst.ty_eq_os.
  Definition ty_eq_wf_ty := Loquat.CartesianCircle.Presupposition.ty_eq_wf_ty.
  Definition wf_ty_binder := Loquat.CartesianCircle.TypingInversion.wf_ty_binder.
  Definition ocompfam_here := Loquat.CartesianCircle.OpenInstances.ocompfam_here.
  Definition ocompfam_inst := Loquat.CartesianCircle.OpenInstances.ocompfam_inst.
End R.
