(** C3's row of the formation and equality of path and Glue types:
    the row of `RowOpenTypeEq.v`, with C3's computations of
    substitution through path types, C1a's laws of instances, and the
    laws, rules and lemmas that `LibCubical/OpenTypeEqGlueRow.v`'s
    [OpenTypeEqGlueJudgments] takes, each bound to C3's own; the
    computability of path and Glue types and its substitution of
    dimensions, and the computations of substitution through Glue types
    and equivalences and C1a's extension of an instance, move here from
    `RowOpenIntro.v`, `RowOpenGlueRules.v` and `RowOpenTermsGlue.v`,
    which take them from it. `RowOpenIntro.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require InstanceLaws Instances SyntaxLaws.
From Loquat.CartesianCircle Require CofStability ComGlueLaws EquivTyping OpenInstances
  OpenStability OpenTypes RowOpenTypeEq Typing.
From Loquat.LibCubical Require OpenTypeEqGlueRow.

Module R <: Loquat.LibCubical.OpenTypeEqGlueRow.OpenTypeEqGlueJudgments.
  Include Loquat.CartesianCircle.RowOpenTypeEq.R.
  Definition ty_subst_path tau A a0 a1 := eq_refl (ty_subst tau (TPath A a0 a1)).
  Definition sat_unshift := Loquat.CartesianInterval.InstanceLaws.sat_unshift.
  Definition sat_seq := Loquat.CartesianInterval.InstanceLaws.sat_seq.
  Definition sat_hd : forall rho a phi, sat rho (a :: phi) -> entails nil (csubst rho a) :=
    fun _ _ _ Hs => Hs _ (or_introl eq_refl).
  Definition sat_tl := Loquat.CartesianInterval.InstanceLaws.sat_tl.
  Definition sat_entails := Loquat.CartesianInterval.Instances.sat_entails.
  Definition csubst_id := Loquat.CartesianInterval.SyntaxLaws.csubst_id.
  Definition ty_binder_inst := Loquat.CartesianCircle.OpenInstances.ty_binder_inst.
  Definition binder_inst := Loquat.CartesianCircle.OpenInstances.binder_inst.
  Definition TE_trans := Loquat.CartesianCircle.Typing.TE_trans.
  Definition wf_ty_cof_cons := Loquat.CartesianCircle.CofStability.wf_ty_cof_cons.
  Definition equiv_eq := Loquat.CartesianCircle.EquivTyping.equiv_eq.
  Definition ocompty_path := Loquat.CartesianCircle.OpenTypes.ocompty_path.
  Definition ocompty_dsubst := Loquat.CartesianCircle.OpenStability.ocompty_dsubst.
  Definition ty_dsubst_glue sigma a T f B := eq_refl (ty_dsubst sigma (TGlue a T f B)).
  Definition ty_dsubst_equiv := Loquat.CartesianCircle.ComGlueLaws.ty_dsubst_equiv.
  Definition ocompty_glue := Loquat.CartesianCircle.OpenTypes.ocompty_glue.
  Definition ty_subst_glue tau a T f B := eq_refl (ty_subst tau (TGlue a T f B)).
  Definition sat_cons := Loquat.CartesianInterval.Instances.sat_cons.
  Definition ty_subst_equiv := Loquat.CartesianCircle.ComGlueLaws.ty_subst_equiv.
End R.
