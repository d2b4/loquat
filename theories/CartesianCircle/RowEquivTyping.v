(** C3's row of equal types of equivalences: the row of `RowTyping.v`,
    with C3's single substitution, contractible types, homotopy fibers
    and equivalences, their definitions, and the rules, laws and lemmas
    that `LibCubical/EquivTyping.v` takes, the fields of
    `LibCubical/EquivTypingRow.v`'s [EquivJudgments], each bound to C3's
    own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianCircle. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require DimStability Equivalences Renaming RowTyping SubstLaws Syntax Typing.
From Loquat.LibCubical Require EquivTypingRow.

Module R <: Loquat.LibCubical.EquivTypingRow.EquivJudgments.
  Include Loquat.CartesianCircle.RowTyping.R.
  Definition ty_subst1 := Loquat.CartesianCircle.Syntax.ty_subst1.
  Definition contractible := Loquat.CartesianCircle.Equivalences.contractible.
  Definition hfiber := Loquat.CartesianCircle.Equivalences.hfiber.
  Definition equiv := Loquat.CartesianCircle.Equivalences.equiv.
  Definition wf_ctx := Loquat.CartesianCircle.Typing.wf_ctx.
  Definition ty_ren_pi xi A B := eq_refl (ty_ren xi (TPi A B)).
  Definition contractible_def A := eq_refl (contractible A).
  Definition hfiber_def T B f b := eq_refl (hfiber T B f b).
  Definition equiv_def T B := eq_refl (equiv T B).
  Definition ty_subst1_var0_shift := Loquat.CartesianCircle.SubstLaws.ty_subst1_var0_shift.
  Definition C_cons := Loquat.CartesianCircle.Typing.C_cons.
  Definition W_pi := Loquat.CartesianCircle.Typing.W_pi.
  Definition W_sigma := Loquat.CartesianCircle.Typing.W_sigma.
  Definition W_path := Loquat.CartesianCircle.Typing.W_path.
  Definition T_var := Loquat.CartesianCircle.Typing.T_var.
  Definition T_app := Loquat.CartesianCircle.Typing.T_app.
  Definition TE_pi := Loquat.CartesianCircle.Typing.TE_pi.
  Definition TE_sigma := Loquat.CartesianCircle.Typing.TE_sigma.
  Definition TE_path := Loquat.CartesianCircle.Typing.TE_path.
  Definition wf_ty_wf_ctx := Loquat.CartesianCircle.Renaming.wf_ty_wf_ctx.
  Definition wf_ty_dshift phi Gamma A (H : wf_ty phi Gamma A) :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A) :=
    proj1 (proj2 Loquat.CartesianCircle.DimStability.judg_dsubst) _ _ _ H dshift.
  Definition wf_ty_weaken := Loquat.CartesianCircle.Renaming.wf_ty_weaken.
  Definition has_ty_weaken := Loquat.CartesianCircle.Renaming.has_ty_weaken.
  Definition ty_eq_weaken := Loquat.CartesianCircle.Renaming.ty_eq_weaken.
  Definition ty_eq_dshift := Loquat.CartesianCircle.Renaming.ty_eq_dshift.
End R.
