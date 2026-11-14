(** C3's row of typing: the row of `RowLaws.v`, with C1a's entailment
    and order, C3's judgments, and the rules and laws that
    `LibCubical/KanSystems.v` takes, the fields of
    `LibCubical/KanSystemsRow.v`'s [KanJudgments], each bound to C3's
    own. With them, C3's well-formed contexts and its rule of variables,
    which `RowEquivTyping.v` and `RowCtxConv.v` both take, and its rule
    of formation of Glue types, which `RowGlueTyping.v` and
    `RowOpenTermsGlue.v` both take, and its rule of the first
    projection, which `RowGlueTyping.v` and `RowOpenKanSigma.v` both
    take, and its rule of application and the computation of renaming at
    Π types, which `RowEquivTyping.v` and `RowOpenKanPi.v` both take,
    and its rule of extension of contexts, which `RowEquivTyping.v` and
    `RowOpenSubst.v` both take, and its rule of formation of Π types,
    which `RowEquivTyping.v` and `RowOpenInstances.v` both take, and its
    rule of formation of Σ types and the context of a well-formed type,
    which `RowEquivTyping.v` and `RowOpenTypeEq.v` both take, and its
    rule of equality of path types, which `RowEquivTyping.v` and
    `RowOpenTypeEqGlue.v` both take, and its rule of equality of Glue
    types and the inversion of their formation, which `RowGlueTyping.v`
    and `RowOpenTypeEqGlue.v` both take, and its booleans, which
    `RowConsistency.v` and `RowOpenTerms.v` both take, and its rule of
    formation of path types, which `RowEquivTyping.v` and
    `RowOpenTerms.v` both take, and C3's contractible types and homotopy
    fibers, the definitions of these, of equivalences and of their
    functions, the shift of a well-formed type and the substitution of
    one term after a weakening, which `RowEquivTyping.v` or
    `RowGlueTyping.v` and `RowOpenFiber.v` both take.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full.

    System: CartesianCircle. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Entailment Stability Syntax.
From Loquat.CartesianCircle Require CofStability DimStability Equivalences Renaming RowLaws
  SubstLaws Syntax Typing.
From Loquat.LibCubical Require KanSystemsRow.

Module R <: Loquat.LibCubical.KanSystemsRow.KanJudgments.
  Include Loquat.CartesianCircle.RowLaws.R.
  Definition cbot := Loquat.CartesianInterval.Syntax.cbot.
  Definition entails := Loquat.CartesianInterval.Entailment.entails.
  Definition cof_le := Loquat.CartesianInterval.Stability.cof_le.
  Definition abort := Loquat.CartesianCircle.Syntax.abort.
  Definition wf_ty := Loquat.CartesianCircle.Typing.wf_ty.
  Definition has_ty := Loquat.CartesianCircle.Typing.has_ty.
  Definition ty_eq := Loquat.CartesianCircle.Typing.ty_eq.
  Definition tm_eq := Loquat.CartesianCircle.Typing.tm_eq.
  Definition E_hyp := Loquat.CartesianInterval.Entailment.E_hyp.
  Definition entails_refl := Loquat.CartesianInterval.Entailment.E_refl.
  Definition E_or_l := Loquat.CartesianInterval.Entailment.E_or_l.
  Definition E_or_r := Loquat.CartesianInterval.Entailment.E_or_r.
  Definition entails_bot01 := Loquat.CartesianInterval.Entailment.entails_bot01.
  Definition entails_weaken := Loquat.CartesianInterval.Stability.entails_weaken.
  Definition cof_le_incl := Loquat.CartesianInterval.Stability.cof_le_incl.
  Definition wf_ty_cof_le := proj1 (proj2 Loquat.CartesianCircle.CofStability.judg_cof_le).
  Definition has_ty_cof_le := proj1 (proj2 (proj2 Loquat.CartesianCircle.CofStability.judg_cof_le)).
  Definition tm_eq_cof_le phi psi Gamma t u A (H : tm_eq phi Gamma t u A)
    (Hle : cof_le psi phi) : tm_eq psi Gamma t u A :=
    proj2 (proj2 (proj2 (proj2 Loquat.CartesianCircle.CofStability.judg_cof_le))) _ _ _ _ _ H _ Hle.
  Definition has_ty_cof_cut := Loquat.CartesianCircle.CofStability.has_ty_cof_cut.
  Definition tm_eq_or := Loquat.CartesianCircle.CofStability.tm_eq_or.
  Definition T_conv := Loquat.CartesianCircle.Typing.T_conv.
  Definition T_papp := Loquat.CartesianCircle.Typing.T_papp.
  Definition T_split := Loquat.CartesianCircle.Typing.T_split.
  Definition E_refl := Loquat.CartesianCircle.Typing.E_refl.
  Definition E_sym := Loquat.CartesianCircle.Typing.E_sym.
  Definition E_trans := Loquat.CartesianCircle.Typing.E_trans.
  Definition E_conv := Loquat.CartesianCircle.Typing.E_conv.
  Definition E_papp := Loquat.CartesianCircle.Typing.E_papp.
  Definition E_papp0 := Loquat.CartesianCircle.Typing.E_papp0.
  Definition E_papp1 := Loquat.CartesianCircle.Typing.E_papp1.
  Definition E_absurd := Loquat.CartesianCircle.Typing.E_absurd.
  Definition E_split_l := Loquat.CartesianCircle.Typing.E_split_l.
  Definition E_split_r := Loquat.CartesianCircle.Typing.E_split_r.
  Definition wf_ctx := Loquat.CartesianCircle.Typing.wf_ctx.
  Definition T_var := Loquat.CartesianCircle.Typing.T_var.
  Definition W_glue := Loquat.CartesianCircle.Typing.W_glue.
  Definition T_fst := Loquat.CartesianCircle.Typing.T_fst.
  Definition ty_ren_pi xi A B := eq_refl (ty_ren xi (TPi A B)).
  Definition T_app := Loquat.CartesianCircle.Typing.T_app.
  Definition C_cons := Loquat.CartesianCircle.Typing.C_cons.
  Definition W_pi := Loquat.CartesianCircle.Typing.W_pi.
  Definition W_sigma := Loquat.CartesianCircle.Typing.W_sigma.
  Definition wf_ty_wf_ctx := Loquat.CartesianCircle.Renaming.wf_ty_wf_ctx.
  Definition TE_path := Loquat.CartesianCircle.Typing.TE_path.
  Definition TE_glue := Loquat.CartesianCircle.Typing.TE_glue.
  Definition wf_glue_inv := Loquat.CartesianCircle.Renaming.wf_glue_inv.
  Definition W_path := Loquat.CartesianCircle.Typing.W_path.
  Definition TBool := Loquat.CartesianCircle.Syntax.TBool.
  Definition ttrue := Loquat.CartesianCircle.Syntax.ttrue.
  Definition tfalse := Loquat.CartesianCircle.Syntax.tfalse.
  Definition contractible := Loquat.CartesianCircle.Equivalences.contractible.
  Definition hfiber := Loquat.CartesianCircle.Equivalences.hfiber.
  Definition contractible_def A := eq_refl (contractible A).
  Definition hfiber_def T B f b := eq_refl (hfiber T B f b).
  Definition equiv_def T B := eq_refl (equiv T B).
  Definition wf_ty_dshift phi Gamma A (H : wf_ty phi Gamma A) :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A) :=
    proj1 (proj2 Loquat.CartesianCircle.DimStability.judg_dsubst) _ _ _ H dshift.
  Definition equiv_fun_def f := eq_refl (equiv_fun f).
  Definition ty_subst1_shift := Loquat.CartesianCircle.SubstLaws.ty_subst1_shift.
  Definition ty_subst1_var0_shift := Loquat.CartesianCircle.SubstLaws.ty_subst1_var0_shift.
  Definition wf_ty_weaken := Loquat.CartesianCircle.Renaming.wf_ty_weaken.
  Definition has_ty_weaken := Loquat.CartesianCircle.Renaming.has_ty_weaken.
  Definition TE_refl := Loquat.CartesianCircle.Typing.TE_refl.
  Definition E_app := Loquat.CartesianCircle.Typing.E_app.
End R.
