(** C5's row of the typing of the fibers of the identity: the row of
    `RowGlueTyping.v`, with the identity function, the centre and the
    contraction, the fibers' definitions, and the rules, laws and lemmas
    that the proofs of `LibCubical/IdentityTypingRow.v` use, the fields
    of its module type [IdentityTypingJudgments], each bound to C5's
    own. `RowIdentityEquivTyping.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require DimStability EquivTyping IdentityEquiv IdentityFiber IdentitySquare Inversion
  RowGlueTyping Typing.
From Loquat.LibCubical Require IdentityTypingRow.

Module R <: Loquat.LibCubical.IdentityTypingRow.IdentityTypingJudgments.
  Include Loquat.CartesianTarget.RowGlueTyping.R.
  Definition id_fun := Loquat.CartesianTarget.IdentityEquiv.id_fun.
  Definition centre := Loquat.CartesianTarget.IdentityEquiv.centre.
  Definition contraction := Loquat.CartesianTarget.IdentityEquiv.contraction.
  Definition T_lam := Loquat.CartesianTarget.Typing.T_lam.
  Definition T_pair := Loquat.CartesianTarget.Typing.T_pair.
  Definition id_fun_typed := Loquat.CartesianTarget.IdentitySquare.id_fun_typed.
  Definition wf_sigma_inv := Loquat.CartesianTarget.Inversion.wf_sigma_inv.
  Definition hfiber_wf := Loquat.CartesianTarget.EquivTyping.hfiber_wf.
  Definition sq_at := Loquat.CartesianTarget.IdentityEquiv.sq_at.
  Definition fib_ctx := Loquat.CartesianTarget.IdentitySquare.fib_ctx.
  Definition fibX := Loquat.CartesianTarget.IdentityFiber.fibX.
  Definition fiberTy := Loquat.CartesianTarget.IdentityFiber.fiberTy.
  Definition fib_ctx_def psi Delta A := eq_refl (fib_ctx psi Delta A).
  Definition fibX_def A := eq_refl (fibX A).
  Definition fiberTy_def A b := eq_refl (fiberTy A b).
  Definition dshift_dim_dvar0 : dshift_dim (dvar 0) = dvar 1 := eq_refl.
  Definition dshift_dim_d0 : dshift_dim d0 = d0 := eq_refl.
  Definition dshift_dim_d1 : dshift_dim d1 = d1 := eq_refl.
  Definition centre_def : centre = pair (var 0) (plam (var 0)) := eq_refl.
  Definition contraction_def A := eq_refl (contraction A).
  Definition tm_ren_centre : tm_ren S centre = pair (var 1) (plam (var 1)) := eq_refl.
  Definition tm_dsubst1_var0 r := eq_refl (tm_dsubst1 r (var 0)).
  Definition tm_dshift_snd0 := eq_refl (tm_dshift (snd (var 0))).
  Definition hfiber_centre := Loquat.CartesianTarget.IdentityFiber.hfiber_centre.
  Definition fiberTy_subst1 := Loquat.CartesianTarget.IdentityFiber.fiberTy_subst1.
  Definition fibX_dshift := Loquat.CartesianTarget.IdentityFiber.fibX_dshift.
  Definition fibX_ren := Loquat.CartesianTarget.IdentityFiber.fibX_ren.
  Definition pair_sq_dsubst1 := Loquat.CartesianTarget.IdentityFiber.pair_sq_dsubst1.
  Definition T_snd := Loquat.CartesianTarget.Typing.T_snd.
  Definition T_plam := Loquat.CartesianTarget.Typing.T_plam.
  Definition E_pair := Loquat.CartesianTarget.Typing.E_pair.
  Definition E_plam := Loquat.CartesianTarget.Typing.E_plam.
  Definition E_pair_eta := Loquat.CartesianTarget.Typing.E_pair_eta.
  Definition E_path_eta := Loquat.CartesianTarget.Typing.E_path_eta.
  Definition has_ty_dshift_var phi Gamma n A H :=
    Loquat.CartesianTarget.DimStability.has_ty_dshift phi Gamma (var n) A H.
  Definition has_ty_at := Loquat.CartesianTarget.IdentitySquare.has_ty_at.
  Definition tm_eq_at := Loquat.CartesianTarget.IdentitySquare.tm_eq_at.
  Definition id_fun_beta := Loquat.CartesianTarget.IdentitySquare.id_fun_beta.
  Definition fib_ctx_dshift := Loquat.CartesianTarget.IdentitySquare.fib_ctx_dshift.
  Definition sq_at_typed := Loquat.CartesianTarget.IdentitySquare.sq_at_typed.
  Definition sq_at_i0 := Loquat.CartesianTarget.IdentitySquare.sq_at_i0.
  Definition sq_at_i1 := Loquat.CartesianTarget.IdentitySquare.sq_at_i1.
  Definition sq_at_fst := Loquat.CartesianTarget.IdentitySquare.sq_at_fst.
  Definition plam_sq_typed := Loquat.CartesianTarget.IdentitySquare.plam_sq_typed.
End R.
