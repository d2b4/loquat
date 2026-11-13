(** C4's row of the typing of the fibers of the identity: the row of
    `RowGlueTyping.v`, with the identity function, the centre and the
    contraction, the fibers' definitions, and the rules, laws and lemmas
    that the proofs of `LibCubical/IdentityTypingRow.v` use, the fields
    of its module type [IdentityTypingJudgments], each bound to C4's
    own. `RowIdentityEquivTyping.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require DimStability EquivTyping IdentityEquiv IdentityFiber IdentitySquare Inversion
  RowGlueTyping Typing.
From Loquat.LibCubical Require IdentityTypingRow.

Module R <: Loquat.LibCubical.IdentityTypingRow.IdentityTypingJudgments.
  Include Loquat.CartesianUniverses.RowGlueTyping.R.
  Definition id_fun := Loquat.CartesianUniverses.IdentityEquiv.id_fun.
  Definition centre := Loquat.CartesianUniverses.IdentityEquiv.centre.
  Definition contraction := Loquat.CartesianUniverses.IdentityEquiv.contraction.
  Definition T_lam := Loquat.CartesianUniverses.Typing.T_lam.
  Definition T_pair := Loquat.CartesianUniverses.Typing.T_pair.
  Definition id_fun_typed := Loquat.CartesianUniverses.IdentitySquare.id_fun_typed.
  Definition wf_sigma_inv := Loquat.CartesianUniverses.Inversion.wf_sigma_inv.
  Definition hfiber_wf := Loquat.CartesianUniverses.EquivTyping.hfiber_wf.
  Definition sq_at := Loquat.CartesianUniverses.IdentityEquiv.sq_at.
  Definition fib_ctx := Loquat.CartesianUniverses.IdentitySquare.fib_ctx.
  Definition fibX := Loquat.CartesianUniverses.IdentityFiber.fibX.
  Definition fiberTy := Loquat.CartesianUniverses.IdentityFiber.fiberTy.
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
  Definition hfiber_centre := Loquat.CartesianUniverses.IdentityFiber.hfiber_centre.
  Definition fiberTy_subst1 := Loquat.CartesianUniverses.IdentityFiber.fiberTy_subst1.
  Definition fibX_dshift := Loquat.CartesianUniverses.IdentityFiber.fibX_dshift.
  Definition fibX_ren := Loquat.CartesianUniverses.IdentityFiber.fibX_ren.
  Definition pair_sq_dsubst1 := Loquat.CartesianUniverses.IdentityFiber.pair_sq_dsubst1.
  Definition T_snd := Loquat.CartesianUniverses.Typing.T_snd.
  Definition T_plam := Loquat.CartesianUniverses.Typing.T_plam.
  Definition E_pair := Loquat.CartesianUniverses.Typing.E_pair.
  Definition E_plam := Loquat.CartesianUniverses.Typing.E_plam.
  Definition E_pair_eta := Loquat.CartesianUniverses.Typing.E_pair_eta.
  Definition E_path_eta := Loquat.CartesianUniverses.Typing.E_path_eta.
  Definition has_ty_dshift_var phi Gamma n A H :=
    Loquat.CartesianUniverses.DimStability.has_ty_dshift phi Gamma (var n) A H.
  Definition has_ty_at := Loquat.CartesianUniverses.IdentitySquare.has_ty_at.
  Definition tm_eq_at := Loquat.CartesianUniverses.IdentitySquare.tm_eq_at.
  Definition id_fun_beta := Loquat.CartesianUniverses.IdentitySquare.id_fun_beta.
  Definition fib_ctx_dshift := Loquat.CartesianUniverses.IdentitySquare.fib_ctx_dshift.
  Definition sq_at_typed := Loquat.CartesianUniverses.IdentitySquare.sq_at_typed.
  Definition sq_at_i0 := Loquat.CartesianUniverses.IdentitySquare.sq_at_i0.
  Definition sq_at_i1 := Loquat.CartesianUniverses.IdentitySquare.sq_at_i1.
  Definition sq_at_fst := Loquat.CartesianUniverses.IdentitySquare.sq_at_fst.
  Definition plam_sq_typed := Loquat.CartesianUniverses.IdentitySquare.plam_sq_typed.
End R.
