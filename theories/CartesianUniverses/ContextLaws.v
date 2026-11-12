(** Laws of C4's contexts that mention no judgment: contexts under a
    substitution of dimension terms, and renamings between contexts,
    with the laws of types and terms they use. The laws are
    LibCubical.Contexts's, taken at this row's operations and laws.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.3 (dimension substitution, p. 436) and §2.6
    (the weakening and exchange of term variables, p. 441, whose
    renamings between contexts these laws serve; the paper states no law
    of contexts); C3's [ContextLaws.v] (CartesianCircle), C2's and
    C1c's, after C1b's [SyntaxDimLaws.v], the part on contexts, over
    C4's types.

    System: CartesianUniverses. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export SubstLaws.
From Loquat.LibCubical Require Contexts.

(** A context after a substitution of dimensions. *)
Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** [ren_ok ξ Γ Δ]: [ξ] maps each variable of [Γ] to one of [Δ] of the
    renamed type. *)
Definition ren_ok (xi : nat -> nat) (Gamma Delta : list ty) : Prop :=
  forall n A, in_ctx Gamma n A -> in_ctx Delta (xi n) (ty_ren xi A).

(** * The laws

    They are LibCubical.Contexts's, taken at C1a's and this row's
    operations and laws: [gen x] applies the library's [x] to them, so that each law
    below has this row's statement. *)

Local Notation gen x := (x dim dvar dsubst dscons dshift dup
  ty tm ty_ren tm_ren ty_subst tm_subst ty_dsubst tm_dsubst var dlift
  ty_dshift ty_dsubst1 tm_dsubst1 in_ctx dshift_ctx ren_ok
  (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ => eq_refl) dsubst_id dup_dscons
  (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ => eq_refl) (fun _ _ _ => eq_refl) in_here in_there in_ctx_ind
  ty_dsubst_ext tm_dsubst_ext ty_dsubst_id ty_dsubst_comp tm_dsubst_comp
  ty_dsubst_ren ty_ren_ext ty_ren_comp ty_subst_ren tm_subst_ren ty_subst_id
  tm_subst_id ty_ren_dshift ty_dsubst_up_shift ty_dsubst1_shift
  ty_subst_dsubst1 tm_subst_dsubst1).

Definition ty_dsubst_dscons_dshift := gen Contexts.ty_dsubst_dscons_dshift.
Definition tm_dsubst_dscons_dshift := gen Contexts.tm_dsubst_dscons_dshift.
Definition ty_dsubst_dup_dscons := gen Contexts.ty_dsubst_dup_dscons.
Definition ty_dsubst1_dup := gen Contexts.ty_dsubst1_dup.
Definition tm_dsubst1_dup := gen Contexts.tm_dsubst1_dup.
Definition ty_line_inst := gen Contexts.ty_line_inst.
Definition tm_line_inst := gen Contexts.tm_line_inst.
Definition ty_dsubst_dscons_comp := gen Contexts.ty_dsubst_dscons_comp.
Definition ty_dsubst_dscons_shift := gen Contexts.ty_dsubst_dscons_shift.
Definition dctx_comp := gen Contexts.dctx_comp.
Definition dctx_id := gen Contexts.dctx_id.
Definition dctx_dscons_dshift := gen Contexts.dctx_dscons_dshift.
Definition dctx_dshift := gen Contexts.dctx_dshift.
Definition in_ctx_dsubst := gen Contexts.in_ctx_dsubst.
Definition in_ctx_dshift_inv := gen Contexts.in_ctx_dshift_inv.
Definition dshift_ctx_dsubst := gen Contexts.dshift_ctx_dsubst.
Definition dshift_ctx_dsubst1 := gen Contexts.dshift_ctx_dsubst1.
Definition ren_ok_in := gen Contexts.ren_ok_in.
Definition ren_ok_dshift := gen Contexts.ren_ok_dshift.
Definition ren_ok_shift := gen Contexts.ren_ok_shift.
Definition ty_ren_id := gen Contexts.ty_ren_id.
Definition tm_ren_id := gen Contexts.tm_ren_id.
Definition ty_ren_up_id := gen Contexts.ty_ren_up_id.
Definition ty_ren_up_comp := gen Contexts.ty_ren_up_comp.
Definition ren_ok_id := gen Contexts.ren_ok_id.
Definition ren_ok_comp := gen Contexts.ren_ok_comp.
Definition in_ctx_dsubst_inv := gen Contexts.in_ctx_dsubst_inv.
Definition ren_ok_dsubst := gen Contexts.ren_ok_dsubst.
Definition ty_ren_up_shift := gen Contexts.ty_ren_up_shift.
