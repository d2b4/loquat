(** The twenty-nine laws of `Contexts.v` at a row, over any cubical rung's
    syntax: a module type [ContextSyntax], the section variables and
    hypotheses of `Contexts.v` but [ren_ok], which [Make] defines, and a
    functor [Make] over it, which takes each law at the row. A rung's
    `RowContexts.v` gives the fields, and its `ContextLaws.v` includes
    [Make] at that row, in place of the [gen] block each rung restated.

    Source: Written here: the laws are `Contexts.v`'s, whose header
    gives their sources; the module type and functor follow the reuse
    pilot (`docs/experiments/cubical-reuse.md`, "Variant (b)"), and
    [ren_ok] is C1c's to C5's [ContextLaws.v]'s.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical Require Contexts.

(** C1a's dimension terms and their operations, a row's syntax and its
    membership of contexts, the computations the row proves by
    [eq_refl], the constructors and induction principle of [in_ctx],
    and the laws of the row's substitutions, as `Contexts.v` takes
    them. *)
Module Type ContextSyntax.
  Parameter Inline dim : Type.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline dsubst : (nat -> dim) -> dim -> dim.
  Parameter Inline dscons : dim -> (nat -> dim) -> nat -> dim.
  Parameter Inline dshift : nat -> dim.
  Parameter Inline dup : (nat -> dim) -> nat -> dim.
  Parameter Inline ty tm : Type.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline ty_subst : (nat -> tm) -> ty -> ty.
  Parameter Inline tm_subst : (nat -> tm) -> tm -> tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline var : nat -> tm.
  Parameter Inline dlift : (nat -> tm) -> nat -> tm.
  Parameter Inline ty_dshift : ty -> ty.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline tm_dsubst1 : dim -> tm -> tm.
  Parameter Inline in_ctx : list ty -> nat -> ty -> Prop.
  Parameter Inline dshift_ctx : list ty -> list ty.

  (** ** Computations and C1a's laws *)
  Parameter Inline dscons_0 : forall r rho, dscons r rho 0 = r.
  Parameter Inline dscons_S : forall r rho n, dscons r rho (S n) = rho n.
  Parameter Inline dsubst_dvar : forall sigma n, dsubst sigma (dvar n) = sigma n.
  Parameter Inline dshift_def : forall n, dshift n = dvar (S n).
  Parameter Inline dsubst_id : forall r, dsubst dvar r = r.
  Parameter Inline dup_dscons : forall rho rho' r n,
    dsubst (dscons r rho') (dup rho n) = dscons r (fun m => dsubst rho' (rho m)) n.

  (** ** The row's definitions, and its membership of contexts *)
  Parameter Inline ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A.
  Parameter Inline ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A.
  Parameter Inline tm_dsubst1_def : forall r t, tm_dsubst1 r t = tm_dsubst (dscons r dvar) t.
  Parameter Inline dshift_ctx_def : forall Gamma, dshift_ctx Gamma = map ty_dshift Gamma.
  Parameter Inline in_here : forall Gamma A, in_ctx (A :: Gamma) 0 (ty_ren S A).
  Parameter Inline in_there : forall Gamma A B n,
    in_ctx Gamma n A -> in_ctx (B :: Gamma) (S n) (ty_ren S A).
  Parameter Inline in_ctx_ind : forall P : list ty -> nat -> ty -> Prop,
    (forall Gamma A, P (A :: Gamma) 0 (ty_ren S A)) ->
    (forall Gamma A B n, in_ctx Gamma n A -> P Gamma n A ->
       P (B :: Gamma) (S n) (ty_ren S A)) ->
    forall Gamma n A, in_ctx Gamma n A -> P Gamma n A.

  (** ** The laws of the row's substitutions *)
  Parameter Inline ty_dsubst_ext : forall A sigma tau,
    (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A.
  Parameter Inline tm_dsubst_ext : forall t sigma tau,
    (forall n, sigma n = tau n) -> tm_dsubst sigma t = tm_dsubst tau t.
  Parameter Inline ty_dsubst_id : forall A, ty_dsubst dvar A = A.
  Parameter Inline ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A.
  Parameter Inline tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t.
  Parameter Inline ty_dsubst_ren : forall A sigma xi,
    ty_dsubst sigma (ty_ren xi A) = ty_ren xi (ty_dsubst sigma A).
  Parameter Inline ty_ren_ext : forall A xi zeta,
    (forall n, xi n = zeta n) -> ty_ren xi A = ty_ren zeta A.
  Parameter Inline ty_ren_comp : forall A xi zeta,
    ty_ren xi (ty_ren zeta A) = ty_ren (fun n => xi (zeta n)) A.
  Parameter Inline ty_subst_ren : forall A tau xi,
    ty_subst tau (ty_ren xi A) = ty_subst (fun n => tau (xi n)) A.
  Parameter Inline tm_subst_ren : forall t tau xi,
    tm_subst tau (tm_ren xi t) = tm_subst (fun n => tau (xi n)) t.
  Parameter Inline ty_subst_id : forall A, ty_subst var A = A.
  Parameter Inline tm_subst_id : forall t, tm_subst var t = t.
  Parameter Inline ty_ren_dshift : forall xi A,
    ty_ren xi (ty_dshift A) = ty_dshift (ty_ren xi A).
  Parameter Inline ty_dsubst_up_shift : forall sigma A,
    ty_dsubst (dup sigma) (ty_dshift A) = ty_dshift (ty_dsubst sigma A).
  Parameter Inline ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A.
  Parameter Inline ty_subst_dsubst1 : forall tau r A,
    ty_subst tau (ty_dsubst1 r A) = ty_dsubst1 r (ty_subst (dlift tau) A).
  Parameter Inline tm_subst_dsubst1 : forall tau r t,
    tm_subst tau (tm_dsubst1 r t) = tm_dsubst1 r (tm_subst (dlift tau) t).
End ContextSyntax.

Module Make (Import R : ContextSyntax).

(** [ren_ok ξ Γ Δ]: [ξ] maps each variable of [Γ] to one of [Δ] of the
    renamed type. *)
Definition ren_ok (xi : nat -> nat) (Gamma Delta : list ty) : Prop :=
  forall n A, in_ctx Gamma n A -> in_ctx Delta (xi n) (ty_ren xi A).

(** [gen x] applies the library's [x] to the row's fields and to
    [ren_ok], so that each law below has the row's statement. *)
Local Notation gen x := (x dim dvar dsubst dscons dshift dup
  ty tm ty_ren tm_ren ty_subst tm_subst ty_dsubst tm_dsubst var dlift
  ty_dshift ty_dsubst1 tm_dsubst1 in_ctx dshift_ctx ren_ok
  dscons_0 dscons_S dsubst_dvar dshift_def dsubst_id dup_dscons
  ty_dshift_def ty_dsubst1_def tm_dsubst1_def dshift_ctx_def
  (fun _ _ _ => eq_refl) in_here in_there in_ctx_ind
  ty_dsubst_ext tm_dsubst_ext ty_dsubst_id ty_dsubst_comp tm_dsubst_comp
  ty_dsubst_ren ty_ren_ext ty_ren_comp ty_subst_ren tm_subst_ren ty_subst_id
  tm_subst_id ty_ren_dshift ty_dsubst_up_shift ty_dsubst1_shift
  ty_subst_dsubst1 tm_subst_dsubst1).

Definition ty_dsubst_dscons_dshift := gen Loquat.LibCubical.Contexts.ty_dsubst_dscons_dshift.
Definition tm_dsubst_dscons_dshift := gen Loquat.LibCubical.Contexts.tm_dsubst_dscons_dshift.
Definition ty_dsubst_dup_dscons := gen Loquat.LibCubical.Contexts.ty_dsubst_dup_dscons.
Definition ty_dsubst1_dup := gen Loquat.LibCubical.Contexts.ty_dsubst1_dup.
Definition tm_dsubst1_dup := gen Loquat.LibCubical.Contexts.tm_dsubst1_dup.
Definition ty_line_inst := gen Loquat.LibCubical.Contexts.ty_line_inst.
Definition tm_line_inst := gen Loquat.LibCubical.Contexts.tm_line_inst.
Definition ty_dsubst_dscons_comp := gen Loquat.LibCubical.Contexts.ty_dsubst_dscons_comp.
Definition ty_dsubst_dscons_shift := gen Loquat.LibCubical.Contexts.ty_dsubst_dscons_shift.
Definition dctx_comp := gen Loquat.LibCubical.Contexts.dctx_comp.
Definition dctx_id := gen Loquat.LibCubical.Contexts.dctx_id.
Definition dctx_dscons_dshift := gen Loquat.LibCubical.Contexts.dctx_dscons_dshift.
Definition dctx_dshift := gen Loquat.LibCubical.Contexts.dctx_dshift.
Definition in_ctx_dsubst := gen Loquat.LibCubical.Contexts.in_ctx_dsubst.
Definition in_ctx_dshift_inv := gen Loquat.LibCubical.Contexts.in_ctx_dshift_inv.
Definition dshift_ctx_dsubst := gen Loquat.LibCubical.Contexts.dshift_ctx_dsubst.
Definition dshift_ctx_dsubst1 := gen Loquat.LibCubical.Contexts.dshift_ctx_dsubst1.
Definition ren_ok_in := gen Loquat.LibCubical.Contexts.ren_ok_in.
Definition ren_ok_dshift := gen Loquat.LibCubical.Contexts.ren_ok_dshift.
Definition ren_ok_shift := gen Loquat.LibCubical.Contexts.ren_ok_shift.
Definition ty_ren_id := gen Loquat.LibCubical.Contexts.ty_ren_id.
Definition tm_ren_id := gen Loquat.LibCubical.Contexts.tm_ren_id.
Definition ty_ren_up_id := gen Loquat.LibCubical.Contexts.ty_ren_up_id.
Definition ty_ren_up_comp := gen Loquat.LibCubical.Contexts.ty_ren_up_comp.
Definition ren_ok_id := gen Loquat.LibCubical.Contexts.ren_ok_id.
Definition ren_ok_comp := gen Loquat.LibCubical.Contexts.ren_ok_comp.
Definition in_ctx_dsubst_inv := gen Loquat.LibCubical.Contexts.in_ctx_dsubst_inv.
Definition ren_ok_dsubst := gen Loquat.LibCubical.Contexts.ren_ok_dsubst.
Definition ty_ren_up_shift := gen Loquat.LibCubical.Contexts.ty_ren_up_shift.

End Make.
