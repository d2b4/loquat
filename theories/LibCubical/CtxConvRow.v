(** Judgments at an instance by a unifier: the lemmas of
    `UnifierInst.v` at a row, over any cubical rung's judgments: a module
    type [CtxConvJudgments], the section variables and hypotheses of
    `UnifierInst.v`, and two functors over it, [Make], which takes the
    instance of the substitution of variables and the three judgments
    made without hypotheses, and [MakeLe], which takes the two made
    under hypotheses that the context's entail. A rung's `RowCtxConv.v`
    gives the fields, and its `CtxConv.v` includes [Make], and [MakeLe]
    where the rung stated those two, in place of the [gen] block each
    rung restated.

    The field [tm_eq_cof_le] takes its arguments in the order of
    `KanSystemsRow.v`'s field of that name, which a row gives once for
    both; the functors pass it to the library in the section's order.

    Source: Written here: the lemmas are `UnifierInst.v`'s, whose header
    gives their sources; the module type and functors follow the reuse
    pilot (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical Require UnifierInst.

(** C1a's cofibrations, their order and its unifiers, the row's syntax,
    operations, judgments and definition of [subst_ok], and the laws,
    rules and lemmas the proofs of `UnifierInst.v` use. *)
Module Type CtxConvJudgments.
  Parameter Inline dim cof : Type.
  Parameter Inline cof_le : list cof -> list cof -> Prop.
  Parameter Inline entails_unifier : list cof -> (nat -> dim) -> Prop.
  Parameter Inline ty tm : Type.
  Parameter Inline var : nat -> tm.
  Parameter Inline ty_subst : (nat -> tm) -> ty -> ty.
  Parameter Inline tm_subst : (nat -> tm) -> tm -> tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline in_ctx : list ty -> nat -> ty -> Prop.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline subst_ok : list cof -> (nat -> tm) -> list ty -> list ty -> Prop.

  (** ** C1a's least cofibrations, and the row's definition of [subst_ok],
      which it proves by [eq_refl] *)
  Parameter Inline cof_le_nil : forall psi, cof_le psi nil.
  Parameter Inline subst_ok_def : forall phi tau Gamma Delta, subst_ok phi tau Gamma Delta =
    forall n A, in_ctx Gamma n A -> has_ty phi Delta (tau n) (ty_subst tau A).

  (** ** The row's laws, rules and lemmas *)
  Parameter Inline ty_subst_id : forall A, ty_subst var A = A.
  Parameter Inline tm_subst_id : forall t, tm_subst var t = t.
  Parameter Inline in_ctx_dsubst_inv : forall sigma Gamma n B,
    in_ctx (map (ty_dsubst sigma) Gamma) n B ->
    exists A, in_ctx Gamma n A /\ B = ty_dsubst sigma A.
  Parameter Inline in_ctx_wf : forall phi Gamma n A,
    wf_ctx phi Gamma -> in_ctx Gamma n A -> wf_ty phi Gamma A.
  Parameter Inline T_var : forall phi Gamma n A,
    wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A.
  Parameter Inline T_conv : forall phi Gamma t A B,
    has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B.
  Parameter Inline ty_eq_dsubst_conv : forall phi Gamma A sigma, wf_ty phi Gamma A ->
    entails_unifier phi sigma -> ty_eq phi Gamma A (ty_dsubst sigma A).
  Parameter Inline has_ty_cof_le : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall psi, cof_le psi phi -> has_ty psi Gamma t A.
  Parameter Inline ty_eq_cof_le : forall phi Gamma A B, ty_eq phi Gamma A B ->
    forall psi, cof_le psi phi -> ty_eq psi Gamma A B.
  Parameter Inline tm_eq_cof_le : forall phi psi Gamma t u A,
    tm_eq phi Gamma t u A -> cof_le psi phi -> tm_eq psi Gamma t u A.
  Parameter Inline has_ty_subst : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    has_ty phi Delta (tm_subst tau t) (ty_subst tau A).
  Parameter Inline ty_eq_subst : forall phi Gamma A B, ty_eq phi Gamma A B ->
    forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    ty_eq phi Delta (ty_subst tau A) (ty_subst tau B).
  Parameter Inline tm_eq_subst : forall phi Gamma t u A, tm_eq phi Gamma t u A ->
    forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    tm_eq phi Delta (tm_subst tau t) (tm_subst tau u) (ty_subst tau A).
End CtxConvJudgments.

(** [gen x] applies the library's [x] to the row's fields, so that each
    lemma below has the row's statement. *)
Module Make (Import R : CtxConvJudgments).

Local Notation gen x := (x dim cof cof_le entails_unifier ty tm var ty_subst
  tm_subst ty_dsubst in_ctx wf_ctx wf_ty has_ty ty_eq tm_eq subst_ok
  cof_le_nil subst_ok_def ty_subst_id tm_subst_id
  in_ctx_dsubst_inv in_ctx_wf T_var T_conv ty_eq_dsubst_conv
  has_ty_cof_le ty_eq_cof_le
  (fun phi Gamma t u A H psi Hle => tm_eq_cof_le phi psi Gamma t u A H Hle)
  has_ty_subst ty_eq_subst tm_eq_subst).

(** Each variable of [Γ], at the image of its type under [θ]. *)
Definition subst_ok_unifier := gen Loquat.LibCubical.UnifierInst.subst_ok_unifier.

Definition has_ty_unifier := gen Loquat.LibCubical.UnifierInst.has_ty_unifier.
Definition ty_eq_unifier := gen Loquat.LibCubical.UnifierInst.ty_eq_unifier.
Definition tm_eq_unifier := gen Loquat.LibCubical.UnifierInst.tm_eq_unifier.

End Make.

Module MakeLe (Import R : CtxConvJudgments).

Local Notation gen x := (x dim cof cof_le entails_unifier ty tm var ty_subst
  tm_subst ty_dsubst in_ctx wf_ctx wf_ty has_ty ty_eq tm_eq subst_ok
  cof_le_nil subst_ok_def ty_subst_id tm_subst_id
  in_ctx_dsubst_inv in_ctx_wf T_var T_conv ty_eq_dsubst_conv
  has_ty_cof_le ty_eq_cof_le
  (fun phi Gamma t u A H psi Hle => tm_eq_cof_le phi psi Gamma t u A H Hle)
  has_ty_subst ty_eq_subst tm_eq_subst).

Definition ty_eq_unifier_le := gen Loquat.LibCubical.UnifierInst.ty_eq_unifier_le.
Definition tm_eq_unifier_le := gen Loquat.LibCubical.UnifierInst.tm_eq_unifier_le.

End MakeLe.
