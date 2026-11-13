(** Equal types of equivalences: the five lemmas of `EquivTyping.v` at
    a row, over any cubical rung's judgments: a module type
    [EquivJudgments], the section variables and hypotheses of
    `EquivTyping.v`, and a functor [Make] over it, which takes each
    lemma at the row. A rung's `RowEquivTyping.v` gives the fields, and
    its `EquivTyping.v` includes [Make] at that row, in place of the
    [gen] block each rung restated.

    The field [equiv_def] states [equiv] as the section's hypothesis of
    that name does, as `IdentityEquivTypingRow.v`'s does; a row whose
    [equiv_def] is [eq_refl] meets both and `GlueTypingRow.v`'s at once.

    Source: Written here: the lemmas are `EquivTyping.v`'s, whose header
    gives their sources; the module type and functor follow the reuse
    pilot (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibRen Require Import Renamings.
From Loquat.LibCubical Require EquivTyping.

(** C1a's dimensions and cofibrations, the row's syntax, judgments and
    definitions, and the laws, rules and lemmas the proofs of
    `EquivTyping.v` use. *)
Module Type EquivJudgments.
  Parameter Inline dim cof : Type.
  Parameter Inline d0 d1 : dim.
  Parameter Inline cshift_ctx : list cof -> list cof.
  Parameter Inline ty tm : Type.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline ty_dshift : ty -> ty.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline ty_subst1 : tm -> ty -> ty.
  Parameter Inline TPi TSigma : ty -> ty -> ty.
  Parameter Inline TPath : ty -> tm -> tm -> ty.
  Parameter Inline var : nat -> tm.
  Parameter Inline app : tm -> tm -> tm.
  Parameter Inline contractible : ty -> ty.
  Parameter Inline hfiber : ty -> ty -> tm -> tm -> ty.
  Parameter Inline equiv : ty -> ty -> ty.
  Parameter Inline in_ctx : list ty -> nat -> ty -> Prop.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.

  (** ** The row's definitions and computations, which it proves by [eq_refl] *)
  Parameter Inline ty_ren_pi : forall xi A B,
    ty_ren xi (TPi A B) = TPi (ty_ren xi A) (ty_ren (up_ren xi) B).
  Parameter Inline contractible_def : forall A, contractible A =
    TSigma A (TPi (ty_ren S A) (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0))).
  Parameter Inline hfiber_def : forall T B f b, hfiber T B f b =
    TSigma T (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S f) (var 0)) (tm_ren S b)).
  Parameter Inline equiv_def : forall T B, equiv T B =
    TSigma (TPi T (ty_ren S B))
      (TPi (ty_ren S B)
         (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)))).

  (** ** The row's laws *)
  Parameter Inline ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A.
  Parameter Inline ty_ren_comp : forall A xi zeta,
    ty_ren xi (ty_ren zeta A) = ty_ren (fun n => xi (zeta n)) A.
  Parameter Inline ty_ren_ext : forall A xi zeta,
    (forall n, xi n = zeta n) -> ty_ren xi A = ty_ren zeta A.
  Parameter Inline ty_subst1_var0_shift : forall B,
    ty_subst1 (var 0) (ty_ren (up_ren S) B) = B.

  (** ** The row's rules *)
  Parameter Inline in_here : forall Gamma A, in_ctx (A :: Gamma) 0 (ty_ren S A).
  Parameter Inline in_there : forall Gamma A B n,
    in_ctx Gamma n A -> in_ctx (B :: Gamma) (S n) (ty_ren S A).
  Parameter Inline C_cons : forall phi Gamma A,
    wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma).
  Parameter Inline W_pi : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> wf_ty phi Gamma (TPi A B).
  Parameter Inline W_sigma : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> wf_ty phi Gamma (TSigma A B).
  Parameter Inline W_path : forall phi Gamma A a0 a1,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) -> has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
    wf_ty phi Gamma (TPath A a0 a1).
  Parameter Inline T_var : forall phi Gamma n A,
    wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A.
  Parameter Inline T_app : forall phi Gamma A B t u,
    has_ty phi Gamma t (TPi A B) -> has_ty phi Gamma u A ->
    has_ty phi Gamma (app t u) (ty_subst1 u B).
  Parameter Inline TE_pi : forall phi Gamma A A' B B',
    wf_ty phi Gamma A -> ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
    ty_eq phi Gamma (TPi A B) (TPi A' B').
  Parameter Inline TE_sigma : forall phi Gamma A A' B B',
    wf_ty phi Gamma A -> ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
    ty_eq phi Gamma (TSigma A B) (TSigma A' B').
  Parameter Inline TE_path : forall phi Gamma A A' a0 a0' a1 a1',
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
    tm_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) -> tm_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
    ty_eq phi Gamma (TPath A a0 a1) (TPath A' a0' a1').
  Parameter Inline E_refl : forall phi Gamma t A,
    has_ty phi Gamma t A -> tm_eq phi Gamma t t A.

  (** ** The lemmas of the row's judgments that the proofs use *)
  Parameter Inline wf_ty_wf_ctx : forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma.
  Parameter Inline wf_ty_dshift : forall phi Gamma A, wf_ty phi Gamma A ->
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A).
  Parameter Inline wf_ty_weaken : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ctx phi (B :: Gamma) -> wf_ty phi (B :: Gamma) (ty_ren S A).
  Parameter Inline has_ty_weaken : forall phi Gamma t A B,
    has_ty phi Gamma t A -> wf_ctx phi (B :: Gamma) ->
    has_ty phi (B :: Gamma) (tm_ren S t) (ty_ren S A).
  Parameter Inline ty_eq_weaken : forall phi Gamma A B C,
    wf_ctx phi (C :: Gamma) -> ty_eq phi Gamma A B ->
    ty_eq phi (C :: Gamma) (ty_ren S A) (ty_ren S B).
  Parameter Inline ty_eq_dshift : forall phi Gamma A B,
    ty_eq phi Gamma A B ->
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A) (ty_dshift B).
End EquivJudgments.

Module Make (Import R : EquivJudgments).

(** [gen x] applies the library's [x] to the row's fields, so that each
    lemma below has the row's statement. *)
Local Notation gen x := (x dim cof d0 d1 cshift_ctx ty tm ty_dsubst1 ty_dshift
  dshift_ctx ty_ren tm_ren ty_subst1 TPi TSigma TPath var app contractible
  hfiber equiv in_ctx wf_ctx wf_ty has_ty ty_eq tm_eq
  ty_ren_pi contractible_def hfiber_def equiv_def
  ty_dsubst1_shift ty_ren_comp ty_ren_ext ty_subst1_var0_shift
  in_here in_there C_cons W_pi W_sigma W_path T_var T_app TE_pi TE_sigma
  TE_path E_refl
  wf_ty_wf_ctx wf_ty_dshift wf_ty_weaken has_ty_weaken ty_eq_weaken ty_eq_dshift).

(** * Equal types of equivalences *)

Definition contractible_eq := gen Loquat.LibCubical.EquivTyping.contractible_eq.

(** The two ends of the path of a homotopy fiber, typed. *)
Definition hfiber_ends := gen Loquat.LibCubical.EquivTyping.hfiber_ends.
Definition hfiber_wf := gen Loquat.LibCubical.EquivTyping.hfiber_wf.
Definition hfiber_eq := gen Loquat.LibCubical.EquivTyping.hfiber_eq.
Definition equiv_eq := gen Loquat.LibCubical.EquivTyping.equiv_eq.

End Make.
