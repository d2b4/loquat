(** Three lemmas of `GlueTyping.v` at a row, over any cubical rung's
    judgments: a module type [GlueJudgments], `KanSystemsRow.v`'s
    [KanJudgments] with the further section variables and hypotheses of
    `GlueTyping.v`, and a functor [Make] over it, which takes at the row
    the typing of the function of an equivalence at an argument, its
    congruence, and the Glue type on an equivalent cofibration. A rung's
    `RowGlueTyping.v` gives the fields, and its `GlueTyping.v` includes
    [Make] at that row, in place of the [gen] block each rung restated.

    Source: Written here: the lemmas are `GlueTyping.v`'s, whose header
    gives their sources; the module type and functor follow the reuse
    pilot (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibCubical Require KanSystemsRow GlueTyping.

(** The row's syntax of Π, Σ and Glue types, application and the first
    projection, its equivalences and their definitions, and the rules
    and laws the proofs of `GlueTyping.v` use; [equiv_snd T B] is the
    type of the second component of an equivalence from [T] to [B]. *)
Module Type GlueJudgments.
  Include Loquat.LibCubical.KanSystemsRow.KanJudgments.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline ty_subst1 : tm -> ty -> ty.
  Parameter Inline TPi TSigma : ty -> ty -> ty.
  Parameter Inline TGlue : cof -> ty -> tm -> ty -> ty.
  Parameter Inline app : tm -> tm -> tm.
  Parameter Inline fst : tm -> tm.
  Parameter Inline equiv equiv_snd : ty -> ty -> ty.
  Parameter Inline equiv_fun : tm -> tm.

  (** ** The row's definitions, which it proves by [eq_refl] *)
  Parameter Inline equiv_def : forall T B,
    equiv T B = TSigma (TPi T (ty_ren S B)) (equiv_snd T B).
  Parameter Inline equiv_fun_def : forall f, equiv_fun f = fst f.

  (** ** C1a's law of order, and the row's laws, rules and lemmas *)
  Parameter Inline cof_le_swap : forall phi a a',
    entails (a' :: phi) a -> cof_le (a' :: phi) (a :: phi).
  Parameter Inline ty_subst1_shift : forall v B, ty_subst1 v (ty_ren S B) = B.
  Parameter Inline W_glue : forall phi Gamma a T f B,
    wf_ty phi Gamma B -> wf_ty (a :: phi) Gamma T ->
    has_ty (a :: phi) Gamma f (equiv T B) -> wf_ty phi Gamma (TGlue a T f B).
  Parameter Inline T_app : forall phi Gamma A B t u,
    has_ty phi Gamma t (TPi A B) -> has_ty phi Gamma u A ->
    has_ty phi Gamma (app t u) (ty_subst1 u B).
  Parameter Inline T_fst : forall phi Gamma A B t,
    has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (fst t) A.
  Parameter Inline TE_refl : forall phi Gamma A, wf_ty phi Gamma A -> ty_eq phi Gamma A A.
  Parameter Inline TE_glue : forall phi Gamma a a' T T' f f' B B',
    wf_ty phi Gamma (TGlue a T f B) -> entails (a :: phi) a' -> entails (a' :: phi) a ->
    ty_eq (a :: phi) Gamma T T' -> tm_eq (a :: phi) Gamma f f' (equiv T B) ->
    ty_eq phi Gamma B B' -> ty_eq phi Gamma (TGlue a T f B) (TGlue a' T' f' B').
  Parameter Inline E_app : forall phi Gamma A B t t' u u',
    tm_eq phi Gamma t t' (TPi A B) -> tm_eq phi Gamma u u' A ->
    tm_eq phi Gamma (app t u) (app t' u') (ty_subst1 u B).
  Parameter Inline wf_glue_inv : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) ->
    wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\ has_ty (a :: phi) Gamma f (equiv T B).
End GlueJudgments.

Module Make (Import R : GlueJudgments).

(** [gen x] applies the library's [x] to the row's fields, so that each
    lemma below has the row's statement. *)
Local Notation gen x := (x cof entails cof_le ty tm ty_ren ty_subst1 TPi
  TSigma TGlue app fst equiv equiv_snd equiv_fun wf_ty has_ty ty_eq tm_eq
  equiv_def equiv_fun_def cof_le_swap ty_subst1_shift W_glue T_app T_fst
  TE_refl TE_glue E_refl E_app wf_ty_cof_le has_ty_cof_le wf_glue_inv).

(** * The function of an equivalence *)

Definition has_ty_equiv_app := gen Loquat.LibCubical.GlueTyping.has_ty_equiv_app.
Definition tm_eq_equiv_app := gen Loquat.LibCubical.GlueTyping.tm_eq_equiv_app.

(** * Glue *)

(** A Glue type is a Glue type on any equivalent cofibration. *)
Definition glue_cof_conv := gen Loquat.LibCubical.GlueTyping.glue_cof_conv.

End Make.
