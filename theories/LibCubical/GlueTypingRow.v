(** Tools for the presupposition of the cubical rungs' rules of Glue,
    over any cubical rung's judgments: the typing of the function of an
    equivalence at an argument, and its congruence; and a Glue type is
    equal to the Glue type on any equivalent cofibration. A module type
    [GlueJudgments], `KanSystemsRow.v`'s [KanJudgments] with the row's
    syntax of Π, Σ and Glue types, its equivalences and the rules and
    laws the proofs use, and a functor [Make] over it, which proves the
    three lemmas at the row. A rung's `RowGlueTyping.v` gives the
    fields, and its `GlueTyping.v` includes [Make] at that row. The
    inversion of a [glue], which inducts on the row's typing, stays in
    the rung.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's to C5's [GlueTyping.v] (CartesianGlue,
    CartesianCircle, CartesianUniverses, CartesianTarget), written for
    the rules of Glue types of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.11, the rules of Glue types (p. 447). Folded
    from a section file of the shared library into this functor on
    2026-11-13 (owner decision of that day, decisions.md); the module
    type and functor follow the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibCubical Require KanSystemsRow.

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

(** * The function of an equivalence *)

Local Lemma has_ty_fst_equiv phi Gamma T B f :
  has_ty phi Gamma f (equiv T B) -> has_ty phi Gamma (equiv_fun f) (TPi T (ty_ren S B)).
Proof. rewrite equiv_def, equiv_fun_def; apply T_fst. Qed.

Lemma has_ty_equiv_app phi Gamma T B f g :
  has_ty phi Gamma f (equiv T B) -> has_ty phi Gamma g T ->
  has_ty phi Gamma (app (equiv_fun f) g) B.
Proof.
  intros Hf Hg; pose proof (T_app _ _ _ _ _ _ (has_ty_fst_equiv _ _ _ _ _ Hf) Hg) as H.
  now rewrite ty_subst1_shift in H.
Qed.

Lemma tm_eq_equiv_app phi Gamma T B f g g' :
  has_ty phi Gamma f (equiv T B) -> tm_eq phi Gamma g g' T ->
  tm_eq phi Gamma (app (equiv_fun f) g) (app (equiv_fun f) g') B.
Proof.
  intros Hf Hg.
  pose proof (E_app _ _ _ _ _ _ _ _ (E_refl _ _ _ _ (has_ty_fst_equiv _ _ _ _ _ Hf)) Hg) as H.
  now rewrite ty_subst1_shift in H.
Qed.

(** * Glue *)

(** A Glue type is a Glue type on any equivalent cofibration. *)
Lemma glue_cof_conv phi Gamma a a' T f B :
  wf_ty phi Gamma (TGlue a T f B) -> entails (a :: phi) a' -> entails (a' :: phi) a ->
  wf_ty phi Gamma (TGlue a' T f B) /\ ty_eq phi Gamma (TGlue a' T f B) (TGlue a T f B).
Proof.
  intros Hw Ha Ha'; destruct (wf_glue_inv _ _ _ _ _ _ Hw) as (HB & HT & Hf).
  assert (Hle : cof_le (a' :: phi) (a :: phi)) by exact (cof_le_swap _ _ _ Ha').
  assert (Hw' : wf_ty phi Gamma (TGlue a' T f B)).
  { apply W_glue; [exact HB | exact (wf_ty_cof_le _ _ _ HT _ Hle)
      | exact (has_ty_cof_le _ _ _ _ Hf _ Hle)]. }
  split; [exact Hw' |]; apply TE_glue; [exact Hw' | exact Ha' | exact Ha | | | now apply TE_refl].
  - apply TE_refl; exact (wf_ty_cof_le _ _ _ HT _ Hle).
  - apply E_refl; exact (has_ty_cof_le _ _ _ _ Hf _ Hle).
Qed.

End Make.
