(** Tools for the presupposition of the cubical rows' rules of Glue,
    generic over the terms and the judgments: the typing of the function
    of an equivalence at an argument, and its congruence; and a Glue
    type is equal to the Glue type on any equivalent cofibration. Each
    lemma takes C1a's entailment and order, the row's syntax, judgments
    and definitions, and the rules and lemmas its proof uses as
    arguments, every one of them in the order of the section below, so
    that a row takes a lemma as [gen x] with a notation [gen] that
    supplies them. The row's definitions are hypotheses that it proves
    by [eq_refl]. The inversion of a [glue], which inducts on the row's
    typing, stays in the row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's to C4's [GlueTyping.v] (CartesianGlue,
    CartesianCircle, CartesianUniverses), written for the rules of Glue
    types of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.11 (pp. 447–449).

    System: LibCubical. Layer: syntactic metatheory.
    Dependencies: Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section GlueTyping.

(** C1a's cofibrations, and its entailment and order. *)
Variables (cof : Type) (entails : list cof -> cof -> Prop)
  (cof_le : list cof -> list cof -> Prop).

(** The row's syntax, operations, judgments and definitions;
    [equiv_snd T B] is the type of the second component of an
    equivalence from [T] to [B]. *)
Variables (ty tm : Type)
  (ty_ren : (nat -> nat) -> ty -> ty) (ty_subst1 : tm -> ty -> ty)
  (TPi TSigma : ty -> ty -> ty) (TGlue : cof -> ty -> tm -> ty -> ty)
  (app : tm -> tm -> tm) (fst : tm -> tm)
  (equiv equiv_snd : ty -> ty -> ty) (equiv_fun : tm -> tm)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop).

(** The row's definitions, which it proves by [eq_refl]. *)
Hypotheses
  (equiv_def : forall T B, equiv T B = TSigma (TPi T (ty_ren S B)) (equiv_snd T B))
  (equiv_fun_def : forall f, equiv_fun f = fst f).

(** C1a's law of order, and the row's laws and rules. *)
Hypotheses
  (cof_le_swap : forall phi a a', entails (a' :: phi) a -> cof_le (a' :: phi) (a :: phi))
  (ty_subst1_shift : forall v B, ty_subst1 v (ty_ren S B) = B)
  (W_glue : forall phi Gamma a T f B,
    wf_ty phi Gamma B -> wf_ty (a :: phi) Gamma T -> has_ty (a :: phi) Gamma f (equiv T B) ->
    wf_ty phi Gamma (TGlue a T f B))
  (T_app : forall phi Gamma A B t u,
    has_ty phi Gamma t (TPi A B) -> has_ty phi Gamma u A -> has_ty phi Gamma (app t u) (ty_subst1 u B))
  (T_fst : forall phi Gamma A B t, has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (fst t) A)
  (TE_refl : forall phi Gamma A, wf_ty phi Gamma A -> ty_eq phi Gamma A A)
  (TE_glue : forall phi Gamma a a' T T' f f' B B',
    wf_ty phi Gamma (TGlue a T f B) -> entails (a :: phi) a' -> entails (a' :: phi) a ->
    ty_eq (a :: phi) Gamma T T' -> tm_eq (a :: phi) Gamma f f' (equiv T B) ->
    ty_eq phi Gamma B B' -> ty_eq phi Gamma (TGlue a T f B) (TGlue a' T' f' B'))
  (E_refl : forall phi Gamma t A, has_ty phi Gamma t A -> tm_eq phi Gamma t t A)
  (E_app : forall phi Gamma A B t t' u u',
    tm_eq phi Gamma t t' (TPi A B) -> tm_eq phi Gamma u u' A ->
    tm_eq phi Gamma (app t u) (app t' u') (ty_subst1 u B)).

(** The lemmas of the row's judgments that the proofs use. *)
Hypotheses
  (wf_ty_cof_le : forall phi Gamma A, wf_ty phi Gamma A ->
    forall psi, cof_le psi phi -> wf_ty psi Gamma A)
  (has_ty_cof_le : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall psi, cof_le psi phi -> has_ty psi Gamma t A)
  (wf_glue_inv : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) ->
    wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\ has_ty (a :: phi) Gamma f (equiv T B)).

(** * The function of an equivalence *)

Lemma has_ty_fst_equiv phi Gamma T B f :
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

End GlueTyping.
