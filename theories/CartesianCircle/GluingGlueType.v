(** The rule of Glue type formation in the semantic judgments of C3's
    gluing relation (GluingSemantic.v), for the glued fundamental lemma.
    The relation's clause at Glue types (GluingTypes.v) reads the type's
    cofibration at the stage, which is the instance's own; where it
    holds, it asks [T] glued and the equivalence's function glued at [T
    → B], which the equivalence's gluing gives through its first
    projection (GluingPiSigma.v's [glued_T_fst]). Part (d6d3) of C3's
    Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingGlueType.v
    (CartesianGlue), unchanged but for its imports, and through it by
    the clause at Glue types of C2's glued types (GluingTypes.v) and the
    rule [W_glue] of Typing.v, which follows Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.11 (pp. 448–449); the semantic judgments
    after Hu, Jang and Pientka, Normalization by evaluation for modal
    dependent type theory, JFP 33, 2023, §7.4 (Definition 7.5, p. 36).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingGlue, CartesianCircle.GluingPiSigma,
    CartesianCircle.Injectivity, CartesianInterval.Entailment,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Entailment Decision.
From Loquat.CartesianCircle Require Export GluingGlue.
From Loquat.CartesianCircle Require Import GluingPiSigma Injectivity.
Import ListNotations.

(** * The rule of Glue types *)

Lemma glued_W_glue phi Gamma a T f B :
  wf_ty phi Gamma (TGlue a T f B) ->
  glued_wf_ty (a :: phi) Gamma T -> glued_has_ty (a :: phi) Gamma f (equiv T B) ->
  glued_wf_ty phi Gamma B -> glued_wf_ty phi Gamma (TGlue a T f B).
Proof.
  intros HW GT Gf GB; destruct (wf_glue_inv _ _ _ _ _ _ HW) as (_ & _ & Hf).
  pose proof (glued_T_fst _ _ _ _ _ Gf (T_fst _ _ _ _ _ Hf)) as Gf1.
  apply glued_wf_ty_intro; intros Delta tau rho delta Hg.
  cbn [shape_of ty_dsubst ty_subst rglued_ty].
  split; [exact (glued_env_wf_ty _ _ _ _ _ _ Hg _ HW) |].
  split; [apply entails_head | split; [apply entails_head |]].
  split; [exact (glued_ty_base _ _ _ _ _ _ (GB _ _ _ _ Hg)) |].
  destruct (decide [] (csubst delta a)) eqn:Ed; [| exact I].
  pose proof (glued_env_cof _ _ _ _ _ _ _ Hg Ed) as Hg'.
  split; [exact (glued_ty_base _ _ _ _ _ _ (GT _ _ _ _ Hg')) |].
  intros n; pose proof (glued_at _ _ _ _ _ _ _ _ (S n) Gf1 Hg') as G.
  cbn [shape_of ty_dsubst ty_subst tm_dsubst tm_subst eval] in G.
  rewrite shape_of_ren, ty_dsubst_ren, ty_subst_up_shift in G; exact G.
Qed.
