(** The Kan property of C3's gluing relation at one environment
    (GluingComAtLine.v's [glued_com_at]) at every line, by induction on
    the line's size from its cases at [bool] and the circle
    (GluingComAtLine.v), at path lines (GluingComAtPath.v), at Σ lines
    (GluingComAtSigma.v), at Π lines (GluingComAtPi.v) and at Glue lines
    (GluingComAtGlue.v). Part (d6d4b3c4) of C3's Dec
    (docs/plans/c3-dec.md), at lines free of Glue types; at every line
    since part (l4c3c) of docs/plans/c3-plainness.md.

    Source: Written here, following C3's GluingCom.v, whose
    [glued_com_rule_all] proves the rule at every valid line in the
    glued judgments by the same induction, here at the level of values,
    for the Kan operations of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComAtPi,
    CartesianCircle.GluingComAtPath, CartesianCircle.GluingComAtSigma,
    CartesianCircle.GluingComAtGlue, CartesianCircle.NormalForms, Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianCircle Require Export GluingComAtPi.
From Loquat.CartesianCircle Require Import GluingComAtPath GluingComAtSigma GluingComAtGlue NormalForms.

(** * The property at every line *)

Theorem glued_com_at_all A : glued_com_at A.
Proof.
  induction A as [A IH] using ty_size_ind.
  destruct A as [| A B | A B | A a0 a1 | a T f B |].
  - exact glued_com_at_bool.
  - apply glued_com_at_pi; [| | intros u]; apply IH; cbn [ty_size];
      rewrite ?ty_size_dsubst, ?ty_size_ren, ?ty_size_subst; lia.
  - apply glued_com_at_sigma; [| | intros u]; apply IH;
      unfold ty_subst1; cbn [ty_size]; rewrite ?ty_size_dsubst, ?ty_size_subst; lia.
  - apply glued_com_at_path, IH; cbn [ty_size]; rewrite ty_size_dsubst; lia.
  - apply glued_com_at_glue; intros sigma; apply IH; cbn [ty_size]; rewrite ty_size_dsubst; lia.
  - exact glued_com_at_s1.
Qed.

(** * Examples *)

(** The property at the line of paths between functions on booleans. *)
Example glued_com_at_path_pi_bool : glued_com_at (TPath (TPi TBool TBool) (lam (var 0)) (lam (var 0))).
Proof. apply glued_com_at_all. Qed.
