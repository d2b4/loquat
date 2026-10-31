(** The Kan property of C3's gluing relation at one environment
    (GluingComAtLine.v's [glued_com_at]) at every line free of Glue
    types (Plain.v's [gfree]), by induction on the line's size from its
    cases at [bool] and the circle (GluingComAtLine.v), at path lines
    (GluingComAtPath.v), at Σ lines (GluingComAtSigma.v) and at Π lines
    (GluingComAtPi.v). Part (d6d4b3c4) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following C3's GluingCom.v, whose
    [glued_com_rule_all] proves the rule at every valid line in the
    glued judgments by the same induction, here at the level of values
    and without its case at Glue types, for the Kan operations of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComAtPi,
    CartesianCircle.GluingComAtPath, CartesianCircle.GluingComAtSigma,
    CartesianCircle.Plain,
    CartesianCircle.NormalForms, Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianCircle Require Export GluingComAtPi.
From Loquat.CartesianCircle Require Import GluingComAtPath GluingComAtSigma Plain NormalForms.

(** * The property at every line free of Glue types *)

Theorem glued_com_at_all A : gfree A -> glued_com_at A.
Proof.
  induction A as [A IH] using ty_size_ind; intros HA.
  destruct A as [| A B | A B | A a0 a1 | a T f B |]; cbn in HA.
  - exact glued_com_at_bool.
  - destruct HA as [HA HB].
    apply glued_com_at_pi; [| | intros u]; apply IH;
      rewrite ?gfree_dsubst, ?gfree_ren, ?gfree_subst; trivial; cbn [ty_size];
      rewrite ?ty_size_dsubst, ?ty_size_ren, ?ty_size_subst; lia.
  - destruct HA as [HA HB].
    apply glued_com_at_sigma; [| | intros u]; apply IH;
      unfold ty_subst1; rewrite ?gfree_dsubst, ?gfree_subst; trivial; cbn [ty_size];
      rewrite ?ty_size_dsubst, ?ty_size_subst; lia.
  - apply glued_com_at_path, IH; [cbn [ty_size]; rewrite ty_size_dsubst; lia | rewrite gfree_dsubst; exact HA].
  - contradiction.
  - exact glued_com_at_s1.
Qed.

(** * Examples *)

(** The property at the line of paths between functions on booleans. *)
Example glued_com_at_path_pi_bool : glued_com_at (TPath (TPi TBool TBool) (lam (var 0)) (lam (var 0))).
Proof. apply glued_com_at_all; cbn; tauto. Qed.
