(** The rule [T_com] of C3 in the glued judgments (GluingSemantic.v)
    at every valid line (GluingValid.v's [gline]), by induction on the
    size of the line: C2's GluingCom.v, from the cases at [bool] and
    at path lines (GluingComPath.v), at the circle (GluingS1Rules.v), at Σ lines (GluingComSigma.v), at
    Π lines (GluingComPi.v), and at Glue lines (GluingComGlueValid.v),
    which asks the rule at every valid line smaller than the Glue line.
    The other cases ask it at instances of the line's parts, of the
    same size as the parts, so the induction is on NormalForms.v's
    [ty_size], which substitutions and renamings keep. Part (d6d3) of
    C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingCom.v (CartesianGlue),
    with the circle's case, and through it C1c's GluingCom.v
    (CartesianPiSigma), for the Kan operation of Glue types of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.11 (pp. 448–449),
    toward Hu, Jang and Pientka, Normalization by evaluation for modal
    dependent type theory, JFP 33, 2023, §7.5 (Theorem 7.4, the
    fundamental theorem, p. 36).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComGlueValid,
    CartesianCircle.GluingS1Rules, CartesianCircle.NormalForms, Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianCircle Require Export GluingComGlueValid GluingS1Rules.
From Loquat.CartesianCircle Require Import NormalForms.

(** * The rule at every line *)

Theorem glued_com_rule_all A : forall phi Gamma, gline phi Gamma A -> glued_com_rule phi Gamma A.
Proof.
  induction A as [A IH] using ty_size_ind; intros phi Gamma HL.
  destruct A as [| A B | A B | A a0 a1 | a T f B |].
  - apply glued_com_rule_bool.
  - apply (glued_com_rule_pi _ _ _ _ HL); intros; apply IH; trivial; cbn [ty_size];
      rewrite ?ty_size_dsubst, ?ty_size_ren, ?ty_size_subst; lia.
  - apply (glued_com_rule_sigma _ _ _ _ HL); intros; apply IH; trivial; cbn [ty_size];
      rewrite ?ty_size_dsubst, ?ty_size_subst1; lia.
  - apply (glued_com_rule_path _ _ _ _ _ HL); intros; apply IH; trivial; cbn [ty_size];
      rewrite ty_size_dsubst; lia.
  - apply (glued_com_rule_glue _ _ _ _ _ _ HL); intros psi Delta A HA HA'; exact (IH _ HA _ _ HA').
  - intros r r' a t b HK Gt Gb; exact (glued_T_com_s1 _ _ _ _ _ _ _ HK Gt Gb).
Qed.
