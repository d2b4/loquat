(** The rule [T_com] of C1c in the glued judgments (GluingSemantic.v)
    at every valid line (GluingValid.v's [gline]). The proof is by
    induction on the size of the line, from the cases at [bool] and at
    path lines (GluingComPath.v), at Σ lines (GluingComSigma.v) and at
    Π lines (GluingComPi.v). Each case asks the rule at lines that are
    not subterms of the line but instances of its parts, of the same
    size as the parts: the path's line with its dimensions exchanged,
    the filler's line [A[dup dshift]], the domain weakened past an
    argument and the family's instances [B[u/x]] and [B[u · ↑]]; so
    the induction is on [Model.v]'s [ty_size], which substitutions and
    renamings keep.

    Source: Written here, following C1b's GluingCom.v (CartesianPaths),
    whose rule at every line ([rglue_com]) is by induction on the line,
    and C1c's NbeKanLineAll.v, which proves the Kan predicate of the
    completeness model at every valid line by induction on its size;
    toward Hu, Jang and Pientka, Normalization by evaluation for modal
    dependent type theory, JFP 33, 2023, §7.5 (Theorem 7.4, the
    fundamental theorem, p. 36, whose proof the paper leaves to its
    Agda development). The paper has no Kan operation.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingComPi, CartesianPiSigma.Model,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianPiSigma Require Export GluingComPi.
From Loquat.CartesianPiSigma Require Import Model.

(** * The rule at every line *)

Theorem glued_com_rule_all A : forall phi Gamma, gline phi Gamma A -> glued_com_rule phi Gamma A.
Proof.
  induction A as [A IH] using ty_size_ind; intros phi Gamma HL.
  destruct A as [| A B | A B | A a0 a1].
  - apply glued_com_rule_bool.
  - apply (glued_com_rule_pi _ _ _ _ HL); intros; apply IH; trivial; cbn [ty_size];
      rewrite ?ty_size_dsubst, ?ty_size_ren, ?ty_size_subst; lia.
  - apply (glued_com_rule_sigma _ _ _ _ HL); intros; apply IH; trivial; cbn [ty_size];
      rewrite ?ty_size_dsubst, ?ty_size_subst1; lia.
  - apply (glued_com_rule_path _ _ _ _ _ HL); intros; apply IH; trivial; cbn [ty_size];
      rewrite ty_size_dsubst; lia.
Qed.
