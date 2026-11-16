(** Validity of D3's variables: a variable of a valid context is valid
    at its type, at the level at which the context's validity makes
    that type reducible. The theorem is an instance of LibLogRel's
    ValidityIntroVarProp.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Var.v at commit 9ca549d, by
    induction on the context's validity and on the variable's position.

    System: MLTTUniverses. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTUniverses.Validity Require Import Validity.
From Loquat.LibLogRel Require ValidityIntroVarProp.

Section Var.
  Context `{GenericTypingProperties}.

  Theorem VTmEq_var {Γ n A} :
    [||-v Γ] -> in_ctx Γ n A -> exists l, [Γ ||-v<l> tRel n : A].
  Proof. exact (ValidityIntroVarProp.VTmEq_var_prop RedTyEq RedTmEq). Qed.

End Var.
