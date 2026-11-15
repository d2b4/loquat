(** Validity for D5: a valid context carries a relation on pairs of
    substitutions into it (VCtx), and valid types and terms are
    reducibly convertible and equal under related substitutions (VTyEq,
    VTmEq). D1 and D2 take their validity from LogRel-Coq; D5's, as
    D3's, is in [Prop] and homogeneous in contexts, as its relation is.
    These are the judgments the fundamental lemma proves. They are
    LibLogRel's ValidityProp.v at D5's relation.

    Source: Written here, following McTT (Jang, Gaulin, Hu and Pientka,
    McTT: A Verified Kernel for a Proof Assistant, ICFP 2025) at commit
    2643df3: theories/Core/Semantic/PER/Definitions.v, its per_ctx_env,
    whose environment relation is given as an argument up to
    equivalence and extended by a head related at the context's last
    type, and theories/Core/Completeness/LogicalRelation/Definitions.v,
    its rel_exp_under_ctx. Here the relation relates substitutions into
    a well-formed context, Kripke-style, and a context is related to
    itself only, as D5's relation is homogeneous in contexts.

    The file is D3's MLTTUniverses.Validity.Validity,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.LibLogRel Require ValidityProp.

(** LibLogRel's validity (ValidityProp.v), at Def.v's relation: a relation
    on pairs of substitutions into the context of its first argument;
    valid contexts with their relations; and reducibly convertible types
    and reducibly equal terms under related substitutions. *)
Notation SubstRel := (@ValidityProp.SubstRel term).
Notation VCtx := (ValidityProp.VCtx RedTyEq RedTmEq).
Notation VCtxNil := (ValidityProp.VCtxNil RedTyEq RedTmEq).
Notation VCtxCons := (ValidityProp.VCtxCons RedTyEq RedTmEq).
Notation VCtxOk := (ValidityProp.VCtxOk RedTyEq RedTmEq).
Notation VTyEq := (ValidityProp.VTyEq RedTyEq RedTmEq).
Notation VTmEq := (ValidityProp.VTmEq RedTyEq RedTmEq).

Section Validity.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  (** The empty context is valid. *)
  Example valid_empty : VCtxOk ε.
  Proof. exact (ValidityProp.valid_empty_prop RedTyEq RedTmEq). Qed.

End Validity.

Notation "[||-v Γ ]" := (VCtxOk Γ) : typing_scope.
Notation "[ Γ ||-v< l > A ≅ B ]" := (VTyEq l Γ A B)
  (at level 0, Γ, l, A, B at level 50) : typing_scope.
Notation "[ Γ ||-v< l > A ]" := (VTyEq l Γ A A) : typing_scope.
Notation "[ Γ ||-v< l > t ≅ u : A ]" := (VTmEq l Γ t u A)
  (at level 0, Γ, l, t, u, A at level 50) : typing_scope.
Notation "[ Γ ||-v< l > t : A ]" := (VTmEq l Γ t t A) : typing_scope.
