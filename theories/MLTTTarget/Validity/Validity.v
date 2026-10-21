(** Validity for D5: a valid context carries a relation on pairs of
    substitutions into it (VCtx), and valid types and terms are
    reducibly convertible and equal under related substitutions (VTyEq,
    VTmEq). D1 and D2 take their validity from LogRel-Coq; D5's, as
    D3's, is in [Prop] and homogeneous in contexts, as its relation is.
    These are the judgments the fundamental lemma proves.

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
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    LibLogRel.NotationsLogRel.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.

(** A relation on pairs of substitutions into the context of its first
    argument. *)
Definition SubstRel := context -> (nat -> term) -> (nat -> term) -> Prop.

Section Validity.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  (** [VCtx Γ S]: [Γ] is valid, and [S] relates the substitutions
      that its validity relates. The empty context relates any two
      substitutions into a well-formed context; [Γ ,, A] relates two
      substitutions when their tails are related and their heads are
      reducibly equal at [A] under the left tail, [A] being reducible
      at some level under related tails. *)
  Inductive VCtx : context -> SubstRel -> Prop :=
  | VCtxNil {S : SubstRel} :
      (forall Δ σ σ', S Δ σ σ' <-> inhabited ([|- Δ])) ->
      VCtx ε S
  | VCtxCons {Γ A l} {S S' : SubstRel} :
      VCtx Γ S ->
      (forall Δ σ σ', S Δ σ σ' -> [Δ ||-<l> A[σ] ≅ A[σ']]) ->
      (forall Δ σ σ', S' Δ σ σ' <->
        S Δ (↑ >> σ) (↑ >> σ') /\ [Δ ||-<l> σ 0 ≅ σ' 0 : A[↑ >> σ]]) ->
      VCtx (Γ ,, A) S'.

  (** Valid contexts, and reducibly convertible types and reducibly
      equal terms under related substitutions. *)
  Definition VCtxOk (Γ : context) : Prop := exists S, VCtx Γ S.

  Definition VTyEq (l : nat) (Γ : context) (A B : term) : Prop :=
    exists S, VCtx Γ S /\
      forall Δ σ σ', S Δ σ σ' -> [Δ ||-<l> A[σ] ≅ B[σ']].

  Definition VTmEq (l : nat) (Γ : context) (t u A : term) : Prop :=
    exists S, VCtx Γ S /\
      forall Δ σ σ', S Δ σ σ' ->
        [Δ ||-<l> A[σ] ≅ A[σ']] /\ [Δ ||-<l> t[σ] ≅ u[σ'] : A[σ]].

  (** The empty context is valid. *)
  Example valid_empty : VCtxOk ε.
  Proof. exists (fun Δ _ _ => inhabited ([|- Δ])); constructor; reflexivity. Qed.

End Validity.

Notation "[||-v Γ ]" := (VCtxOk Γ) : typing_scope.
Notation "[ Γ ||-v< l > A ≅ B ]" := (VTyEq l Γ A B)
  (at level 0, Γ, l, A, B at level 50) : typing_scope.
Notation "[ Γ ||-v< l > A ]" := (VTyEq l Γ A A) : typing_scope.
Notation "[ Γ ||-v< l > t ≅ u : A ]" := (VTmEq l Γ t u A)
  (at level 0, Γ, l, t, u, A at level 50) : typing_scope.
Notation "[ Γ ||-v< l > t : A ]" := (VTmEq l Γ t t A) : typing_scope.
