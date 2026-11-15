(** The escape of validity for the Prop-valued logical relations of D3
    and D5, generic over the terms and over the relation: the relation
    of a valid context relates the identity substitution to itself in a
    well-formed context ([VCtx_id_prop]), so valid types and terms are
    reducible at the identity ([VTyEq_RedTyEq_prop],
    [VTmEq_RedTmEq_prop]). The relation's escape, its weakening of
    terms, and its relation of the last variable to itself are
    hypotheses, which each system proves of its own relation.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Properties.v at commit 9ca549d: its soundCtxId
    and idSubst (the identity substitution is valid), escapeValidTy
    and escapeValidTm. Moved here from D3's Validity/Escape.v and its
    copy in MLTTTarget, with the terms and the relation made
    parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments GenericProperties ValidityProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws WellWeakening.
Import UnscopedNotations.

Section ValidityEscapeProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
  Hypothesis tm_wk : forall {l Γ Δ t u A} (ρ : Δ ≤ Γ),
    [|- Δ] -> RedTmEq l Γ t u A A -> RedTmEq l Δ t⟨ρ⟩ u⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.
  (** The last variable is related to itself at a reducible type convertible to its own. *)
  Hypothesis var0 : forall {l Γ A A'}, RedTyEq l (A :: Γ) A' A' -> [A :: Γ |- A⟨↑⟩ ≅ A'] ->
    [Γ |- A] -> RedTmEq l (A :: Γ) (ids 0) (ids 0) A' A'.

  Local Notation VCtx := (VCtx RedTyEq RedTmEq).

  (** A valid context is well-formed, and its relation relates the
      identity substitution to itself. *)
  Lemma VCtx_id_prop {Γ S} : VCtx Γ S -> inhabited ([|- Γ]) /\ S Γ ids ids.
  Proof.
    intros h; induction h as [S hS|Γ A l S S' h [[wfΓ] hid] hA hS'].
    - split; [constructor; apply wfc_nil|apply hS; constructor; apply wfc_nil].
    - pose proof (hA _ _ _ hid) as hAid; rewrite subst_ids in hAid.
      destruct (escape_ty hAid) as [[tyA _ _]].
      assert (wfΓA : [|- A :: Γ]) by (apply wfc_cons; assumption).
      split; [constructor; exact wfΓA|].
      assert (htl : S (A :: Γ)%list (↑ >> ids) (↑ >> ids)).
      { refine (VCtx_ext_prop RedTyEq RedTmEq h
          (VCtx_wk_prop RedTyEq RedTmEq (@tm_wk) (wk1 (Γ := Γ) A) h wfΓA hid) _ _);
          intros n; refine (eq_trans (ren_as_subst _ _) _); rewrite subst_var;
          exact (f_equal ids (wk1_ren n)). }
      apply hS'; split; [exact htl|].
      pose proof (hA _ _ _ htl) as hA1.
      rewrite <- (ren_as_subst ↑ A) in hA1 |- *.
      destruct (escape_ty hA1) as [[_ _ cA1]].
      exact (var0 hA1 cA1 tyA).
  Qed.

  (** Valid types and terms are reducible, at the identity substitution. *)
  Lemma VTyEq_RedTyEq_prop {l Γ A B} : VTyEq RedTyEq RedTmEq l Γ A B -> RedTyEq l Γ A B.
  Proof.
    intros [S [h hAB]]; pose proof (hAB _ _ _ (proj2 (VCtx_id_prop h))) as hid.
    rewrite 2!subst_ids in hid; exact hid.
  Qed.

  Lemma VTmEq_RedTmEq_prop {l Γ t u A} : VTmEq RedTyEq RedTmEq l Γ t u A -> RedTmEq l Γ t u A A.
  Proof.
    intros [S [h htu]]; pose proof (proj2 (htu _ _ _ (proj2 (VCtx_id_prop h)))) as hid.
    rewrite 3!subst_ids in hid; exact hid.
  Qed.

End ValidityEscapeProp.
