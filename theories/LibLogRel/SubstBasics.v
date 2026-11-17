(** Well-typed substitutions under weakening and binders, for the
    systems built from LogRel-Coq, generic over the terms and over the
    judgments of one tag: a well-typed substitution stays well-typed
    when its target context is weakened or when it is lifted under a
    binder, the identity and single substitutions are well-typed, and a
    well-typed substitution is convertible to itself. The typing of a
    variable, the reflexivity of term conversion and the inversion of a
    context extension are hypotheses, the class SubstBaseProperties of
    LibLogRel's SubstProperties, of which each system gives an instance
    from its declarative rules.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/SubstConsequences.v at commit 9ca549d, its
    lemmas subst_wk, well_subst_up, id_subst and subst_refl;
    well_subst_lift and well_subst_single are written here. Moved here
    from TypingProperties/SubstConsequences.v of MLTT, MLTTSigmaId and
    MLTTSigmaId_WeakJ and TypingProperties/SubstitutionBasics.v and
    SubstitutionConv.v of MLTTUniverses and MLTTTarget, with the terms
    made a parameter, the substitution's laws rewritten in place of
    AutoSubst's tactics, and id_subst by induction on the context, the
    judgments being classes.

    System: LibLogRel. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils JudgmentNotations GenericJudgments
  GenericProperties TypingBaseProperties SubstProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  RawWeakening WellWeakening ContextAccess.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section SubstBasics.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}.

  (** The basic group of hypotheses: the typing of a variable, the
      inversion of a context extension, and the reflexivity of term
      conversion, among others. *)
  Context `{!SubstBaseProperties (term := term) (ta := ta)}.

  Lemma subst_wk {Γ Δ Δ'} (ρ : Δ' ≤ Δ) σ :
    [|- Δ'] -> [Δ |-s σ : Γ] -> [Δ' |-s σ⟨ρ⟩ : Γ].
  Proof.
    intros wfΔ'.
    induction 1 as [|σ Γ A hσ ih ht]; constructor.
    1: exact ih.
    cbn; eapply typing_meta_conv; [exact (ty_wk ρ wfΔ' ht)|].
    change (A[↑ >> fun n => (σ n)⟨wk_to_ren ρ.(wk)⟩] =
      A[↑ >> σ]⟨wk_to_ren ρ.(wk)⟩).
    rewrite ren_as_subst, subst_comp; apply subst_ext; intros n.
    apply ren_as_subst.
  Qed.

  Lemma well_subst_up {Γ Δ} A σ :
    [Δ |- A] -> [Δ |-s σ : Γ] -> [Δ ,, A |-s σ⟨↑⟩ : Γ].
  Proof.
    intros hA hσ.
    eapply (subst_wk (wk_step A wk_id)) in hσ.
    2: exact (wfc_cons (wfc_wft hA) hA).
    eapply well_subst_ext; [|exact hσ].
    intros n; cbn; apply ren_ext; exact wk1_ren.
  Qed.

  (** A well-typed substitution lifted under a binder. *)
  Lemma well_subst_lift {Γ Δ} A σ :
    [Δ |- A[σ]] -> [Δ |-s σ : Γ] ->
    [Δ ,, A[σ] |-s (ids var_zero .: σ⟨↑⟩) : Γ ,, A].
  Proof.
    intros hA hσ; constructor.
    1: exact (well_subst_up _ _ hA hσ).
    eapply typing_meta_conv.
    1: apply sbp_var; [exact (wfc_cons (wfc_wft hA) hA)|constructor].
    cbn; rewrite (ren_as_subst _ A[σ]), subst_comp; apply subst_ext.
    intros n; cbn; apply ren_as_subst.
  Qed.

  Lemma id_subst {Γ} : [|- Γ] -> [Γ |-s ids : Γ].
  Proof.
    induction Γ as [|A Γ ih]; intros wfΓ; constructor.
    - destruct (sbp_cons _ _ wfΓ) as [wfΓ' hA].
      eapply well_subst_ext; [|exact (well_subst_up A _ hA (ih wfΓ'))].
      intros n; cbn.
      change ((ids n)⟨↑⟩ = ids (↑ n)).
      now rewrite (ren_as_subst _ (ids n)), subst_var.
    - eapply typing_meta_conv; [apply sbp_var; [exact wfΓ|constructor]|].
      cbn; now rewrite ren_as_subst.
  Qed.

  (** The substitution of one term for the last variable. *)
  Lemma well_subst_single {Γ} A a :
    [|- Γ] -> [Γ |- a : A] -> [Γ |-s (a .: ids) : Γ ,, A].
  Proof.
    intros wfΓ ha; constructor.
    - eapply well_subst_ext; [|exact (id_subst wfΓ)]; now intros n.
    - cbn; eapply typing_meta_conv; [exact ha|].
      rewrite (subst_ext _ ids); [apply subst_ids|now intros n].
  Qed.

  (** A well-typed substitution is convertible to itself. *)
  Lemma subst_refl {Γ Δ σ} : [Γ |-s σ : Δ] -> [Γ |-s σ ≅ σ : Δ].
  Proof.
    induction 1; constructor; [assumption|now apply sbp_tmrefl].
  Qed.
End SubstBasics.
