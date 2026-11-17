(** Stability of the declarative judgments under context conversion,
    for the systems built from LogRel-Coq, generic over the terms and
    over the judgments of one tag: context conversion is reflexive on
    well-formed contexts, symmetric and transitive between them, the
    variables of convertible contexts have convertible types, the identity
    substitution goes from a context to any context convertible to it,
    and types, terms and their conversions stay derivable when their
    context is replaced by a convertible well-formed one, in particular
    at its last type. The four parts of the substitution theorem, the
    typing of a variable, the reflexivity of type conversion and the
    inversion of a context extension are hypotheses, in two groups,
    the classes SubstBaseProperties and SubstTheoremProperties of
    LibLogRel's SubstProperties, of which each system gives instances
    from its declarative rules: ctx_refl, conv_well_subst and
    in_ctx_conv_r take only the first.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/SubstConsequences.v at commit 9ca549d,
    its lemmas ctx_refl, _stability1 and _conv_well_subst and its
    section Stability (_stability, whose four parts are stability_ty
    to stability_tmeq here, and _convCtxSym),
    and from its section ConvCtx the proofs of ConvCtxTrans,
    in_ctx_conv_r and in_ctx_conv_l, as conv_ctx_trans, in_ctx_conv_r
    and in_ctx_conv_l here, with premises on the contexts. Moved here
    from TypingProperties/ConvCtx.v of the five systems below and from TypingProperties/SubstConsequences.v and
    Stability.v of MLTT, MLTTSigmaId and MLTTSigmaId_WeakJ and
    TypingProperties/Stability.v of MLTTUniverses and MLTTTarget, with
    the terms made a parameter, the substitution's laws rewritten in
    place of AutoSubst's tactics, and ctx_refl by induction on the
    context, the judgments being classes. The tactic eapply_stability1
    applies stability1 at a system's tag, its instances found first.

    System: LibLogRel. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils JudgmentNotations GenericJudgments
  GenericProperties TypingBaseProperties ConvTypeBaseProperties SubstProperties
  SubstBasics.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  WellWeakening ContextAccess.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

(** The hypotheses come in two groups, each a section: the basic ones,
    and the substitution theorem. Each lemma takes every hypothesis of
    the groups its proof uses, so that a system passes the same
    arguments to every lemma of a group. *)
#[local] Set Default Proof Using "All".

Section SubstStability.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}.

  (** The basic group: the typing of a variable, the inversion of a
      context extension and the reflexivity of type conversion. *)
  Context `{!SubstBaseProperties (term := term) (ta := ta)}.

  (** Context conversion is reflexive on well-formed contexts. *)
  Lemma ctx_refl {Γ} : [|- Γ] -> [|- Γ ≅ Γ].
  Proof.
    induction Γ as [|A Γ ih]; intros wfΓ; constructor.
    - exact (ih (fst (sbp_cons _ _ wfΓ))).
    - exact (sbp_tyrefl _ _ (snd (sbp_cons _ _ wfΓ))).
  Qed.

  (** The identity substitution between convertible contexts. *)
  Lemma conv_well_subst {Γ Δ} : [|- Γ] -> [|- Γ ≅ Δ] -> [Γ |-s ids : Δ].
  Proof.
    intros wfΓ h; induction h as [|Γ A Δ B h ih hAB]; constructor.
    - destruct (sbp_cons _ _ wfΓ) as [wfΓ' hA].
      eapply well_subst_ext; [|exact (well_subst_up A _ hA (ih wfΓ'))].
      intros n; cbn.
      change ((ids n)⟨↑⟩ = ids (↑ n)).
      now rewrite (ren_as_subst _ (ids n)), subst_var.
    - destruct (sbp_cons _ _ wfΓ) as [wfΓ' hA].
      eapply ty_conv; [apply sbp_var; [exact wfΓ|constructor]|].
      pose proof (convty_wk (wk1 (Γ := Γ) A) wfΓ hAB) as h'.
      assert (e : forall t, t⟨wk1 (Γ := Γ) A⟩ = t⟨↑⟩)
        by (intros t; apply ren_ext; exact wk1_ren).
      rewrite 2!e in h'; cbn.
      rewrite <- (ren_as_subst ↑ B); exact h'.
  Qed.

  (** The variables of convertible contexts have convertible types. *)
  Lemma in_ctx_conv_r {Γ' Γ n decl} : [|- Γ'] -> [|- Γ' ≅ Γ] -> in_ctx Γ n decl ->
    ∑ decl', in_ctx Γ' n decl' × [Γ' |- decl' ≅ decl].
  Proof.
    intros wfΓ' hconv hin; induction hin as [Γ d|Γ d d' n hin ih] in Γ', wfΓ', hconv |- *.
    all: inversion hconv as [|Γ'' A'' ? ? hΓ hA]; subst; clear hconv.
    all: assert (e : forall t, t⟨wk1 (Γ := Γ'') A''⟩ = t⟨↑⟩) by (intros t; apply ren_ext; exact wk1_ren).
    - exists A''⟨↑⟩; split; [constructor|].
      pose proof (convty_wk (wk1 (Γ := Γ'') A'') wfΓ' hA) as h; rewrite 2!e in h; exact h.
    - destruct (ih _ (fst (sbp_cons _ _ wfΓ')) hΓ) as [d'' [hin' hd]].
      exists d''⟨↑⟩; split; [now constructor|].
      pose proof (convty_wk (wk1 (Γ := Γ'') A'') wfΓ' hd) as h; rewrite 2!e in h; exact h.
  Qed.

  Section Subst.

  (** The substitution group: the substitution theorem at each
      judgment. *)
  Context `{!SubstTheoremProperties (term := term) (ta := ta)}.

  (** Stability of the four judgments under context conversion, the
      target context well-formed. *)
  Lemma stability_ty {Γ A} : [Γ |- A] ->
    forall Δ, [|- Δ] -> [|- Δ ≅ Γ] -> [Δ |- A].
  Proof.
    intros h Δ wfΔ hΔ; pose proof (sbp_ty _ _ _ _ wfΔ (conv_well_subst wfΔ hΔ) h) as h'.
    now rewrite subst_ids in h'.
  Qed.

  Lemma stability_tm {Γ A t} : [Γ |- t : A] ->
    forall Δ, [|- Δ] -> [|- Δ ≅ Γ] -> [Δ |- t : A].
  Proof.
    intros h Δ wfΔ hΔ; pose proof (sbp_tm _ _ _ _ _ wfΔ (conv_well_subst wfΔ hΔ) h) as h'.
    now rewrite 2!subst_ids in h'.
  Qed.

  Lemma stability_tyeq {Γ A B} : [Γ |- A ≅ B] ->
    forall Δ, [|- Δ] -> [|- Δ ≅ Γ] -> [Δ |- A ≅ B].
  Proof.
    intros h Δ wfΔ hΔ; pose proof (sbp_tyeq _ _ _ _ _ wfΔ (conv_well_subst wfΔ hΔ) h) as h'.
    now rewrite 2!subst_ids in h'.
  Qed.

  Lemma stability_tmeq {Γ A t u} : [Γ |- t ≅ u : A] ->
    forall Δ, [|- Δ] -> [|- Δ ≅ Γ] -> [Δ |- t ≅ u : A].
  Proof.
    intros h Δ wfΔ hΔ; pose proof (sbp_tmeq _ _ _ _ _ _ wfΔ (conv_well_subst wfΔ hΔ) h) as h'.
    now rewrite 3!subst_ids in h'.
  Qed.

  (** Context conversion is symmetric between well-formed contexts. *)
  Lemma conv_ctx_sym {Γ Δ} : [|- Δ] -> [|- Γ] -> [|- Δ ≅ Γ] -> [|- Γ ≅ Δ].
  Proof.
    intros wfΔ wfΓ h; induction h as [|Δ A Γ B h ih hAB] in wfΔ, wfΓ |- *.
    1: constructor.
    destruct (sbp_cons _ _ wfΔ) as [wfΔ' _], (sbp_cons _ _ wfΓ) as [wfΓ' _].
    pose proof (ih wfΔ' wfΓ') as ih'.
    constructor; [exact ih'|].
    apply (stability_tyeq (Γ := Δ)); [now symmetry|exact wfΓ'|exact ih'].
  Qed.

  (** Context conversion is transitive from a well-formed context. *)
  Lemma conv_ctx_trans {Γ1 Γ2 Γ3} : [|- Γ1] -> [|- Γ1 ≅ Γ2] -> [|- Γ2 ≅ Γ3] -> [|- Γ1 ≅ Γ3].
  Proof.
    intros wfΓ1 h1 h2; induction h1 as [|Γ1 A1 Γ2 A2 h1 ih hA] in Γ3, wfΓ1, h2 |- *.
    all: inversion h2 as [|? ? Γ3' A3 h2' hA']; subst; clear h2.
    1: constructor.
    destruct (sbp_cons _ _ wfΓ1) as [wfΓ1' _].
    constructor; [exact (ih _ wfΓ1' h2')|].
    etransitivity; [exact hA|].
    exact (stability_tyeq hA' _ wfΓ1' h1).
  Qed.

  Lemma in_ctx_conv_l {Γ' Γ n decl'} : [|- Γ'] -> [|- Γ] -> [|- Γ' ≅ Γ] -> in_ctx Γ' n decl' ->
    ∑ decl, in_ctx Γ n decl × [Γ' |- decl' ≅ decl].
  Proof.
    intros wfΓ' wfΓ h hin.
    destruct (in_ctx_conv_r wfΓ (conv_ctx_sym wfΓ' wfΓ h) hin) as [d [hin' hd]].
    exists d; split; [exact hin'|].
    symmetry; exact (stability_tyeq hd _ wfΓ' h).
  Qed.

  (** Changing the last type of a context to a convertible one. *)
  Theorem stability1 {Γ A A'} : [Γ |- A] -> [Γ |- A ≅ A'] ->
    (forall T, [Γ,, A' |- T] -> [Γ,, A |- T]) ×
    (forall T t, [Γ,, A' |- t : T] -> [Γ,, A |- t : T]) ×
    (forall T T', [Γ,, A' |- T ≅ T'] -> [Γ,, A |- T ≅ T']) ×
    (forall T t u, [Γ,, A' |- t ≅ u : T] -> [Γ,, A |- t ≅ u : T]).
  Proof.
    intros hA hAA'; pose proof (wfc_wft hA) as wfΓ.
    pose proof (wfc_cons wfΓ hA) as wfΓA.
    assert (hc : [|- Γ,, A ≅ Γ,, A']) by (constructor; [exact (ctx_refl wfΓ)|exact hAA']).
    refine (_, _, _, _); intros * h.
    - exact (stability_ty h _ wfΓA hc).
    - exact (stability_tm h _ wfΓA hc).
    - exact (stability_tyeq h _ wfΓA hc).
    - exact (stability_tmeq h _ wfΓA hc).
  Qed.

  End Subst.
End SubstStability.

(** [eapply stability1] at a system's tag [ta], its instances found
    first: applied directly, the evars of its classes would unify with
    the inductive judgments that [econstructor] leaves in a goal, and
    no instance would then be found for them. *)
Ltac eapply_stability1 ta :=
  let hs := fresh "hs" in
  epose proof (stability1 (ta := ta)) as hs; eapply hs; clear hs.
