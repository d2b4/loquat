(** The declarative facts that the neutral conversion of J needs, read
    off the typing of both sides: the annotations and motives are
    convertible, the branch of the right-hand side is typed at the
    left-hand side's motive, and so are the output types. The
    stability, symmetry and transitivity of D3's algorithmic conversion
    use them, and so does its checker.

    Source: Written here, for MLTTUniverses.Algorithmic.ConvConv,
    ConvSymmetry and ConvTransitivity, whose D2 counterparts, adapted
    from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvPER.v at commit 9ca549d, read these
    facts off D2's bundled invariants.

    System: MLTTUniverses. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTUniverses.Syntax.All,
    MLTTUniverses.GenericAll, MLTTUniverses.DeclarativeTyping,
    MLTTUniverses.DeclarativeInstances,
    MLTTUniverses.DeclarativeInduction,
    MLTTUniverses.AlgorithmicJudgments,
    MLTTUniverses.AlgorithmicInstances,
    MLTTUniverses.TypingProperties.DeclarativeBoundaries,
    MLTTUniverses.TypingProperties.SubstitutionConv,
    MLTTUniverses.TypingProperties.Boundary,
    MLTTUniverses.TypingProperties.TypeConstructors,
    MLTTUniverses.TypingProperties.Stability,
    MLTTUniverses.TypingProperties.ConvCtx,
    MLTTUniverses.TypingProperties.TypeUniqueness,
    MLTTUniverses.Algorithmic.ConvSoundness,
    MLTTUniverses.Algorithmic.ConvConvBasics.

    License: MIT; written here. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTUniverses.TypingProperties Require Import
  DeclarativeBoundaries SubstitutionConv Boundary TypeConstructors Stability ConvCtx
  TypeUniqueness.
From Loquat.MLTTUniverses.Algorithmic Require Import ConvSoundness ConvConvBasics.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** The annotations and the scrutinees are convertible, and so are
    the contexts of the motives. *)
Lemma idElim_neu_ctx {Γ A A' A'' x x' x'' P P' hr hr' y y' y'' e e'} :
  [Γ |-[al] e ~h e' ▹ tId A'' x'' y''] ->
  inhabited (well_typed (ta := de) Γ (tIdElim A x P hr y e)) ->
  inhabited (well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e')) ->
  inhabited ([× [Γ |-[de] A ≅ A'], [Γ |-[de] x ≅ x' : A], [Γ |-[de] y ≅ y' : A],
    [Γ |-[de] e ≅ e' : tId A x y],
    [|-[de] (Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) ≅
      (Γ,, A'),, tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0)] &
    [(Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[de] P']]).
Proof.
  intros dE [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wA wx wP wr wy we] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wA' wx' wP' wr' wy' we'] & _)].
  destruct (neu_red_sound dE ltac:(constructor; now eexists)
    ltac:(constructor; now eexists)) as [ce].
  destruct (boundary_tm_conv_l ce) as [he1], (boundary_tm_conv_r ce) as [he2].
  destruct (type_uniq he1 we) as [e1], (type_uniq he2 we') as [e2].
  destruct (id_ty_inj e1) as [[a1 x1 y1]], (id_ty_inj e2) as [[a2 x2 y2]].
  pose proof (cA := TypeTrans (TypeSym a1) a2).
  pose proof (cx := TermConv (TermTrans (TermSym x1) x2) a1).
  pose proof (cy := TermConv (TermTrans (TermSym y1) y2) a1).
  pose proof (wΓ := boundary_tm_ctx wx).
  destruct (idElimMotiveCtxConv (ctx_refl Γ wΓ) (TypeSym cA)
    (TermConv (TermSym cx) cA)) as [cΓ].
  destruct stability as (_ & sTy & _).
  destruct (sTy _ _ wP' _ cΓ) as [wP''].
  constructor; split; tea.
  exact (TermConv ce e1).
Qed.

(** The motives are convertible, the right-hand side's branch is
    typed at the left-hand side's motive, and so are the output types. *)
Lemma idElim_neu_facts {Γ A A' A'' x x' x'' P P' hr hr' y y' y'' e e'} :
  [Γ |-[al] e ~h e' ▹ tId A'' x'' y''] ->
  [(Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[al] P ≅ P'] ->
  inhabited (well_typed (ta := de) Γ (tIdElim A x P hr y e)) ->
  inhabited (well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e')) ->
  inhabited ([× well_typed (ta := de) Γ e, well_typed (ta := de) Γ e',
    [Γ |-[de] A ≅ A'], [Γ |-[de] x ≅ x' : A],
    [|-[de] (Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) ≅
      (Γ,, A'),, tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0)],
    [Γ |-[de] P[e .: y..] ≅ P'[e' .: y'..]] &
    [× [(Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[de] P],
       [(Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[de] P'],
       [(Γ,, A'),, tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0) |-[de] P'],
       [Γ |-[de] hr : P[tRefl A x .: x..]],
       [Γ |-[de] hr' : P'[tRefl A' x' .: x'..]],
       [Γ |-[de] hr' : P[tRefl A x .: x..]] &
       [Γ |-[de] P[tRefl A x .: x..] ≅ P'[tRefl A' x' .: x'..]]]]).
Proof.
  intros dE dP wt wt'.
  destruct (idElim_neu_ctx dE wt wt') as [[cA cx cy ce cΓ wP'']].
  destruct wt as [[T hT]], wt' as [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wA wx wP wr wy we] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wA' wx' wP' wr' wy' we'] & _)].
  pose proof (wΓ := boundary_tm_ctx wx).
  destruct (algo_conv_sound_ty _ _ _ wP wP'' dP) as [cP].
  pose proof (hs := idElim_conv_subst wΓ cx (TermReflCong cA cx)).
  destruct (fst (snd (snd (typing_subst_conv wΓ hs))) _ _ cP) as [cr0].
  pose proof (he := idElim_conv_subst wΓ cy ce).
  destruct (fst (snd (snd (typing_subst_conv wΓ he))) _ _ cP) as [cPe].
  constructor; split; try (now eexists); tea.
  split; tea; now eapply wfTermConv, TypeSym.
Qed.
