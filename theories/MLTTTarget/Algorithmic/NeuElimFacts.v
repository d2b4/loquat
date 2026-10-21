(** The declarative facts that the neutral conversion of J and of the
    eliminator of sums needs, read off the typing of both sides: the
    annotations and motives are convertible, the branches of the
    right-hand side are typed at the left-hand side's motive, and so
    are the output types. The stability, symmetry and transitivity of
    D5's algorithmic conversion use them, as D5's checker will.

    Source: Written here, for MLTTTarget.Algorithmic.ConvConv,
    ConvSymmetry and ConvTransitivity, whose D2 counterparts, adapted
    from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvPER.v at commit 9ca549d, read these
    facts off D2's bundled invariants. The file is D3's
    MLTTUniverses.Algorithmic.NeuElimFacts, with the eliminator of sums.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.DeclarativeInduction,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.SubstitutionConv,
    MLTTTarget.TypingProperties.Boundary,
    MLTTTarget.TypingProperties.TypeConstructors,
    MLTTTarget.TypingProperties.Stability,
    MLTTTarget.TypingProperties.ConvCtx,
    MLTTTarget.TypingProperties.TypeUniqueness,
    MLTTTarget.Algorithmic.ConvSoundness,
    MLTTTarget.Algorithmic.ConvConvBasics.

    License: MIT; written here. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  DeclarativeBoundaries SubstitutionConv Boundary TypeConstructors Stability ConvCtx
  TypeUniqueness.
From Loquat.MLTTTarget.Algorithmic Require Import ConvSoundness ConvConvBasics.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** J: the annotations and the scrutinees are convertible, and so are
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

(** J: the motives are convertible, the right-hand side's branch is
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

(** The eliminator of sums: the annotations and the scrutinees are
    convertible, and the right-hand side's motive is well-formed in the
    left-hand side's context. *)
Lemma sumElim_neu_ctx {Γ A A' A'' B B' B'' P P' hl hl' hr hr' s s'} :
  [Γ |-[al] s ~h s' ▹ tSum A'' B''] ->
  inhabited (well_typed (ta := de) Γ (tSumElim A B P hl hr s)) ->
  inhabited (well_typed (ta := de) Γ (tSumElim A' B' P' hl' hr' s')) ->
  inhabited ([× [Γ |-[de] A ≅ A'], [Γ |-[de] B ≅ B'], [Γ |-[de] s ≅ s' : tSum A B] &
    [Γ,, tSum A B |-[de] P']]).
Proof.
  intros ds [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wA wB wP wl wr ws] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wA' wB' wP' wl' wr' ws'] & _)].
  destruct (neu_red_sound ds ltac:(constructor; now eexists)
    ltac:(constructor; now eexists)) as [cs].
  destruct (boundary_tm_conv_l cs) as [hs1], (boundary_tm_conv_r cs) as [hs2].
  destruct (type_uniq hs1 ws) as [e1], (type_uniq hs2 ws') as [e2].
  destruct (sum_ty_inj e1) as [[a1 b1]], (sum_ty_inj e2) as [[a2 b2]].
  pose proof (cA := TypeTrans (TypeSym a1) a2).
  pose proof (cB := TypeTrans (TypeSym b1) b2).
  destruct (fst (stability1 _ _ _ (TypeSumCong cA cB)) _ wP') as [wP''].
  constructor; split; tea.
  exact (TermConv cs e1).
Qed.

(** The eliminator of sums: the motives are convertible, the branches
    of the right-hand side are typed in the left-hand side's contexts,
    at its motive, and so are the output types. *)
Lemma sumElim_neu_facts {Γ A A' A'' B B' B'' P P' hl hl' hr hr' s s'} :
  [Γ |-[al] s ~h s' ▹ tSum A'' B''] ->
  [Γ,, tSum A B |-[al] P ≅ P'] ->
  inhabited (well_typed (ta := de) Γ (tSumElim A B P hl hr s)) ->
  inhabited (well_typed (ta := de) Γ (tSumElim A' B' P' hl' hr' s')) ->
  inhabited ([× well_typed (ta := de) Γ s, well_typed (ta := de) Γ s',
    [Γ |-[de] A ≅ A'], [Γ |-[de] B ≅ B'], [Γ |-[de] P[s..] ≅ P'[s'..]],
    [Γ,, tSum A B |-[de] P], [Γ,, tSum A B |-[de] P'] &
    [× [Γ,, tSum A' B' |-[de] P'],
       [Γ,, A |-[de] hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑],
       [Γ,, A |-[de] hl' : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑],
       [Γ,, A |-[de] P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ ≅
         P'[tInl A'⟨↑⟩ B'⟨↑⟩ (tRel 0)]⇑],
       [Γ,, B |-[de] hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑],
       [Γ,, B |-[de] hr' : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] &
       [Γ,, B |-[de] P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ ≅
         P'[tInr A'⟨↑⟩ B'⟨↑⟩ (tRel 0)]⇑]]]).
Proof.
  intros ds dP wt wt'.
  destruct (sumElim_neu_ctx ds wt wt') as [[cA cB cs wP'']].
  destruct wt as [[T hT]], wt' as [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wA wB wP wl wr ws] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wA' wB' wP' wl' wr' ws'] & _)].
  destruct (algo_conv_sound_ty _ _ _ wP wP'' dP) as [cP].
  pose proof (wΓ := boundary_tm_ctx ws).
  destruct (fst (snd (snd (typing_subst_conv (concons wΓ wA)
    (sumElim_inl_conv_subst wA wB cA cB)))) _ _ cP) as [cl0].
  destruct (fst (snd (snd (typing_subst_conv (concons wΓ wB)
    (sumElim_inr_conv_subst wA wB cA cB)))) _ _ cP) as [cr0].
  destruct (fst (snd (stability1 _ _ _ cA)) _ _ wl') as [wl''].
  destruct (fst (snd (stability1 _ _ _ cB)) _ _ wr') as [wr''].
  destruct (fst (snd (snd (typing_subst1_conv _ _ _ _ cs))) _ _ cP)
    as [cPs].
  constructor; split; try (now eexists); tea.
  split; first [eassumption
    |exact (wfTermConv wl'' (TypeSym cl0))|exact (wfTermConv wr'' (TypeSym cr0))].
Qed.
