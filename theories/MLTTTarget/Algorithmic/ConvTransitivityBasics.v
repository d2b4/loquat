(** Tools for the transitivity of D5's algorithmic conversion
    (MLTTTarget.Algorithmic.ConvTransitivity): algorithmic
    derivations moved to a convertible context, the declarative facts
    that J's neutral conversion needs, the convertibility of the output
    types of chained neutral conversions, and a tactic discarding the
    cases of an inversion whose neutral is not one.

    Source: Written here, for MLTTTarget.Algorithmic.ConvTransitivity,
    whose D2 counterpart, adapted from LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), file theories/Algorithmic/TypedConvPER.v at commit
    9ca549d, reads these facts off D2's bundled invariants. The file is
    D3's MLTTUniverses.Algorithmic.ConvTransitivityBasics, with the
    facts that the eliminator of sums needs added.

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
    MLTTTarget.Algorithmic.ConvConvBasics,
    MLTTTarget.Algorithmic.ConvConv,
    MLTTTarget.Algorithmic.ConvSymmetry.

    License: MIT; written here. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  DeclarativeBoundaries SubstitutionConv Boundary TypeConstructors Stability ConvCtx
  TypeUniqueness.
From Loquat.MLTTTarget.Algorithmic Require Import ConvSoundness ConvConvBasics
  ConvConv ConvSymmetry.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** ** Moving a derivation to a convertible context *)

Lemma algo_conv_ty_ctx {Γ Γ' A B} :
  [Γ |-[al] A ≅ B] -> inhabited ([|-[de] Γ' ≅ Γ]) ->
  inhabited ([Γ |-[de] A]) -> inhabited ([Γ |-[de] B]) -> [Γ' |-[al] A ≅ B].
Proof. intros d; exact (fst algo_conv_conv _ _ _ d _). Qed.

Lemma algo_conv_tm_ctx {Γ Γ' A t u} :
  [Γ |-[al] t ≅ u : A] -> inhabited ([|-[de] Γ' ≅ Γ]) ->
  inhabited ([Γ |-[de] t : A]) -> inhabited ([Γ |-[de] u : A]) ->
  [Γ' |-[al] t ≅ u : A].
Proof.
  intros d hΓ ht hu.
  apply (fst (snd (snd (snd (snd algo_conv_conv)))) _ _ _ _ d); tea.
  apply (stab_refl hΓ); destruct ht as [ht]; exact (boundary_tm ht).
Qed.

(** A term conversion moved to a convertible context and retyped there. *)
Lemma algo_conv_tm_move {Γ Γ' A A' t u} :
  [Γ |-[al] t ≅ u : A] -> inhabited ([|-[de] Γ' ≅ Γ]) ->
  inhabited ([Γ |-[de] t : A]) -> inhabited ([Γ |-[de] u : A]) ->
  inhabited ([Γ' |-[de] A ≅ A']) -> [Γ' |-[al] t ≅ u : A'].
Proof.
  intros d hΓ ht hu c.
  eapply algo_conv_retype; [exact (algo_conv_tm_ctx d hΓ ht hu)|exact c|..].
  - exact (stab_tm hΓ ht).
  - exact (stab_tm hΓ hu).
Qed.

Lemma ctx_cons_conv {Γ A A'} :
  inhabited ([Γ |-[de] A ≅ A']) -> inhabited ([|-[de] Γ,, A ≅ Γ,, A']).
Proof.
  intros [c]; apply conv_ctx_cons_conv; [|now constructor].
  destruct (boundary_ty_conv_l c) as [wA].
  constructor; exact (ctx_refl _ (boundary_ty_ctx wA)).
Qed.

(** ** Facts about neutrals *)

(** The declarative facts that J's neutral conversion needs, read off
    the typing of both sides. *)
Lemma idElim_neu_facts {Γ A A' A'' x x' x'' P P' hr hr' y y' y'' e e'} :
  [Γ |-[al] e ~h e' ▹ tId A'' x'' y''] ->
  [(Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[al] P ≅ P'] ->
  inhabited (well_typed (ta := de) Γ (tIdElim A x P hr y e)) ->
  inhabited (well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e')) ->
  inhabited ([× well_typed (ta := de) Γ e, well_typed (ta := de) Γ e',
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
  intros dE dP [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wA wx wP wr wy we] & eT)].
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
  destruct (algo_conv_sound_ty _ _ _ wP wP'' dP) as [cP].
  pose proof (hs := idElim_conv_subst wΓ cx (TermReflCong cA cx)).
  destruct (fst (snd (snd (typing_subst_conv wΓ hs))) _ _ cP) as [cr0].
  pose proof (he := idElim_conv_subst wΓ cy (TermConv ce e1)).
  destruct (fst (snd (snd (typing_subst_conv wΓ he))) _ _ cP) as [cPe].
  constructor; split; try (now eexists); tea.
  split; tea; now eapply wfTermConv, TypeSym.
Qed.

(** The declarative facts that the neutral conversion of the eliminator
    of sums needs, read off the typing of both sides: the branches of
    the right-hand side are typed in the left-hand side's contexts, at
    its motive. *)
Lemma sumElim_neu_facts {Γ A A' A'' B B' B'' P P' hl hl' hr hr' s s'} :
  [Γ |-[al] s ~h s' ▹ tSum A'' B''] ->
  [Γ,, tSum A B |-[al] P ≅ P'] ->
  inhabited (well_typed (ta := de) Γ (tSumElim A B P hl hr s)) ->
  inhabited (well_typed (ta := de) Γ (tSumElim A' B' P' hl' hr' s')) ->
  inhabited ([× well_typed (ta := de) Γ s, well_typed (ta := de) Γ s',
    [|-[de] Γ,, tSum A B ≅ Γ,, tSum A' B'], [|-[de] Γ,, A ≅ Γ,, A'],
    [|-[de] Γ,, B ≅ Γ,, B'], [Γ,, tSum A B |-[de] P], [Γ,, tSum A B |-[de] P'],
    [Γ,, tSum A' B' |-[de] P'] &
    [× [Γ,, A |-[de] hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑],
       [Γ,, A |-[de] hl' : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑],
       [Γ,, A |-[de] P'[tInl A'⟨↑⟩ B'⟨↑⟩ (tRel 0)]⇑ ≅
         P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑],
       [Γ,, B |-[de] hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑],
       [Γ,, B |-[de] hr' : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] &
       [Γ,, B |-[de] P'[tInr A'⟨↑⟩ B'⟨↑⟩ (tRel 0)]⇑ ≅
         P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑]]]).
Proof.
  intros ds dP [[T hT]] [[T' hT']].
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
  destruct (algo_conv_sound_ty _ _ _ wP wP'' dP) as [cP].
  pose proof (wΓ := boundary_tm_ctx ws).
  destruct (fst (snd (snd (typing_subst_conv (concons wΓ wA)
    (sumElim_inl_conv_subst wA wB cA cB)))) _ _ cP) as [cl0].
  destruct (fst (snd (snd (typing_subst_conv (concons wΓ wB)
    (sumElim_inr_conv_subst wA wB cA cB)))) _ _ cP) as [cr0].
  destruct (fst (snd (stability1 _ _ _ cA)) _ _ wl') as [wl''].
  destruct (fst (snd (stability1 _ _ _ cB)) _ _ wr') as [wr''].
  destruct (ctx_cons_conv (inhabits (TypeSumCong cA cB))) as [cΓS].
  destruct (ctx_cons_conv (inhabits cA)) as [cΓA].
  destruct (ctx_cons_conv (inhabits cB)) as [cΓB].
  constructor; split; try (now eexists); tea.
  split; first [eassumption|now apply TypeSym
    |exact (wfTermConv wl'' (TypeSym cl0))|exact (wfTermConv wr'' (TypeSym cr0))].
Qed.

(** The output types of two chained neutral conversions are
    convertible, by uniqueness of types. *)
Lemma neu_red_out_conv {Γ A A' t u v} :
  [Γ |-[al] t ~h u ▹ A] -> [Γ |-[al] u ~h v ▹ A'] ->
  inhabited (well_typed (ta := de) Γ t) -> inhabited (well_typed (ta := de) Γ u) ->
  inhabited (well_typed (ta := de) Γ v) -> inhabited ([Γ |-[de] A ≅ A']).
Proof.
  intros d d' wt wu wv.
  destruct (neu_red_sound d wt wu) as [c], (neu_red_sound d' wu wv) as [c'].
  destruct (boundary_tm_conv_r c) as [h], (boundary_tm_conv_l c') as [h'].
  exact (type_uniq h h').
Qed.

(** Discard a case of an inversion whose neutral is not one. *)
Ltac absurd_neu :=
  solve [inv_whne
    | match goal with
      | h : ConvNeuAlg _ _ _ _ |- _ => solve [inversion h]
      | h : isPosType _ |- _ => solve [inversion h; subst; inv_whne]
      end].
