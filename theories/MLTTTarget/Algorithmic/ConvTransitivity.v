(** Typed algorithmic conversion of D5 is transitive between
    well-typed terms of one context.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvPER.v at commit 9ca549d, its section
    Transitivity, as adapted for D2 in
    MLTTSigmaId.Algorithmic.ConvTransitivity. D2's induction carries a
    second context convertible to the first; here the context is one,
    and a second derivation over another context or at another type is
    first moved to the first's by MLTTTarget.Algorithmic.ConvConv.
    The premises are [inhabited] declarative facts, read off through
    MLTTTarget.Algorithmic.ConvTransitivityBasics, and the output
    type of a neutral conversion is not tracked, since uniqueness of
    types relates it to the other's. The cases of universes, decodings, codes
    and lifts are written here. The file is D3's
    MLTTUniverses.Algorithmic.ConvTransitivity, with the cases of unit,
    booleans, sums and their codes added; the eliminator of sums moves
    the second derivation's branches to the first's contexts. The file
    is over 250 lines and stays whole, as one induction.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.DeclarativeInduction,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.SubstitutionBasics,
    MLTTTarget.TypingProperties.Substitution,
    MLTTTarget.TypingProperties.SubstitutionConv,
    MLTTTarget.TypingProperties.Boundary,
    MLTTTarget.TypingProperties.TypeConstructors,
    MLTTTarget.TypingProperties.SubjectReductionSteps,
    MLTTTarget.TypingProperties.Stability,
    MLTTTarget.TypingProperties.ConvCtx,
    MLTTTarget.TypingProperties.TypeUniqueness,
    MLTTTarget.Algorithmic.ConvProperties,
    MLTTTarget.Algorithmic.ConvSoundness,
    MLTTTarget.Algorithmic.ConvConvBasics,
    MLTTTarget.Algorithmic.ConvConv,
    MLTTTarget.Algorithmic.ConvSymmetry,
    MLTTTarget.Algorithmic.NeuElimFacts,
    MLTTTarget.Algorithmic.ConvTransitivityBasics.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  DeclarativeBoundaries SubstitutionBasics Substitution SubstitutionConv Boundary
  TypeConstructors SubjectReductionSteps Stability ConvCtx TypeUniqueness.
From Loquat.MLTTTarget.Algorithmic Require Import ConvProperties ConvSoundness
  ConvConvBasics ConvConv ConvSymmetry NeuElimFacts ConvTransitivityBasics.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** ** Transitivity *)

Section Transitivity.

  Let PTyEq (Γ : context) (A B : term) := forall C,
    inhabited ([Γ |-[de] A]) -> inhabited ([Γ |-[de] B]) -> inhabited ([Γ |-[de] C]) ->
    [Γ |-[al] B ≅ C] -> [Γ |-[al] A ≅ C].
  Let PTyRedEq (Γ : context) (A B : term) := forall C,
    inhabited ([Γ |-[de] A]) -> inhabited ([Γ |-[de] B]) -> inhabited ([Γ |-[de] C]) ->
    [Γ |-[al] B ≅h C] -> [Γ |-[al] A ≅h C].
  Let PNeEq (Γ : context) (A t u : term) := forall A' v,
    inhabited (well_typed (ta := de) Γ t) -> inhabited (well_typed (ta := de) Γ u) ->
    inhabited (well_typed (ta := de) Γ v) ->
    [Γ |-[al] u ~ v ▹ A'] -> [Γ |-[al] t ~ v ▹ A].
  Let PNeRedEq (Γ : context) (A t u : term) := forall A' v,
    inhabited (well_typed (ta := de) Γ t) -> inhabited (well_typed (ta := de) Γ u) ->
    inhabited (well_typed (ta := de) Γ v) ->
    [Γ |-[al] u ~h v ▹ A'] -> [Γ |-[al] t ~h v ▹ A].
  Let PTmEq (Γ : context) (A t u : term) := forall v,
    inhabited ([Γ |-[de] t : A]) -> inhabited ([Γ |-[de] u : A]) ->
    inhabited ([Γ |-[de] v : A]) ->
    [Γ |-[al] u ≅ v : A] -> [Γ |-[al] t ≅ v : A].
  Let PTmRedEq (Γ : context) (A t u : term) := forall v,
    inhabited ([Γ |-[de] t : A]) -> inhabited ([Γ |-[de] u : A]) ->
    inhabited ([Γ |-[de] v : A]) ->
    [Γ |-[al] u ≅h v : A] -> [Γ |-[al] t ≅h v : A].

  Theorem algo_conv_trans :
    AlgoConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply AlgoConvInduction.
    (** Conversion of types *)
    - intros * rA rB dAB IH C hA hB hC d'.
      inversion d' as [? ? B2 ? C' rB2 rC d2]; subst; clear d'.
      assert (e : B2 = B').
      { pose proof (fst (snd algo_conv_wh) _ _ _ d2) as [w2 _].
        pose proof (fst (snd algo_conv_wh) _ _ _ dAB) as [_ w1].
        exact (whred_det _ _ _ (isType_whnf _ w2) (isType_whnf _ w1) rB2 rB). }
      subst B2.
      econstructor; [exact rA|exact rC|apply IH; tea].
      + uninh; exact (subject_reduction_raw_ty hA rA).
      + uninh; exact (subject_reduction_raw_ty hB rB).
      + uninh; exact (subject_reduction_raw_ty hC rC).
    - intros * dA IHA dB IHB C hT hT' hC d'.
      inversion d' as [? ? ? A2 B2 dA2 dB2| | | | | | | | |]; subst; clear d'.
      assert (h : inhabited ([× [Γ |-[de] A], [Γ |-[de] A'], [Γ |-[de] A2],
        [Γ,, A |-[de] B], [Γ,, A |-[de] B'], [Γ,, A |-[de] B2] &
        [× [Γ,, A' |-[de] B'], [Γ,, A' |-[de] B2] & [Γ |-[de] A ≅ A']]])).
      { uninh; destruct (prod_ty_inv _ _ _ hT) as [hA hB].
        destruct (prod_ty_inv _ _ _ hT') as [hA' hB'].
        destruct (prod_ty_inv _ _ _ hC) as [hA2 hB2].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [c].
        destruct (algo_conv_sound_ty _ _ _ hA' hA2 dA2) as [c2].
        destruct (fst (stability1 _ _ _ c) _ hB') as [hB'A].
        destruct (fst (stability1 _ _ _ c2) _ hB2) as [hB2A'].
        destruct (fst (stability1 _ _ _ c) _ hB2A') as [hB2A].
        constructor; split; tea; now split. }
      econstructor; [apply IHA; tea|apply IHB; [..|apply (algo_conv_ty_ctx dB2)]].
      all: destruct h as [[? ? ? ? ? ? []]]; try now constructor.
      apply ctx_cons_conv; now constructor.
    - intros * _ _ _ d'; inversion d'; subst; constructor.
    - intros * _ _ _ d'; inversion d'; subst; constructor.
    - intros * _ _ _ d'; inversion d'; subst; constructor.
    - intros * dA IHA dB IHB C hT hT' hC d'.
      inversion d' as [| | | |? ? ? A2 B2 dA2 dB2| | | | |]; subst; clear d'.
      assert (h : inhabited ([× [Γ |-[de] A], [Γ |-[de] A'], [Γ |-[de] A2],
        [Γ,, A |-[de] B], [Γ,, A |-[de] B'], [Γ,, A |-[de] B2] &
        [× [Γ,, A' |-[de] B'], [Γ,, A' |-[de] B2] & [Γ |-[de] A ≅ A']]])).
      { uninh; destruct (sig_ty_inv _ _ _ hT) as [hA hB].
        destruct (sig_ty_inv _ _ _ hT') as [hA' hB'].
        destruct (sig_ty_inv _ _ _ hC) as [hA2 hB2].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [c].
        destruct (algo_conv_sound_ty _ _ _ hA' hA2 dA2) as [c2].
        destruct (fst (stability1 _ _ _ c) _ hB') as [hB'A].
        destruct (fst (stability1 _ _ _ c2) _ hB2) as [hB2A'].
        destruct (fst (stability1 _ _ _ c) _ hB2A') as [hB2A].
        constructor; split; tea; now split. }
      econstructor; [apply IHA; tea|apply IHB; [..|apply (algo_conv_ty_ctx dB2)]].
      all: destruct h as [[? ? ? ? ? ? []]]; try now constructor.
      apply ctx_cons_conv; now constructor.
    - intros * dA IHA dx IHx dy IHy C hT hT' hC d'.
      inversion d' as [| | | | |? ? A2 ? x2 ? y2 dA2 dx2 dy2| | | |]; subst; clear d'.
      assert (h : inhabited ([× [Γ |-[de] A], [Γ |-[de] A'], [Γ |-[de] A2],
        [Γ |-[de] A' ≅ A], [Γ |-[de] x : A], [Γ |-[de] x' : A], [Γ |-[de] x2 : A] &
        [× [Γ |-[de] x' : A'], [Γ |-[de] x2 : A'], [Γ |-[de] y : A], [Γ |-[de] y' : A],
           [Γ |-[de] y2 : A], [Γ |-[de] y' : A'] & [Γ |-[de] y2 : A']]])).
      { uninh; destruct (id_ty_inv _ _ _ _ hT) as [hA hx hy].
        destruct (id_ty_inv _ _ _ _ hT') as [hA' hx' hy'].
        destruct (id_ty_inv _ _ _ _ hC) as [hA2 hx2 hy2].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [c].
        destruct (algo_conv_sound_ty _ _ _ hA' hA2 dA2) as [c2].
        pose proof (c' := TypeSym c); pose proof (c2' := TypeSym c2).
        pose proof (c3 := TypeTrans c2' c').
        constructor; split; tea; try split; tea.
        all: eapply wfTermConv; eassumption. }
      econstructor; [apply IHA; tea
        |apply IHx; [..|eapply (algo_conv_retype (A := A')); [exact dx2|..]]
        |apply IHy; [..|eapply (algo_conv_retype (A := A')); [exact dy2|..]]].
      all: destruct h as [[? ? ? ? ? ? ? []]]; now constructor.
    - intros * _ _ _ d'; inversion d'; subst; constructor.
    - intros * _ _ _ d'; inversion d'; subst; constructor.
    - intros * dA IHA dB IHB C hT hT' hC d'.
      inversion d' as [| | | | | | | |? ? A2 ? B2 dA2 dB2|]; subst; clear d'.
      assert (h : inhabited ([× [Γ |-[de] A], [Γ |-[de] A'], [Γ |-[de] A2],
        [Γ |-[de] B], [Γ |-[de] B'] & [Γ |-[de] B2]])).
      { uninh; destruct (sum_ty_inv _ _ _ hT), (sum_ty_inv _ _ _ hT'),
          (sum_ty_inv _ _ _ hC).
        constructor; now split. }
      econstructor; [apply IHA; [..|exact dA2]|apply IHB; [..|exact dB2]].
      all: destruct h as [[]]; now constructor.
    - intros * wm wn dm IH C hT hT' hC d'.
      inversion d' as [| | | | | | | | |? ? v T2 _ wv dnv]; subst; clear d'.
      assert (h : [× inhabited (well_typed (ta := de) Γ m),
        inhabited (well_typed (ta := de) Γ n) & inhabited (well_typed (ta := de) Γ v)]).
      { split; uninh; [destruct (el_ty_inv _ _ hT) as [l h]
          |destruct (el_ty_inv _ _ hT') as [l h]|destruct (el_ty_inv _ _ hC) as [l h]].
        all: constructor; now eexists. }
      destruct h as [hm hn hv].
      econstructor; [exact wm|exact wv|exact (IH _ _ hm hn hv dnv)].
    (** Conversion of neutrals *)
    - intros * hin A' v _ _ _ d'; inversion d'; subst; now constructor.
    - intros * dm IHm dt IHt A' v wt wt' wv d'.
      inversion d' as [|? ? v0 ? w A2 B2 dn2 du2| | | | | | | |]; subst; clear d'.
      assert (h : inhabited ([× well_typed (ta := de) Γ m, well_typed (ta := de) Γ n,
        well_typed (ta := de) Γ v0, [Γ |-[de] t : A], [Γ |-[de] u : A],
        [Γ |-[de] w : A] & [× [Γ |-[de] u : A2], [Γ |-[de] w : A2] & [Γ |-[de] A2 ≅ A]]])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'], wv as [T'' hT''].
        destruct (termGen' _ _ _ hT) as [(? & (A0 & B0 & [-> hm ht]) & _)].
        destruct (termGen' _ _ _ hT') as [(? & (A1 & B1 & [-> hn hu]) & _)].
        destruct (termGen' _ _ _ hT'') as [(? & (A3 & B3 & [-> hv hw]) & _)].
        assert (wm0 : inhabited (well_typed (ta := de) Γ m)) by (constructor; now eexists).
        assert (wn0 : inhabited (well_typed (ta := de) Γ n)) by (constructor; now eexists).
        assert (wv0 : inhabited (well_typed (ta := de) Γ v0)) by (constructor; now eexists).
        destruct (neu_red_sound dm wm0 wn0) as [c], (neu_red_sound dn2 wn0 wv0) as [c'].
        destruct (boundary_tm_conv_l c) as [hm'], (boundary_tm_conv_r c) as [hn'].
        destruct (boundary_tm_conv_r c') as [hv'].
        destruct (type_uniq hm' hm) as [[[eA _]]%prod_ty_inj].
        destruct (type_uniq hn' hn) as [[[eA' _]]%prod_ty_inj].
        destruct (type_uniq hv' hv) as [[[eA'' _]]%prod_ty_inj].
        destruct (neu_red_out_conv dm dn2 wm0 wn0 wv0) as [[[e2 _]]%prod_ty_inj].
        assert (hw2 : [Γ |-[de] w : A2]) by now eapply wfTermConv.
        constructor; split; try now eexists.
        + exact (wfTermConv ht eA).
        + exact (wfTermConv hu eA').
        + exact (wfTermConv hw2 e2).
        + split; tea; exact (wfTermConv (wfTermConv hu eA') (TypeSym e2)). }
      econstructor; [eapply IHm; [..|exact dn2]
        |eapply IHt; [..|eapply (algo_conv_retype (A := A2)); [exact du2|..]]].
      all: destruct h as [[? ? ? ? ? ? []]]; now constructor.
    - intros * dn IHn dP IHP dz IHz ds IHs A' V wt wt' wv d'.
      inversion d' as [| |? ? v ? P2 ? hz2 ? hs2 dn2 dP2 dz2 ds2| | | | | | |];
        subst; clear d'.
      assert (h : inhabited ([× well_typed (ta := de) Γ n, well_typed (ta := de) Γ n',
        well_typed (ta := de) Γ v, [Γ,, tNat |-[de] P], [Γ,, tNat |-[de] P'],
        [Γ,, tNat |-[de] P2] &
        [× [Γ |-[de] hz : P[tZero..]], [Γ |-[de] hz' : P[tZero..]],
           [Γ |-[de] hz2 : P[tZero..]], [Γ |-[de] hz' : P'[tZero..]],
           [Γ |-[de] hz2 : P'[tZero..]], [Γ |-[de] P'[tZero..] ≅ P[tZero..]] &
           [× [Γ |-[de] hs : elimSuccHypTy P], [Γ |-[de] hs' : elimSuccHypTy P],
              [Γ |-[de] hs2 : elimSuccHypTy P], [Γ |-[de] hs' : elimSuccHypTy P'],
              [Γ |-[de] hs2 : elimSuccHypTy P'] &
              [Γ |-[de] elimSuccHypTy P' ≅ elimSuccHypTy P]]]])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'], wv as [T'' hT''].
        destruct (termGen' _ _ _ hT) as [(? & [-> wP wz ws wn] & _)].
        destruct (termGen' _ _ _ hT') as [(? & [-> wP' wz' ws' wn'] & _)].
        destruct (termGen' _ _ _ hT'') as [(? & [-> wP2 wz2 ws2 wv] & _)].
        destruct (algo_conv_sound_ty _ _ _ wP wP' dP) as [cP].
        destruct (algo_conv_sound_ty _ _ _ wP' wP2 dP2) as [cP2].
        pose proof (wΓ := boundary_tm_ctx wn).
        pose proof (sz := fst (snd (snd (typing_subst1 _ _ _ (wfTermZero wΓ))))).
        pose proof (cz1 := TypeSym (sz _ _ cP)).
        pose proof (cz2 := TypeSym (sz _ _ cP2)).
        pose proof (cz3 := TypeTrans cz2 cz1).
        pose proof (cs1 := TypeSym (elimSuccHypTy_conv _ _ _ wΓ wP cP)).
        pose proof (cs2 := TypeSym (elimSuccHypTy_conv _ _ _ wΓ wP' cP2)).
        pose proof (cs3 := TypeTrans cs2 cs1).
        constructor; split; try (now eexists); tea.
        all: repeat split; tea.
        all: eapply wfTermConv; eassumption. }
      econstructor; [eapply IHn; [..|exact dn2]|apply IHP; [..|exact dP2]
        |apply IHz; [..|eapply (algo_conv_retype (A := P'[tZero..])); [exact dz2|..]]
        |apply IHs; [..|eapply (algo_conv_retype (A := elimSuccHypTy P')); [exact ds2|..]]].
      all: destruct h as [[? ? ? ? ? ? [? ? ? ? ? ? []]]]; now constructor.
    - intros * dE IHe dP IHP A' V wt wt' wv d'.
      inversion d' as [| | |? ? P2 ? v dE2 dP2| | | | | |]; subst; clear d'.
      assert (h : inhabited ([× well_typed (ta := de) Γ e, well_typed (ta := de) Γ e',
        well_typed (ta := de) Γ v, [Γ,, tEmpty |-[de] P], [Γ,, tEmpty |-[de] P'] &
        [Γ,, tEmpty |-[de] P2]])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'], wv as [T'' hT''].
        destruct (termGen' _ _ _ hT) as [(? & [-> wP we] & _)].
        destruct (termGen' _ _ _ hT') as [(? & [-> wP' we'] & _)].
        destruct (termGen' _ _ _ hT'') as [(? & [-> wP2 wv] & _)].
        constructor; split; try (now eexists); tea. }
      econstructor; [eapply IHe; [..|exact dE2]|apply IHP; [..|exact dP2]].
      all: destruct h as [[]]; now constructor.
    - intros * dm IHm A' V wt wt' wv d'.
      inversion d' as [| | | |? ? v A2 B2 dn2| | | | |]; subst; clear d'.
      assert (h : inhabited ([× well_typed (ta := de) Γ m, well_typed (ta := de) Γ n &
        well_typed (ta := de) Γ v])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'], wv as [T'' hT''].
        destruct (termGen' _ _ _ hT) as [(? & (A0 & B0 & [-> hm]) & _)].
        destruct (termGen' _ _ _ hT') as [(? & (A1 & B1 & [-> hn]) & _)].
        destruct (termGen' _ _ _ hT'') as [(? & (A3 & B3 & [-> hv]) & _)].
        constructor; split; now eexists. }
      econstructor; eapply IHm; [..|exact dn2].
      all: destruct h as [[]]; now constructor.
    - intros * dm IHm A' V wt wt' wv d'.
      inversion d' as [| | | | |? ? v A2 B2 dn2| | | |]; subst; clear d'.
      assert (h : inhabited ([× well_typed (ta := de) Γ m, well_typed (ta := de) Γ n &
        well_typed (ta := de) Γ v])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'], wv as [T'' hT''].
        destruct (termGen' _ _ _ hT) as [(? & (A0 & B0 & [-> hm]) & _)].
        destruct (termGen' _ _ _ hT') as [(? & (A1 & B1 & [-> hn]) & _)].
        destruct (termGen' _ _ _ hT'') as [(? & (A3 & B3 & [-> hv]) & _)].
        constructor; split; now eexists. }
      econstructor; eapply IHm; [..|exact dn2].
      all: destruct h as [[]]; now constructor.
    - intros * dE IHe dP IHP dr IHr T v wt wt' wv d'.
      inversion d' as [| | | | | |? ? A2 ? ? x2 ? ? P2 ? hr2 ? y2 ? ? e2 dE2 dP2 dr2| | |];
        subst; clear d'.
      pose proof (F1 := idElim_neu_facts dE dP wt wt').
      pose proof (F2 := idElim_neu_facts dE2 dP2 wt' wv).
      econstructor; [eapply IHe; [..|exact dE2]
        |apply IHP; [..|apply (algo_conv_ty_ctx dP2)]
        |apply IHr; [..|eapply (algo_conv_retype (A := P'[tRefl A' x' .: x'..]));
          [exact dr2|..]]].
      all: destruct F1 as [[we we' _ _ cΓ1 _ [hP hP'1 hP'r hr0 hr'r hr'1 cr1]]].
      all: destruct F2 as [[_ we2 _ _ cΓ2 _ [_ hP2' _ _ hr2r hr2' cr2]]].
      all: first [constructor; first [eassumption
        | exact (wfTermConv hr2' (TypeSym cr1)) | exact (TypeSym cr1)]
        | exact (stab_ty (inhabits cΓ1) (inhabits hP2'))].
    - intros * db IHb dP IHP dt IHt df IHf A' V wt wt' wv d'.
      inversion d' as [| | | | | | |? ? P2 ? ht2 ? hf2 ? b2 db2 dP2 dt2 df2| |]; subst; clear d'.
      assert (h : inhabited ([× well_typed (ta := de) Γ b, well_typed (ta := de) Γ b',
        well_typed (ta := de) Γ b2, [Γ,, tBool |-[de] P], [Γ,, tBool |-[de] P'],
        [Γ,, tBool |-[de] P2] &
        [× [Γ |-[de] ht : P[tTrue..]], [Γ |-[de] ht' : P[tTrue..]],
           [Γ |-[de] ht2 : P[tTrue..]], [Γ |-[de] ht' : P'[tTrue..]],
           [Γ |-[de] ht2 : P'[tTrue..]], [Γ |-[de] P'[tTrue..] ≅ P[tTrue..]] &
           [× [Γ |-[de] hf : P[tFalse..]], [Γ |-[de] hf' : P[tFalse..]],
              [Γ |-[de] hf2 : P[tFalse..]], [Γ |-[de] hf' : P'[tFalse..]],
              [Γ |-[de] hf2 : P'[tFalse..]] &
              [Γ |-[de] P'[tFalse..] ≅ P[tFalse..]]]]])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'], wv as [T'' hT''].
        destruct (termGen' _ _ _ hT) as [(? & [-> wP wt wf wb] & _)].
        destruct (termGen' _ _ _ hT') as [(? & [-> wP' wt' wf' wb'] & _)].
        destruct (termGen' _ _ _ hT'') as [(? & [-> wP2 wt2 wf2 wb2] & _)].
        destruct (algo_conv_sound_ty _ _ _ wP wP' dP) as [cP].
        destruct (algo_conv_sound_ty _ _ _ wP' wP2 dP2) as [cP2].
        pose proof (wΓ := boundary_tm_ctx wb).
        pose proof (st := fst (snd (snd (typing_subst1 _ _ _ (wfTermTrue wΓ))))).
        pose proof (sf := fst (snd (snd (typing_subst1 _ _ _ (wfTermFalse wΓ))))).
        pose proof (ct3 := TypeTrans (TypeSym (st _ _ cP2)) (TypeSym (st _ _ cP))).
        pose proof (cf3 := TypeTrans (TypeSym (sf _ _ cP2)) (TypeSym (sf _ _ cP))).
        pose proof (ct1 := TypeSym (st _ _ cP)).
        pose proof (cf1 := TypeSym (sf _ _ cP)).
        pose proof (ct2 := TypeSym (st _ _ cP2)).
        pose proof (cf2 := TypeSym (sf _ _ cP2)).
        constructor; split; try (now eexists); tea.
        all: repeat split; tea.
        all: eapply wfTermConv; eassumption. }
      eapply neuBoolElimCong; [eapply IHb; [..|exact db2]|apply IHP; [..|exact dP2]
        |apply IHt; [..|eapply (algo_conv_retype (A := P'[tTrue..])); [exact dt2|..]]
        |apply IHf; [..|eapply (algo_conv_retype (A := P'[tFalse..])); [exact df2|..]]].
      all: destruct h as [[? ? ? ? ? ? [? ? ? ? ? ? []]]]; now constructor.
    - (* The eliminator of sums: the second derivation's motive and
         branches are moved to the first's contexts and retyped at its
         motive. *)
      intros * ds IHs dP IHP dl IHl dr IHr T v wt wt' wv d'.
      inversion d' as [| | | | | | | |? ? A2 ? ? B2 ? ? P2 ? hl2 ? hr2 ? s2 ds2 dP2 dl2 dr2|]
        ; subst; clear d'.
      pose proof (F1 := sumElim_neu_facts ds dP wt wt').
      pose proof (F2 := sumElim_neu_facts ds2 dP2 wt' wv).
      eapply neuSumElimCong; [eapply IHs; [..|exact ds2]
        |apply IHP; [..|apply (algo_conv_ty_ctx dP2)]
        |apply IHl; [..|eapply (algo_conv_tm_move dl2)]
        |apply IHr; [..|eapply (algo_conv_tm_move dr2)]].
      all: destruct F1 as [[ws ws' cA cB _ wP wP' [_ wl wl' cl wr wr' cr]]].
      all: destruct F2 as [[_ ws2 _ _ _ wP'2 wP2 [_ wl'2 wl2 _ wr'2 wr2 _]]].
      all: pose proof (cΓS := ctx_cons_conv (inhabits (TypeSumCong cA cB))).
      all: pose proof (cΓA := ctx_cons_conv (inhabits cA)).
      all: pose proof (cΓB := ctx_cons_conv (inhabits cB)).
      all: first [eassumption | constructor; first [eassumption | now apply TypeSym]
        | apply (stab_ty cΓS); now constructor
        | apply (stab_tm cΓA); now constructor
        | apply (stab_tm cΓB); now constructor
        | destruct (stab_tm cΓA (inhabits wl2)) as [h];
          constructor; exact (wfTermConv h (TypeSym cl))
        | destruct (stab_tm cΓB (inhabits wr2)) as [h];
          constructor; exact (wfTermConv h (TypeSym cr))].
    - intros * dn IHn A' V wt wt' wv d'.
      inversion d' as [| | | | | | | | |? l2 ? v dn2]; subst; clear d'.
      assert (h : inhabited ([× well_typed (ta := de) Γ n, well_typed (ta := de) Γ n' &
        well_typed (ta := de) Γ v])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'], wv as [T'' hT''].
        destruct (termGen' _ _ _ hT) as [(? & (l0 & [-> hm]) & _)].
        destruct (termGen' _ _ _ hT') as [(? & (l1 & [-> hn]) & _)].
        destruct (termGen' _ _ _ hT'') as [(? & (l3 & [-> hv]) & _)].
        constructor; split; now eexists. }
      econstructor; eapply IHn; [..|exact dn2].
      all: destruct h as [[]]; now constructor.
    - intros * dm IHm rA wA A'' v wm wn wv d'.
      inversion d' as [? ? ? A3 ? dnv rA3 wA3]; subst; clear d'.
      econstructor; [exact (IHm _ _ wm wn wv dnv)|exact rA|exact wA].
    (** Conversion of terms *)
    - intros * rA rt ru d IH v ht hu hv d'.
      inversion d' as [? ? u2 ? v' ? A2 rA2 ru2 rv d2]; subst; clear d'.
      pose proof (snd (snd (snd (snd (snd algo_conv_wh)))) _ _ _ _ d) as [_ wu wA].
      pose proof (snd (snd (snd (snd (snd algo_conv_wh)))) _ _ _ _ d2) as [wu2 _ wA2].
      assert (eA : A2 = A') by exact (whred_det _ _ _ (isType_whnf _ wA2)
        (isType_whnf _ wA) rA2 rA).
      assert (eu : u2 = u') by exact (whred_det _ _ _ wu2 wu ru2 ru).
      subst A2 u2.
      econstructor; [exact rA|exact rt|exact rv|apply IH; [..|exact d2]].
      all: uninh.
      + destruct (boundary_tm ht) as [wA'].
        destruct (subject_reduction_type wA' rA) as [c1%RedConvTyC].
        destruct (subject_reduction_raw ht rt) as [ht'].
        constructor; exact (wfTermConv ht' c1).
      + destruct (boundary_tm hu) as [wA'].
        destruct (subject_reduction_type wA' rA) as [c1%RedConvTyC].
        destruct (subject_reduction_raw hu ru) as [hu'].
        constructor; exact (wfTermConv hu' c1).
      + destruct (boundary_tm hv) as [wA'].
        destruct (subject_reduction_type wA' rA) as [c1%RedConvTyC].
        destruct (subject_reduction_raw hv rv) as [hv'].
        constructor; exact (wfTermConv hv' c1).
    - intros * _ _ _ d'; inversion d'; subst; try absurd_neu; constructor.
    - intros * _ IH v ht hu hv d'.
      inversion d' as [|? ? v0 d2| | | | | | | | | | | | | | | | | |]; subst; try absurd_neu.
      constructor; apply IH; [..|exact d2].
      + uninh; destruct (termGen' _ _ _ ht) as [(? & [_ wt] & _)]; now constructor.
      + uninh; destruct (termGen' _ _ _ hu) as [(? & [_ wt] & _)]; now constructor.
      + uninh; destruct (termGen' _ _ _ hv) as [(? & [_ wt] & _)]; now constructor.
    - intros * wf wg _ IH v hf hg hv d'.
      inversion d' as [| |? ? v0 ? ? _ wv dv| | | | | | | | | | | | | | | | |]
        ; subst; try absurd_neu.
      constructor; tea; apply IH; [..|exact dv].
      all: uninh; first [exact (typing_eta' _ _ _ _ hf) | exact (typing_eta' _ _ _ _ hg)
        | exact (typing_eta' _ _ _ _ hv)].
    - intros * wp wq d1 IH1 d2 IH2 r hp hq hr d'.
      inversion d' as [| | |? ? ? ? ? _ wr d1' d2'| | | | | | | | | | | | | | | |]
        ; subst; try absurd_neu.
      assert (h : inhabited ([× [Γ |-[de] tFst p : A], [Γ |-[de] tFst q : A],
        [Γ |-[de] tFst r : A], [Γ |-[de] tSnd p : B[(tFst p)..]],
        [Γ |-[de] tSnd q : B[(tFst p)..]], [Γ |-[de] tSnd r : B[(tFst p)..]] &
        [× [Γ |-[de] tSnd q : B[(tFst q)..]], [Γ |-[de] tSnd r : B[(tFst q)..]] &
           [Γ |-[de] B[(tFst q)..] ≅ B[(tFst p)..]]]])).
      { uninh; destruct (boundary_tm hp) as [[wA wB]%sig_ty_inv].
        destruct (algo_conv_sound_tm _ _ _ _ (wfTermFst hp) (wfTermFst hq) d1) as [c1].
        destruct (algo_conv_sound_tm _ _ _ _ (wfTermFst hq) (wfTermFst hr) d1') as [c2].
        destruct (fst (typing_subst1_conv _ _ _ _ (TermSym c1)) _ wB) as [cqp].
        destruct (fst (typing_subst1_conv _ _ _ _ (TermSym c2)) _ wB) as [crq].
        pose proof (crp := TypeTrans crq cqp).
        pose proof (wfTermSnd hp); pose proof (wfTermSnd hq); pose proof (wfTermSnd hr).
        constructor; split; try (now eapply wfTermFst); tea.
        all: try split; tea.
        all: eapply wfTermConv; eassumption. }
      constructor; tea; [apply IH1; [..|exact d1']
        |apply IH2; [..|eapply (algo_conv_retype (A := B[(tFst q)..])); [exact d2'|..]]].
      all: destruct h as [[? ? ? ? ? ? []]]; now constructor.
    - intros * _ _ _ d'; inversion d'; subst; try absurd_neu; constructor.
    - intros * wt wu v _ _ _ d'.
      inversion d'; subst; try absurd_neu; now constructor.
    - intros * _ _ _ d'; inversion d'; subst; try absurd_neu; constructor.
    - intros * _ _ _ d'; inversion d'; subst; try absurd_neu; constructor.
    - intros * da IHa v h h' hv d'.
      inversion d' as [| | | | | | | |? ? A2 ? ? B2 ? ? a2 da2| | | | | | | | | | |]
        ; subst; try absurd_neu.
      constructor; apply IHa; [..|exact da2].
      all: uninh.
      1: destruct (termGen' _ _ _ h) as [(? & [-> _ _ wa] & e)].
      2: destruct (termGen' _ _ _ h') as [(? & [-> _ _ wa] & e)].
      3: destruct (termGen' _ _ _ hv) as [(? & [-> _ _ wa] & e)].
      all: destruct (sum_ty_inj e) as [[eA _]]; constructor; now eapply wfTermConv.
    - intros * db IHb v h h' hv d'.
      inversion d' as [| | | | | | | | |? ? A2 ? ? B2 ? ? b2 db2| | | | | | | | | |]
        ; subst; try absurd_neu.
      constructor; apply IHb; [..|exact db2].
      all: uninh.
      1: destruct (termGen' _ _ _ h) as [(? & [-> _ _ wb] & e)].
      2: destruct (termGen' _ _ _ h') as [(? & [-> _ _ wb] & e)].
      3: destruct (termGen' _ _ _ hv) as [(? & [-> _ _ wb] & e)].
      all: destruct (sum_ty_inj e) as [[_ eB]]; constructor; now eapply wfTermConv.
    - intros * _ _ _ d'; inversion d'; subst; try absurd_neu; constructor.
    - intros * _ _ _ d'; inversion d'; subst; try absurd_neu; constructor.
    - intros * _ _ _ d'; inversion d'; subst; try absurd_neu; constructor.
    - intros * da IHa db IHb v h h' hv d'.
      inversion d' as [| | | | | | | | | | | | |? ? ? a2 ? b2 da2 db2| | | | | |]
        ; subst; try absurd_neu.
      assert (hs : inhabited ([× [Γ |-[de] a : U l], [Γ |-[de] a' : U l],
        [Γ |-[de] a2 : U l], [Γ,, tEl a |-[de] b : U l], [Γ,, tEl a |-[de] b' : U l],
        [Γ,, tEl a |-[de] b2 : U l] &
        [× [Γ,, tEl a' |-[de] b' : U l], [Γ,, tEl a' |-[de] b2 : U l] &
           [Γ |-[de] tEl a ≅ tEl a']]])).
      { uninh.
        destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wb]) & e)].
        destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wb']) & e')].
        destruct (termGen' _ _ _ hv) as [(? & (l2 & [-> wa2 wb2]) & e2)].
        apply univ_ty_inj in e, e', e2; subst.
        destruct (algo_conv_sound_tm _ _ _ _ wa wa' da) as [ca].
        destruct (algo_conv_sound_tm _ _ _ _ wa' wa2 da2) as [ca2].
        destruct (fst (snd (stability1 _ _ _ (TypeElCong ca))) _ _ wb') as [wbA].
        destruct (fst (snd (stability1 _ _ _ (TypeElCong ca2))) _ _ wb2) as [wb2A'].
        destruct (fst (snd (stability1 _ _ _ (TypeElCong ca))) _ _ wb2A') as [wb2A].
        constructor; split; tea; split; tea; exact (TypeElCong ca). }
      constructor; [apply IHa; [..|exact da2]|apply IHb; [..|apply (algo_conv_tm_ctx db2)]].
      all: destruct hs as [[? ? ? ? ? ? []]]; try now constructor.
      apply ctx_cons_conv; now constructor.
    - intros * da IHa db IHb v h h' hv d'.
      inversion d' as [| | | | | | | | | | | | | |? ? ? a2 ? b2 da2 db2| | | | |]
        ; subst; try absurd_neu.
      assert (hs : inhabited ([× [Γ |-[de] a : U l], [Γ |-[de] a' : U l],
        [Γ |-[de] a2 : U l], [Γ,, tEl a |-[de] b : U l], [Γ,, tEl a |-[de] b' : U l],
        [Γ,, tEl a |-[de] b2 : U l] &
        [× [Γ,, tEl a' |-[de] b' : U l], [Γ,, tEl a' |-[de] b2 : U l] &
           [Γ |-[de] tEl a ≅ tEl a']]])).
      { uninh.
        destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wb]) & e)].
        destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wb']) & e')].
        destruct (termGen' _ _ _ hv) as [(? & (l2 & [-> wa2 wb2]) & e2)].
        apply univ_ty_inj in e, e', e2; subst.
        destruct (algo_conv_sound_tm _ _ _ _ wa wa' da) as [ca].
        destruct (algo_conv_sound_tm _ _ _ _ wa' wa2 da2) as [ca2].
        destruct (fst (snd (stability1 _ _ _ (TypeElCong ca))) _ _ wb') as [wbA].
        destruct (fst (snd (stability1 _ _ _ (TypeElCong ca2))) _ _ wb2) as [wb2A'].
        destruct (fst (snd (stability1 _ _ _ (TypeElCong ca))) _ _ wb2A') as [wb2A].
        constructor; split; tea; split; tea; exact (TypeElCong ca). }
      constructor; [apply IHa; [..|exact da2]|apply IHb; [..|apply (algo_conv_tm_ctx db2)]].
      all: destruct hs as [[? ? ? ? ? ? []]]; try now constructor.
      apply ctx_cons_conv; now constructor.
    - intros * da IHa dx IHx dy IHy v h h' hv d'.
      inversion d' as [| | | | | | | | | | | | | | |? ? ? a2 ? x2 ? y2 da2 dx2 dy2| | | |];
        subst; try absurd_neu.
      assert (hs : inhabited ([× [Γ |-[de] a : U l], [Γ |-[de] a' : U l],
        [Γ |-[de] a2 : U l], [Γ |-[de] tEl a' ≅ tEl a], [Γ |-[de] x : tEl a],
        [Γ |-[de] x' : tEl a], [Γ |-[de] x2 : tEl a] &
        [× [Γ |-[de] x' : tEl a'], [Γ |-[de] x2 : tEl a'], [Γ |-[de] y : tEl a],
           [Γ |-[de] y' : tEl a], [Γ |-[de] y2 : tEl a], [Γ |-[de] y' : tEl a'] &
           [Γ |-[de] y2 : tEl a']]])).
      { uninh.
        destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wx wy]) & e)].
        destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wx' wy']) & e')].
        destruct (termGen' _ _ _ hv) as [(? & (l2 & [-> wa2 wx2 wy2]) & e2)].
        apply univ_ty_inj in e, e', e2; subst.
        destruct (algo_conv_sound_tm _ _ _ _ wa wa' da) as [ca].
        destruct (algo_conv_sound_tm _ _ _ _ wa' wa2 da2) as [ca2].
        pose proof (c' := TypeSym (TypeElCong ca)).
        pose proof (c2' := TypeSym (TypeElCong ca2)).
        pose proof (c3 := TypeTrans c2' c').
        constructor; split; tea; try split; tea.
        all: eapply wfTermConv; eassumption. }
      constructor; [apply IHa; [..|exact da2]
        |apply IHx; [..|eapply (algo_conv_retype (A := tEl a')); [exact dx2|..]]
        |apply IHy; [..|eapply (algo_conv_retype (A := tEl a')); [exact dy2|..]]].
      all: destruct hs as [[? ? ? ? ? ? ? []]]; now constructor.
    - intros * _ _ _ d'; inversion d'; subst; try absurd_neu; constructor.
    - intros * _ _ _ d'; inversion d'; subst; try absurd_neu; constructor.
    - intros * da IHa db IHb v h h' hv d'.
      inversion d' as [| | | | | | | | | | | | | | | | | |? ? ? a2 ? b2 da2 db2|]
        ; subst; try absurd_neu.
      assert (hs : inhabited ([× [Γ |-[de] a : U l], [Γ |-[de] a' : U l],
        [Γ |-[de] a2 : U l], [Γ |-[de] b : U l], [Γ |-[de] b' : U l] &
        [Γ |-[de] b2 : U l]])).
      { uninh.
        destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wb]) & e)].
        destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wb']) & e')].
        destruct (termGen' _ _ _ hv) as [(? & (l2 & [-> wa2 wb2]) & e2)].
        apply univ_ty_inj in e, e', e2; subst.
        constructor; now split. }
      constructor; [apply IHa; [..|exact da2]|apply IHb; [..|exact db2]].
      all: destruct hs as [[]]; now constructor.
    - intros * dm IH hP v hm hn hv d'.
      pose proof (fst (snd (snd algo_conv_wh)) _ _ _ _ dm) as [wm wn].
      inversion d'; subst; try absurd_neu.
      match goal with h : ConvNeuAlg _ _ _ _ |- _ =>
        eapply termNeuConvAlg; [eapply IH; [..|exact h]|exact hP] end.
      all: uninh; constructor; now eexists.
  Qed.

End Transitivity.
