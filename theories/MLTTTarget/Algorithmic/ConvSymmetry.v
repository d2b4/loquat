(** Typed algorithmic conversion of D5 is symmetric, across convertible
    contexts; neutral conversion may then output a different,
    convertible type.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvPER.v at commit 9ca549d, its section
    Symmetry, as adapted for D2 in MLTTSigmaId.Algorithmic.ConvSymmetry.
    As in MLTTTarget.Algorithmic.ConvConv, the premises are
    [inhabited] declarative facts instead of D2's bundled ones, and the
    algorithmic derivation is computed through
    MLTTTarget.Algorithmic.ConvConvBasics. The cases of universes,
    decodings, codes and lifts are written here. The file is over 250
    lines and stays whole, as one induction.

    The file is D3's MLTTUniverses.Algorithmic.ConvSymmetry, with the
    cases of unit, booleans, sums and their codes added.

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
    MLTTTarget.Algorithmic.ConvSoundness,
    MLTTTarget.Algorithmic.ConvConvBasics,
    MLTTTarget.Algorithmic.ConvConv.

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
From Loquat.MLTTTarget.Algorithmic Require Import ConvSoundness ConvConvBasics
  ConvConv.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** ** Changing the type of a term conversion *)

Lemma algo_conv_retype {Γ A A' t u} :
  [Γ |-[al] t ≅ u : A] -> inhabited ([Γ |-[de] A ≅ A']) ->
  inhabited ([Γ |-[de] t : A]) -> inhabited ([Γ |-[de] u : A]) ->
  [Γ |-[al] t ≅ u : A'].
Proof.
  intros d cA ht hu.
  apply (fst (snd (snd (snd (snd algo_conv_conv)))) _ _ _ _ d); tea.
  destruct ht as [ht]; constructor; exact (ctx_refl _ (boundary_tm_ctx ht)).
Qed.

Lemma conv_ctx_cons_conv {Δ Γ A A'} :
  inhabited ([|-[de] Δ ≅ Γ]) -> inhabited ([Γ |-[de] A' ≅ A]) ->
  inhabited ([|-[de] Δ,, A' ≅ Γ,, A]).
Proof.
  intros hΓ c; destruct (stab_ty_conv hΓ c) as [c'], hΓ as [hΓ].
  constructor; now constructor.
Qed.

(** ** Symmetry *)

Section Symmetry.

  Let PTyEq (Γ : context) (A B : term) := forall Δ,
    inhabited ([|-[de] Δ ≅ Γ]) ->
    inhabited ([Γ |-[de] A]) -> inhabited ([Γ |-[de] B]) ->
    [Δ |-[al] B ≅ A].
  Let PTyRedEq (Γ : context) (A B : term) := forall Δ,
    inhabited ([|-[de] Δ ≅ Γ]) ->
    inhabited ([Γ |-[de] A]) -> inhabited ([Γ |-[de] B]) ->
    [Δ |-[al] B ≅h A].
  Let PNeEq (Γ : context) (A m n : term) := forall Δ,
    inhabited ([|-[de] Δ ≅ Γ]) ->
    inhabited (well_typed (ta := de) Γ m) ->
    inhabited (well_typed (ta := de) Γ n) ->
    ∑ A', [Δ |-[al] n ~ m ▹ A'] × inhabited ([Δ |-[de] A' ≅ A]).
  Let PNeRedEq (Γ : context) (A m n : term) := forall Δ,
    inhabited ([|-[de] Δ ≅ Γ]) ->
    inhabited (well_typed (ta := de) Γ m) ->
    inhabited (well_typed (ta := de) Γ n) ->
    ∑ A', [Δ |-[al] n ~h m ▹ A'] × inhabited ([Δ |-[de] A' ≅ A]).
  Let PTmEq (Γ : context) (A t u : term) := forall Δ,
    inhabited ([|-[de] Δ ≅ Γ]) ->
    inhabited ([Γ |-[de] t : A]) -> inhabited ([Γ |-[de] u : A]) ->
    [Δ |-[al] u ≅ t : A].
  Let PTmRedEq (Γ : context) (A t u : term) := forall Δ,
    inhabited ([|-[de] Δ ≅ Γ]) ->
    inhabited ([Γ |-[de] t : A]) -> inhabited ([Γ |-[de] u : A]) ->
    [Δ |-[al] u ≅h t : A].

  Theorem algo_conv_sym :
    AlgoConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply AlgoConvInduction.
    (** Conversion of types *)
    - intros * rA rB _ IH Δ hΓ hA hB.
      econstructor; [exact rB|exact rA|]; apply IH; tea.
      + uninh; exact (subject_reduction_raw_ty hA rA).
      + uninh; exact (subject_reduction_raw_ty hB rB).
    - intros * dA IHA dB IHB Δ hΓ hT hT'.
      assert (h : inhabited ([× [Γ |-[de] A], [Γ |-[de] A'], [Γ,, A |-[de] B],
        [Γ,, A |-[de] B'] & [Γ |-[de] A' ≅ A]])).
      { uninh; destruct (prod_ty_inv _ _ _ hT) as [hA hB].
        destruct (prod_ty_inv _ _ _ hT') as [hA' hB'0].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [c].
        destruct (fst (stability1 _ _ _ c) _ hB'0) as [hB'].
        constructor; split; tea; now apply TypeSym. }
      econstructor; [apply IHA|apply IHB]; tea.
      all: try (destruct h as [[]]; now constructor).
      apply conv_ctx_cons_conv; tea; destruct h as [[]]; now constructor.
    - intros; constructor.
    - intros; constructor.
    - intros; constructor.
    - intros * dA IHA dB IHB Δ hΓ hT hT'.
      assert (h : inhabited ([× [Γ |-[de] A], [Γ |-[de] A'], [Γ,, A |-[de] B],
        [Γ,, A |-[de] B'] & [Γ |-[de] A' ≅ A]])).
      { uninh; destruct (sig_ty_inv _ _ _ hT) as [hA hB].
        destruct (sig_ty_inv _ _ _ hT') as [hA' hB'0].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [c].
        destruct (fst (stability1 _ _ _ c) _ hB'0) as [hB'].
        constructor; split; tea; now apply TypeSym. }
      econstructor; [apply IHA|apply IHB]; tea.
      all: try (destruct h as [[]]; now constructor).
      apply conv_ctx_cons_conv; tea; destruct h as [[]]; now constructor.
    - intros * dA IHA dx IHx dy IHy Δ hΓ hT hT'.
      assert (h : inhabited ([× [Γ |-[de] A], [Γ |-[de] A'], [Γ |-[de] x : A],
        [Γ |-[de] x' : A], [Γ |-[de] y : A], [Γ |-[de] y' : A] &
        [Γ |-[de] A ≅ A']])).
      { uninh; destruct (id_ty_inv _ _ _ _ hT) as [hA hx hy].
        destruct (id_ty_inv _ _ _ _ hT') as [hA' hx' hy'].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [c].
        constructor; split; tea; eapply wfTermConv; tea; now apply TypeSym. }
      econstructor; [apply IHA; tea; destruct h as [[]]; now constructor
        |eapply (algo_conv_retype (A := A)); [apply IHx; tea|..]
        |eapply (algo_conv_retype (A := A)); [apply IHy; tea|..]].
      all: destruct h as [[]]; try now constructor.
      all: first [eapply stab_ty_conv|eapply stab_tm]; tea; now constructor.
    - intros; constructor.
    - intros; constructor.
    - intros * dA IHA dB IHB Δ hΓ hT hT'.
      assert (h : inhabited ([× [Γ |-[de] A], [Γ |-[de] A'], [Γ |-[de] B] &
        [Γ |-[de] B']])).
      { uninh; destruct (sum_ty_inv _ _ _ hT), (sum_ty_inv _ _ _ hT').
        constructor; now split. }
      econstructor; [apply IHA|apply IHB]; tea.
      all: destruct h as [[]]; now constructor.
    - intros * wm wn dm IH Δ hΓ hT hT'.
      assert (h : inhabited (well_typed (ta := de) Γ m) ×
        inhabited (well_typed (ta := de) Γ n)).
      { split; uninh; [destruct (el_ty_inv _ _ hT) as [l h]
          |destruct (el_ty_inv _ _ hT') as [l h]].
        all: constructor; now eexists. }
      destruct h as [hm hn], (IH Δ hΓ hm hn) as [T' [d _]].
      now econstructor.
    (** Conversion of neutrals *)
    - intros * hin Δ hΓ _ _.
      assert (h : inhabited (∑ d', in_ctx Δ n d' × [Δ |-[de] d' ≅ decl]))
        by (destruct hΓ as [hΓ]; now eapply in_ctx_conv_r).
      destruct (in_ctx_dec Δ n) as [[d' hd']|nd].
      2: exfalso; destruct h as [[? [? _]]]; eauto.
      exists d'; split; [now constructor|].
      destruct h as [[d'' [hd'' c]]]; constructor.
      now rewrite (in_ctx_inj _ _ _ _ hd' hd'').
    - intros * dm IHm dt IHt Δ hΓ wt wt'.
      assert (h : inhabited ([× well_typed (ta := de) Γ m, well_typed (ta := de) Γ n,
        [Γ |-[de] t : A], [Γ |-[de] u : A] & [Γ |-[de] u ≅ t : A]])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'].
        destruct (termGen' _ _ _ hT) as [(? & (A0 & B0 & [-> hm ht]) & _)].
        destruct (termGen' _ _ _ hT') as [(? & (A1 & B1 & [-> hn hu]) & _)].
        destruct (neu_red_sound dm ltac:(constructor; now eexists)
          ltac:(constructor; now eexists)) as [c].
        destruct (boundary_tm_conv_l c) as [hm'], (boundary_tm_conv_r c) as [hn'].
        destruct (type_uniq hm' hm) as [[[eA _]]%prod_ty_inj].
        destruct (type_uniq hn' hn) as [[[eA' _]]%prod_ty_inj].
        assert (ht' : [Γ |-[de] t : A]) by now eapply wfTermConv.
        assert (hu' : [Γ |-[de] u : A]) by now eapply wfTermConv.
        destruct (algo_conv_sound_tm _ _ _ _ ht' hu' dt) as [ctu].
        constructor; split; try (now eexists); tea; now apply TermSym. }
      destruct (IHm Δ hΓ) as [T' [d c]].
      1,2: destruct h as [[]]; now constructor.
      hd_view (algo_conv_neu_red_whnf d) c.
      eexists; split.
      + eapply neuAppCongAlg; [exact d|eapply (algo_conv_retype (A := A)); [apply IHt; tea|..]].
        1,2: destruct h as [[]]; now constructor.
        1: destruct v as [[]]; now constructor.
        all: eapply stab_tm; tea; destruct h as [[]]; now constructor.
      + destruct v as [[_ cB]].
        destruct (stab_tm_conv hΓ (A := A) (t := u) (u := t)) as [cut].
        1: destruct h as [[]]; now constructor.
        exact (fst (snd (snd (typing_subst1_conv _ _ _ _ cut))) _ _ cB).
    - intros * dn IHn dP IHP dz IHz ds IHs Δ hΓ wt wt'.
      assert (h : inhabited ([× well_typed (ta := de) Γ n, well_typed (ta := de) Γ n',
        [Γ,, tNat |-[de] P], [Γ,, tNat |-[de] P'], [Γ |-[de] tNat] &
        [× [Γ |-[de] hz : P[tZero..]], [Γ |-[de] hz' : P[tZero..]],
           [Γ |-[de] hs : elimSuccHypTy P], [Γ |-[de] hs' : elimSuccHypTy P],
           [Γ |-[de] P[tZero..] ≅ P'[tZero..]],
           [Γ |-[de] elimSuccHypTy P ≅ elimSuccHypTy P'] &
           [Γ |-[de] P'[n'..] ≅ P[n..]]]])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'].
        destruct (termGen' _ _ _ hT) as [(? & [-> wP wz ws wn] & _)].
        destruct (termGen' _ _ _ hT') as [(? & [-> wP' wz' ws' wn'] & _)].
        destruct (algo_conv_sound_ty _ _ _ wP wP' dP) as [cP].
        pose proof (wΓ := boundary_tm_ctx wn).
        pose proof (cz := fst (snd (snd (typing_subst1 _ _ _ (wfTermZero wΓ)))) _ _ cP).
        pose proof (cs := elimSuccHypTy_conv _ _ _ wΓ wP cP).
        destruct (neu_red_sound dn ltac:(constructor; now eexists)
          ltac:(constructor; now eexists)) as [cn].
        destruct (fst (snd (snd (typing_subst1_conv _ _ _ _ (TermSym cn)))) _ _
          (TypeSym cP)) as [cPn].
        constructor; split; try (now eexists); tea.
        1: now constructor.
        split; tea; eapply wfTermConv; tea; now apply TypeSym. }
      destruct (IHn Δ hΓ) as [T' [d c]].
      1,2: destruct h as [[]]; now constructor.
      hd_view (algo_conv_neu_red_whnf d) c.
      exists P'[n'..]; split.
      + eapply neuNatElimCong; [exact d|apply IHP
          |eapply (algo_conv_retype (A := P[tZero..])); [apply IHz; tea|..]
          |eapply (algo_conv_retype (A := elimSuccHypTy P)); [apply IHs; tea|..]].
        1: apply conv_ctx_cons; tea; destruct h as [[]]; now constructor.
        all: destruct h as [[? ? ? ? ? []]]; try now constructor.
        all: first [eapply stab_ty_conv|eapply stab_tm]; tea; now constructor.
      + eapply stab_ty_conv; tea; destruct h as [[? ? ? ? ? []]]; now constructor.
    - intros * dE IHe dP IHP Δ hΓ wt wt'.
      assert (h : inhabited ([× well_typed (ta := de) Γ e, well_typed (ta := de) Γ e',
        [Γ,, tEmpty |-[de] P], [Γ,, tEmpty |-[de] P'], [Γ |-[de] tEmpty] &
        [Γ |-[de] P'[e'..] ≅ P[e..]]])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'].
        destruct (termGen' _ _ _ hT) as [(? & [-> wP we] & _)].
        destruct (termGen' _ _ _ hT') as [(? & [-> wP' we'] & _)].
        destruct (algo_conv_sound_ty _ _ _ wP wP' dP) as [cP].
        destruct (neu_red_sound dE ltac:(constructor; now eexists)
          ltac:(constructor; now eexists)) as [ce].
        destruct (fst (snd (snd (typing_subst1_conv _ _ _ _ (TermSym ce)))) _ _
          (TypeSym cP)) as [cPe].
        constructor; split; try (now eexists); tea.
        constructor; exact (boundary_tm_ctx we). }
      destruct (IHe Δ hΓ) as [T' [d c]].
      1,2: destruct h as [[]]; now constructor.
      hd_view (algo_conv_neu_red_whnf d) c.
      exists P'[e'..]; split.
      + econstructor; [exact d|apply IHP].
        all: destruct h as [[]]; try now constructor.
        apply conv_ctx_cons; tea; now constructor.
      + eapply stab_ty_conv; tea; destruct h as [[]]; now constructor.
    - intros * dm IHm Δ hΓ wt wt'.
      assert (h : inhabited (well_typed (ta := de) Γ m) ×
        inhabited (well_typed (ta := de) Γ n)).
      { split; uninh; [destruct wt as [T hT]|destruct wt' as [T hT]].
        all: destruct (termGen' _ _ _ hT) as [(? & (A0 & B0 & [-> hm]) & _)].
        all: constructor; now eexists. }
      destruct h as [hm hn], (IHm Δ hΓ hm hn) as [T' [d c]].
      hd_view (algo_conv_neu_red_whnf d) c.
      eexists; split; [now econstructor|].
      now destruct v as [[cA _]].
    - intros * dm IHm Δ hΓ wt wt'.
      assert (h : inhabited (well_typed (ta := de) Γ m) ×
        inhabited (well_typed (ta := de) Γ n)).
      { split; uninh; [destruct wt as [T hT]|destruct wt' as [T hT]].
        all: destruct (termGen' _ _ _ hT) as [(? & (A0 & B0 & [-> hm]) & _)].
        all: constructor; now eexists. }
      destruct h as [hm hn], (IHm Δ hΓ hm hn) as [T' [d c]].
      hd_view (algo_conv_neu_red_whnf d) c.
      eexists; split; [now econstructor|].
      destruct (neu_red_sound dm hm hn) as [cm].
      destruct (stab_tm_conv hΓ (inhabits (TermSym cm))) as [cnm].
      destruct v as [[cA cB]].
      exact (fst (snd (snd (typing_subst1_conv _ _ _ _
        (TermConv (TermFstCong cnm) (TypeSym cA))))) _ _ cB).
    - (* J: the arguments that the algorithm does not compare are
         convertible through the type of the neutral. *)
      intros * dE IHe dP IHP dr IHr Δ hΓ wt wt'.
      assert (h : inhabited ([× well_typed (ta := de) Γ e, well_typed (ta := de) Γ e',
        [Γ |-[de] A ≅ A'], [Γ |-[de] x ≅ x' : A], [Γ |-[de] P'[e' .: y'..] ≅ P[e .: y..]] &
        [× [(Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[de] P],
           [(Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[de] P'],
           [Γ |-[de] hr : P[tRefl A x .: x..]],
           [Γ |-[de] hr' : P[tRefl A x .: x..]] &
           [Γ |-[de] P[tRefl A x .: x..] ≅ P'[tRefl A' x' .: x'..]]]])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'].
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
        1: now apply TypeSym.
        split; tea; now eapply wfTermConv, TypeSym. }
      destruct (IHe Δ hΓ) as [T' [d c]].
      1,2: destruct h as [[]]; now constructor.
      hd_view (algo_conv_neu_red_whnf d) c.
      exists P'[e' .: y'..]; split.
      + eapply neuIdElimCong; [exact d|apply IHP
          |eapply (algo_conv_retype (A := P[tRefl A x .: x..])); [apply IHr; tea|..]].
        all: destruct h as [[? ? ? ? ? []]]; try now constructor.
        * destruct hΓ as [hΓ]; destruct (conv_ctx_sym hΓ) as [hΓ'].
          exact (idElimMotiveCtxConv hΓ' c0 c1).
        * eapply stab_ty_conv; tea; now constructor.
        * eapply stab_tm; tea; now constructor.
        * eapply stab_tm; tea; now constructor.
      + eapply stab_ty_conv; tea; destruct h as [[]]; now constructor.
    - intros * db IHb dP IHP dt IHt df IHf Δ hΓ wt wt'.
      assert (h : inhabited ([× well_typed (ta := de) Γ b, well_typed (ta := de) Γ b',
        [Γ,, tBool |-[de] P], [Γ,, tBool |-[de] P'], [Γ |-[de] tBool] &
        [× [Γ |-[de] ht : P[tTrue..]], [Γ |-[de] ht' : P[tTrue..]],
           [Γ |-[de] hf : P[tFalse..]], [Γ |-[de] hf' : P[tFalse..]],
           [Γ |-[de] P[tTrue..] ≅ P'[tTrue..]],
           [Γ |-[de] P[tFalse..] ≅ P'[tFalse..]] &
           [Γ |-[de] P'[b'..] ≅ P[b..]]]])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'].
        destruct (termGen' _ _ _ hT) as [(? & [-> wP wtt wff wb] & _)].
        destruct (termGen' _ _ _ hT') as [(? & [-> wP' wtt' wff' wb'] & _)].
        destruct (algo_conv_sound_ty _ _ _ wP wP' dP) as [cP].
        pose proof (wΓ := boundary_tm_ctx wb).
        pose proof (ct := fst (snd (snd (typing_subst1 _ _ _ (wfTermTrue wΓ)))) _ _ cP).
        pose proof (cf := fst (snd (snd (typing_subst1 _ _ _ (wfTermFalse wΓ)))) _ _ cP).
        destruct (neu_red_sound db ltac:(constructor; now eexists)
          ltac:(constructor; now eexists)) as [cb].
        destruct (fst (snd (snd (typing_subst1_conv _ _ _ _ (TermSym cb)))) _ _
          (TypeSym cP)) as [cPb].
        constructor; split; try (now eexists); tea.
        1: now constructor.
        split; tea; eapply wfTermConv; tea; now apply TypeSym. }
      destruct (IHb Δ hΓ) as [T' [d c]].
      1,2: destruct h as [[]]; now constructor.
      hd_view (algo_conv_neu_red_whnf d) c.
      exists P'[b'..]; split.
      + eapply neuBoolElimCong; [exact d|apply IHP
          |eapply (algo_conv_retype (A := P[tTrue..])); [apply IHt; tea|..]
          |eapply (algo_conv_retype (A := P[tFalse..])); [apply IHf; tea|..]].
        1: apply conv_ctx_cons; tea; destruct h as [[]]; now constructor.
        all: destruct h as [[? ? ? ? ? []]]; try now constructor.
        all: first [eapply stab_ty_conv|eapply stab_tm]; tea; now constructor.
      + eapply stab_ty_conv; tea; destruct h as [[? ? ? ? ? []]]; now constructor.
    - (* The eliminator of sums: as for J, the annotations are convertible
         through the type of the neutral. *)
      intros * ds IHs dP IHP dl IHl dr IHr Δ hΓ wt wt'.
      assert (h : inhabited ([× well_typed (ta := de) Γ s, well_typed (ta := de) Γ s',
        [Γ |-[de] A' ≅ A], [Γ |-[de] B' ≅ B], [Γ |-[de] P'[s'..] ≅ P[s..]] &
        [× [Γ,, tSum A B |-[de] P], [Γ,, tSum A B |-[de] P'],
           [Γ,, A |-[de] hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑],
           [Γ,, A |-[de] hl' : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑],
           [Γ,, B |-[de] hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑],
           [Γ,, B |-[de] hr' : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑],
           [Γ,, A |-[de] P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ ≅
             P'[tInl A'⟨↑⟩ B'⟨↑⟩ (tRel 0)]⇑] &
           [Γ,, B |-[de] P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ ≅
             P'[tInr A'⟨↑⟩ B'⟨↑⟩ (tRel 0)]⇑]]])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'].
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
        destruct (fst (snd (snd (typing_subst1_conv _ _ _ _
          (TermSym (TermConv cs e1))))) _ _ (TypeSym cP)) as [cPs].
        constructor; split; try (now eexists); tea.
        1,2: now apply TypeSym.
        split; tea.
        + exact (wfTermConv wl'' (TypeSym cl0)).
        + exact (wfTermConv wr'' (TypeSym cr0)). }
      assert (cΓS : inhabited ([|-[de] Δ,, tSum A' B' ≅ Γ,, tSum A B])).
      { apply conv_ctx_cons_conv; tea; destruct h as [[? ? cA cB]].
        constructor; exact (TypeSumCong cA cB). }
      assert (cΓA : inhabited ([|-[de] Δ,, A' ≅ Γ,, A]))
        by (apply conv_ctx_cons_conv; tea; destruct h as [[]]; now constructor).
      assert (cΓB : inhabited ([|-[de] Δ,, B' ≅ Γ,, B]))
        by (apply conv_ctx_cons_conv; tea; destruct h as [[]]; now constructor).
      destruct (IHs Δ hΓ) as [T' [d c]].
      1,2: destruct h as [[]]; now constructor.
      hd_view (algo_conv_neu_red_whnf d) c.
      exists P'[s'..]; split.
      + eapply neuSumElimCong; [exact d|apply IHP
          |eapply (algo_conv_retype (A := P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑)); [apply IHl; tea|..]
          |eapply (algo_conv_retype (A := P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑)); [apply IHr; tea|..]].
        all: destruct h as [[? ? ? ? ? []]]; tea; try now constructor.
        all: first [eapply stab_ty_conv|eapply stab_tm]; tea; now constructor.
      + eapply stab_ty_conv; tea; destruct h as [[]]; now constructor.
    - intros * dn IHn Δ hΓ wt wt'.
      assert (h : inhabited (well_typed (ta := de) Γ n) ×
        inhabited (well_typed (ta := de) Γ n')).
      { split; uninh; [destruct wt as [T hT]|destruct wt' as [T hT]].
        all: destruct (termGen' _ _ _ hT) as [(? & (l0 & [-> hm]) & _)].
        all: constructor; now eexists. }
      destruct h as [hm hn], (IHn Δ hΓ hm hn) as [T' [d c]].
      hd_view (algo_conv_neu_red_whnf d) c.
      eexists; split; [now econstructor|].
      destruct hΓ as [hΓ]; destruct (conv_ctx_wf hΓ) as [[wΔ _]].
      constructor; apply TypeRefl; now econstructor.
    - intros * dm IHm rA wA Δ hΓ wm wn.
      destruct (IHm Δ hΓ wm wn) as [T' [d c]].
      destruct (ty_whnf_type (Γ := Δ) (A := T')) as [T'' [r w]].
      1: destruct c as [c]; exact (boundary_ty_conv_l c).
      exists T''; split; [econstructor; eassumption|].
      destruct (neu_ty dm wm wn) as [hA].
      destruct (subject_reduction_type hA rA) as [cA%RedConvTyC].
      destruct (stab_ty_conv hΓ (inhabits cA)) as [cA'].
      destruct c as [c].
      destruct (boundary_ty_conv_l c) as [wT'].
      destruct (subject_reduction_type wT' r) as [cT%RedConvTyC].
      constructor; exact (TypeTrans (TypeSym cT) (TypeTrans c cA')).
    (** Conversion of terms *)
    - intros * rA rt ru _ IH Δ hΓ ht hu.
      econstructor; [exact rA|exact ru|exact rt|].
      apply IH; tea.
      + uninh; destruct (boundary_tm ht) as [wA].
        destruct (subject_reduction_type wA rA) as [c1%RedConvTyC].
        destruct (subject_reduction_raw ht rt) as [ht'].
        constructor; exact (wfTermConv ht' c1).
      + uninh; destruct (boundary_tm hu) as [wA].
        destruct (subject_reduction_type wA rA) as [c1%RedConvTyC].
        destruct (subject_reduction_raw hu ru) as [hu'].
        constructor; exact (wfTermConv hu' c1).
    - intros; constructor.
    - intros * _ IH Δ hΓ ht hu.
      constructor; apply IH; tea.
      + uninh; destruct (termGen' _ _ _ ht) as [(? & [_ wt] & _)]; now constructor.
      + uninh; destruct (termGen' _ _ _ hu) as [(? & [_ wt] & _)]; now constructor.
    - intros * wf wg _ IH Δ hΓ hf hg.
      constructor; tea; apply IH; tea.
      + apply conv_ctx_cons; tea; uninh.
        destruct (boundary_tm hf) as [[wA _]%prod_ty_inv]; now constructor.
      + uninh; exact (typing_eta' _ _ _ _ hf).
      + uninh; exact (typing_eta' _ _ _ _ hg).
    - intros * wp wq d1 IH1 _ IH2 Δ hΓ hp hq.
      assert (h : inhabited ([× [Γ |-[de] tFst p : A], [Γ |-[de] tFst q : A],
        [Γ |-[de] tSnd p : B[(tFst p)..]], [Γ |-[de] tSnd q : B[(tFst p)..]] &
        [Γ |-[de] B[(tFst p)..] ≅ B[(tFst q)..]]])).
      { uninh; destruct (boundary_tm hp) as [[wA wB]%sig_ty_inv].
        destruct (algo_conv_sound_tm _ _ _ _ (wfTermFst hp) (wfTermFst hq) d1) as [c1].
        destruct (fst (typing_subst1_conv _ _ _ _ (TermSym c1)) _ wB) as [cB].
        destruct (fst (typing_subst1_conv _ _ _ _ c1) _ wB) as [cB'].
        constructor; split; [exact (wfTermFst hp)|exact (wfTermFst hq)
          |exact (wfTermSnd hp)|exact (wfTermConv (wfTermSnd hq) cB)|exact cB']. }
      constructor; tea;
        [apply IH1|eapply (algo_conv_retype (A := B[(tFst p)..])); [apply IH2|..]]; tea.
      all: destruct h as [[]]; try now constructor.
      + eapply stab_ty_conv; tea; now constructor.
      + eapply stab_tm; tea; now constructor.
      + eapply stab_tm; tea; now constructor.
    - intros; constructor.
    - intros * wt wu Δ hΓ _ _; now constructor.
    - intros; constructor.
    - intros; constructor.
    - intros * _ IH Δ hΓ h h'.
      constructor; apply IH; tea.
      + uninh; destruct (termGen' _ _ _ h) as [(? & [-> _ _ wa] & e)].
        destruct (sum_ty_inj e) as [[eA _]]; constructor; now eapply wfTermConv.
      + uninh; destruct (termGen' _ _ _ h') as [(? & [-> _ _ wa] & e)].
        destruct (sum_ty_inj e) as [[eA _]]; constructor; now eapply wfTermConv.
    - intros * _ IH Δ hΓ h h'.
      constructor; apply IH; tea.
      + uninh; destruct (termGen' _ _ _ h) as [(? & [-> _ _ wb] & e)].
        destruct (sum_ty_inj e) as [[_ eB]]; constructor; now eapply wfTermConv.
      + uninh; destruct (termGen' _ _ _ h') as [(? & [-> _ _ wb] & e)].
        destruct (sum_ty_inj e) as [[_ eB]]; constructor; now eapply wfTermConv.
    - intros; constructor.
    - intros; constructor.
    - intros; constructor.
    - intros * da IHa _ IHb Δ hΓ h h'.
      assert (hs : inhabited ([× [Γ |-[de] a : U l], [Γ |-[de] a' : U l],
        [Γ,, tEl a |-[de] b : U l], [Γ,, tEl a |-[de] b' : U l] &
        [Γ |-[de] tEl a' ≅ tEl a]])).
      { uninh.
        destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wb]) & e)].
        destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wb']) & e')].
        apply univ_ty_inj in e, e'; subst.
        destruct (algo_conv_sound_tm _ _ _ _ wa wa' da) as [ca].
        destruct (fst (snd (stability1 _ _ _ (TypeElCong ca))) _ _ wb') as [wb''].
        constructor; split; tea; exact (TypeSym (TypeElCong ca)). }
      constructor; [apply IHa|apply IHb]; tea.
      all: try (destruct hs as [[]]; now constructor).
      apply conv_ctx_cons_conv; tea; destruct hs as [[]]; now constructor.
    - intros * da IHa _ IHb Δ hΓ h h'.
      assert (hs : inhabited ([× [Γ |-[de] a : U l], [Γ |-[de] a' : U l],
        [Γ,, tEl a |-[de] b : U l], [Γ,, tEl a |-[de] b' : U l] &
        [Γ |-[de] tEl a' ≅ tEl a]])).
      { uninh.
        destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wb]) & e)].
        destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wb']) & e')].
        apply univ_ty_inj in e, e'; subst.
        destruct (algo_conv_sound_tm _ _ _ _ wa wa' da) as [ca].
        destruct (fst (snd (stability1 _ _ _ (TypeElCong ca))) _ _ wb') as [wb''].
        constructor; split; tea; exact (TypeSym (TypeElCong ca)). }
      constructor; [apply IHa|apply IHb]; tea.
      all: try (destruct hs as [[]]; now constructor).
      apply conv_ctx_cons_conv; tea; destruct hs as [[]]; now constructor.
    - intros * da IHa dx IHx dy IHy Δ hΓ h h'.
      assert (hs : inhabited ([× [Γ |-[de] a : U l], [Γ |-[de] a' : U l],
        [Γ |-[de] x : tEl a], [Γ |-[de] x' : tEl a], [Γ |-[de] y : tEl a],
        [Γ |-[de] y' : tEl a] & [Γ |-[de] tEl a ≅ tEl a']])).
      { uninh.
        destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wx wy]) & e)].
        destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wx' wy']) & e')].
        apply univ_ty_inj in e, e'; subst.
        destruct (algo_conv_sound_tm _ _ _ _ wa wa' da) as [ca].
        pose proof (cel := TypeSym (TypeElCong ca)).
        constructor; split; tea; try now eapply wfTermConv.
        exact (TypeElCong ca). }
      constructor; [apply IHa; tea; destruct hs as [[]]; now constructor
        |eapply (algo_conv_retype (A := tEl a)); [apply IHx; tea|..]
        |eapply (algo_conv_retype (A := tEl a)); [apply IHy; tea|..]].
      all: destruct hs as [[]]; try now constructor.
      all: first [eapply stab_ty_conv|eapply stab_tm]; tea; now constructor.
    - intros; constructor.
    - intros; constructor.
    - intros * da IHa db IHb Δ hΓ h h'.
      assert (hs : inhabited ([× [Γ |-[de] a : U l], [Γ |-[de] a' : U l],
        [Γ |-[de] b : U l] & [Γ |-[de] b' : U l]])).
      { uninh.
        destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wb]) & e)].
        destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wb']) & e')].
        apply univ_ty_inj in e, e'; subst.
        constructor; now split. }
      constructor; [apply IHa|apply IHb]; tea.
      all: destruct hs as [[]]; now constructor.
    - intros * dm IH hP Δ hΓ hm hn.
      destruct (IH Δ hΓ) as [T' [d _]].
      1,2: uninh; constructor; now eexists.
      now econstructor.
  Qed.

End Symmetry.
