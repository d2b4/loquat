(** Typed algorithmic conversion of D5 is stable under a change of its
    context and of its input type to convertible ones; neutral
    conversion may then output a different, convertible type.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvProperties.v at commit 9ca549d, its
    section AlgoConvConv, as adapted for D2 in
    MLTTSigmaId.Algorithmic.ConvConv. D5's declarative facts are
    [inhabited] statements, so the premises are too, and the
    algorithmic derivation is computed by decisions: a variable's type
    by deciding [in_ctx], the weak-head normal form of a new type by
    [normalising_type], and its head by [ty_conv_inj]
    (MLTTTarget.Algorithmic.ConvConvBasics). The cases of universes,
    decodings, codes and lifts are written here. The file is over 250
    lines and stays whole, as one induction.

    The file is D3's MLTTUniverses.Algorithmic.ConvConv, with the cases
    of unit, booleans, sums and their codes added.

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
    MLTTTarget.Algorithmic.ConvConvBasics.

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
From Loquat.MLTTTarget.Algorithmic Require Import ConvSoundness ConvConvBasics.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** ** Stability of algorithmic conversion by context and type change *)

Section AlgoConvConv.

  Let PTyEq (Γ : context) (A B : term) := forall Γ',
    inhabited ([|-[de] Γ' ≅ Γ]) ->
    inhabited ([Γ |-[de] A]) -> inhabited ([Γ |-[de] B]) ->
    [Γ' |-[al] A ≅ B].
  Let PTyRedEq (Γ : context) (A B : term) := forall Γ',
    inhabited ([|-[de] Γ' ≅ Γ]) ->
    inhabited ([Γ |-[de] A]) -> inhabited ([Γ |-[de] B]) ->
    [Γ' |-[al] A ≅h B].
  Let PNeEq (Γ : context) (A m n : term) := forall Γ',
    inhabited ([|-[de] Γ' ≅ Γ]) ->
    inhabited (well_typed (ta := de) Γ m) ->
    inhabited (well_typed (ta := de) Γ n) ->
    ∑ A', [Γ' |-[al] m ~ n ▹ A'] × inhabited ([Γ' |-[de] A' ≅ A]).
  Let PNeRedEq (Γ : context) (A m n : term) := forall Γ',
    inhabited ([|-[de] Γ' ≅ Γ]) ->
    inhabited (well_typed (ta := de) Γ m) ->
    inhabited (well_typed (ta := de) Γ n) ->
    ∑ A', [Γ' |-[al] m ~h n ▹ A'] × inhabited ([Γ' |-[de] A' ≅ A]).
  Let PTmEq (Γ : context) (A t u : term) := forall Γ' A',
    inhabited ([|-[de] Γ' ≅ Γ]) -> inhabited ([Γ' |-[de] A ≅ A']) ->
    inhabited ([Γ |-[de] t : A]) -> inhabited ([Γ |-[de] u : A]) ->
    [Γ' |-[al] t ≅ u : A'].
  Let PTmRedEq (Γ : context) (A t u : term) := forall Γ' A',
    inhabited ([|-[de] Γ' ≅ Γ]) -> whnf A' -> inhabited ([Γ' |-[de] A ≅ A']) ->
    inhabited ([Γ |-[de] t : A]) -> inhabited ([Γ |-[de] u : A]) ->
    [Γ' |-[al] t ≅h u : A'].

  Theorem algo_conv_conv :
    AlgoConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply AlgoConvInduction.
    (** Conversion of types *)
    - intros * rA rB _ IH Γ' hΓ hA hB.
      econstructor; [exact rA|exact rB|]; apply IH; tea.
      + uninh; exact (subject_reduction_raw_ty hA rA).
      + uninh; exact (subject_reduction_raw_ty hB rB).
    - intros * dA IHA dB IHB Γ' hΓ hT hT'.
      assert (hA : inhabited ([Γ |-[de] A])) by (uninh; constructor; now eapply prod_ty_inv).
      assert (hB : inhabited ([Γ,, A |-[de] B])) by (uninh; constructor; now eapply prod_ty_inv).
      assert (hA' : inhabited ([Γ |-[de] A'])) by (uninh; constructor; now eapply prod_ty_inv).
      assert (hB' : inhabited ([Γ,, A |-[de] B'])).
      { uninh; destruct (prod_ty_inv _ _ _ hT') as [_ hB'0].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [c].
        exact (fst (stability1 _ _ _ c) _ hB'0). }
      econstructor; [now apply IHA|apply IHB; tea].
      now apply conv_ctx_cons.
    - intros; constructor.
    - intros; constructor.
    - intros; constructor.
    - intros * dA IHA dB IHB Γ' hΓ hT hT'.
      assert (hA : inhabited ([Γ |-[de] A])) by (uninh; constructor; now eapply sig_ty_inv).
      assert (hB : inhabited ([Γ,, A |-[de] B])) by (uninh; constructor; now eapply sig_ty_inv).
      assert (hA' : inhabited ([Γ |-[de] A'])) by (uninh; constructor; now eapply sig_ty_inv).
      assert (hB' : inhabited ([Γ,, A |-[de] B'])).
      { uninh; destruct (sig_ty_inv _ _ _ hT') as [_ hB'0].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [c].
        exact (fst (stability1 _ _ _ c) _ hB'0). }
      econstructor; [now apply IHA|apply IHB; tea].
      now apply conv_ctx_cons.
    - intros * dA IHA dx IHx dy IHy Γ' hΓ hT hT'.
      assert (h : inhabited ([× [Γ |-[de] A], [Γ |-[de] A'], [Γ |-[de] x : A],
        [Γ |-[de] x' : A], [Γ |-[de] y : A] & [Γ |-[de] y' : A]])).
      { uninh; destruct (id_ty_inv _ _ _ _ hT) as [hA hx hy].
        destruct (id_ty_inv _ _ _ _ hT') as [hA' hx' hy'].
        destruct (algo_conv_sound_ty _ _ _ hA hA' dA) as [c].
        constructor; split; tea; eapply wfTermConv; tea; now apply TypeSym. }
      econstructor; [apply IHA|apply IHx|apply IHy]; tea.
      all: destruct h as [[]]; try now constructor.
      all: eapply stab_refl; tea; now constructor.
    - intros; constructor.
    - intros; constructor.
    - intros * dA IHA dB IHB Γ' hΓ hT hT'.
      assert (h : inhabited ([× [Γ |-[de] A], [Γ |-[de] A'], [Γ |-[de] B] &
        [Γ |-[de] B']])).
      { uninh; destruct (sum_ty_inv _ _ _ hT), (sum_ty_inv _ _ _ hT').
        constructor; now split. }
      econstructor; [apply IHA|apply IHB]; tea.
      all: destruct h as [[]]; now constructor.
    - intros * wm wn dm IH Γ' hΓ hT hT'.
      assert (h : inhabited (well_typed (ta := de) Γ m) ×
        inhabited (well_typed (ta := de) Γ n)).
      { split; uninh; [destruct (el_ty_inv _ _ hT) as [l h]
          |destruct (el_ty_inv _ _ hT') as [l h]].
        all: constructor; now eexists. }
      destruct h as [hm hn], (IH Γ' hΓ hm hn) as [T' [d _]].
      now econstructor.
    (** Conversion of neutrals *)
    - intros * hin Γ' hΓ _ _.
      assert (h : inhabited (∑ d', in_ctx Γ' n d' × [Γ' |-[de] d' ≅ decl]))
        by (destruct hΓ as [hΓ]; now eapply in_ctx_conv_r).
      destruct (in_ctx_dec Γ' n) as [[d' hd']|nd].
      2: exfalso; destruct h as [[? [? _]]]; eauto.
      exists d'; split; [now constructor|].
      destruct h as [[d'' [hd'' c]]]; constructor.
      now rewrite (in_ctx_inj _ _ _ _ hd' hd'').
    - intros * dm IHm dt IHt Γ' hΓ wt wt'.
      assert (h : inhabited ([× well_typed (ta := de) Γ m, well_typed (ta := de) Γ n,
        [Γ |-[de] t : A] & [Γ |-[de] u : A]])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'].
        destruct (termGen' _ _ _ hT) as [(? & (A0 & B0 & [-> hm ht]) & _)].
        destruct (termGen' _ _ _ hT') as [(? & (A1 & B1 & [-> hn hu]) & _)].
        destruct (neu_red_sound dm ltac:(constructor; now eexists)
          ltac:(constructor; now eexists)) as [c].
        destruct (boundary_tm_conv_l c) as [hm'], (boundary_tm_conv_r c) as [hn'].
        destruct (type_uniq hm' hm) as [[[eA _]]%prod_ty_inj].
        destruct (type_uniq hn' hn) as [[[eA' _]]%prod_ty_inj].
        constructor; split; try (now eexists); now eapply wfTermConv. }
      destruct (IHm Γ' hΓ) as [T' [d c]].
      1,2: destruct h as [[]]; now constructor.
      hd_view (algo_conv_neu_red_whnf d) c.
      eexists; split.
      + econstructor; [exact d|apply IHt; tea].
        1: destruct v as [[]]; now constructor.
        all: destruct h as [[]]; now constructor.
      + destruct v as [[_ cB]].
        destruct (stab_tm hΓ (A := A) (t := t)) as [ht'].
        1: destruct h as [[]]; now constructor.
        constructor; exact (fst (snd (snd (typing_subst1 _ _ _ ht'))) _ _ cB).
    - intros * dn IHn dP IHP dz IHz ds IHs Γ' hΓ wt wt'.
      assert (h : inhabited ([× well_typed (ta := de) Γ n, well_typed (ta := de) Γ n',
        [Γ,, tNat |-[de] P], [Γ,, tNat |-[de] P'], [Γ |-[de] P[n..]] &
        [× [Γ |-[de] hz : P[tZero..]], [Γ |-[de] hz' : P[tZero..]],
           [Γ |-[de] hs : elimSuccHypTy P] & [Γ |-[de] hs' : elimSuccHypTy P]]])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'].
        destruct (termGen' _ _ _ hT) as [(? & [-> wP wz ws wn] & _)].
        destruct (termGen' _ _ _ hT') as [(? & [-> wP' wz' ws' wn'] & _)].
        destruct (algo_conv_sound_ty _ _ _ wP wP' dP) as [cP].
        pose proof (wΓ := boundary_tm_ctx wn).
        pose proof (cz := fst (snd (snd (typing_subst1 _ _ _ (wfTermZero wΓ)))) _ _ cP).
        pose proof (cs := elimSuccHypTy_conv _ _ _ wΓ wP cP).
        constructor; split; try (now eexists); tea.
        1: exact (fst (typing_subst1 _ _ _ wn) _ wP).
        split; tea; eapply wfTermConv; tea; now apply TypeSym. }
      destruct (IHn Γ' hΓ) as [T' [d c]].
      1,2: destruct h as [[]]; now constructor.
      hd_view (algo_conv_neu_red_whnf d) c.
      exists P[n..]; split.
      + econstructor; [exact d|apply IHP|apply IHz|apply IHs]; tea.
        all: destruct h as [[? ? ? ? ? []]]; try now constructor.
        * apply conv_ctx_cons; tea; constructor; constructor; now eapply boundary_tm_ctx.
        * eapply stab_refl; tea; eapply boundary_tm; eassumption.
        * eapply stab_refl; tea; eapply boundary_tm; eassumption.
      + eapply stab_refl; tea; destruct h as [[]]; now constructor.
    - intros * dE IHe dP IHP Γ' hΓ wt wt'.
      assert (h : inhabited ([× well_typed (ta := de) Γ e, well_typed (ta := de) Γ e',
        [Γ,, tEmpty |-[de] P], [Γ,, tEmpty |-[de] P'] & [Γ |-[de] P[e..]]])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'].
        destruct (termGen' _ _ _ hT) as [(? & [-> wP we] & _)].
        destruct (termGen' _ _ _ hT') as [(? & [-> wP' we'] & _)].
        constructor; split; try (now eexists); tea.
        exact (fst (typing_subst1 _ _ _ we) _ wP). }
      destruct (IHe Γ' hΓ) as [T' [d c]].
      1,2: destruct h as [[]]; now constructor.
      hd_view (algo_conv_neu_red_whnf d) c.
      exists P[e..]; split.
      + econstructor; [exact d|apply IHP]; tea.
        all: destruct h as [[]]; try now constructor.
        apply conv_ctx_cons; tea; constructor.
        destruct w as [? hw]; pose proof (boundary_tm_ctx hw); now econstructor.
      + eapply stab_refl; tea; destruct h as [[]]; now constructor.
    - intros * dm IHm Γ' hΓ wt wt'.
      assert (h : inhabited (well_typed (ta := de) Γ m) ×
        inhabited (well_typed (ta := de) Γ n)).
      { split; uninh; [destruct wt as [T hT]|destruct wt' as [T hT]].
        all: destruct (termGen' _ _ _ hT) as [(? & (A0 & B0 & [-> hm]) & _)].
        all: constructor; now eexists. }
      destruct h as [hm hn], (IHm Γ' hΓ hm hn) as [T' [d c]].
      hd_view (algo_conv_neu_red_whnf d) c.
      eexists; split; [now econstructor|].
      now destruct v as [[cA _]].
    - intros * dm IHm Γ' hΓ wt wt'.
      assert (h : inhabited (well_typed (ta := de) Γ m) ×
        inhabited (well_typed (ta := de) Γ n)).
      { split; uninh; [destruct wt as [T hT]|destruct wt' as [T hT]].
        all: destruct (termGen' _ _ _ hT) as [(? & (A0 & B0 & [-> hm]) & _)].
        all: constructor; now eexists. }
      destruct h as [hm hn], (IHm Γ' hΓ hm hn) as [T' [d c]].
      hd_view (algo_conv_neu_red_whnf d) c.
      eexists; split; [now econstructor|].
      destruct (neu_red_sound d (stab_wt hΓ hm) (stab_wt hΓ hn)) as [cm].
      destruct (boundary_tm_conv_l cm) as [hm'].
      destruct v as [[_ cB]]; constructor.
      exact (fst (snd (snd (typing_subst1 _ _ _ (wfTermFst hm')))) _ _ cB).
    - (* J: the arguments that the algorithm does not compare are
         convertible through the type of the neutral. *)
      intros * dE IHe dP IHP dr IHr Γ' hΓ wt wt'.
      assert (h : inhabited ([× well_typed (ta := de) Γ e, well_typed (ta := de) Γ e',
        [Γ |-[de] A], [Γ |-[de] x : A], [Γ |-[de] P[e .: y..]] &
        [× [(Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[de] P],
           [(Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[de] P'],
           [Γ |-[de] hr : P[tRefl A x .: x..]] &
           [Γ |-[de] hr' : P[tRefl A x .: x..]]]])).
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
        pose proof (wΓ := boundary_tm_ctx wx).
        destruct (idElimMotiveCtxConv (ctx_refl Γ wΓ) (TypeSym cA)
          (TermConv (TermSym cx) cA)) as [cΓ].
        destruct stability as (_ & sTy & _).
        destruct (sTy _ _ wP' _ cΓ) as [wP''].
        destruct (algo_conv_sound_ty _ _ _ wP wP'' dP) as [cP].
        pose proof (hs := idElim_conv_subst wΓ cx (TermReflCong cA cx)).
        destruct (fst (snd (snd (typing_subst_conv wΓ hs))) _ _ cP) as [cr0].
        destruct (boundary_ty_conv_l eT) as [wT].
        constructor; split; try (now eexists); tea.
        split; tea; now eapply wfTermConv, TypeSym. }
      destruct (IHe Γ' hΓ) as [T' [d c]].
      1,2: destruct h as [[]]; now constructor.
      hd_view (algo_conv_neu_red_whnf d) c.
      exists P[e .: y..]; split.
      + econstructor; [exact d|apply IHP|apply IHr]; tea.
        all: destruct h as [[? ? ? ? ? []]]; try now constructor.
        * destruct hΓ as [hΓ]; destruct (conv_ctx_sym hΓ) as [hΓ'].
          exact (idElimMotiveCtxConv hΓ' (TypeRefl w1) (TermRefl t)).
        * eapply stab_refl; tea; eapply boundary_tm; eassumption.
      + eapply stab_refl; tea; destruct h as [[]]; now constructor.
    - intros * db IHb dP IHP dt IHt df IHf Γ' hΓ wt wt'.
      assert (h : inhabited ([× well_typed (ta := de) Γ b, well_typed (ta := de) Γ b',
        [Γ,, tBool |-[de] P], [Γ,, tBool |-[de] P'], [Γ |-[de] P[b..]] &
        [× [Γ |-[de] ht : P[tTrue..]], [Γ |-[de] ht' : P[tTrue..]],
           [Γ |-[de] hf : P[tFalse..]] & [Γ |-[de] hf' : P[tFalse..]]]])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'].
        destruct (termGen' _ _ _ hT) as [(? & [-> wP wtt wff wb] & _)].
        destruct (termGen' _ _ _ hT') as [(? & [-> wP' wtt' wff' wb'] & _)].
        destruct (algo_conv_sound_ty _ _ _ wP wP' dP) as [cP].
        pose proof (wΓ := boundary_tm_ctx wb).
        pose proof (ct := fst (snd (snd (typing_subst1 _ _ _ (wfTermTrue wΓ)))) _ _ cP).
        pose proof (cf := fst (snd (snd (typing_subst1 _ _ _ (wfTermFalse wΓ)))) _ _ cP).
        constructor; split; try (now eexists); tea.
        1: exact (fst (typing_subst1 _ _ _ wb) _ wP).
        split; tea; eapply wfTermConv; tea; now apply TypeSym. }
      destruct (IHb Γ' hΓ) as [T' [d c]].
      1,2: destruct h as [[]]; now constructor.
      hd_view (algo_conv_neu_red_whnf d) c.
      exists P[b..]; split.
      + econstructor; [exact d|apply IHP|apply IHt|apply IHf]; tea.
        all: destruct h as [[? ? ? ? ? []]]; try now constructor.
        * apply conv_ctx_cons; tea; constructor; constructor; now eapply boundary_tm_ctx.
        * eapply stab_refl; tea; eapply boundary_tm; eassumption.
        * eapply stab_refl; tea; eapply boundary_tm; eassumption.
      + eapply stab_refl; tea; destruct h as [[]]; now constructor.
    - (* The eliminator of sums: as for J, the annotations are convertible
         through the type of the neutral. *)
      intros * ds IHs dP IHP dl IHl dr IHr Γ' hΓ wt wt'.
      assert (h : inhabited ([× well_typed (ta := de) Γ s, well_typed (ta := de) Γ s',
        [Γ |-[de] A], [Γ |-[de] B], [Γ |-[de] P[s..]] &
        [× [Γ,, tSum A B |-[de] P], [Γ,, tSum A B |-[de] P'],
           [Γ,, A |-[de] hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑],
           [Γ,, A |-[de] hl' : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑],
           [Γ,, B |-[de] hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] &
           [Γ,, B |-[de] hr' : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑]]])).
      { uninh; destruct wt as [T hT], wt' as [T' hT'].
        destruct (termGen' _ _ _ hT) as [(? & [-> wA wB wP wl wr ws] & eT)].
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
        destruct (boundary_ty_conv_l eT) as [wT].
        constructor; split; try (now eexists); tea.
        split; tea.
        + exact (wfTermConv wl'' (TypeSym cl0)).
        + exact (wfTermConv wr'' (TypeSym cr0)). }
      destruct (IHs Γ' hΓ) as [T' [d c]].
      1,2: destruct h as [[]]; now constructor.
      hd_view (algo_conv_neu_red_whnf d) c.
      exists P[s..]; split.
      + econstructor; [exact d|apply IHP|apply IHl|apply IHr]; tea.
        all: destruct h as [[? ? wA wB ? []]]; try now constructor.
        * apply conv_ctx_cons; tea; constructor; now constructor.
        * apply conv_ctx_cons; tea; now constructor.
        * eapply (stab_refl (Γ := Γ,, A)); [apply conv_ctx_cons; tea; now constructor|].
          eapply boundary_tm; eassumption.
        * apply conv_ctx_cons; tea; now constructor.
        * eapply (stab_refl (Γ := Γ,, B)); [apply conv_ctx_cons; tea; now constructor|].
          eapply boundary_tm; eassumption.
      + eapply stab_refl; tea; destruct h as [[]]; now constructor.
    - intros * dn IHn Γ' hΓ wt wt'.
      assert (h : inhabited (well_typed (ta := de) Γ n) ×
        inhabited (well_typed (ta := de) Γ n')).
      { split; uninh; [destruct wt as [T hT]|destruct wt' as [T hT]].
        all: destruct (termGen' _ _ _ hT) as [(? & (l0 & [-> hm]) & _)].
        all: constructor; now eexists. }
      destruct h as [hm hn], (IHn Γ' hΓ hm hn) as [T' [d c]].
      hd_view (algo_conv_neu_red_whnf d) c.
      eexists; split; [now econstructor|].
      destruct hΓ as [hΓ]; destruct (conv_ctx_wf hΓ) as [[wΓ' _]].
      constructor; apply TypeRefl; now econstructor.
    - intros * dm IHm rA wA Γ' hΓ wm wn.
      destruct (IHm Γ' hΓ wm wn) as [T' [d c]].
      destruct (ty_whnf_type (Γ := Γ') (A := T')) as [T'' [r w]].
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
    - intros * rA rt ru _ IH Γ' A'' hΓ cA ht hu.
      destruct (ty_whnf_type (Γ := Γ') (A := A'')) as [A3 [r3 w3]].
      1: destruct cA as [cA]; exact (boundary_ty_conv_r cA).
      econstructor; [exact r3|exact rt|exact ru|].
      apply IH; tea.
      + uninh.
        destruct (boundary_tm ht) as [wA].
        destruct (subject_reduction_type wA rA) as [c1%RedConvTyC].
        destruct (stab_ty_conv (inhabits hΓ) (inhabits c1)) as [c1'].
        destruct (boundary_ty_conv_r cA) as [wA''].
        destruct (subject_reduction_type wA'' r3) as [c3%RedConvTyC].
        constructor; exact (TypeTrans (TypeSym c1') (TypeTrans cA c3)).
      + uninh; destruct (boundary_tm ht) as [wA].
        destruct (subject_reduction_type wA rA) as [c1%RedConvTyC].
        destruct (subject_reduction_raw ht rt) as [ht'].
        constructor; exact (wfTermConv ht' c1).
      + uninh; destruct (boundary_tm hu) as [wA].
        destruct (subject_reduction_type wA rA) as [c1%RedConvTyC].
        destruct (subject_reduction_raw hu ru) as [hu'].
        constructor; exact (wfTermConv hu' c1).
    - intros * hΓ w cA _ _.
      hd_view w cA.
      constructor.
    - intros * _ IH Γ' A' hΓ w cA ht hu.
      hd_view w cA.
      constructor; apply IH; tea.
      + uninh; destruct (termGen' _ _ _ ht) as [(? & [_ wt] & _)]; now constructor.
      + uninh; destruct (termGen' _ _ _ hu) as [(? & [_ wt] & _)]; now constructor.
    - intros * wf wg _ IH Γ' A' hΓ w cA hf hg.
      hd_view w cA.
      constructor; tea; apply IH; tea.
      + uninh; destruct v as [cA1 _]; constructor; now constructor.
      + destruct v as [[_ cB]]; now constructor.
      + uninh; exact (typing_eta' _ _ _ _ hf).
      + uninh; exact (typing_eta' _ _ _ _ hg).
    - intros * wp wq d1 IH1 _ IH2 Γ' A' hΓ w cA hp hq.
      hd_view w cA.
      assert (h : inhabited ([× [Γ |-[de] tFst p : A], [Γ |-[de] tFst q : A],
        [Γ |-[de] tSnd p : B[(tFst p)..]] & [Γ |-[de] tSnd q : B[(tFst p)..]]])).
      { uninh; destruct (boundary_tm hp) as [[wA wB]%sig_ty_inv].
        destruct (algo_conv_sound_tm _ _ _ _ (wfTermFst hp) (wfTermFst hq) d1) as [c1].
        destruct (fst (typing_subst1_conv _ _ _ _ (TermSym c1)) _ wB) as [cB].
        constructor; split; [exact (wfTermFst hp)|exact (wfTermFst hq)
          |exact (wfTermSnd hp)|exact (wfTermConv (wfTermSnd hq) cB)]. }
      constructor; tea; [apply IH1|apply IH2]; tea.
      all: try (destruct h as [[]]; now constructor).
      + destruct v as [[cA1 _]]; now constructor.
      + destruct (stab_tm hΓ (A := A) (t := tFst p)) as [hp'].
        1: destruct h as [[]]; now constructor.
        destruct v as [[_ cB]].
        constructor; exact (fst (snd (snd (typing_subst1 _ _ _ hp'))) _ _ cB).
    - intros * hΓ w cA _ _.
      hd_view w cA.
      constructor.
    - intros * wt wu Γ' A' hΓ w cA _ _.
      hd_view w cA.
      now constructor.
    - intros * hΓ w cA _ _.
      hd_view w cA.
      constructor.
    - intros * hΓ w cA _ _.
      hd_view w cA.
      constructor.
    - intros * _ IH Γ' T hΓ w cA h h'.
      hd_view w cA.
      constructor; apply IH; tea.
      + destruct v as [[cA1 _]]; now constructor.
      + uninh; destruct (termGen' _ _ _ h) as [(? & [-> _ _ wa] & e)].
        destruct (sum_ty_inj e) as [[eA _]]; constructor; now eapply wfTermConv.
      + uninh; destruct (termGen' _ _ _ h') as [(? & [-> _ _ wa] & e)].
        destruct (sum_ty_inj e) as [[eA _]]; constructor; now eapply wfTermConv.
    - intros * _ IH Γ' T hΓ w cA h h'.
      hd_view w cA.
      constructor; apply IH; tea.
      + destruct v as [[_ cB1]]; now constructor.
      + uninh; destruct (termGen' _ _ _ h) as [(? & [-> _ _ wb] & e)].
        destruct (sum_ty_inj e) as [[_ eB]]; constructor; now eapply wfTermConv.
      + uninh; destruct (termGen' _ _ _ h') as [(? & [-> _ _ wb] & e)].
        destruct (sum_ty_inj e) as [[_ eB]]; constructor; now eapply wfTermConv.
    - intros * hΓ w cA _ _.
      hd_view w cA.
      constructor.
    - intros * hΓ w cA _ _.
      hd_view w cA.
      constructor.
    - intros * hΓ w cA _ _.
      hd_view w cA.
      constructor.
    - intros * da IHa _ IHb Γ' T hΓ w cA h h'.
      hd_view w cA.
      assert (hs : inhabited ([× [Γ |-[de] a : U l], [Γ |-[de] a' : U l],
        [Γ,, tEl a |-[de] b : U l] & [Γ,, tEl a |-[de] b' : U l]])).
      { uninh.
        destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wb]) & e)].
        destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wb']) & e')].
        apply univ_ty_inj in e, e'; subst.
        destruct (algo_conv_sound_tm _ _ _ _ wa wa' da) as [ca].
        destruct (fst (snd (stability1 _ _ _ (TypeElCong ca))) _ _ wb') as [wb''].
        constructor; now split. }
      constructor; [apply IHa|apply IHb]; tea.
      all: try (destruct hs as [[]]; now constructor).
      + apply conv_ctx_cons; tea; destruct hs as [[wa]]; constructor; now econstructor.
      + apply (stab_refl (Γ := Γ,, tEl a)).
        * apply conv_ctx_cons; tea; destruct hs as [[wa]]; constructor; now econstructor.
        * destruct hs as [[_ _ wb]]; exact (boundary_tm wb).
    - intros * da IHa _ IHb Γ' T hΓ w cA h h'.
      hd_view w cA.
      assert (hs : inhabited ([× [Γ |-[de] a : U l], [Γ |-[de] a' : U l],
        [Γ,, tEl a |-[de] b : U l] & [Γ,, tEl a |-[de] b' : U l]])).
      { uninh.
        destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wb]) & e)].
        destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wb']) & e')].
        apply univ_ty_inj in e, e'; subst.
        destruct (algo_conv_sound_tm _ _ _ _ wa wa' da) as [ca].
        destruct (fst (snd (stability1 _ _ _ (TypeElCong ca))) _ _ wb') as [wb''].
        constructor; now split. }
      constructor; [apply IHa|apply IHb]; tea.
      all: try (destruct hs as [[]]; now constructor).
      + apply conv_ctx_cons; tea; destruct hs as [[wa]]; constructor; now econstructor.
      + apply (stab_refl (Γ := Γ,, tEl a)).
        * apply conv_ctx_cons; tea; destruct hs as [[wa]]; constructor; now econstructor.
        * destruct hs as [[_ _ wb]]; exact (boundary_tm wb).
    - intros * da IHa dx IHx dy IHy Γ' T hΓ w cA h h'.
      hd_view w cA.
      assert (hs : inhabited ([× [Γ |-[de] a : U l], [Γ |-[de] a' : U l],
        [Γ |-[de] x : tEl a], [Γ |-[de] x' : tEl a], [Γ |-[de] y : tEl a] &
        [Γ |-[de] y' : tEl a]])).
      { uninh.
        destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wx wy]) & e)].
        destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wx' wy']) & e')].
        apply univ_ty_inj in e, e'; subst.
        destruct (algo_conv_sound_tm _ _ _ _ wa wa' da) as [ca].
        pose proof (cel := TypeSym (TypeElCong ca)).
        constructor; split; tea; now eapply wfTermConv. }
      constructor; [apply IHa|apply IHx|apply IHy]; tea.
      all: try (destruct hs as [[]]; now constructor).
      all: eapply stab_refl; tea; destruct hs as [[wa]]; constructor; now econstructor.
    - intros * hΓ w cA _ _.
      hd_view w cA.
      constructor.
    - intros * hΓ w cA _ _.
      hd_view w cA.
      constructor.
    - intros * da IHa db IHb Γ' T hΓ w cA h h'.
      hd_view w cA.
      assert (hs : inhabited ([× [Γ |-[de] a : U l], [Γ |-[de] a' : U l],
        [Γ |-[de] b : U l] & [Γ |-[de] b' : U l]])).
      { uninh.
        destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wb]) & e)].
        destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wb']) & e')].
        apply univ_ty_inj in e, e'; subst.
        constructor; now split. }
      constructor; [apply IHa|apply IHb]; tea.
      all: destruct hs as [[]]; now constructor.
    - intros * dm IH hP Γ' T hΓ w cA hm hn.
      destruct (IH Γ' hΓ) as [T' [d _]].
      1,2: uninh; constructor; now eexists.
      econstructor; [exact d|].
      exact (isPosType_conv hP w cA).
  Qed.

End AlgoConvConv.
