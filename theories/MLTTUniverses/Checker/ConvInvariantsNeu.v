(** The pre-conditions of the premises of D3's algorithmic conversion
    of neutrals: for each rule, from the well-typedness of
    the conclusion's sides and the earlier premises, the well-typedness
    of the next premise's sides, as [inhabited] facts. D3's soundness
    gives the post-conditions, so they are not restated here.

    Source: Adapted from MLTTSigmaId.Algorithmic.ConvInvariants and
    MLTTSigmaId.Algorithmic.ConvInvariantsElim, which follow LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), file theories/Algorithmic/Bundled.v at commit
    9ca549d, its section Invariants: the lemmas named _prem there, for
    neutrals. The proofs follow the cases of D3's soundness,
    MLTTUniverses.Algorithmic.ConvSoundness; the case of lifts is
    written here.

    System: MLTTUniverses. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTUniverses.Syntax.All,
    MLTTUniverses.GenericAll, MLTTUniverses.DeclarativeTyping,
    MLTTUniverses.DeclarativeInstances,
    MLTTUniverses.DeclarativeInduction,
    MLTTUniverses.AlgorithmicJudgments,
    MLTTUniverses.AlgorithmicInstances,
    MLTTUniverses.TypingProperties.Substitution,
    MLTTUniverses.TypingProperties.SubstitutionConv,
    MLTTUniverses.TypingProperties.Boundary,
    MLTTUniverses.TypingProperties.TypeConstructors,
    MLTTUniverses.TypingProperties.SubjectReduction,
    MLTTUniverses.TypingProperties.Stability,
    MLTTUniverses.TypingProperties.ConvCtx,
    MLTTUniverses.TypingProperties.TypeUniqueness,
    MLTTUniverses.Algorithmic.ConvSoundness,
    MLTTUniverses.Algorithmic.ConvConvBasics,
    MLTTUniverses.Algorithmic.ConvTransitivityBasics.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTUniverses.TypingProperties Require Import
  DeclarativeBoundaries Substitution SubstitutionConv Boundary
  TypeConstructors SubjectReduction Stability ConvCtx TypeUniqueness.
From Loquat.MLTTUniverses.Algorithmic Require Import ConvSoundness
  ConvConvBasics ConvTransitivityBasics.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** ** Neutrals *)

(** The neutral in head position of an eliminator is well-typed. *)
Ltac head_wt :=
  intros [[T hT]] [[T' hT']];
  destruct (termGen' _ _ _ hT) as [(? & ? & _)];
  destruct (termGen' _ _ _ hT') as [(? & ? & _)];
  cbn [termGenData] in *;
  repeat match goal with
    | h : ∑ _, _ |- _ => destruct h
    | h : _ × _ |- _ => destruct h
    | h : [× _, _ & _] |- _ => destruct h
    | h : [× _, _, _ & _] |- _ => destruct h
    | h : [× _, _, _, _ & _] |- _ => destruct h
    | h : [× _, _, _, _, _ & _] |- _ => destruct h
    | h : [× _, _, _, _, _, _ & _] |- _ => destruct h
    end;
  split; constructor; eexists; eassumption.

Lemma neuAppCongAlg_prem0 {Γ m n t u} :
  inhabited (well_typed (ta := de) Γ (tApp m t)) ->
  inhabited (well_typed (ta := de) Γ (tApp n u)) ->
  inhabited (well_typed (ta := de) Γ m) /\ inhabited (well_typed (ta := de) Γ n).
Proof. head_wt. Qed.

Lemma neuAppCongAlg_prem1 {Γ m n t u A B} :
  [Γ |-[al] m ~h n ▹ tProd A B] ->
  inhabited (well_typed (ta := de) Γ (tApp m t)) ->
  inhabited (well_typed (ta := de) Γ (tApp n u)) ->
  inhabited ([Γ |-[de] t : A]) /\ inhabited ([Γ |-[de] u : A]).
Proof.
  intros d [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & (A0 & B0 & [-> hm ht]) & _)].
  destruct (termGen' _ _ _ hT') as [(? & (A1 & B1 & [-> hn hu]) & _)].
  destruct (neu_red_sound d ltac:(constructor; now eexists)
    ltac:(constructor; now eexists)) as [c].
  destruct (boundary_tm_conv_l c) as [hm'], (boundary_tm_conv_r c) as [hn'].
  destruct (type_uniq hm' hm) as [[[eA _]]%prod_ty_inj].
  destruct (type_uniq hn' hn) as [[[eA' _]]%prod_ty_inj].
  split; constructor; [exact (wfTermConv ht eA)|exact (wfTermConv hu eA')].
Qed.

Lemma neuNatElimCong_prem0 {Γ n n' P P' hz hz' hs hs'} :
  inhabited (well_typed (ta := de) Γ (tNatElim P hz hs n)) ->
  inhabited (well_typed (ta := de) Γ (tNatElim P' hz' hs' n')) ->
  inhabited (well_typed (ta := de) Γ n) /\ inhabited (well_typed (ta := de) Γ n').
Proof. head_wt. Qed.

Lemma neuNatElimCong_prem1 {Γ n n' P P' hz hz' hs hs'} :
  inhabited (well_typed (ta := de) Γ (tNatElim P hz hs n)) ->
  inhabited (well_typed (ta := de) Γ (tNatElim P' hz' hs' n')) ->
  inhabited ([Γ,, tNat |-[de] P]) /\ inhabited ([Γ,, tNat |-[de] P']).
Proof.
  intros [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wP _ _ _] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wP' _ _ _] & _)].
  split; now constructor.
Qed.

Lemma neuNatElimCong_prem2 {Γ n n' P P' hz hz' hs hs'} :
  [Γ,, tNat |-[al] P ≅ P'] ->
  inhabited (well_typed (ta := de) Γ (tNatElim P hz hs n)) ->
  inhabited (well_typed (ta := de) Γ (tNatElim P' hz' hs' n')) ->
  inhabited ([Γ |-[de] hz : P[tZero..]]) /\ inhabited ([Γ |-[de] hz' : P[tZero..]]).
Proof.
  intros d [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wP wz ws wn] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wP' wz' ws' wn'] & _)].
  destruct (algo_conv_sound_ty _ _ _ wP wP' d) as [cP].
  pose proof (wΓ := boundary_tm_ctx wn).
  pose proof (cz := fst (snd (snd (typing_subst1 _ _ _ (wfTermZero wΓ)))) _ _ cP).
  split; constructor; [exact wz|exact (wfTermConv wz' (TypeSym cz))].
Qed.

Lemma neuNatElimCong_prem3 {Γ n n' P P' hz hz' hs hs'} :
  [Γ,, tNat |-[al] P ≅ P'] ->
  inhabited (well_typed (ta := de) Γ (tNatElim P hz hs n)) ->
  inhabited (well_typed (ta := de) Γ (tNatElim P' hz' hs' n')) ->
  inhabited ([Γ |-[de] hs : elimSuccHypTy P]) /\
  inhabited ([Γ |-[de] hs' : elimSuccHypTy P]).
Proof.
  intros d [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wP wz ws wn] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wP' wz' ws' wn'] & _)].
  destruct (algo_conv_sound_ty _ _ _ wP wP' d) as [cP].
  pose proof (wΓ := boundary_tm_ctx wn).
  pose proof (cs := elimSuccHypTy_conv _ _ _ wΓ wP cP).
  split; constructor; [exact ws|exact (wfTermConv ws' (TypeSym cs))].
Qed.

Lemma neuEmptyElimCong_prem0 {Γ P P' e e'} :
  inhabited (well_typed (ta := de) Γ (tEmptyElim P e)) ->
  inhabited (well_typed (ta := de) Γ (tEmptyElim P' e')) ->
  inhabited (well_typed (ta := de) Γ e) /\ inhabited (well_typed (ta := de) Γ e').
Proof. head_wt. Qed.

Lemma neuEmptyElimCong_prem1 {Γ P P' e e'} :
  inhabited (well_typed (ta := de) Γ (tEmptyElim P e)) ->
  inhabited (well_typed (ta := de) Γ (tEmptyElim P' e')) ->
  inhabited ([Γ,, tEmpty |-[de] P]) /\ inhabited ([Γ,, tEmpty |-[de] P']).
Proof.
  intros [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wP _] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wP' _] & _)].
  split; now constructor.
Qed.

Lemma neuFstCongAlg_prem0 {Γ m n} :
  inhabited (well_typed (ta := de) Γ (tFst m)) ->
  inhabited (well_typed (ta := de) Γ (tFst n)) ->
  inhabited (well_typed (ta := de) Γ m) /\ inhabited (well_typed (ta := de) Γ n).
Proof. head_wt. Qed.

Lemma neuSndCongAlg_prem0 {Γ m n} :
  inhabited (well_typed (ta := de) Γ (tSnd m)) ->
  inhabited (well_typed (ta := de) Γ (tSnd n)) ->
  inhabited (well_typed (ta := de) Γ m) /\ inhabited (well_typed (ta := de) Γ n).
Proof. head_wt. Qed.

Lemma neuIdElimCong_prem0 {Γ A A' x x' P P' hr hr' y y' e e'} :
  inhabited (well_typed (ta := de) Γ (tIdElim A x P hr y e)) ->
  inhabited (well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e')) ->
  inhabited (well_typed (ta := de) Γ e) /\ inhabited (well_typed (ta := de) Γ e').
Proof. head_wt. Qed.

Lemma neuIdElimCong_prem1 {Γ A A' A'' x x' x'' P P' hr hr' y y' y'' e e'} :
  [Γ |-[al] e ~h e' ▹ tId A'' x'' y''] ->
  inhabited (well_typed (ta := de) Γ (tIdElim A x P hr y e)) ->
  inhabited (well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e')) ->
  inhabited ([Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[de] P]) /\
  inhabited ([Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[de] P']).
Proof.
  intros dE [[T hT]] [[T' hT']].
  destruct (termGen' _ _ _ hT) as [(? & [-> wA wx wP wr wy we] & _)].
  destruct (termGen' _ _ _ hT') as [(? & [-> wA' wx' wP' wr' wy' we'] & _)].
  split; [now constructor|].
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
  exact (sTy _ _ wP' _ cΓ).
Qed.

Lemma neuIdElimCong_prem2 {Γ A A' A'' x x' x'' P P' hr hr' y y' y'' e e'} :
  [Γ |-[al] e ~h e' ▹ tId A'' x'' y''] ->
  [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |-[al] P ≅ P'] ->
  inhabited (well_typed (ta := de) Γ (tIdElim A x P hr y e)) ->
  inhabited (well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e')) ->
  inhabited ([Γ |-[de] hr : P[tRefl A x .: x..]]) /\
  inhabited ([Γ |-[de] hr' : P[tRefl A x .: x..]]).
Proof.
  intros dE dP w w'.
  destruct (idElim_neu_facts dE dP w w') as [[_ _ _ _ [_ _ _ hr0 _ hr1 _]]].
  split; now constructor.
Qed.

Lemma neuLiftCongAlg_prem0 {Γ n n'} :
  inhabited (well_typed (ta := de) Γ (cLift n)) ->
  inhabited (well_typed (ta := de) Γ (cLift n')) ->
  inhabited (well_typed (ta := de) Γ n) /\ inhabited (well_typed (ta := de) Γ n').
Proof. head_wt. Qed.
