(** Soundness of the typed algorithmic conversion of D5: between
    well-typed sides, an algorithmic conversion implies its declarative
    counterpart.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/Bundled.v at commit 9ca549d, its sections
    Invariants and ConvSoundness, as adapted for D2 in
    MLTTSigmaId.Algorithmic.ConvInvariants and
    MLTTSigmaId.Algorithmic.ConvSoundness. D5's injectivity and
    boundaries are [inhabited] statements, so the proof is one
    induction with [Prop] conclusions, and a neutral's inferred type is
    convertible to its given types by uniqueness of types, where D2
    uses its structural neutral conversion. The cases of universes,
    decodings, codes and lifts are written here. The file is over 250
    lines and stays whole, as one induction.

    The file is D3's MLTTUniverses.Algorithmic.ConvSoundness, with the
    cases of unit, booleans, sums and their codes added, and the
    substitution of the branches of the eliminator of sums at
    convertible annotations.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.DeclarativeInduction,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.DeclarativeProperties,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.SubstitutionBasics,
    MLTTTarget.TypingProperties.Substitution,
    MLTTTarget.TypingProperties.SubstitutionConv,
    MLTTTarget.TypingProperties.Boundary,
    MLTTTarget.TypingProperties.TypeConstructors,
    MLTTTarget.TypingProperties.SubjectReductionSteps,
    MLTTTarget.TypingProperties.Stability,
    MLTTTarget.TypingProperties.ConvCtx,
    MLTTTarget.TypingProperties.TypeUniqueness.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  DeclarativeProperties DeclarativeBoundaries SubstitutionBasics Substitution
  SubstitutionConv Boundary
  TypeConstructors SubjectReductionSteps Stability ConvCtx TypeUniqueness.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** The substitution of J's motive at convertible arguments. *)
Lemma idElim_conv_subst {Γ A x y y' e e'} :
  [|-[de] Γ] -> [Γ |-[de] y ≅ y' : A] -> [Γ |-[de] e ≅ e' : tId A x y] ->
  [Γ |-[de]s (e .: y..) ≅ (e' .: y'..) :
    Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)].
Proof.
  intros wΓ cy ce.
  econstructor; [econstructor|].
  - asimpl; now eapply subst_refl, id_subst.
  - cbn; now asimpl.
  - rewrite !wk1_ren_on; cbn; asimpl; exact ce.
Qed.

(** The substitution of the branches of the eliminator of sums, at
    convertible annotations. *)
Lemma sumElim_inl_conv_subst {Γ A A' B B'} :
  [Γ |-[de] A] -> [Γ |-[de] B] -> [Γ |-[de] A ≅ A'] -> [Γ |-[de] B ≅ B'] ->
  [Γ,, A |-[de]s (tInl A⟨↑⟩ B⟨↑⟩ (tRel 0) .: (↑ >> tRel)) ≅
    (tInl A'⟨↑⟩ B'⟨↑⟩ (tRel 0) .: (↑ >> tRel)) : Γ,, tSum A B].
Proof.
  intros hA hB cA cB.
  assert (w : [|-[de] Γ,, A]) by (econstructor; [now eapply boundary_ty_ctx|tea]).
  econstructor.
  - eapply subst_refl; bsimpl.
    eapply well_subst_ext.
    2: eapply well_subst_up.
    3: eapply id_subst; now eapply boundary_ty_ctx.
    2: exact hA.
    now bsimpl.
  - cbn.
    assert (h : [Γ,, A |-[de] tInl A⟨↑⟩ B⟨↑⟩ (tRel 0) ≅ tInl A'⟨↑⟩ B'⟨↑⟩ (tRel 0) :
      tSum A⟨↑⟩ B⟨↑⟩]).
    { rewrite <- !(wk1_ren_on Γ A); eapply TermInlCong.
      1,2: now eapply typing_wk.
      eapply TermRefl; rewrite wk1_ren_on; econstructor; [exact w|constructor]. }
    revert h; bsimpl; now rewrite <- !rinstInst'_term.
Qed.

Lemma sumElim_inr_conv_subst {Γ A A' B B'} :
  [Γ |-[de] A] -> [Γ |-[de] B] -> [Γ |-[de] A ≅ A'] -> [Γ |-[de] B ≅ B'] ->
  [Γ,, B |-[de]s (tInr A⟨↑⟩ B⟨↑⟩ (tRel 0) .: (↑ >> tRel)) ≅
    (tInr A'⟨↑⟩ B'⟨↑⟩ (tRel 0) .: (↑ >> tRel)) : Γ,, tSum A B].
Proof.
  intros hA hB cA cB.
  assert (w : [|-[de] Γ,, B]) by (econstructor; [now eapply boundary_ty_ctx|tea]).
  econstructor.
  - eapply subst_refl; bsimpl.
    eapply well_subst_ext.
    2: eapply well_subst_up.
    3: eapply id_subst; now eapply boundary_ty_ctx.
    2: exact hB.
    now bsimpl.
  - cbn.
    assert (h : [Γ,, B |-[de] tInr A⟨↑⟩ B⟨↑⟩ (tRel 0) ≅ tInr A'⟨↑⟩ B'⟨↑⟩ (tRel 0) :
      tSum A⟨↑⟩ B⟨↑⟩]).
    { rewrite <- !(wk1_ren_on Γ B); eapply TermInrCong.
      1,2: now eapply typing_wk.
      eapply TermRefl; rewrite wk1_ren_on; econstructor; [exact w|constructor]. }
    revert h; bsimpl; now rewrite <- !rinstInst'_term.
Qed.

Section ConvSoundness.

  Let PTyEq (Γ : context) (A B : term) :=
    [Γ |-[de] A] -> [Γ |-[de] B] -> inhabited ([Γ |-[de] A ≅ B]).
  Let PNeEq (Γ : context) (A m n : term) :=
    well_typed (ta := de) Γ m -> well_typed (ta := de) Γ n ->
    inhabited ([Γ |-[de] m ≅ n : A]).
  Let PTmEq (Γ : context) (A t u : term) :=
    [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> inhabited ([Γ |-[de] t ≅ u : A]).

  Theorem algo_conv_sound :
    AlgoConvInductionConcl PTyEq PTyEq PNeEq PNeEq PTmEq PTmEq.
  Proof.
    subst PTyEq PNeEq PTmEq.
    apply AlgoConvInduction.
    all: try solve [intros; constructor;
      first [now apply TypeRefl | now apply TermRefl]].
    (** Conversion of types *)
    - intros * rA rB _ IH hA hB.
      destruct (subject_reduction_type hA rA) as [cA%RedConvTyC].
      destruct (subject_reduction_type hB rB) as [cB%RedConvTyC].
      destruct (boundary_ty_conv_r cA) as [hA'], (boundary_ty_conv_r cB) as [hB'].
      destruct (IH hA' hB') as [c]; constructor.
      exact (TypeTrans cA (TypeTrans c (TypeSym cB))).
    - intros * _ IHA _ IHB [hA hB]%prod_ty_inv [hA' hB']%prod_ty_inv.
      destruct (IHA hA hA') as [cA].
      destruct (fst (stability1 _ _ _ cA) _ hB') as [hB''].
      destruct (IHB hB hB'') as [cB].
      constructor; now eapply TypePiCong.
    - intros * _ IHA _ IHB [hA hB]%sig_ty_inv [hA' hB']%sig_ty_inv.
      destruct (IHA hA hA') as [cA].
      destruct (fst (stability1 _ _ _ cA) _ hB') as [hB''].
      destruct (IHB hB hB'') as [cB].
      constructor; now eapply TypeSigCong.
    - intros * _ IHA _ IHx _ IHy [hA hx hy]%id_ty_inv [hA' hx' hy']%id_ty_inv.
      destruct (IHA hA hA') as [cA].
      destruct (IHx hx (wfTermConv hx' (TypeSym cA))) as [cx].
      destruct (IHy hy (wfTermConv hy' (TypeSym cA))) as [cy].
      constructor; now eapply TypeIdCong.
    - intros * _ IHA _ IHB [hA hB]%sum_ty_inv [hA' hB']%sum_ty_inv.
      destruct (IHA hA hA') as [cA], (IHB hB hB') as [cB].
      constructor; now eapply TypeSumCong.
    - intros * _ _ _ IH [l hm]%el_ty_inv [l' hn]%el_ty_inv.
      destruct (IH ltac:(now eexists) ltac:(now eexists)) as [c].
      destruct (boundary_tm_conv_l c) as [hm'].
      destruct (type_uniq hm' hm) as [e].
      constructor; eapply TypeElCong; exact (TermConv c e).
    (** Conversion of neutrals *)
    - intros * hin [T hT] _.
      destruct (termGen' _ _ _ hT) as [(? & (? & [-> wΓ _]) & _)].
      constructor; apply TermRefl; now econstructor.
    - intros * _ IHm _ IHt [T hT] [T' hT'].
      destruct (termGen' _ _ _ hT) as [(? & (A0 & B0 & [-> hm ht]) & _)].
      destruct (termGen' _ _ _ hT') as [(? & (A1 & B1 & [-> hn hu]) & _)].
      destruct (IHm ltac:(now eexists) ltac:(now eexists)) as [c].
      destruct (boundary_tm_conv_l c) as [hm'], (boundary_tm_conv_r c) as [hn'].
      destruct (type_uniq hm' hm) as [[[eA _]]%prod_ty_inj].
      destruct (type_uniq hn' hn) as [[[eA' _]]%prod_ty_inj].
      destruct (IHt (wfTermConv ht eA) (wfTermConv hu eA')) as [ct].
      constructor; now eapply TermAppCong.
    - intros * _ IHn _ IHP _ IHz _ IHs [T hT] [T' hT'].
      destruct (termGen' _ _ _ hT) as [(? & [-> wP wz ws wn] & _)].
      destruct (termGen' _ _ _ hT') as [(? & [-> wP' wz' ws' wn'] & _)].
      destruct (IHn ltac:(now eexists) ltac:(now eexists)) as [cn].
      destruct (IHP wP wP') as [cP].
      pose proof (wΓ := boundary_tm_ctx wn).
      pose proof (cz := fst (snd (snd (typing_subst1 _ _ _ (wfTermZero wΓ)))) _ _ cP).
      destruct (IHz wz (wfTermConv wz' (TypeSym cz))) as [cz'].
      pose proof (cs := elimSuccHypTy_conv _ _ _ wΓ wP cP).
      destruct (IHs ws (wfTermConv ws' (TypeSym cs))) as [cs'].
      constructor; now eapply TermNatElimCong.
    - intros * _ IHe _ IHP [T hT] [T' hT'].
      destruct (termGen' _ _ _ hT) as [(? & [-> wP we] & _)].
      destruct (termGen' _ _ _ hT') as [(? & [-> wP' we'] & _)].
      destruct (IHe ltac:(now eexists) ltac:(now eexists)) as [ce].
      destruct (IHP wP wP') as [cP].
      constructor; now eapply TermEmptyElimCong.
    - intros * _ IHm [T hT] [T' hT'].
      destruct (termGen' _ _ _ hT) as [(? & (A0 & B0 & [-> wm]) & _)].
      destruct (termGen' _ _ _ hT') as [(? & (A1 & B1 & [-> wn]) & _)].
      destruct (IHm ltac:(now eexists) ltac:(now eexists)) as [c].
      constructor; now eapply TermFstCong.
    - intros * _ IHm [T hT] [T' hT'].
      destruct (termGen' _ _ _ hT) as [(? & (A0 & B0 & [-> wm]) & _)].
      destruct (termGen' _ _ _ hT') as [(? & (A1 & B1 & [-> wn]) & _)].
      destruct (IHm ltac:(now eexists) ltac:(now eexists)) as [c].
      constructor; now eapply TermSndCong.
    - (* J: the arguments that the algorithm does not compare are
         convertible through the type of the neutral. *)
      intros * _ IHe _ IHP _ IHr [T hT] [T' hT'].
      destruct (termGen' _ _ _ hT) as [(? & [-> wA wx wP wr wy we] & _)].
      destruct (termGen' _ _ _ hT') as [(? & [-> wA' wx' wP' wr' wy' we'] & _)].
      destruct (IHe ltac:(now eexists) ltac:(now eexists)) as [ce].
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
      destruct (IHP wP wP'') as [cP].
      pose proof (hs := idElim_conv_subst wΓ cx (TermReflCong cA cx)).
      destruct (fst (snd (snd (typing_subst_conv wΓ hs))) _ _ cP) as [cr0].
      destruct (IHr wr (wfTermConv wr' (TypeSym cr0))) as [cr].
      constructor; eapply TermIdElim; tea.
      exact (TermConv ce e1).
    - intros * _ IHb _ IHP _ IHt _ IHf [T hT] [T' hT'].
      destruct (termGen' _ _ _ hT) as [(? & [-> wP wt wf0 wb] & _)].
      destruct (termGen' _ _ _ hT') as [(? & [-> wP' wt' wf0' wb'] & _)].
      destruct (IHb ltac:(now eexists) ltac:(now eexists)) as [cb].
      destruct (IHP wP wP') as [cP].
      pose proof (wΓ := boundary_tm_ctx wb).
      pose proof (ct := fst (snd (snd (typing_subst1 _ _ _ (wfTermTrue wΓ)))) _ _ cP).
      pose proof (cf := fst (snd (snd (typing_subst1 _ _ _ (wfTermFalse wΓ)))) _ _ cP).
      destruct (IHt wt (wfTermConv wt' (TypeSym ct))) as [ct'].
      destruct (IHf wf0 (wfTermConv wf0' (TypeSym cf))) as [cf'].
      constructor; now eapply TermBoolElimCong.
    - (* The eliminator of sums: as for J, the annotations are convertible
         through the type of the neutral. *)
      intros * _ IHs _ IHP _ IHl _ IHr [T hT] [T' hT'].
      destruct (termGen' _ _ _ hT) as [(? & [-> wA wB wP wl wr ws] & _)].
      destruct (termGen' _ _ _ hT') as [(? & [-> wA' wB' wP' wl' wr' ws'] & _)].
      destruct (IHs ltac:(now eexists) ltac:(now eexists)) as [cs].
      destruct (boundary_tm_conv_l cs) as [hs1], (boundary_tm_conv_r cs) as [hs2].
      destruct (type_uniq hs1 ws) as [e1], (type_uniq hs2 ws') as [e2].
      destruct (sum_ty_inj e1) as [[a1 b1]], (sum_ty_inj e2) as [[a2 b2]].
      pose proof (cA := TypeTrans (TypeSym a1) a2).
      pose proof (cB := TypeTrans (TypeSym b1) b2).
      destruct (fst (stability1 _ _ _ (TypeSumCong cA cB)) _ wP') as [wP''].
      destruct (IHP wP wP'') as [cP].
      pose proof (wΓ := boundary_tm_ctx ws).
      destruct (fst (snd (snd (typing_subst_conv (concons wΓ wA)
        (sumElim_inl_conv_subst wA wB cA cB)))) _ _ cP) as [cl0].
      destruct (fst (snd (snd (typing_subst_conv (concons wΓ wB)
        (sumElim_inr_conv_subst wA wB cA cB)))) _ _ cP) as [cr0].
      destruct (fst (snd (stability1 _ _ _ cA)) _ _ wl') as [wl''].
      destruct (fst (snd (stability1 _ _ _ cB)) _ _ wr') as [wr''].
      destruct (IHl wl (wfTermConv wl'' (TypeSym cl0))) as [cl].
      destruct (IHr wr (wfTermConv wr'' (TypeSym cr0))) as [cr].
      constructor; eapply TermSumElimCong; tea.
      exact (TermConv cs e1).
    - intros * _ IHn [T hT] [T' hT'].
      destruct (termGen' _ _ _ hT) as [(? & (l0 & [-> wn]) & _)].
      destruct (termGen' _ _ _ hT') as [(? & (l1 & [-> wn']) & _)].
      destruct (IHn ltac:(now eexists) ltac:(now eexists)) as [c].
      constructor; now eapply TermcLiftCong.
    - intros * _ IH r _ wm wn.
      destruct (IH wm wn) as [c].
      destruct (boundary_tm_conv_ty c) as [wA].
      destruct (subject_reduction_type wA r) as [cA%RedConvTyC].
      constructor; exact (TermConv c cA).
    (** Conversion of terms *)
    - intros * rA rt ru _ IH ht hu.
      destruct (boundary_tm ht) as [wA].
      destruct (subject_reduction_type wA rA) as [cA%RedConvTyC].
      destruct (subject_reduction ht rt) as [ct%RedConvTeC].
      destruct (subject_reduction hu ru) as [cu%RedConvTeC].
      destruct (boundary_tm_conv_r ct) as [ht'], (boundary_tm_conv_r cu) as [hu'].
      destruct (IH (wfTermConv ht' cA) (wfTermConv hu' cA)) as [c].
      constructor.
      exact (TermTrans ct (TermTrans (TermConv c (TypeSym cA)) (TermSym cu))).
    - intros * _ IH ht ht'.
      destruct (termGen' _ _ _ ht) as [(? & [_ wt] & _)].
      destruct (termGen' _ _ _ ht') as [(? & [_ wt'] & _)].
      destruct (IH wt wt') as [c].
      constructor; now eapply TermSuccCong.
    - intros * _ _ _ IH hf hg.
      destruct (boundary_tm hf) as [[wA _]%prod_ty_inv].
      destruct (typing_eta' _ _ _ _ hf) as [ef], (typing_eta' _ _ _ _ hg) as [eg].
      destruct (IH ef eg) as [c].
      constructor.
      eapply TermTrans; [eapply TermSym, TermFunEta, hf|].
      eapply TermTrans; [|eapply TermFunEta, hg].
      eapply TermLambdaCong; [exact wA|now apply TypeRefl|now apply TypeRefl|exact c].
    - intros * _ _ _ IH1 _ IH2 hp hq.
      destruct (boundary_tm hp) as [[wA wB]%sig_ty_inv].
      destruct (IH1 (wfTermFst hp) (wfTermFst hq)) as [c1].
      destruct (fst (typing_subst1_conv _ _ _ _ (TermSym c1)) _ wB) as [cB].
      destruct (IH2 (wfTermSnd hp) (wfTermConv (wfTermSnd hq) cB)) as [c2].
      constructor.
      eapply TermTrans; [eapply TermSym, TermPairEta, hp|].
      eapply TermTrans; [|eapply TermPairEta, hq].
      eapply TermPairCong; tea; now apply TypeRefl.
    - intros * hr hr'.
      destruct (termGen' _ _ _ hr) as [(? & [-> wA wx] & e1)].
      destruct (termGen' _ _ _ hr') as [(? & [-> wA' wx'] & e2)].
      destruct (id_ty_inj e1) as [[a1 x1 y1]], (id_ty_inj e2) as [[a2 x2 y2]].
      pose proof (cA := TypeTrans a1 (TypeSym a2)).
      pose proof (cx := TermTrans x1 (TermConv (TermSym x2) (TypeSym cA))).
      constructor; exact (TermConv (TermReflCong cA cx) e1).
    - intros * _ _ ht hu; constructor; now apply TermUnitEta.
    - intros * _ IH h h'.
      destruct (termGen' _ _ _ h) as [(? & [-> wA wB wa] & e)].
      destruct (termGen' _ _ _ h') as [(? & [-> wA' wB' wa'] & e')].
      destruct (sum_ty_inj e) as [[eA eB]], (sum_ty_inj e') as [[eA' eB']].
      destruct (IH (wfTermConv wa eA) (wfTermConv wa' eA')) as [c].
      constructor; eapply TermConv; [|exact e].
      eapply TermInlCong; tea.
      + exact (TypeTrans eA (TypeSym eA')).
      + exact (TypeTrans eB (TypeSym eB')).
      + exact (TermConv c (TypeSym eA)).
    - intros * _ IH h h'.
      destruct (termGen' _ _ _ h) as [(? & [-> wA wB wb] & e)].
      destruct (termGen' _ _ _ h') as [(? & [-> wA' wB' wb'] & e')].
      destruct (sum_ty_inj e) as [[eA eB]], (sum_ty_inj e') as [[eA' eB']].
      destruct (IH (wfTermConv wb eB) (wfTermConv wb' eB')) as [c].
      constructor; eapply TermConv; [|exact e].
      eapply TermInrCong; tea.
      + exact (TypeTrans eA (TypeSym eA')).
      + exact (TypeTrans eB (TypeSym eB')).
      + exact (TermConv c (TypeSym eB)).
    - intros * _ IHa _ IHb h h'.
      destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wb]) & e)].
      destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wb']) & e')].
      apply univ_ty_inj in e, e'; subst.
      destruct (IHa wa wa') as [ca].
      destruct (fst (snd (stability1 _ _ _ (TypeElCong ca))) _ _ wb') as [wb''].
      destruct (IHb wb wb'') as [cb].
      constructor; now eapply TermcProdCong.
    - intros * _ IHa _ IHb h h'.
      destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wb]) & e)].
      destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wb']) & e')].
      apply univ_ty_inj in e, e'; subst.
      destruct (IHa wa wa') as [ca].
      destruct (fst (snd (stability1 _ _ _ (TypeElCong ca))) _ _ wb') as [wb''].
      destruct (IHb wb wb'') as [cb].
      constructor; now eapply TermcSigCong.
    - intros * _ IHa _ IHx _ IHy h h'.
      destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wx wy]) & e)].
      destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wx' wy']) & e')].
      apply univ_ty_inj in e, e'; subst.
      destruct (IHa wa wa') as [ca].
      pose proof (cel := TypeSym (TypeElCong ca)).
      destruct (IHx wx (wfTermConv wx' cel)) as [cx].
      destruct (IHy wy (wfTermConv wy' cel)) as [cy].
      constructor; now eapply TermcIdCong.
    - intros * _ IHa _ IHb h h'.
      destruct (termGen' _ _ _ h) as [(? & (l0 & [-> wa wb]) & e)].
      destruct (termGen' _ _ _ h') as [(? & (l1 & [-> wa' wb']) & e')].
      apply univ_ty_inj in e, e'; subst.
      destruct (IHa wa wa') as [ca], (IHb wb wb') as [cb].
      constructor; now eapply TermcSumCong.
    - intros * _ IH _ hm hn.
      destruct (IH ltac:(now eexists) ltac:(now eexists)) as [c].
      destruct (boundary_tm_conv_l c) as [hm'].
      destruct (type_uniq hm' hm) as [e].
      constructor; exact (TermConv c e).
  Qed.

  Corollary algo_conv_sound_ty Γ A B :
    [Γ |-[de] A] -> [Γ |-[de] B] -> [Γ |-[al] A ≅ B] ->
    inhabited ([Γ |-[de] A ≅ B]).
  Proof. intros hA hB h; exact (fst algo_conv_sound _ _ _ h hA hB). Qed.

  Corollary algo_conv_sound_tm Γ A t u :
    [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> [Γ |-[al] t ≅ u : A] ->
    inhabited ([Γ |-[de] t ≅ u : A]).
  Proof.
    intros ht hu h.
    exact (fst (snd (snd (snd (snd algo_conv_sound)))) _ _ _ _ h ht hu).
  Qed.

End ConvSoundness.
