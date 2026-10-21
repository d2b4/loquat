(** D5's logical relation is closed under weak-head expansion: a type
    that reduces to a reducible type is reducible with the same term
    relation, and terms that reduce to related terms are related. The
    reductions of lifted codes and of their decodings, which the
    universe case needs, are here too.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Reduction.v at commit 9ca549d: redSubst,
    redwfSubst, redURedTm, redPiRedTm, redSigRedTm, redSubstLeftTmEq,
    redSubstTmEq and redwfSubstTmEq, by cases on the derivation rather
    than by induction, the term relation being kept. The lemmas on
    lifts are written here. The file is D3's
    MLTTUniverses.LogicalRelation.Reduction, with the cases of unit,
    booleans and sums.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Irrelevance,
    MLTTTarget.LogicalRelation.Symmetry.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Irrelevance
  Symmetry.

Section Reduction.
  Context `{GenericTypingProperties}.

  (** ** Reductions *)

  Lemma red_redtywf_trans {Γ A B C} :
    [Γ |- A ⤳* B] -> [Γ |- B :⤳*: C] -> [Γ |- A :⤳*: C].
  Proof.
    intros ? []; constructor; [assumption|]; etransitivity; eassumption.
  Qed.

  Lemma red_redtmwf_trans {Γ t u v A B} :
    [Γ |- A ≅ B] -> [Γ |- t ⤳* u : A] -> [Γ |- u :⤳*: v : B] ->
    [Γ |- t :⤳*: v : B].
  Proof.
    intros ?? []; constructor; [assumption|].
    etransitivity; [|eassumption]; eapply redtm_conv; eassumption.
  Qed.

  (** Lifts of typed codes are typed, and lifts commute with reduction. *)
  Lemma ty_lifts {Γ j a} n : [Γ |- a : U j] -> [Γ |- lifts n a : U (n + j)].
  Proof. intros h; induction n as [|n ih]; [exact h|exact (ty_cLift ih)]. Qed.

  Lemma redtm_lifts {Γ j a a'} n :
    [Γ |- a ⤳* a' : U j] -> [Γ |- lifts n a ⤳* lifts n a' : U (n + j)].
  Proof. intros h; induction n as [|n ih]; [exact h|exact (redtm_lift ih)]. Qed.

  (** The lifts of a code reduce to codes [c n] when each lift of
      [c n] reduces to [c (S n)]. The premises are in [Prop], as the
      logical relation gives them. *)
  Lemma redtmwf_lifts {Γ j a} (c : nat -> term) :
    inhabited ([Γ |- a :⤳*: c 0 : U j]) ->
    (forall n, inhabited ([Γ |- c n : U (n + j)])) ->
    (forall n, inhabited ([Γ |- cLift (c n) ⤳* c (S n) : U (S (n + j))])) ->
    forall n, inhabited ([Γ |- lifts n a :⤳*: c n : U (n + j)]).
  Proof.
    intros h0 hc hstep n; induction n as [|n [ih]]; [exact h0|].
    destruct (hc (S n)) as [hcn], (hstep n) as [hs]; do 2 constructor.
    - exact hcn.
    - etransitivity; [exact (redtm_lift (tmr_wf_red ih))|exact hs].
  Qed.

  Lemma convneu_lifts {Γ j a a'} n :
    [Γ |- a ~ a' : U j] -> [Γ |- lifts n a ~ lifts n a' : U (n + j)].
  Proof. intros h; induction n as [|n ih]; [exact h|exact (convneu_lift ih)]. Qed.

  (** The decoding of a lifted neutral code reduces to that of the code. *)
  Lemma redty_elLifts {Γ j a} n :
    [Γ |- a : U j] -> whne a -> [Γ |- tEl (lifts n a) ⤳* tEl a].
  Proof.
    intros h ne; induction n as [|n ih]; [exact (redty_refl (wft_el h))|].
    etransitivity; [|exact ih].
    exact (redty_elLift (ty_lifts n h) (whne_lifts n a ne)).
  Qed.

  (** A type is convertible to the weak-head normal form it reduces to,
      when that form is convertible to some type. *)
  Lemma red_whnf_conv {Γ A X Y} :
    [Γ |- A :⤳*: X] -> [Γ |- X ≅ Y] -> [Γ |- A ≅ X].
  Proof.
    intros hA hXY; eapply convty_wfexp; [exact hA|apply redtywf_refl|].
    - exact (tyr_wf_r hA).
    - etransitivity; [exact hXY|symmetry; exact hXY].
  Qed.

  (** ** Types *)

  (** No case looks into the relations of the lower levels, so this
      holds for any of them. *)
  Lemma LR_redSubst {l rec Γ A A' B R} :
    LR l rec Γ A B R -> [Γ |- A' ⤳* A] -> LR l rec Γ A' B R.
  Proof.
    intros h hred; destruct h as [Γ A B R [j hj redA redB] hE
      |Γ A B R [tyL tyR redA redB liftL liftR jL neL jR neR eq] hE
      |Γ A B R [dL dR cL cR redA redB ???? edom e] RA RB hdom hcod hE
      |Γ A B R [dL dR cL cR redA redB ???? edom e] RA RB hdom hcod hE
      |Γ A B R [redA redB] hE|Γ A B R [redA redB] hE
      |Γ A B R [tyL tyR xL xR yL yR redA redB e] RT hT hPER hx hy hE
      |Γ A B R [redA redB] hE|Γ A B R [redA redB] hE
      |Γ A B R [lL lR rL rR redA redB e] RL RR hL hR hE].
    - exact (LRU {| URedTy_level := j; URedTy_lt := hj;
        URedTy_redL := red_redtywf_trans hred redA; URedTy_redR := redB |} hE).
    - exact (LRne _ _ {| neRedTy_redL := red_redtywf_trans hred redA;
        neRedTy_redR := redB; neRedTy_liftL := liftL; neRedTy_liftR := liftR;
        neRedTy_neL := neL; neRedTy_neR := neR; neRedTy_eq := eq |} hE).
    - unshelve eapply (LRPi _ _ {| redL := red_redtywf_trans hred redA;
        redR := redB; eqdom := edom; eq := e |} RA RB hdom hcod);
        [assumption..|].
      eapply RelEquiv_trans; [exact hE|]; intros t u; split;
        apply PiRedTmEq_irrel_impl; try reflexivity; intros;
        apply RelEquiv_refl.
    - unshelve eapply (LRSig _ _ {| redL := red_redtywf_trans hred redA;
        redR := redB; eqdom := edom; eq := e |} RA RB hdom hcod);
        [assumption..|].
      eapply RelEquiv_trans; [exact hE|]; intros t u; split;
        apply SigRedTmEq_irrel_impl; try reflexivity; intros;
        apply RelEquiv_refl.
    - exact (LRNat _ _ {| NatRedTy_redL := red_redtywf_trans hred redA;
        NatRedTy_redR := redB |} hE).
    - exact (LREmpty _ _ {| EmptyRedTy_redL := red_redtywf_trans hred redA;
        EmptyRedTy_redR := redB |} hE).
    - unshelve eapply (LRId _ _ {| IdRedTy_redL := red_redtywf_trans hred redA;
        IdRedTy_redR := redB; IdRedTy_eq := e |} RT hT hPER hx hy).
      eapply RelEquiv_trans; [exact hE|]; intros t u; split;
        apply IdRedTmEq_irrel_impl; try reflexivity; apply RelEquiv_refl.
    - exact (LRUnit _ _ {| UnitRedTy_redL := red_redtywf_trans hred redA;
        UnitRedTy_redR := redB |} hE).
    - exact (LRBool _ _ {| BoolRedTy_redL := red_redtywf_trans hred redA;
        BoolRedTy_redR := redB |} hE).
    - unshelve eapply (LRSum _ _ {| SumRedTy_redL := red_redtywf_trans hred redA;
        SumRedTy_redR := redB; SumRedTy_eq := e |} RL RR hL hR).
      eapply RelEquiv_trans; [exact hE|]; intros t u; split;
        apply SumRedTmEq_irrel_impl; try reflexivity; apply RelEquiv_refl.
  Qed.

  Theorem LogRel_redSubst {l Γ A A' B R} :
    LogRel l Γ A B R -> [Γ |- A' ⤳* A] -> LogRel l Γ A' B R.
  Proof. exact LR_redSubst. Qed.

  (** On the right, by symmetry. *)
  Lemma LogRel_redSubst_right {l Γ A B B' R} :
    LogRel l Γ A B R -> [Γ |- B' ⤳* B] -> LogRel l Γ A B' R.
  Proof.
    intros h hred; exact (LogRel_sym (LogRel_redSubst (LogRel_sym h) hred)).
  Qed.

  Lemma RedTyEq_redSubst {l Γ A A' B B'} :
    [Γ ||-<l> A ≅ B] -> [Γ |- A' ⤳* A] -> [Γ |- B' ⤳* B] ->
    [Γ ||-<l> A' ≅ B'].
  Proof.
    intros [R h] hA hB; exists R.
    exact (LogRel_redSubst_right (LogRel_redSubst h hA) hB).
  Qed.

  (** ** Terms *)

  Lemma LogRel_redSubstTm {l Γ A B R t u v} :
    LogRel l Γ A B R -> R u v -> [Γ |- t ⤳* u : A] -> R t v.
  Proof.
    unfold LogRel; intros h huv hred.
    destruct h as [Γ A B R [j hj redA redB] hE
      |Γ A B R neA hE
      |Γ A B R ΠA RA RB hdom hcod hE
      |Γ A B R ΣA RA RB hdom hcod hE
      |Γ A B R [redA redB] hE|Γ A B R [redA redB] hE
      |Γ A B R IA RT hT hPER hx hy hE
      |Γ A B R [redA redB] hE|Γ A B R [redA redB] hE
      |Γ A B R SA RL RR hL hR hE];
      apply hE; apply hE in huv; cbn in *.
    (* Universes: the decodings reduce, at the lower level. *)
    - assert (hAU : [Γ |- A ≅ U j])
        by (eapply red_whnf_conv; [exact redA|];
          eapply convty_uni, wfc_wft, tyr_wf_l, redA).
      pose proof (redtm_conv hred hAU) as hredU.
      destruct huv as [code rel]; constructor.
      + intros n; destruct (code n) as [[te redt cd] redR eq].
        assert (hU : [Γ |- U (n + j) ≅ U (n + j)])
          by (eapply convty_uni, wfc_wft, tyr_wf_l, redA).
        apply (Build_UCodeEq _ _ _ _
          {| URedTm_te := te; URedTm_code := cd;
             URedTm_red := red_redtmwf_trans hU (redtm_lifts n hredU) redt |}
          redR eq).
      + intros n m; destruct (rel n m) as [R' hR'].
        exists R'; rewrite (LogRelBelow_lt l j hj) in hR' |- *.
        apply (LR_redSubst hR'); eapply redty_el, (redtm_lifts n hredU).
    - destruct huv as [tL tR redt redu eq].
      apply (Build_neRedTmEq _ _ _ _ tL tR); [|exact redu|exact eq].
      eapply red_redtmwf_trans; [|exact hred|exact redt].
      exact (red_whnf_conv (neRedTy_redL _ _ _ neA) (neRedTy_eq _ _ _ neA)).
    - destruct huv as [nfL nfR redt redu funL funR htu eqApp].
      apply (Build_PiRedTmEq _ _ _ _ _ _ _ _ nfL nfR); try assumption.
      eapply red_redtmwf_trans; [|exact hred|exact redt].
      exact (red_whnf_conv (redL _ _ _ _ ΠA) (eq _ _ _ _ ΠA)).
    - destruct huv as [nfL nfR redt redu pairL pairR htu eqFst eqSnd].
      apply (Build_SigRedTmEq _ _ _ _ _ _ _ _ nfL nfR); try assumption.
      eapply red_redtmwf_trans; [|exact hred|exact redt].
      exact (red_whnf_conv (redL _ _ _ _ ΣA) (eq _ _ _ _ ΣA)).
    - destruct huv as [t' u' nfL nfR redt redu eq prop].
      apply (Build_NatRedTmEq _ nfL nfR); try assumption.
      eapply red_redtmwf_trans; [|exact hred|exact redt].
      eapply red_whnf_conv; [exact redA|].
      eapply convty_nat, wfc_wft, tyr_wf_l, redA.
    - destruct huv as [nfL nfR redt redu tyL tyR eq].
      econstructor; [|exact redu|exact tyL|exact tyR|exact eq].
      eapply red_redtmwf_trans; [|exact hred|exact redt].
      eapply red_whnf_conv; [exact redA|].
      eapply convty_empty, wfc_wft, tyr_wf_l, redA.
    - destruct huv as [nfL nfR redt redu eq prop].
      econstructor; [|exact redu|exact eq|exact prop].
      eapply red_redtmwf_trans; [|exact hred|exact redt].
      exact (red_whnf_conv (IdRedTy_redL _ _ _ IA) (IdRedTy_eq _ _ _ IA)).
    - destruct huv as [nfL nfR redt redu unitL unitR].
      econstructor; [|exact redu|exact unitL|exact unitR].
      eapply red_redtmwf_trans; [|exact hred|exact redt].
      eapply red_whnf_conv; [exact redA|].
      eapply convty_unit, wfc_wft, tyr_wf_l, redA.
    - destruct huv as [nfL nfR redt redu eq prop].
      econstructor; [|exact redu|exact eq|exact prop].
      eapply red_redtmwf_trans; [|exact hred|exact redt].
      eapply red_whnf_conv; [exact redA|].
      eapply convty_bool, wfc_wft, tyr_wf_l, redA.
    - destruct huv as [nfL nfR redt redu eq prop].
      econstructor; [|exact redu|exact eq|exact prop].
      eapply red_redtmwf_trans; [|exact hred|exact redt].
      exact (red_whnf_conv (SumRedTy_redL _ _ _ SA) (SumRedTy_eq _ _ _ SA)).
  Qed.

  (** On both sides, by symmetry; the right-hand term reduces at the
      right-hand type. *)
  Theorem LogRel_redSubstTmEq {l Γ A B R tl tr ul ur} :
    LogRel l Γ A B R -> R ul ur ->
    [Γ |- tl ⤳* ul : A] -> [Γ |- tr ⤳* ur : B] -> R tl tr.
  Proof.
    intros h hu hl hr.
    exact (LogRel_redSubstTm h (LogRel_redSubstTm (LogRel_sym h) hu hr) hl).
  Qed.

  Lemma RedTmEq_redSubst {l Γ A tl tr ul ur} :
    [Γ ||-<l> ul ≅ ur : A] ->
    [Γ |- tl ⤳* ul : A] -> [Γ |- tr ⤳* ur : A] ->
    [Γ ||-<l> tl ≅ tr : A].
  Proof.
    intros [R [h hu]] hl hr; exists R; split; [exact h|].
    exact (LogRel_redSubstTmEq h hu hl hr).
  Qed.

End Reduction.
