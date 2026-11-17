(** D5's logical relation is closed under weak-head expansion: a type
    that reduces to a reducible type is reducible with the same term
    relation, and terms that reduce to related terms are related. The
    reductions of lifted codes and of their decodings, which the
    universe case needs, are here too.
    After the section, D5's instance of LibLogRel's RedRelLaws
    (LogRelPropLaws.v): the escape, symmetry, transitivity, left
    reflexivity, conversion, level irrelevance, cumulativity and closure
    under typed reduction of the relation, which the library's LogRelIntro*Prop.v files take as one
    class, and its instance of RedRelPER, the laws among them that name
    no judgment, which the library's Validity*Prop.v files take.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Reduction.v at commit 9ca549d: redSubst,
    redwfSubst, redURedTm, redPiRedTm, redSigRedTm, redSubstLeftTmEq,
    redSubstTmEq and redwfSubstTmEq, by cases on the derivation rather
    than by induction, the term relation being kept. The lemmas on
    lifts are written here. The file is D3's
    MLTTUniverses.LogicalRelation.Reduction, with the cases of unit,
    booleans and sums; the cases shared with D3, but the universe's
    term case, are LibLogRel.LogRelReductionCasesProp's.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Irrelevance Cumulativity Symmetry Escape Transitivity Conversion.

From Loquat.LibLogRel Require LogRelNeutralCasesProp.
From Loquat.LibLogRel Require Import LogRelReductionCasesProp LogRelPropLaws.

(** A type is convertible to the weak-head normal form it reduces to,
    when that form is convertible to some type: LibLogRel's. *)
Notation red_whnf_conv := LogRelNeutralCasesProp.red_whnf_conv.

Section Reduction.
  Context `{GenericTypingProperties}.

  (** ** Reductions *)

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

  (** ** Types *)

  (** No case looks into the relations of the lower levels, so this
      holds for any of them. *)
  Lemma LR_redSubst {l rec Γ A A' B R} :
    LR l rec Γ A B R -> [Γ |- A' ⤳* A] -> LR l rec Γ A' B R.
  Proof.
    intros h hred; destruct h as [???? hU hE|???? hne hE|???? ΠA RA RB hdom hcod hE
      |???? ΣA RA RB hdom hcod hE|???? NA hE|???? NA hE|???? IA RT hT hPER hx hy hE
      |Γ A B R [redA redB] hE|Γ A B R [redA redB] hE
      |Γ A B R [lL lR rL rR redA redB e] RL RR hL hR hE].
    - exact (LRU (URedTy_redSubst hU hred) hE).
    - exact (LRne _ _ (neRedTy_redSubst hne hred) hE).
    - exact (LRPi _ _ (ParamRedTy_redSubst ΠA hred) RA RB hdom hcod
        (RelEquiv_trans _ _ _ hE (PiRedTmEq_redSubst ΠA hred RA RB))).
    - exact (LRSig _ _ (ParamRedTy_redSubst ΣA hred) RA RB hdom hcod
        (RelEquiv_trans _ _ _ hE (SigRedTmEq_redSubst ΣA hred RA RB))).
    - exact (LRNat _ _ (NatRedTy_redSubst NA hred) hE).
    - exact (LREmpty _ _ (EmptyRedTy_redSubst NA hred) hE).
    - exact (LRId _ _ (IdRedTy_redSubst IA hred) RT hT hPER hx hy
        (RelEquiv_trans _ _ _ hE (IdRedTmEq_redSubst IA hred RT))).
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
      |Γ A B R NA hE|Γ A B R NA hE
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
    - exact (neRedTmEq_redSubstTm neA huv hred).
    - exact (PiRedTmEq_redSubstTm ΠA RA RB huv hred).
    - exact (SigRedTmEq_redSubstTm ΣA RA RB huv hred).
    - exact (NatRedTmEq_redSubstTm (fun _ h => convty_nat h) NA huv hred).
    - exact (EmptyRedTmEq_redSubstTm (fun _ h => convty_empty h) NA huv hred).
    - exact (IdRedTmEq_redSubstTm IA RT huv hred).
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

(** The laws of the relation that LibLogRel's LogRelIntro*Prop.v files
    take as one class, LogRelPropLaws.RedRelLaws, and those of them that
    name no judgment, which its Validity*Prop.v files take as
    LogRelPropLaws.RedRelPER. *)

#[export] Instance RedRelPER_LR `{GenericTypingProperties} :
  RedRelPER RedTyEq RedTmEq := {|
  rr_ty_sym _ _ _ _ := RedTyEq_sym ;
  rr_ty_refl_l _ _ _ _ := RedTyEq_refl_l ;
  rr_tm_sym _ _ _ _ _ := RedTmEq_sym ;
  rr_tm_trans _ _ _ _ _ _ := RedTmEq_trans ;
  rr_tm_conv _ _ _ _ _ _ _ := RedTmEq_conv ;
  rr_ty_trans _ _ _ _ _ _ := RedTyEq_trans ;
  rr_tm_refl_l _ _ _ _ _ := RedTmEq_refl_l ;
  rr_tm_level _ _ _ _ _ _ := RedTmEq_level ;
  rr_ty_cumu _ _ _ _ _ := RedTyEq_cumu ;
  rr_tm_cumu _ _ _ _ _ _ := RedTmEq_cumu |}.

#[export] Instance RedRelLaws_LR `{GenericTypingProperties} :
  RedRelLaws RedTyEq RedTmEq := {|
  rr_per := RedRelPER_LR ;
  rr_escape_ty _ _ _ _ := escape_RedTyEq ;
  rr_escape_tm _ _ _ _ _ := escape_RedTmEq ;
  rr_tm_redSubst _ _ _ _ _ _ _ := RedTmEq_redSubst |}.
