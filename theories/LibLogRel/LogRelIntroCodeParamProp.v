(** Codes of binding formers in the Prop-valued logical relations of D3
    and D5, generic over the terms, over the relation and over the
    former: a domain code reducibly equal at [U j] in every weakening,
    with codomain codes reducibly equal at reducibly equal arguments of
    its decoding, gives a code [C a b] reducibly equal at [U j]
    ([RedTmEq_cParam_prop]). The codes of dependent products and sums
    are its instances, [C] and [T] being their code and type formers.
    On the way, the decodings of the lifts of such a family are related
    in every weakening, and the typings and conversions that the lifts
    of the code's rules ask for hold ([codeFam_lifts_wf_prop]). The
    relation's laws, the lifts' typing and reductions, the code's
    typing, conversion, lift and decoding, and the relation at [T], are
    hypotheses, which each system proves of its own judgments and
    relation.

    Source: Written here. Moved from the proofs of [RedTmEq_cProd] and
    [RedTmEq_cSig] and their section [Family] in D3's and D5's
    LogicalRelation/Introductions/Codes.v, with the formers, the terms
    and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils TermFormers JudgmentNotations GenericJudgments.
From Loquat.LibLogRel Require Import GenericProperties ConvTypeBaseProperties
  ConvTermBaseProperties RedTypeProperties RedTermBaseProperties LogRelIntroUniverseProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import Lifts RenamingLaws SubstitutionLaws
  RawWeakening WellWeakening WellWeakeningLemmas WeakeningSubstLemmas.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section IntroCodeParamProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {red : term -> term -> Set}
    {U : nat -> term} {isCode : term -> Set} {El : HasEl term}
    {Lift : HasLift term} {LLaws : LiftLaws (El := El) (Lift := Lift)} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}.

  Local Notation UCodeEq := (LogRelUniverseProp.UCodeEq (U := U) (isCode := isCode)).

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** As in LogRelIntroUniverseProp.v: the relation's introduction at a
      universe, its weak-head expansion and the reduction of a
      decoding; and the decodings and lifts of reducibly equal codes. *)
  Hypothesis U_intro : forall {l Γ j a b}, j < l ->
    (forall n, UCodeEq (n + j) Γ (lifts n a) (lifts n b)) ->
    (forall n m, RedTyEq j Γ (El (lifts n a)) (El (lifts m b))) ->
    RedTmEq l Γ a b (U j) (U j).
  Hypothesis redSubst : forall {l Γ A A' B B'},
    RedTyEq l Γ A B -> [Γ |- A' ⤳* A] -> [Γ |- B' ⤳* B] -> RedTyEq l Γ A' B'.
  Hypothesis redty_el : forall {Γ l a a'}, [Γ |- a ⤳* a' : U l] -> [Γ |- El a ⤳* El a'].
  Hypothesis U_El_lifts : forall {l Γ j a b} n m, RedTmEq l Γ a b (U j) (U j) ->
    RedTyEq j Γ (El (lifts n a)) (El (lifts m b)).
  Hypothesis U_conv_lifts : forall {l Γ j a b} n, RedTmEq l Γ a b (U j) (U j) ->
    inhabited ([Γ |- lifts n a ≅ lifts n b : U (n + j)]).

  (** The relation's laws: reflexivity on the left, symmetry,
      transitivity, the last variable, conversion and escape. *)
  Hypothesis RedTyEq_refl_l : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ A A.
  Hypothesis RedTyEq_sym : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ B A.
  Hypothesis RedTyEq_trans : forall {l Γ A B C},
    RedTyEq l Γ A B -> RedTyEq l Γ B C -> RedTyEq l Γ A C.
  Hypothesis RedTmEq_var0 : forall {l Γ A A'},
    RedTyEq l (Γ ,, A) A' A' -> [Γ ,, A |- A⟨↑⟩ ≅ A'] -> [Γ |- A] ->
    RedTmEq l (Γ ,, A) (ids 0) (ids 0) A' A'.
  Hypothesis RedTmEq_conv : forall {l l' Γ t u A B},
    RedTyEq l Γ A B -> RedTmEq l' Γ t u B B -> RedTmEq l Γ t u A A.
  Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
  Hypothesis escape_tm : forall {l Γ t u A},
    RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u).

  (** The lifts' typing, and their reduction along a family of codes. *)
  Hypothesis ty_lifts : forall {Γ j a} n, [Γ |- a : U j] -> [Γ |- lifts n a : U (n + j)].
  Hypothesis redtmwf_lifts : forall {Γ j a} (c : nat -> term),
    inhabited ([Γ |- a :⤳*: c 0 : U j]) ->
    (forall n, inhabited ([Γ |- c n : U (n + j)])) ->
    (forall n, inhabited ([Γ |- Lift (c n) ⤳* c (S n) : U (S (n + j))])) ->
    forall n, inhabited ([Γ |- lifts n a :⤳*: c n : U (n + j)]).

  (** ** Families of codes *)

  Section Family.
    Context {l j Γ a a' b b'} (wfΓ : [|- Γ]) (hj : j < l)
      (ha : forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a⟨ρ⟩ a'⟨ρ⟩ (U j) (U j))
      (hb : forall Δ t u (ρ : Δ ≤ Γ), [|- Δ] ->
        RedTmEq j Δ t u (El a)⟨ρ⟩ (El a)⟨ρ⟩ ->
        RedTmEq l Δ b[t .: (ρ >> ids)] b'[u .: (ρ >> ids)] (U j) (U j)).

    (** The decodings of the domains, in every weakening. *)
    Lemma codeKripkeEl_prop :
      forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq j Δ (El a)⟨ρ⟩ (El a')⟨ρ⟩.
    Proof.
      intros Δ ρ wfΔ; exact (eq_ind_r (fun A => RedTyEq j Δ A _) (eq_ind_r (RedTyEq j Δ _)
        (U_El_lifts 0 0 (ha Δ ρ wfΔ)) (el_lifts_wk 0 a' ρ)) (el_lifts_wk 0 a ρ)).
    Qed.

    Lemma codeKripke_prop : RedTmEq l Γ a a' (U j) (U j).
    Proof.
      pose proof (ha Γ wk_id wfΓ) as h; rewrite 2!wk_id_ren_on in h; exact h.
    Qed.

    (** The codomains are related over any type convertible to the
        domain's decoding. *)
    Lemma codeKripkeFam_at_prop {F} :
      [Γ |- F] -> [Γ |- F ≅ El a] -> RedTmEq l (Γ ,, F) b b' (U j) (U j).
    Proof.
      intros tyF cF.
      assert (wfΓF : [|- Γ ,, F]) by (apply wfc_cons; assumption).
      pose proof (RedTyEq_refl_l (codeKripkeEl_prop _ (@wk1 _ _ _ Γ F) wfΓF)) as hF1.
      assert (c : [Γ ,, F |- F⟨↑⟩ ≅ (El a)⟨@wk1 _ _ _ Γ F⟩]).
      { pose proof (convty_wk (@wk1 _ _ _ Γ F) wfΓF cF) as c.
        rewrite !wk1_ren_on in c; rewrite !wk1_ren_on; exact c. }
      pose proof (hb _ _ _ (@wk1 _ _ _ Γ F) wfΓF (RedTmEq_var0 hF1 c tyF))
        as hinst.
      rewrite 2!var0_wk1_id in hinst; exact hinst.
    Qed.

    (** The decodings of the lifts of the domains, in every weakening. *)
    Lemma codeKripkeElLifts_prop n m :
      forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
        RedTyEq j Δ (El (lifts n a))⟨ρ⟩ (El (lifts m a'))⟨ρ⟩.
    Proof.
      intros Δ ρ wfΔ; rewrite 2!el_lifts_wk.
      exact (U_El_lifts n m (ha Δ ρ wfΔ)).
    Qed.

    Lemma codeKripkeElLifts_l_prop n :
      forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq j Δ (El a)⟨ρ⟩ (El (lifts n a))⟨ρ⟩.
    Proof.
      intros Δ ρ wfΔ; exact (RedTyEq_trans (codeKripkeElLifts_prop 0 0 Δ ρ wfΔ)
        (RedTyEq_sym (codeKripkeElLifts_prop n 0 Δ ρ wfΔ))).
    Qed.

    (** The decodings of the lifts of the codomains, at reducibly equal
        arguments. *)
    Lemma codeKripkeElFamLifts_prop n m :
      forall Δ t u (ρ : Δ ≤ Γ), [|- Δ] ->
        RedTmEq j Δ t u (El (lifts n a))⟨ρ⟩ (El (lifts n a))⟨ρ⟩ ->
        RedTyEq j Δ (El (lifts n b))[t .: (ρ >> ids)] (El (lifts m b'))[u .: (ρ >> ids)].
    Proof.
      intros Δ t u ρ wfΔ htu; rewrite 2!el_lifts_subst.
      apply (U_El_lifts (l := l) n m), (hb Δ t u ρ wfΔ).
      exact (RedTmEq_conv (l' := j) (codeKripkeElLifts_l_prop n Δ ρ wfΔ) htu).
    Qed.

    (** The typings and conversions that the lifts of the codes' rules
        ask for. *)
    Lemma codeFam_lifts_wf_prop n : inhabited (
      [Γ |- lifts n a : U (n + j)] × [Γ |- lifts n a' : U (n + j)] ×
      [Γ |- lifts n a ≅ lifts n a' : U (n + j)] ×
      [Γ ,, El (lifts n a) |- lifts n b : U (n + j)] ×
      [Γ ,, El (lifts n a') |- lifts n b' : U (n + j)] ×
      [Γ ,, El (lifts n a) |- lifts n b ≅ lifts n b' : U (n + j)]).
    Proof.
      destruct (escape_tm codeKripke_prop) as [[tya tya' _]].
      destruct (U_conv_lifts n codeKripke_prop) as [caa'].
      pose proof (U_El_lifts 0 0 codeKripke_prop) as hEl.
      destruct (escape_ty (RedTyEq_trans hEl
        (RedTyEq_sym (U_El_lifts n 0 codeKripke_prop)))) as [[_ wfL cL]].
      destruct (escape_ty (U_El_lifts 0 n codeKripke_prop)) as [[_ wfR cR]].
      pose proof (codeKripkeFam_at_prop wfL ltac:(symmetry; exact cL)) as hL.
      destruct (escape_tm hL) as [[tyb _ _]].
      destruct (U_conv_lifts n hL) as [cbb'].
      destruct (escape_tm (codeKripkeFam_at_prop wfR ltac:(symmetry; exact cR)))
        as [[_ tyb' _]].
      repeat constructor;
        [exact (ty_lifts n tya)|exact (ty_lifts n tya')|exact caa'
        |exact (ty_lifts n tyb)|exact (ty_lifts n tyb')|exact cbb'].
    Qed.

  End Family.

  (** ** The code of a binding former *)

  (** The code former [C], of the type former [T]: its codes, typing,
      conversion, lift and decoding, and the relation at [T]. *)
  Variable C T : term -> term -> term.
  Hypothesis C_code : forall a b, isCode (C a b).
  Hypothesis ty_C : forall {Γ l a b},
    [Γ |- a : U l] -> [Γ ,, El a |- b : U l] -> [Γ |- C a b : U l].
  Hypothesis convtm_C : forall {Γ l a a' b b'},
    [Γ |- a : U l] -> [Γ |- a ≅ a' : U l] -> [Γ ,, El a |- b ≅ b' : U l] ->
    [Γ |- C a b ≅ C a' b' : U l].
  Hypothesis redtm_liftC : forall {Γ l a b},
    [Γ |- a : U l] -> [Γ ,, El a |- b : U l] ->
    [Γ |- Lift (C a b) ⤳* C (Lift a) (Lift b) : U (S l)].
  Hypothesis redty_elC : forall {Γ l a b},
    [Γ |- a : U l] -> [Γ ,, El a |- b : U l] ->
    [Γ |- El (C a b) ⤳* T (El a) (El b)].
  Hypothesis RedTyEq_T : forall {l Γ F F' G G'}, [|- Γ] ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
      RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]) ->
    RedTyEq l Γ (T F G) (T F' G').

  Theorem RedTmEq_cParam_prop {l j Γ a a' b b'} :
    [|- Γ] -> j < l ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a⟨ρ⟩ a'⟨ρ⟩ (U j) (U j)) ->
    (forall Δ t u (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq j Δ t u (El a)⟨ρ⟩ (El a)⟨ρ⟩ ->
      RedTmEq l Δ b[t .: (ρ >> ids)] b'[u .: (ρ >> ids)] (U j) (U j)) ->
    RedTmEq l Γ (C a b) (C a' b') (U j) (U j).
  Proof.
    intros wfΓ hj ha hb.
    assert (hred : forall a b, (forall n, inhabited
      ([Γ |- lifts n a : U (n + j)] × [Γ ,, El (lifts n a) |- lifts n b : U (n + j)])) ->
      forall n, inhabited
        ([Γ |- lifts n (C a b) :⤳*: C (lifts n a) (lifts n b) : U (n + j)])).
    { intros a0 b0 h; apply (redtmwf_lifts (fun n => C (lifts n a0) (lifts n b0))).
      - destruct (h 0) as [[tya tyb]].
        exact (inhabits (redtmwf_refl (ty_C tya tyb))).
      - intros n; destruct (h n) as [[tya tyb]].
        exact (inhabits (ty_C tya tyb)).
      - intros n; destruct (h n) as [[tya tyb]].
        exact (inhabits (redtm_liftC tya tyb)). }
    refine (RedTmEq_U_intro_red_prop RedTyEq RedTmEq (@U_intro) (@redSubst) (@redty_el)
      (fun n => C (lifts n a) (lifts n b)) (fun n => C (lifts n a') (lifts n b'))
      (fun n => T (El (lifts n a)) (El (lifts n b)))
      (fun n => T (El (lifts n a')) (El (lifts n b'))) hj
      (hred a b _) (hred a' b' _) (fun _ => C_code _ _) (fun _ => C_code _ _) _ _ _ _).
    - intros n; destruct (codeFam_lifts_wf_prop wfΓ ha hb n) as [[? [? [? [? [? ?]]]]]].
      constructor; split; assumption.
    - intros n; destruct (codeFam_lifts_wf_prop wfΓ ha hb n) as [[? [? [? [? [? ?]]]]]].
      constructor; split; assumption.
    - intros n; destruct (codeFam_lifts_wf_prop wfΓ ha hb n) as [[? [? [? [? [? ?]]]]]].
      constructor; apply convtm_C; assumption.
    - intros n; destruct (codeFam_lifts_wf_prop wfΓ ha hb n) as [[? [? [? [? [? ?]]]]]].
      constructor; eapply redty_elC; eassumption.
    - intros n; destruct (codeFam_lifts_wf_prop wfΓ ha hb n) as [[? [? [? [? [? ?]]]]]].
      constructor; eapply redty_elC; eassumption.
    - intros n m; exact (RedTyEq_T wfΓ (codeKripkeElLifts_prop ha n m)
        (codeKripkeElFamLifts_prop ha hb n m)).
  Qed.

End IntroCodeParamProp.
