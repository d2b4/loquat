(** Reducibly equal codes in the Prop-valued logical relations of D3
    and D5, generic over the terms and over the relation: terms that
    reduce to convertible codes are convertible ([UCodeEq_conv_prop]),
    so the lifts of reducibly equal codes are, and codes whose lifts
    reduce to convertible codes, with decodings reducing to reducibly
    convertible types, are reducibly equal. The rules of a universe's
    formation and conversion, the reduction of a decoding along that of
    its code, and the relation's introduction at a universe, the codes
    it gives back and its weak-head expansion are hypotheses, which
    each system proves of its own judgments and relation.

    Source: Written here. Moved from D3's
    LogicalRelation/Introductions/Universe.v and its copy in
    MLTTTarget, with the terms and the relation made parameters; those
    files follow LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot
    and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Universe.v at commit 9ca549d,
    its UnivEq.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  GenericProperties ConvTermBaseProperties RedTypeProperties LogRelUniverseProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import Lifts RenamingLaws.

Section IntroUniverseProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {red : term -> term -> Set}
    {U : nat -> term} {isCode : term -> Set} {El : term -> term}
    {Lift : HasLift term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}.

  Local Notation UCodeEq := (LogRelUniverseProp.UCodeEq (U := U) (isCode := isCode)).

  (** The universes' formation and conversion. *)
  Hypothesis wft_U : forall {Γ l}, [|- Γ] -> [Γ |- U l].
  Hypothesis convty_uni : forall {Γ l}, [|- Γ] -> [Γ |- U l ≅ U l].

  (** Terms that reduce to convertible codes are convertible. *)
  Lemma UCodeEq_conv_prop {j Γ t u} :
    UCodeEq j Γ t u -> inhabited ([Γ |- t ≅ u : U j]).
  Proof.
    intros [[te rt ct] [ue ru cu] e]; cbn in e; constructor.
    pose proof (wfc_ty (tmr_wf_r rt)) as wfΓ.
    eapply convtm_exp; [exact (tmr_wf_red rt)|exact (tmr_wf_red ru)
      |exact (wft_U wfΓ)|exact (tmr_wf_r rt)|exact (tmr_wf_r ru)
      |exact (convty_uni wfΓ)|exact e].
  Qed.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** The relation at a universe: introduced from the codes' lifts and
      the decodings of the lifts, and giving the codes back; and its
      weak-head expansion, along the reduction of a decoding. *)
  Hypothesis U_intro : forall {l Γ j a b}, j < l ->
    (forall n, UCodeEq (n + j) Γ (lifts n a) (lifts n b)) ->
    (forall n m, RedTyEq j Γ (El (lifts n a)) (El (lifts m b))) ->
    RedTmEq l Γ a b (U j) (U j).
  Hypothesis U_code : forall {l Γ j a b} n, RedTmEq l Γ a b (U j) (U j) ->
    UCodeEq (n + j) Γ (lifts n a) (lifts n b).
  Hypothesis redSubst : forall {l Γ A A' B B'},
    RedTyEq l Γ A B -> [Γ |- A' ⤳* A] -> [Γ |- B' ⤳* B] -> RedTyEq l Γ A' B'.
  Hypothesis redty_el : forall {Γ l a a'}, [Γ |- a ⤳* a' : U l] -> [Γ |- El a ⤳* El a'].

  (** The lifts of reducibly equal codes are convertible. *)
  Theorem RedTmEq_U_conv_lifts_prop {l Γ j a b} n :
    RedTmEq l Γ a b (U j) (U j) ->
    inhabited ([Γ |- lifts n a ≅ lifts n b : U (n + j)]).
  Proof. intros h; exact (UCodeEq_conv_prop (U_code n h)). Qed.

  (** Codes whose lifts reduce to codes [cL n] and [cR n], convertible
      with each other, whose decodings reduce to reducibly convertible
      types, are reducibly equal. *)
  Theorem RedTmEq_U_intro_red_prop {l Γ j a b} (cL cR TL TR : nat -> term) :
    j < l ->
    (forall n, inhabited ([Γ |- lifts n a :⤳*: cL n : U (n + j)])) ->
    (forall n, inhabited ([Γ |- lifts n b :⤳*: cR n : U (n + j)])) ->
    (forall n, isCode (cL n)) -> (forall n, isCode (cR n)) ->
    (forall n, inhabited ([Γ |- cL n ≅ cR n : U (n + j)])) ->
    (forall n, inhabited ([Γ |- El (cL n) ⤳* TL n])) ->
    (forall n, inhabited ([Γ |- El (cR n) ⤳* TR n])) ->
    (forall n m, RedTyEq j Γ (TL n) (TR m)) ->
    RedTmEq l Γ a b (U j) (U j).
  Proof.
    intros hj ra rb ca cb hc hTL hTR hT; apply (U_intro hj).
    - intros n; destruct (ra n) as [ran], (rb n) as [rbn], (hc n) as [hcn].
      exact (Build_UCodeEq _ _ _ _
        {| URedTm_te := cL n; URedTm_red := ran; URedTm_code := ca n |}
        {| URedTm_te := cR n; URedTm_red := rbn; URedTm_code := cb n |} hcn).
    - intros n m; destruct (ra n) as [ran], (rb m) as [rbm],
        (hTL n) as [hl], (hTR m) as [hr].
      eapply redSubst; [exact (hT n m)| |].
      + etransitivity; [exact (redty_el (tmr_wf_red ran))|exact hl].
      + etransitivity; [exact (redty_el (tmr_wf_red rbm))|exact hr].
  Qed.

End IntroUniverseProp.
