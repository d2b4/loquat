(** Identity types' codes and reflexivity in the Prop-valued logical
    relations of D3 and D5, generic over the terms and over the
    relation: reducibly equal codes, carriers and endpoints give
    reducibly equal codes of identity types ([RedTmEq_cId_prop]), and
    reducibly equal carriers and points give reducibly equal
    reflexivities ([RedTmEq_refl_prop]). The relation's escape,
    symmetry, transitivity, conversion and reflexivity, its universes'
    decodings, conversions and introduction from reductions, its
    identity types and the reflexivity of terms related to both
    endpoints are hypotheses, which each system proves by unfolding its
    own relation, as are the typing, conversion and reduction rules of
    the code.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Id.v at commit 9ca549d
    (IdCongRedU and reflCongRed), here over the Prop-valued relation.
    Moved here from D3's LogicalRelation/Introductions/Id.v and its copy
    in MLTTTarget, with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  RedTermBaseProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import Lifts RenamingLaws.

Section IntroIdProp.
  (** Every lemma takes every section variable, so that each system
      instantiates it with the same arguments. *)
  Local Set Default Proof Using "All".

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {red : term -> term -> Set} {U : nat -> term} {isCode : term -> Set} {El : term -> term}
    {Lift : HasLift term} `{Id : HasId term} `{Refl : HasRefl term}
    {cId : term -> term -> term -> term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}.

  Local Notation tId := (Id : term -> term -> term -> term).
  Local Notation tRefl := (Refl : term -> term -> term).

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** The relation's laws. *)
  Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
  Hypothesis escape_tm : forall {l Γ t u A},
    RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u).
  Hypothesis ty_sym : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ B A.
  Hypothesis ty_trans : forall {l l' Γ A B C},
    RedTyEq l Γ A B -> RedTyEq l' Γ B C -> RedTyEq l Γ A C.
  Hypothesis ty_refl_l : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ A A.
  Hypothesis tm_refl_l : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ t t A A.
  Hypothesis tm_conv : forall {l l' Γ t u A B},
    RedTyEq l Γ A B -> RedTmEq l' Γ t u B B -> RedTmEq l Γ t u A A.

  (** Its universes: the decodings of related codes' lifts, their
      conversion, and the introduction from reductions to codes
      (Universe.v of each system). *)
  Hypothesis U_El_lifts : forall {l Γ j a b} n m,
    RedTmEq l Γ a b (U j) (U j) -> RedTyEq j Γ (El (lifts n a)) (El (lifts m b)).
  Hypothesis U_conv_lifts : forall {l Γ j a b} n,
    RedTmEq l Γ a b (U j) (U j) -> inhabited ([Γ |- lifts n a ≅ lifts n b : U (n + j)]).
  Hypothesis U_intro_red : forall {l Γ j a b} (cL cR TL TR : nat -> term),
    j < l ->
    (forall n, inhabited ([Γ |- lifts n a :⤳*: cL n : U (n + j)])) ->
    (forall n, inhabited ([Γ |- lifts n b :⤳*: cR n : U (n + j)])) ->
    (forall n, isCode (cL n)) -> (forall n, isCode (cR n)) ->
    (forall n, inhabited ([Γ |- cL n ≅ cR n : U (n + j)])) ->
    (forall n, inhabited ([Γ |- El (cL n) ⤳* TL n])) ->
    (forall n, inhabited ([Γ |- El (cR n) ⤳* TR n])) ->
    (forall n m, RedTyEq j Γ (TL n) (TR m)) ->
    RedTmEq l Γ a b (U j) (U j).

  (** Its identity types. *)
  Hypothesis Id_intro : forall {l Γ A A' t t' u u'},
    RedTyEq l Γ A A' -> RedTmEq l Γ t t' A A -> RedTmEq l Γ u u' A A ->
    RedTyEq l Γ (tId A t u) (tId A' t' u').

  (** The code's rules, and the lifts' typing and reductions. *)
  Hypothesis ty_lifts : forall {Γ j a} n, [Γ |- a : U j] -> [Γ |- lifts n a : U (n + j)].
  Hypothesis redtmwf_lifts : forall {Γ j a} (c : nat -> term),
    inhabited ([Γ |- a :⤳*: c 0 : U j]) ->
    (forall n, inhabited ([Γ |- c n : U (n + j)])) ->
    (forall n, inhabited ([Γ |- Lift (c n) ⤳* c (S n) : U (S (n + j))])) ->
    forall n, inhabited ([Γ |- lifts n a :⤳*: c n : U (n + j)]).
  Hypothesis isCode_cId : forall a x y, isCode (cId a x y).
  Hypothesis ty_cId : forall {Γ l a x y},
    [Γ |- a : U l] -> [Γ |- x : El a] -> [Γ |- y : El a] -> [Γ |- cId a x y : U l].
  Hypothesis convtm_cId : forall {Γ l a a' x x' y y'},
    [Γ |- a ≅ a' : U l] -> [Γ |- x ≅ x' : El a] -> [Γ |- y ≅ y' : El a] ->
    [Γ |- cId a x y ≅ cId a' x' y' : U l].
  Hypothesis redty_elId : forall {Γ l a x y},
    [Γ |- a : U l] -> [Γ |- x : El a] -> [Γ |- y : El a] ->
    [Γ |- El (cId a x y) ⤳* tId (El a) x y].
  Hypothesis redtm_liftId : forall {Γ l a x y},
    [Γ |- a : U l] -> [Γ |- x : El a] -> [Γ |- y : El a] ->
    [Γ |- Lift (cId a x y) ⤳* cId (Lift a) x y : U (S l)].

  (** ** The code *)

  Theorem RedTmEq_cId_prop {l Γ j a a' x x' y y'} :
    j < l -> RedTmEq l Γ a a' (U j) (U j) ->
    RedTmEq j Γ x x' (El a) (El a) -> RedTmEq j Γ y y' (El a) (El a) ->
    RedTmEq l Γ (cId a x y) (cId a' x' y') (U j) (U j).
  Proof.
    intros hj haa' hxx' hyy'.
    pose proof (U_El_lifts 0 0 haa') as hEl; cbn in hEl.
    destruct (escape_tm haa') as [[tya tya' _]].
    destruct (escape_tm hxx') as [[tyx tyx' cxx']].
    destruct (escape_tm hyy') as [[tyy tyy' cyy']].
    (* The decodings of the lifts are reducibly convertible to that of
       [a], so the endpoints are typed at them. *)
    assert (hL : forall n, RedTyEq j Γ (El (lifts n a)) (El a)) by (intros n;
      exact (ty_trans (U_El_lifts n 0 haa') (ty_sym hEl))).
    assert (hR : forall n, RedTyEq j Γ (El (lifts n a')) (El a))
      by (intros n; exact (ty_sym (U_El_lifts 0 n haa'))).
    assert (hty : forall b n z, RedTyEq j Γ (El (lifts n b)) (El a) ->
      [Γ |- z : El a] -> inhabited ([Γ |- z : El (lifts n b)])).
    { intros b n z h hz; destruct (escape_ty h) as [[_ _ c]].
      constructor; eapply ty_conv; [exact hz|symmetry; exact c]. }
    assert (hred : forall b z w, [Γ |- b : U j] -> [Γ |- z : El a] ->
      [Γ |- w : El a] -> (forall n, RedTyEq j Γ (El (lifts n b)) (El a)) ->
      forall n, inhabited
        ([Γ |- lifts n (cId b z w) :⤳*: cId (lifts n b) z w : U (n + j)])).
    { intros b z w tyb tyz tyw hb.
      apply (redtmwf_lifts (fun n => cId (lifts n b) z w)).
      - destruct (hty b 0 z (hb 0) tyz) as [hz],
          (hty b 0 w (hb 0) tyw) as [hw].
        exact (inhabits (redtmwf_refl (ty_cId tyb hz hw))).
      - intros n; destruct (hty b n z (hb n) tyz) as [hz],
          (hty b n w (hb n) tyw) as [hw].
        exact (inhabits (ty_cId (ty_lifts n tyb) hz hw)).
      - intros n; destruct (hty b n z (hb n) tyz) as [hz],
          (hty b n w (hb n) tyw) as [hw].
        exact (inhabits (redtm_liftId (ty_lifts n tyb) hz hw)). }
    refine (U_intro_red _ _ (fun n => tId (El (lifts n a)) x y)
      (fun n => tId (El (lifts n a')) x' y') hj
      (hred a x y tya tyx tyy hL) (hred a' x' y' tya' tyx' tyy' hR)
      (fun _ => isCode_cId _ _ _) (fun _ => isCode_cId _ _ _) _ _ _ _).
    - intros n; destruct (U_conv_lifts n haa') as [c],
        (escape_ty (hL n)) as [[_ _ cL]].
      constructor; apply convtm_cId; [exact c| |];
        (eapply convtm_conv; [eassumption|symmetry; exact cL]).
    - intros n; destruct (hty a n x (hL n) tyx) as [hx],
        (hty a n y (hL n) tyy) as [hy].
      exact (inhabits (redty_elId (ty_lifts n tya) hx hy)).
    - intros n; destruct (hty a' n x' (hR n) tyx') as [hx],
        (hty a' n y' (hR n) tyy') as [hy].
      exact (inhabits (redty_elId (ty_lifts n tya') hx hy)).
    - intros n m; apply (Id_intro (U_El_lifts n m haa'));
        apply (tm_conv (l' := j) (hL n)); assumption.
  Qed.

  (** ** Reflexivity *)

  Section Refl.
    (** The reflexivity of terms related to both endpoints. *)
    Hypothesis refl_gen : forall {l Γ A x y A0 A1 z z'},
      RedTyEq l Γ (tId A x y) (tId A x y) ->
      [Γ |- A0] -> [Γ |- A1] -> [Γ |- A ≅ A0] -> [Γ |- A ≅ A1] ->
      RedTmEq l Γ x z A A -> RedTmEq l Γ x z' A A ->
      RedTmEq l Γ y z A A -> RedTmEq l Γ y z' A A ->
      RedTmEq l Γ (tRefl A0 z) (tRefl A1 z') (tId A x y) (tId A x y).

    Theorem RedTmEq_refl_prop {l Γ A A' x x'} :
      RedTyEq l Γ A A' -> RedTmEq l Γ x x' A A ->
      RedTmEq l Γ (tRefl A x) (tRefl A' x') (tId A x x) (tId A x x).
    Proof.
      intros hA hxx'.
      pose proof (tm_refl_l hxx') as hx.
      destruct (escape_ty hA) as [[wfA wfA' cA]].
      apply refl_gen; try assumption.
      - exact (Id_intro (ty_refl_l hA) hx hx).
      - etransitivity; [exact cA|symmetry; exact cA].
    Qed.
  End Refl.

End IntroIdProp.
