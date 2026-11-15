(** The identity types' eliminator in the Prop-valued logical
    relations of D3 and D5, generic over the terms and over the
    relation: related endpoints' types, endpoints, motives, base cases
    and scrutinees give related eliminations, through the scrutinees'
    weak-head normal forms, reflexivities or neutrals. The relation's
    escape, symmetry, transitivity, conversion, closure under
    reduction, reflection of neutrals, its relation at identity types
    (inversion and introduction through [IdRedTmEq], identity types and
    reflexivity) are hypotheses, which each system proves of its own
    relation; so are J's neutral conversion and reductions, which
    LibLogRel's classes do not state, and that an eliminator is no
    lift.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Id.v at commit 9ca549d, its
    idElimPropCongRed and idElimCongRed, here over the Prop-valued
    relation. Moved here from D3's
    LogicalRelation/Introductions/IdElim.v and its copy in MLTTTarget,
    with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  GenericProperties TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  RedTermBaseProperties SigIdTypingProperties SigIdConvNeuProperties SigIdRedTermProperties
  LogRelIdProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section IntroIdElimProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {elimSuccHypTy : term -> term} {isLift : term -> bool} {red : term -> term -> Set}
    `{U : HasU term} `{Rel : HasRel term}
    `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    `{Nat : HasNat term} `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{IdElim : HasIdElim term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy) (ta := ta)}
    `{!ConvNeuProperties (term := term) (elimSuccHypTy := elimSuccHypTy) (ta := ta)}.

  Local Notation tId := (Id : term -> term -> term -> term).
  Local Notation tRefl := (Refl : term -> term -> term).
  Local Notation tIdElim := (IdElim : term -> term -> term -> term -> term -> term -> term).
  Local Notation IdRedTy := (LogRelIdProp.IdRedTy (term := term) (Id := tId)).
  Local Notation IdRedTmEq := (LogRelIdProp.IdRedTmEq (term := term) (Id := tId) (Refl := tRefl)).

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** The systems' notations for the relation, in proofs. *)
  Local Notation "[ Γ ||-< l > A ≅ B ]" := (RedTyEq l Γ A B) (at level 0, Γ, l, A, B at level 50).
  Local Notation "[ Γ ||-< l > t ≅ u : A ]" := (RedTmEq l Γ t u A A)
    (at level 0, Γ, l, t, u, A at level 50).

  Hypothesis escape_tm : forall {l Γ t u A}, RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u).
  Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
  Hypothesis ty_sym : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ B A.
  Hypothesis ty_trans : forall {l Γ A B C}, RedTyEq l Γ A B -> RedTyEq l Γ B C -> RedTyEq l Γ A C.
  Hypothesis ty_refl_l : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ A A.
  Hypothesis tm_sym : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ u t A A.
  Hypothesis tm_trans : forall {l Γ t u v A},
    RedTmEq l Γ t u A A -> RedTmEq l Γ u v A A -> RedTmEq l Γ t v A A.
  Hypothesis tm_refl_l : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ t t A A.
  Hypothesis tm_conv : forall {l Γ t u A B}, RedTyEq l Γ A B -> RedTmEq l Γ t u B B -> RedTmEq l Γ t u A A.
  Hypothesis tm_redSubst : forall {l Γ A tl tr ul ur}, RedTmEq l Γ ul ur A A ->
    [Γ |- tl ⤳* ul : A] -> [Γ |- tr ⤳* ur : A] -> RedTmEq l Γ tl tr A A.
  Hypothesis tm_neu : forall {l Γ A n n'}, RedTyEq l Γ A A -> isLift n = false -> isLift n' = false ->
    [Γ |- n : A] -> [Γ |- n' : A] -> [Γ |- n ~ n' : A] -> RedTmEq l Γ n n' A A.
  (** The relation at an identity type, as [IdRedTmEq] at the
      endpoints' type's relation. *)
  Hypothesis id_inv : forall {l Γ A x y e e'}, RedTmEq l Γ e e' (tId A x y) (tId A x y) ->
    exists IA : IdRedTy Γ (tId A x y) (tId A x y),
      IdRedTy_tyL IA = A /\ IdRedTy_lhsL IA = x /\ IdRedTy_rhsL IA = y /\
      IdRedTmEq IA (fun t u => RedTmEq l Γ t u A A) e e'.
  Hypothesis id_intro : forall {l Γ A x y e e'} (IA : IdRedTy Γ (tId A x y) (tId A x y)),
    IdRedTy_tyL IA = A -> IdRedTy_lhsL IA = x -> IdRedTy_rhsL IA = y ->
    RedTyEq l Γ (tId A x y) (tId A x y) ->
    IdRedTmEq IA (fun t u => RedTmEq l Γ t u A A) e e' -> RedTmEq l Γ e e' (tId A x y) (tId A x y).
  Hypothesis ty_id : forall {l Γ A A' t t' u u'}, RedTyEq l Γ A A' -> RedTmEq l Γ t t' A A ->
    RedTmEq l Γ u u' A A -> RedTyEq l Γ (tId A t u) (tId A' t' u').
  Hypothesis tm_refl_gen : forall {l Γ A x y A0 A1 z z'}, RedTyEq l Γ (tId A x y) (tId A x y) ->
    [Γ |- A0] -> [Γ |- A1] -> [Γ |- A ≅ A0] -> [Γ |- A ≅ A1] ->
    RedTmEq l Γ x z A A -> RedTmEq l Γ x z' A A -> RedTmEq l Γ y z A A -> RedTmEq l Γ y z' A A ->
    RedTmEq l Γ (tRefl A0 z) (tRefl A1 z') (tId A x y) (tId A x y).
  Hypothesis tm_refl : forall {l Γ A A' x x'}, RedTyEq l Γ A A' -> RedTmEq l Γ x x' A A ->
    RedTmEq l Γ (tRefl A x) (tRefl A' x') (tId A x x) (tId A x x).
  Hypothesis isLift_idElim : forall A x P hr y e, isLift (tIdElim A x P hr y e) = false.
  (** J's neutral conversion and reductions. *)
  Hypothesis convneu_idElim : forall {Γ A A' x x' P P' hr hr' y y' e e'},
    [Γ |- A] -> [Γ |- x : A] -> [Γ |- A ≅ A'] -> [Γ |- x ≅ x' : A] ->
    [Γ ,, A ,, tId A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P ≅ P'] ->
    [Γ |- hr ≅ hr' : P[tRefl A x .: x..]] -> [Γ |- y ≅ y' : A] -> [Γ |- e ~ e' : tId A x y] ->
    [Γ |- tIdElim A x P hr y e ~ tIdElim A' x' P' hr' y' e' : P[e .: y..]].
  Hypothesis redtm_idElimRefl : forall {Γ A x P hr y A' z},
    [Γ |- A] -> [Γ |- x : A] -> [Γ ,, A ,, tId A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P] ->
    [Γ |- hr : P[tRefl A x .: x..]] -> [Γ |- y : A] -> [Γ |- A'] -> [Γ |- z : A] ->
    [Γ |- A ≅ A'] -> [Γ |- x ≅ y : A] -> [Γ |- x ≅ z : A] ->
    [Γ |- tIdElim A x P hr y (tRefl A' z) ⤳* hr : P[tRefl A' z .: y..]].
  Hypothesis redtm_idElim : forall {Γ A x P hr y e e'},
    [Γ |- A] -> [Γ |- x : A] -> [Γ ,, A ,, tId A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P] ->
    [Γ |- hr : P[tRefl A x .: x..]] -> [Γ |- y : A] -> [Γ |- e ⤳* e' : tId A x y] ->
    [Γ |- tIdElim A x P hr y e ⤳* tIdElim A x P hr y e' : P[e .: y..]].

  Theorem RedTmEq_IdElim_prop {l Γ A A' x x' P P' hr hr' y y' e e'} :
    RedTyEq l Γ A A' -> RedTmEq l Γ x x' A A ->
    [Γ ,, A ,, tId A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P] ->
    [Γ ,, A' ,, tId A'⟨@wk1 _ _ _ Γ A'⟩ x'⟨@wk1 _ _ _ Γ A'⟩ (Rel 0) |- P'] ->
    [Γ ,, A ,, tId A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P ≅ P'] ->
    (forall z z' f f', RedTmEq l Γ z z' A A -> RedTmEq l Γ f f' (tId A x z) (tId A x z) ->
      RedTyEq l Γ P[f .: z..] P'[f' .: z'..]) ->
    RedTmEq l Γ hr hr' P[tRefl A x .: x..] P[tRefl A x .: x..] ->
    RedTmEq l Γ y y' A A -> RedTmEq l Γ e e' (tId A x y) (tId A x y) ->
    RedTmEq l Γ (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e') P[e .: y..] P[e .: y..].
  Proof.
    intros hA hxx' tyP tyP' cPP' hPQ hhr hyy' hee'.
    pose proof (tm_refl_l hxx') as hx.
    pose proof (tm_refl_l hyy') as hy.
    pose proof (ty_refl_l hA) as hAA.
    destruct (escape_ty hA) as [[wfA wfA' cA]].
    destruct (escape_tm hxx') as [[tyx tyx0 cxx']].
    destruct (escape_tm hyy') as [[tyy tyy0 cyy']].
    destruct (escape_tm hhr) as [[tyhr tyhr0 chr]].
    (** The motive on the left at reducibly equal arguments. *)
    assert (hPP : forall z z' f f', [Γ ||-<l> z ≅ z' : A] ->
      [Γ ||-<l> f ≅ f' : tId A x z] ->
      [Γ ||-<l> P[f .: z..] ≅ P[f' .: z'..]]).
    { intros z z' f f' hz hf.
      eapply ty_trans; [exact (hPQ _ _ _ _ hz hf)|apply ty_sym].
      apply hPQ; [exact (tm_refl_l (tm_sym hz))|].
      exact (tm_refl_l (tm_sym
        (tm_conv (ty_id hAA hx (tm_sym hz)) hf))). }
    destruct (escape_ty (hPQ _ _ _ _ hxx' (tm_refl hA hxx')))
      as [[_ _ cPr]].
    assert (tyx' : [Γ |- x' : A']) by (eapply ty_conv; eassumption).
    assert (tyy' : [Γ |- y' : A']) by (eapply ty_conv; eassumption).
    assert (tyhr' : [Γ |- hr' : P'[tRefl A' x' .: x'..]])
      by (eapply ty_conv; eassumption).
    clear tyx0 tyy0 tyhr0.
    (** The weak-head normal forms of [e] and [e']. *)
    destruct (id_inv hee') as [IA [eT [ex [ey [nfL nfR redL redR cnf prop]]]]].
    assert (eO : IdRedTy_outTy IA = tId A x y)
      by (unfold IdRedTy_outTy; congruence).
    rewrite eO in redL, redR, cnf.
    assert (hnf : [Γ ||-<l> nfL ≅ nfR : tId A x y]).
    { apply (id_intro IA eT ex ey (ty_id hAA hx hy)).
      exists nfL nfR; try rewrite eO; [| | |exact prop].
      - apply redtmwf_refl, (tmr_wf_r redL).
      - apply redtmwf_refl, (tmr_wf_r redR).
      - exact cnf. }
    assert (htnf : [Γ ||-<l> e ≅ nfL : tId A x y]).
    { eapply tm_trans; [|exact (tm_sym hnf)].
      eapply tm_redSubst; [exact hnf|exact (tmr_wf_red redL)|].
      apply redtm_refl, (tmr_wf_r redR). }
    clear cnf.
    destruct (escape_ty (hPQ _ _ _ _ hyy' hee')) as [[_ _ cPe]].
    destruct (escape_ty (hPQ _ _ _ _ hyy' hnf)) as [[_ _ cPnf]].
    destruct (escape_ty (ty_id hA hxx' hyy')) as [[_ _ cId]].
    (** It suffices to relate the eliminations of the normal forms. *)
    enough (hcore : [Γ ||-<l> tIdElim A x P hr y nfL ≅
      tIdElim A' x' P' hr' y' nfR : P[nfL .: y..]]).
    { eapply tm_redSubst.
      - eapply tm_conv; [exact (hPP _ _ _ _ hy htnf)|exact hcore].
      - eapply redtm_idElim; try eassumption; exact (tmr_wf_red redL).
      - eapply redtm_conv;
          [eapply redtm_idElim; try eassumption|symmetry; exact cPe].
        eapply redtm_conv; [exact (tmr_wf_red redR)|exact cId]. }
    clear hee' htnf cPe.
    destruct prop as [A0 A1 z z' wfA0 wfA1 tyz0 tyz1 c0 c1 hxz hxz' hyz hyz'
      |n n' tyn tyn' cnn'].
    (** Neutral normal forms: the eliminations are neutral. *)
    2:{ rewrite eO in tyn, tyn', cnn'.
      apply tm_neu; [exact (ty_refl_l (hPQ _ _ _ _ hyy' hnf))
        |apply isLift_idElim|apply isLift_idElim| | | ].
      - eapply ty_IdElim; eassumption.
      - eapply ty_conv;
          [eapply ty_IdElim; try eassumption|symmetry; exact cPnf].
        eapply ty_conv; eassumption.
      - eapply convneu_idElim; eassumption. }
    (** Reflexivities: both eliminations reduce to the branches. *)
    cbv beta in hxz, hxz', hyz, hyz'; rewrite ?eT, ?ex, ?ey in *.
    pose proof (tm_trans hyz (tm_sym hxz)) as hyx.
    assert (hrefl : [Γ ||-<l> tRefl A0 z ≅ tRefl A x : tId A x y]).
    { apply tm_refl_gen; try assumption.
      - exact (ty_id hAA hx hy).
      - etransitivity; [exact cA|symmetry; exact cA]. }
    pose proof (tm_conv (hPP _ _ _ _ hyx hrefl) hhr) as hhr'.
    destruct (escape_tm hxz) as [[_ tyz cxz]].
    destruct (escape_tm hxz') as [[_ tyz' cxz']].
    destruct (escape_tm hyx) as [[_ _ cyx]].
    assert (tyzA' : [Γ |- z' : A']) by (eapply ty_conv; eassumption).
    assert (cA1 : [Γ |- A' ≅ A1])
      by (etransitivity; [symmetry|]; eassumption).
    assert (cxy' : [Γ |- x' ≅ y' : A']).
    { eapply convtm_conv; [|exact cA].
      etransitivity; [symmetry; exact cxx'|].
      etransitivity; [symmetry; exact cyx|exact cyy']. }
    assert (cxz'' : [Γ |- x' ≅ z' : A']).
    { eapply convtm_conv; [|exact cA].
      etransitivity; [symmetry; exact cxx'|exact cxz']. }
    eapply tm_redSubst; [exact hhr'| |].
    - eapply redtm_idElimRefl; try eassumption.
      symmetry; exact cyx.
    - eapply redtm_conv; [eapply redtm_idElimRefl; eassumption|].
      symmetry; exact cPnf.
  Qed.

End IntroIdElimProp.
