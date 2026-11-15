(** The empty type's eliminator in the Prop-valued logical relations of
    D3 and D5, generic over the terms and over the relation: related
    families and related scrutinees give related eliminations. The
    relation's escape, symmetry, transitivity, conversion, closure under
    reduction, reflection of neutrals and its relation at the empty type
    are hypotheses, which each system proves of its own relation; that
    an eliminator is no lift is a hypothesis at each system's lifts.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Empty.v at commit 9ca549d,
    its emptyElimRedEq, here over the Prop-valued relation. Moved here
    from D3's LogicalRelation/Introductions/Empty.v and its copy in
    MLTTTarget, with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  GenericProperties TypingBaseProperties ConvTypeBaseProperties RedTermBaseProperties
  SigIdTypingProperties SigIdConvNeuProperties SigIdRedTermProperties LogRelEmptyProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section IntroEmptyProp.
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
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy) (ta := ta)}
    `{!ConvNeuProperties (term := term) (elimSuccHypTy := elimSuccHypTy) (ta := ta)}.

  Local Notation tEmpty := (Empty : term).
  Local Notation EmptyRedTmEq := (EmptyRedTmEq (term := term) (Empty := tEmpty)).

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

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
  Hypothesis empty_inv : forall {l Γ e e'}, RedTmEq l Γ e e' tEmpty tEmpty -> EmptyRedTmEq Γ e e'.
  Hypothesis empty_intro : forall {l Γ e e'}, [|- Γ] -> EmptyRedTmEq Γ e e' -> RedTmEq l Γ e e' tEmpty tEmpty.
  Hypothesis isLift_emptyElim : forall P e, isLift (EmptyElim P e) = false.

  Theorem RedTmEq_emptyElim_prop {l Γ P Q e e'} :
    [Γ ,, tEmpty |- P] -> [Γ ,, tEmpty |- Q] -> [Γ ,, tEmpty |- P ≅ Q] ->
    (forall m m', RedTmEq l Γ m m' tEmpty tEmpty -> RedTyEq l Γ P[m..] Q[m'..]) ->
    RedTmEq l Γ e e' tEmpty tEmpty ->
    RedTmEq l Γ (EmptyElim P e) (EmptyElim Q e') P[e..] P[e..].
  Proof.
    intros tyP tyQ cPQ hPQ hee'.
    assert (hPP : forall m m', RedTmEq l Γ m m' tEmpty tEmpty -> RedTyEq l Γ P[m..] P[m'..]).
    { intros m m' hm; exact (ty_trans (hPQ _ _ hm) (ty_sym (hPQ _ _ (tm_refl_l (tm_sym hm))))). }
    destruct (escape_tm hee') as [[tye _ _]].
    assert (wfΓ : [|- Γ]) by exact (wfc_ty tye).
    destruct (empty_inv hee') as [nfL nfR redL redR tyL tyR c].
    pose proof (empty_intro (l := l) wfΓ
      (Build_EmptyRedTmEq _ _ _ nfL nfR (redtmwf_refl tyL) (redtmwf_refl tyR) tyL tyR c)) as hnf.
    assert (htnf : RedTmEq l Γ e nfL tEmpty tEmpty).
    { eapply tm_trans; [|exact (tm_sym hnf)].
      eapply tm_redSubst; [exact hnf|exact (tmr_wf_red redL)|].
      apply redtm_refl, tyR. }
    destruct (escape_ty (hPQ _ _ hee')) as [[_ _ cee']].
    destruct (escape_ty (hPQ _ _ hnf)) as [[_ _ cnf]].
    eapply tm_redSubst.
    - eapply tm_conv; [exact (hPP _ _ htnf)|].
      apply (tm_neu (n := EmptyElim P nfL) (n' := EmptyElim Q nfR)
        (ty_refl_l (hPP _ _ hnf)) (isLift_emptyElim _ _) (isLift_emptyElim _ _)).
      + eapply ty_emptyElim; eassumption.
      + eapply ty_conv; [eapply ty_emptyElim; eassumption|].
        symmetry; exact cnf.
      + eapply convneu_emptyElim; eassumption.
    - eapply redtm_emptyelim; [exact tyP|exact (tmr_wf_red redL)].
    - eapply redtm_conv; [eapply redtm_emptyelim; [exact tyQ|]|].
      + exact (tmr_wf_red redR).
      + symmetry; exact cee'.
  Qed.

End IntroEmptyProp.
