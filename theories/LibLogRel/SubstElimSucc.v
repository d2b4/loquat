(** The type of the successor case of the recursor on the natural
    numbers, for the systems built from LogRel-Coq that have Σ and
    identity types, generic over the terms and over the judgments of
    one tag: the substitution of the successor of the last variable for
    it is well-typed, and the type of the successor case is well-formed,
    and convertible at convertible motives. The type of the natural
    numbers and the typing of the successor of the last variable are
    hypotheses, the class ElimSuccTypingProperties stated here, of
    which each system gives an instance from its declarative rules;
    the substitution theorem is the class SubstTheoremProperties of
    LibLogRel's SubstProperties.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/SubstConsequences.v at commit 9ca549d, its
    lemmas elimSuccHypTy_ty and elimSuccHypTy_conv, and
    elimSuccHyp_well_subst, which MLTTUniverses wrote from the former's
    proof. Moved here from TypingProperties/WeakDeclarativeInstance.v of
    MLTTSigmaId and MLTTSigmaId_WeakJ and TypingProperties/Stability.v
    of MLTTUniverses and MLTTTarget, with the terms made a parameter,
    elimSuccHypTy unfolded by LibLogRel's ElimSuccHypLaws, and the
    conversion proved by the substitution theorem at the successor's
    substitution rather than at a convertible one.

    System: LibLogRel. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  GenericJudgments GenericProperties TypingBaseProperties
  ConvTypeBaseProperties SigIdTypeProperties SigIdGenericDerived
  SubstProperties SubstSingle.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  ElimSuccLaws.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section ElimSuccTypingProperties.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    `{Rel : HasRel term} `{Nat : HasNat term} `{Succ : HasSucc term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta}
    `{!Typing term ta}.

  (** The natural numbers are a type in every well-formed context, and
      the successor of the last variable of a context ending in them
      is a natural number. *)
  Class ElimSuccTypingProperties :=
  {
    wft_Nat {Γ} : [|- Γ] -> [Γ |- (Nat : term)] ;
    ty_Succ_var0 {Γ} : [|- Γ,, (Nat : term)] -> [Γ,, (Nat : term) |- Succ (Rel 0) : (Nat : term)⟨↑⟩] ;
  }.

End ElimSuccTypingProperties.

Section SubstElimSucc.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {elimSuccHypTy : term -> term}
    `{Rel : HasRel term} `{Prod : HasProd term} `{Nat : HasNat term}
    `{Succ : HasSucc term} `{Sig : HasSig term} `{Id : HasId term}
    `{!ElimSuccHypLaws elimSuccHypTy}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!WfTypeProperties (term := term) (ta := ta)}
    `{!ConvTypeProperties (term := term) (ta := ta)}
    `{!SubstBaseProperties (term := term) (ta := ta)}
    `{!SubstTheoremProperties (term := term) (ta := ta)}
    `{!ElimSuccTypingProperties (term := term) (ta := ta)}.

  (** The substitution of the successor of the last variable for it. *)
  Lemma elimSuccHyp_well_subst Γ :
    [|- Γ] -> [Γ,, (Nat : term) |-s (Succ (Rel 0) .: ↑ >> ids) : Γ,, (Nat : term)].
  Proof.
    intros wfΓ.
    apply well_subst_map1, ty_Succ_var0.
    exact (wfc_cons wfΓ (wft_Nat wfΓ)).
  Qed.

  Lemma elimSuccHypTy_ty Γ P :
    [|- Γ] -> [Γ,, (Nat : term) |- P] -> [Γ |- elimSuccHypTy P].
  Proof.
    intros wfΓ hP.
    rewrite (elimSuccHypTy_eq (elimSuccHypTy := elimSuccHypTy) P).
    apply wft_prod; [exact (wft_Nat wfΓ)|].
    apply wft_simple_arr; [exact hP|].
    exact (sbp_ty _ _ _ _ (wfc_wft hP) (elimSuccHyp_well_subst Γ wfΓ) hP).
  Qed.

  Lemma elimSuccHypTy_conv Γ P P' :
    [|- Γ] -> [Γ,, (Nat : term) |- P] -> [Γ,, (Nat : term) |- P ≅ P'] ->
    [Γ |- elimSuccHypTy P ≅ elimSuccHypTy P'].
  Proof.
    intros wfΓ hP hPP'.
    rewrite (elimSuccHypTy_eq (elimSuccHypTy := elimSuccHypTy) P),
      (elimSuccHypTy_eq (elimSuccHypTy := elimSuccHypTy) P').
    apply convty_prod;
      [exact (wft_Nat wfΓ)|exact (sbp_tyrefl _ _ (wft_Nat wfΓ))|].
    apply convty_simple_arr; [exact hP|exact hPP'|].
    exact (sbp_tyeq _ _ _ _ _ (wfc_wft hP) (elimSuccHyp_well_subst Γ wfΓ) hPP').
  Qed.

End SubstElimSucc.
