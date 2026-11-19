(** Validity of η for Σ types, for the Prop-valued logical relations of
    D3 and D5, generic over the terms and over the relation: the
    η-expansion of a valid term of a Σ type is valid-equal to it
    ([VTmEq_pair_eta_prop]), from the relation's η for pairs under each
    pair of related substitutions. The relation's η for pairs is a
    hypothesis, which each system proves of its own relation (the
    section SigmaEta of its LogicalRelation/Introductions/SigmaPair.v),
    and its transitivity and reflexivity on the left are read from the
    class RedRelPER (LogRelPropLaws.v).

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Sigma.v at commit 9ca549d
    (sigEtaValid). Moved here from D3's
    Validity/Introductions/SigmaEta.v and its copy in MLTTTarget, with
    the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations ValidityProp
  LogRelPropLaws.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import SigIdLaws.
Import UnscopedNotations.

Section ValidityIntroSigmaEtaProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term}
    `{Rel : HasRel term} `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term} `{IdElim : HasIdElim term}
    {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst) (Snd := Snd)
      (Id := Id) (Refl := Refl) (IdElim := IdElim)}
    `{ta : tag} `{!WfContext term ta}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).

  Hypothesis tm_pair_eta : forall {l Γ F G p},
    RedTmEq l Γ p p (Sig F G) (Sig F G) ->
    RedTmEq l Γ (Pair F G (Fst p) (Snd p)) p (Sig F G) (Sig F G).
  Context {RP : RedRelPER RedTyEq RedTmEq}.

  (** The η-expansion of a valid term of a Σ type is valid-equal to it. *)
  Theorem VTmEq_pair_eta_prop {l Γ F G p} :
    VTmEq l Γ p p (Sig F G) -> VTmEq l Γ (Pair F G (Fst p) (Snd p)) p (Sig F G).
  Proof.
    intros [S [h hp]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (hp _ _ _ hσ) as [hΣ hpσ]; split; [exact hΣ|].
    rewrite (Sig_subst (SigIdLaws := SILaws)) in hpσ |- *.
    rewrite (Pair_subst (SigIdLaws := SILaws)), (Fst_subst (SigIdLaws := SILaws)), (Snd_subst (SigIdLaws := SILaws)).
    exact (rr_tm_trans (tm_pair_eta (rr_tm_refl_l hpσ)) hpσ).
  Qed.

End ValidityIntroSigmaEtaProp.
