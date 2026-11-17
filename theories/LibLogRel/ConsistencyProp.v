(** Consistency and canonicity in the empty context, for the logical
    relations in Prop of D3 and D5, generic over the terms: no closed
    term inhabits the empty type, and every closed natural number is
    convertible to a numeral. What depends on the system is a
    hypothesis: that no neutral is typed in the empty context, which
    each system proves by induction on its neutrals, and that a closed
    term of the empty type or of the natural numbers is reducible
    there, which its fundamental lemma gives.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NormalisationConsequences.v at commit
    9ca549d, its sections Consistency and Canonicity, whose statements
    these are; the proofs go through the logical relation, as
    MLTTUniverses.TypingProperties.Consistency and Canonicity did until
    2026-11-16, where they were written, and are moved here with the
    terms made a parameter.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  ConvTermBaseProperties SigIdConvTermProperties LogRelNatProp LogRelEmptyProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Stdlib Require Import CRelationClasses.

Section ConsistencyProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {isPosType : term -> Type}
    `{U : HasU term} `{Rel : HasRel term} `{Prod : HasProd term}
    `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
    `{Zero : HasZero term} `{Succ : HasSucc term} `{Empty : HasEmpty term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}.

  Local Notation tNat := (Nat : term).
  Local Notation tZero := (Zero : term).
  Local Notation tSucc := (Succ : term -> term).
  Local Notation tEmpty := (Empty : term).
  Local Notation NatRedTmEq :=
    (NatRedTmEq (term := term) (Nat := tNat) (Zero := tZero) (Succ := tSucc)).
  Local Notation NatRedTmEq_mut_ind :=
    (NatRedTmEq_mut_ind (term := term) (Nat := tNat) (Zero := tZero) (Succ := tSucc)).
  Local Notation EmptyRedTmEq := (EmptyRedTmEq (term := term) (Empty := tEmpty)).

  (** No neutral is typed in the empty context; the empty context is
      well-formed; and a reduction in it gives a conversion. *)
  Hypothesis no_neutral :
    forall A t u, [nil |- t : A] -> [nil |- t ~ u : A] -> False.
  Hypothesis wf_nil : [|- (nil : list term)].
  Hypothesis red_conv :
    forall t u, [nil |- t ⤳* u : tNat] -> [nil |- t ≅ u : tNat].

  (** No closed term reducible at the empty type: it reduces to a typed
      neutral. *)
  Theorem consistency_prop
    (empty_red : forall t, [nil |- t : tEmpty] -> EmptyRedTmEq nil t t)
    {t} : [nil |- t : tEmpty] -> False.
  Proof.
    intros h; destruct (empty_red t h) as [nfL nfR _ _ tyL _ eq].
    exact (no_neutral _ _ _ tyL eq).
  Qed.

  (** A closed natural number reducible at ℕ is convertible to a
      numeral, by induction on its reducibility. *)
  Lemma nat_red_canonicity_prop {t u} : NatRedTmEq nil t u ->
    exists n : nat, inhabited ([nil |- t ≅ Nat.iter n tSucc tZero : tNat]).
  Proof.
    revert t u.
    apply (NatRedTmEq_mut_ind nil
      (fun t _ _ => exists n : nat,
        inhabited ([nil |- t ≅ Nat.iter n tSucc tZero : tNat]))
      (fun t _ _ => exists n : nat,
        inhabited ([nil |- t ≅ Nat.iter n tSucc tZero : tNat]))).
    - intros * red _ _ _ [n [Hn]]; exists n; constructor.
      exact (PER_Transitive (PER := convtm_equiv) _ _ _
        (red_conv _ _ (tmr_wf_red red)) Hn).
    - exists 0; constructor; cbn; exact (convtm_zero wf_nil).
    - intros * _ [k [Hk]]; exists (S k); constructor; cbn.
      exact (convtm_succ Hk).
    - intros * hty _ hne; exfalso; exact (no_neutral _ _ _ hty hne).
  Qed.

  (** Every closed natural number reducible at ℕ, as every closed
      natural number is by the fundamental lemma, is convertible to a
      numeral. *)
  Theorem nat_canonicity_prop
    (nat_red : forall t, [nil |- t : tNat] -> NatRedTmEq nil t t)
    {t} : [nil |- t : tNat] ->
    exists n : nat, inhabited ([nil |- t ≅ Nat.iter n tSucc tZero : tNat]).
  Proof. intros h; exact (nat_red_canonicity_prop (nat_red t h)). Qed.

End ConsistencyProp.
