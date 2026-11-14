(** Kripke families of the Prop-valued logical relations of D3 and D5,
    instantiated at the identity weakening and at the last variable,
    generic over the terms and over the relation: a type reducible in
    every weakening is reducible, and a family reducible at every pair
    of reducibly equal arguments is reducible in the extended context.
    The relation's symmetry, transitivity and escape, and the
    reflection of the last variable, are hypotheses, which each system
    proves of its own relation.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/InstKripke.v at commit 9ca549d, its
    instKripke and instKripkeFam, here instKripke_prop and
    instKripkeFam_prop. Moved here from the copies of D3's
    LogicalRelation/InstKripke.v in MLTTUniverses and MLTTTarget, with
    the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments GenericProperties
  TypingBaseProperties ConvTypeBaseProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  WellWeakening WellWeakeningLemmas WeakeningSubstLemmas.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section InstKripkeProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}.

  (** The relation, at a level, between two types in a context, with
      its term relation. *)
  Variable LogRel : nat -> list term -> term -> term -> (term -> term -> Prop) -> Prop.

  Hypothesis LogRel_sym : forall {l Γ A B R},
    LogRel l Γ A B R -> LogRel l Γ B A (fun t u => R u t).
  Hypothesis LogRel_trans : forall {l l' Γ A B C R R'},
    LogRel l Γ A B R -> LogRel l' Γ B C R' ->
    LogRel l Γ A C R /\ (forall t u v, R t u -> R' u v -> R t v).
  Hypothesis escape : forall {l Γ A B R}, LogRel l Γ A B R -> inhabited (TypeConvWf Γ A B).

  (** Reducibly convertible types and reducibly equal terms, as the
      systems define them. *)
  Local Definition RedTyEq l Γ A B : Prop := exists R, LogRel l Γ A B R.
  Local Definition RedTmEq l Γ t u A : Prop := exists R, LogRel l Γ A A R /\ R t u.

  (** The last variable is reducible at a reducible type convertible to
      the weakened one it is declared at. *)
  Hypothesis RedTmEq_var0 : forall {l Γ A A'},
    RedTyEq l (Γ ,, A) A' A' -> [Γ ,, A |- A⟨↑⟩ ≅ A'] -> [Γ |- A] ->
    RedTmEq l (Γ ,, A) (ids 0) (ids 0) A'.

  Section Kripke.
    Context {l Γ F F' G G'} (wfΓ : [|- Γ])
      (hF : forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩)
      (hG : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ ->
        RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]).

    Lemma instKripke_prop : RedTyEq l Γ F F'.
    Proof. pose proof (hF Γ wk_id wfΓ) as h; rewrite 2!wk_id_ren_on in h; exact h. Qed.

    (** The codomains are related over any type convertible to the
        domain. *)
    Lemma instKripkeFam_at_prop {F''} :
      [Γ |- F''] -> [Γ |- F'' ≅ F] -> RedTyEq l (Γ ,, F'') G G'.
    Proof.
      intros tyF'' cF''.
      assert (wfΓF : [|- Γ ,, F'']) by (apply wfc_cons; assumption).
      destruct (hF _ (@wk1 _ _ _ Γ F'') wfΓF) as [R hR].
      assert (hF1 : RedTyEq l (Γ ,, F'') F⟨@wk1 _ _ _ Γ F''⟩ F⟨@wk1 _ _ _ Γ F''⟩)
        by (exists R; exact (proj1 (LogRel_trans hR (LogRel_sym hR)))).
      assert (c : [Γ ,, F'' |- F''⟨↑⟩ ≅ F⟨@wk1 _ _ _ Γ F''⟩]).
      { pose proof (convty_wk (@wk1 _ _ _ Γ F'') wfΓF cF'') as c.
        rewrite !wk1_ren_on in c; rewrite !wk1_ren_on; exact c. }
      pose proof (hG _ _ _ (@wk1 _ _ _ Γ F'') wfΓF (RedTmEq_var0 hF1 c tyF''))
        as hinst.
      rewrite 2!var0_wk1_id in hinst; exact hinst.
    Qed.

    Lemma instKripkeFam_prop : RedTyEq l (Γ ,, F) G G'.
    Proof.
      destruct instKripke_prop as [R h]; destruct (escape h) as [[tyF _ cF]].
      apply instKripkeFam_at_prop; [exact tyF|etransitivity; [exact cF|symmetry; exact cF]].
    Qed.

  End Kripke.

End InstKripkeProp.
