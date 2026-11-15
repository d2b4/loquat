(** The projections of reducible pairs in the Prop-valued logical
    relations of D3 and D5, generic over the terms and over the
    relation: the projections of a pair of reducibly equal components
    are reducibly equal to them, and the second components stay related
    in every weakening. The relation's escape, reflexivity on the left,
    conversion, weakening and closure under typed reduction, its Σ
    types' parts, the well-formedness of their codomains and the typed
    β-reductions of the projections are hypotheses, which each system
    proves of its own relation and typing.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/SigmaPair.v at commit
    9ca549d (pairFstRed, pairSndRed), here over the Prop-valued
    relation. Moved here from D3's
    LogicalRelation/Introductions/SigmaPair.v and its copy in
    MLTTTarget, with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils TermFormers JudgmentNotations GenericJudgments.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  WellWeakening WeakeningSubstLemmas.
Import UnscopedNotations.

Section IntroSigmaPairProp.
  (** Every lemma takes every section variable, so that each system
      instantiates the two projections with the same arguments. *)
  Local Set Default Proof Using "All".

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term} `{Snd : HasSnd term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** ** Second components under a weakening *)

  Section Wk.
    Hypothesis tm_wk : forall {l Γ Δ t u A} (ρ : Δ ≤ Γ), [|- Δ] ->
      RedTmEq l Γ t u A A -> RedTmEq l Δ t⟨ρ⟩ u⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.

    (** The second components, in every weakening. *)
    Lemma pair_wk_prop {l Γ Δ A B a b b'} (ρ : Δ ≤ Γ) :
      [|- Δ] -> RedTmEq l Γ b b' B[a..] B[a..] ->
      RedTmEq l Δ b⟨ρ⟩ b'⟨ρ⟩ B⟨wk_up A ρ⟩[a⟨ρ⟩..] B⟨wk_up A ρ⟩[a⟨ρ⟩..].
    Proof.
      intros wfΔ hb; rewrite <- (subst_ren_wk_up ρ); exact (tm_wk ρ wfΔ hb).
    Qed.
  End Wk.

  (** ** Projections *)

  Section Proj.
    Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
    Hypothesis escape_tm : forall {l Γ t u A}, RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u).
    Hypothesis ty_refl_l : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ A A.
    Hypothesis tm_refl_l : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ t t A A.
    Hypothesis tm_conv : forall {l Γ t u A B},
      RedTyEq l Γ A B -> RedTmEq l Γ t u B B -> RedTmEq l Γ t u A A.
    (** The codomains of a related Σ type are well-formed. *)
    Hypothesis sig_wf : forall {l Γ A A' B B'}, RedTyEq l Γ (Sig A B) (Sig A' B') ->
      inhabited ([A :: Γ |- B] × [A' :: Γ |- B']).
    Hypothesis sig_dom : forall {l Γ A A' B B'},
      RedTyEq l Γ (Sig A B) (Sig A' B') -> RedTyEq l Γ A A'.
    Hypothesis sig_cod : forall {l Γ A A' B B' u u'},
      RedTyEq l Γ (Sig A B) (Sig A' B') -> RedTmEq l Γ u u' A A ->
      RedTyEq l Γ B[u..] B'[u'..].
    Hypothesis red_subst : forall {l Γ A tl tr ul ur},
      RedTmEq l Γ ul ur A A -> [Γ |- tl ⤳* ul : A] -> [Γ |- tr ⤳* ur : A] ->
      RedTmEq l Γ tl tr A A.
    Hypothesis fst_beta : forall {Γ A B a b},
      [Γ |- A] -> [A :: Γ |- B] -> [Γ |- a : A] -> [Γ |- b : B[a..]] ->
      [Γ |- Fst (Pair A B a b) ⤳* a : A].
    Hypothesis snd_beta : forall {Γ A B a b},
      [Γ |- A] -> [A :: Γ |- B] -> [Γ |- a : A] -> [Γ |- b : B[a..]] ->
      [Γ |- Snd (Pair A B a b) ⤳* b : B[(Fst (Pair A B a b))..]].
    Hypothesis red_conv : forall {Γ t u A B},
      [Γ |- t ⤳* u : A] -> [Γ |- A ≅ B] -> [Γ |- t ⤳* u : B].
    Hypothesis red_refl : forall {Γ A t}, [Γ |- t : A] -> [Γ |- t ⤳* t : A].
    Hypothesis tm_ty_conv : forall {Γ t A B}, [Γ |- t : A] -> [Γ |- A ≅ B] -> [Γ |- t : B].
    Hypothesis ty_conv_sym : forall {Γ A B}, [Γ |- A ≅ B] -> [Γ |- B ≅ A].

    Section Pair.
      Context {l Γ A A' B B' a a' b b'}
        (hΣ : RedTyEq l Γ (Sig A B) (Sig A' B'))
        (ha : RedTmEq l Γ a a' A A)
        (hb : RedTmEq l Γ b b' B[a..] B[a..]).

      (** The first projections are reducibly equal. *)
      Lemma pair_fst_prop :
        RedTmEq l Γ (Fst (Pair A B a b)) (Fst (Pair A' B' a' b')) A A.
      Proof.
        destruct (sig_wf hΣ) as [[tyB tyB']].
        destruct (escape_ty (sig_dom hΣ)) as [[tyA tyA' cA]].
        destruct (escape_ty (sig_cod hΣ ha)) as [[_ _ cB]].
        destruct (escape_tm ha) as [[tya tya' _]].
        destruct (escape_tm hb) as [[tyb tyb' _]].
        refine (red_subst ha (fst_beta tyA tyB tya tyb) _).
        refine (red_conv _ (ty_conv_sym cA)).
        exact (fst_beta tyA' tyB' (tm_ty_conv tya' cA) (tm_ty_conv tyb' cB)).
      Qed.

      (** The second projections are reducibly equal. *)
      Lemma pair_snd_prop :
        RedTmEq l Γ (Snd (Pair A B a b)) (Snd (Pair A' B' a' b'))
          B[(Fst (Pair A B a b))..] B[(Fst (Pair A B a b))..].
      Proof.
        destruct (sig_wf hΣ) as [[tyB tyB']].
        destruct (escape_ty (sig_dom hΣ)) as [[tyA tyA' cA]].
        destruct (escape_ty (sig_cod hΣ ha)) as [[_ _ cB]].
        destruct (escape_ty (sig_cod hΣ pair_fst_prop)) as [[_ _ cBf]].
        destruct (escape_tm ha) as [[tya tya' _]].
        destruct (escape_tm hb) as [[tyb tyb' _]].
        assert (hfa : RedTmEq l Γ (Fst (Pair A B a b)) a A A)
          by exact (red_subst (tm_refl_l ha) (fst_beta tyA tyB tya tyb) (red_refl tya)).
        refine (red_subst (tm_conv (sig_cod (ty_refl_l hΣ) hfa) hb) (snd_beta tyA tyB tya tyb) _).
        refine (red_conv _ (ty_conv_sym cBf)).
        exact (snd_beta tyA' tyB' (tm_ty_conv tya' cA) (tm_ty_conv tyb' cB)).
      Qed.
    End Pair.
  End Proj.

End IntroSigmaPairProp.
