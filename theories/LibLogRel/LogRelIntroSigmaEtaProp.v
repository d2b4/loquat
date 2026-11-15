(** Extensionality of pairs in the Prop-valued logical relations of D3
    and D5, generic over the terms and over the relation: the
    projections of terms reducibly equal to related ones are related,
    and the η-expansion of a reducible pair is reducibly equal to it,
    given the extensionality of pairs, which each system proves by
    unfolding its own relation. The relation's escape, symmetry,
    transitivity, conversion and closure under typed reduction, its Σ
    types' parts, projections and pairs, the well-formedness of their
    codomains and the typed β-reductions of the projections are
    hypotheses, which each system proves of its own relation and typing.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Sigma.v at commit 9ca549d
    (sigEtaRed), and theories/Validity/Introductions/Sigma.v
    (sigEtaValid), here over the Prop-valued relation. Moved here from
    D3's LogicalRelation/Introductions/SigmaEta.v and its copy in
    MLTTTarget, with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils TermFormers JudgmentNotations GenericJudgments.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
Import UnscopedNotations.

Section IntroSigmaEtaProp.
  (** Every lemma takes every section variable, so that each system
      instantiates it with the same arguments. *)
  Local Set Default Proof Using "All".

  Context {term : Set}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term} `{Snd : HasSnd term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  Hypothesis tm_sym : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ u t A A.
  Hypothesis tm_trans : forall {l Γ t u v A},
    RedTmEq l Γ t u A A -> RedTmEq l Γ u v A A -> RedTmEq l Γ t v A A.
  Hypothesis tm_conv : forall {l Γ t u A B},
    RedTyEq l Γ A B -> RedTmEq l Γ t u B B -> RedTmEq l Γ t u A A.
  Hypothesis sig_cod : forall {l Γ A A' B B' u u'},
    RedTyEq l Γ (Sig A B) (Sig A' B') -> RedTmEq l Γ u u' A A ->
    RedTyEq l Γ B[u..] B'[u'..].
  Hypothesis tm_fst : forall {l Γ A B p p'},
    RedTmEq l Γ p p' (Sig A B) (Sig A B) -> RedTmEq l Γ (Fst p) (Fst p') A A.
  Hypothesis tm_snd : forall {l Γ A B p p'},
    RedTmEq l Γ p p' (Sig A B) (Sig A B) ->
    RedTmEq l Γ (Snd p) (Snd p') B[(Fst p)..] B[(Fst p)..].

  (** ** The projections of related terms *)

  (** Projections of terms reducibly equal to related ones are related. *)
  Lemma sig_ext_parts_prop {l Γ F G p q np nq} :
    RedTyEq l Γ (Sig F G) (Sig F G) ->
    RedTmEq l Γ p np (Sig F G) (Sig F G) -> RedTmEq l Γ q nq (Sig F G) (Sig F G) ->
    RedTmEq l Γ (Fst p) (Fst q) F F ->
    RedTmEq l Γ (Snd p) (Snd q) G[(Fst p)..] G[(Fst p)..] ->
    RedTmEq l Γ (Fst np) (Fst nq) F F /\
    RedTmEq l Γ (Snd np) (Snd nq) G[(Fst np)..] G[(Fst np)..].
  Proof.
    intros hΣ hp hq hf hs.
    pose proof (tm_fst hp) as hfp; pose proof (tm_fst hq) as hfq.
    split; [exact (tm_trans (tm_sym hfp) (tm_trans hf hfq))|].
    pose proof (sig_cod hΣ (tm_sym hfp)) as c1.
    pose proof (sig_cod hΣ (tm_trans (tm_sym hfp) hf)) as c2.
    refine (tm_trans (tm_conv c1 (tm_sym (tm_snd hp))) _).
    refine (tm_trans (tm_conv c1 hs) _).
    exact (tm_conv c2 (tm_snd hq)).
  Qed.

  (** ** η *)

  Section Eta.
    Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
    Hypothesis escape_tm : forall {l Γ t u A}, RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u).
    Hypothesis tm_ty : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTyEq l Γ A A.
    (** The codomains of a related Σ type are well-formed. *)
    Hypothesis sig_wf : forall {l Γ A A' B B'}, RedTyEq l Γ (Sig A B) (Sig A' B') ->
      inhabited ([A :: Γ |- B] × [A' :: Γ |- B']).
    Hypothesis sig_dom : forall {l Γ A A' B B'},
      RedTyEq l Γ (Sig A B) (Sig A' B') -> RedTyEq l Γ A A'.
    Hypothesis red_subst : forall {l Γ A tl tr ul ur},
      RedTmEq l Γ ul ur A A -> [Γ |- tl ⤳* ul : A] -> [Γ |- tr ⤳* ur : A] ->
      RedTmEq l Γ tl tr A A.
    Hypothesis fst_beta : forall {Γ A B a b},
      [Γ |- A] -> [A :: Γ |- B] -> [Γ |- a : A] -> [Γ |- b : B[a..]] ->
      [Γ |- Fst (Pair A B a b) ⤳* a : A].
    Hypothesis snd_beta : forall {Γ A B a b},
      [Γ |- A] -> [A :: Γ |- B] -> [Γ |- a : A] -> [Γ |- b : B[a..]] ->
      [Γ |- Snd (Pair A B a b) ⤳* b : B[(Fst (Pair A B a b))..]].
    Hypothesis red_refl : forall {Γ A t}, [Γ |- t : A] -> [Γ |- t ⤳* t : A].
    Hypothesis pair_intro : forall {l Γ A A' B B' a a' b b'},
      RedTyEq l Γ (Sig A B) (Sig A' B') -> RedTmEq l Γ a a' A A ->
      RedTmEq l Γ b b' B[a..] B[a..] ->
      RedTmEq l Γ (Pair A B a b) (Pair A' B' a' b') (Sig A B) (Sig A B).
    (** Extensionality of pairs, which unfolds the relation. *)
    Hypothesis sig_ext : forall {l Γ F G p q},
      RedTmEq l Γ p p (Sig F G) (Sig F G) -> RedTmEq l Γ q q (Sig F G) (Sig F G) ->
      RedTmEq l Γ (Fst p) (Fst q) F F ->
      RedTmEq l Γ (Snd p) (Snd q) G[(Fst p)..] G[(Fst p)..] ->
      RedTmEq l Γ p q (Sig F G) (Sig F G).

    (** The η-expansion of a reducible pair is reducibly equal to it. *)
    Lemma pair_eta_prop {l Γ F G p} :
      RedTmEq l Γ p p (Sig F G) (Sig F G) ->
      RedTmEq l Γ (Pair F G (Fst p) (Snd p)) p (Sig F G) (Sig F G).
    Proof.
      intros hp.
      pose proof (tm_ty hp) as hΣ.
      pose proof (tm_fst hp) as hf; pose proof (tm_snd hp) as hs.
      destruct (sig_wf hΣ) as [[tyG _]].
      destruct (escape_ty (sig_dom hΣ)) as [[tyF _ _]].
      destruct (escape_tm hf) as [[tyf _ _]].
      destruct (escape_tm hs) as [[tys _ _]].
      pose proof (red_subst hf (fst_beta tyF tyG tyf tys) (red_refl tyf)) as hfβ.
      apply (sig_ext (pair_intro hΣ hf hs) hp hfβ).
      pose proof (tm_conv (sig_cod hΣ hfβ) hs) as hs'.
      destruct (escape_tm hs') as [[tys' _ _]].
      exact (red_subst hs' (snd_beta tyF tyG tyf tys) (red_refl tys')).
    Qed.
  End Eta.

End IntroSigmaEtaProp.
