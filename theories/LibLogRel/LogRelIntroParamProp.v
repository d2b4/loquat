(** Reducible Π and Σ types in the Prop-valued logical relations of D3
    and D5, generic over the terms, over the former and its term
    relation, and over the relation: the type of a domain related in
    every weakening and of a codomain family related at every pair of
    related arguments is related, and a related type's domain and its
    codomains at related arguments are related. The relation's
    constructor and inversion at the former, its symmetry,
    transitivity, escape and irrelevance, the reflection of the last
    variable, and the typing of the former, are hypotheses, which each
    system proves of its own relation and typing; Π and Σ are two
    instances.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Introductions/Poly.v, Pi.v and Sigma.v at
    commit 9ca549d: mkParamRedTy and LRPiPoly, codSubst, here over the
    Prop-valued relation. Moved here from D3's
    LogicalRelation/Introductions/Pi.v and Sigma.v and their copies in
    MLTTTarget, with the terms, the former and the relation made
    parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments GenericProperties
  ConvTypeBaseProperties LogRelPreludeProp LogRelPiProp LogRelInstKripkeProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening WellWeakening
  WellWeakeningLemmas WeakeningSubstLemmas.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section IntroParamProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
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

  Hypothesis RedTmEq_var0 : forall {l Γ A A'},
    RedTyEq l (Γ ,, A) A' A' -> [Γ ,, A |- A⟨↑⟩ ≅ A'] -> [Γ |- A] ->
    RedTmEq l (Γ ,, A) (ids 0) (ids 0) A'.
  Hypothesis escape_tm : forall {l Γ t u A},
    RedTmEq l Γ t u A -> inhabited (TermConvWf Γ A t u).
  (** A related type relates its terms by the relation's own terms. *)
  Hypothesis ty_logrel : forall {l Γ A B},
    RedTyEq l Γ A B -> LogRel l Γ A B (fun t u => RedTmEq l Γ t u A).
  Hypothesis tm_irrel : forall {l l' Γ t u A B R},
    RedTmEq l Γ t u A -> LogRel l' Γ A B R -> R t u.

  (** The former, Π or Σ, and the term relation of its types. *)
  Variable T : term -> term -> term.
  Variable TmRel : forall {Γ A B}, ParamRedTy T Γ A B -> DomRel Γ -> CodRel Γ ->
    term -> term -> Prop.

  (** The relation's case at the former, and its inversion. *)
  Hypothesis T_intro : forall {l Γ A B R} (P : ParamRedTy T Γ A B)
    (RA : DomRel Γ) (RB : CodRel Γ),
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> LogRel l Δ (domL P)⟨ρ⟩ (domR P)⟨ρ⟩ (RA Δ ρ)) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
      LogRel l Δ (codL P)[a .: (ρ >> ids)] (codR P)[b .: (ρ >> ids)] (RB Δ ρ a b)) ->
    RelEquiv R (TmRel P RA RB) -> LogRel l Γ A B R.
  Hypothesis T_inv : forall {l Γ F G B R}, LogRel l Γ (T F G) B R ->
    exists (P : ParamRedTy T Γ (T F G) B) (RA : DomRel Γ) (RB : CodRel Γ),
      domL P = F /\ codL P = G /\
      (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> LogRel l Δ F⟨ρ⟩ (domR P)⟨ρ⟩ (RA Δ ρ)) /\
      (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
        LogRel l Δ G[a .: (ρ >> ids)] (codR P)[b .: (ρ >> ids)] (RB Δ ρ a b)) /\
      RelEquiv R (TmRel P RA RB).

  (** The former's typing, and that a type of its form reduces only to
      itself. *)
  Hypothesis T_red_inj : forall {Γ F G F' G'},
    [Γ |- T F G :⤳*: T F' G'] -> F = F' /\ G = G'.
  Hypothesis wft_T : forall {Γ F G}, [Γ |- F] -> [Γ ,, F |- G] -> [Γ |- T F G].
  Hypothesis convty_T : forall {Γ F F' G G'},
    [Γ |- F] -> [Γ |- F ≅ F'] -> [Γ ,, F |- G ≅ G'] -> [Γ |- T F G ≅ T F' G'].
  Hypothesis redtywf_refl : forall {Γ A}, [Γ |- A] -> [Γ |- A :⤳*: A].

  (** The codomain at a term and the identity weakening. *)
  Lemma subst_scons_wk_id {Γ} a (B : term) : B[a .: (wk_id (Γ := Γ)) >> ids] = B[a..].
  Proof. rewrite (eq_subst_scons (Γ := Γ) a B), wk_id_ren_on; reflexivity. Qed.

  (** ** The type *)

  Theorem RedTyEq_param_prop {l Γ F F' G G'} :
    [|- Γ] ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ ->
      RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]) ->
    RedTyEq l Γ (T F G) (T F' G').
  Proof.
    intros wfΓ hF hG.
    destruct (instKripke_prop LogRel wfΓ hF) as [RF hRF].
    destruct (escape hRF) as [[tyF tyF' cF]].
    destruct (instKripkeFam_prop LogRel (@LogRel_sym) (@LogRel_trans) (@escape)
      (@RedTmEq_var0) wfΓ hF hG) as [RG hRG].
    destruct (escape hRG) as [[tyG _ cG]].
    destruct (instKripkeFam_at_prop LogRel (@LogRel_sym) (@LogRel_trans)
      (@RedTmEq_var0) wfΓ hF hG tyF' ltac:(symmetry; exact cF)) as [RG' hRG'].
    destruct (escape hRG') as [[_ tyG' _]].
    pose (P := Build_ParamRedTy T Γ (T F G) (T F' G') F F' G G'
      (redtywf_refl (wft_T tyF tyG)) (redtywf_refl (wft_T tyF' tyG'))
      tyF tyG tyF' tyG' cF (convty_T tyF cF cG)).
    exists (TmRel P (fun Δ ρ a b => RedTmEq l Δ a b F⟨ρ⟩)
      (fun Δ ρ a b t u => RedTmEq l Δ t u G[a .: (ρ >> ids)])).
    eapply (T_intro P); [| |apply RelEquiv_refl].
    - intros Δ ρ wfΔ; exact (ty_logrel (hF Δ ρ wfΔ)).
    - intros Δ a b ρ wfΔ hab; exact (ty_logrel (hG Δ a b ρ wfΔ hab)).
  Qed.

  (** ** Domain and codomains *)

  Theorem param_dom_prop {l Γ F F' G G'} :
    RedTyEq l Γ (T F G) (T F' G') -> RedTyEq l Γ F F'.
  Proof.
    intros [R h].
    destruct (T_inv h) as [P [RA [RB [_ [_ [hdom _]]]]]].
    destruct (T_red_inj (redR _ _ _ _ P)) as [eDR eCR].
    pose proof (hdom Γ wk_id (wfc_wft (domTyL _ _ _ _ P))) as hF.
    rewrite <- eDR, !wk_id_ren_on in hF; exists (RA Γ wk_id); exact hF.
  Qed.

  Theorem param_cod_prop {l Γ F F' G G' u u'} :
    RedTyEq l Γ (T F G) (T F' G') -> RedTmEq l Γ u u' F ->
    RedTyEq l Γ G[u..] G'[u'..].
  Proof.
    intros [R h] huu'.
    destruct (T_inv h) as [P [RA [RB [_ [_ [hdom [hcod _]]]]]]].
    destruct (T_red_inj (redR _ _ _ _ P)) as [eDR eCR].
    destruct (escape_tm huu') as [[tyu _ _]].
    pose proof (wfc_ty tyu) as wfΓ.
    pose proof (hdom Γ wk_id wfΓ) as hF; rewrite !wk_id_ren_on in hF.
    pose proof (hcod Γ u u' wk_id wfΓ (tm_irrel huu' hF)) as hc.
    rewrite <- eCR, !subst_scons_wk_id in hc.
    exists (RB Γ wk_id u u'); exact hc.
  Qed.

End IntroParamProp.
