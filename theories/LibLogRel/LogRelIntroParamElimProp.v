(** Application of reducible functions and projections of reducible
    pairs in the Prop-valued logical relations of D3 and D5, generic
    over the terms and over the relation: reducibly equal functions
    applied to reducibly equal arguments give reducibly equal results,
    and the projections of reducibly equal pairs are reducibly equal.
    The relation's inversion at Π and Σ types, its symmetry,
    transitivity, escape, irrelevance, conversion and closure under
    typed reduction, and the typed reductions of the eliminations, are
    hypotheses, which each system proves of its own relation and
    typing; the conversion of typed reductions is the instance of the
    class RedTermBaseProperties.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Introductions/Application.v and Sigma.v at
    commit 9ca549d: appcongTerm, fstRed and sndRed, here over the
    Prop-valued relation. Moved here from D3's
    LogicalRelation/Introductions/Pi.v and Sigma.v and their copies in
    MLTTTarget, with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments GenericProperties
  ConvTypeBaseProperties RedTermBaseProperties LogRelPreludeProp LogRelPiProp LogRelSigProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  WellWeakening WellWeakeningLemmas WeakeningSubstLemmas.
Import UnscopedNotations.

Section IntroParamElimProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term} {red : term -> term -> Set}
    {Prod Lam App Sig : term -> term -> term} {Pair : term -> term -> term -> term -> term}
    {Fst Snd : term -> term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}.

  Local Notation PiRedTmEq := (PiRedTmEq (Lam := Lam) (App := App)).
  Local Notation SigRedTmEq := (SigRedTmEq (Pair := Pair) (Fst := Fst) (Snd := Snd)).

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

  Hypothesis escape_tm : forall {l Γ t u A},
    RedTmEq l Γ t u A -> inhabited (TermConvWf Γ A t u).
  Hypothesis tm_irrel : forall {l l' Γ t u A B R},
    RedTmEq l Γ t u A -> LogRel l' Γ A B R -> R t u.
  Hypothesis tm_sym : forall {l Γ A R t u}, LogRel l Γ A A R -> R t u -> R u t.
  Hypothesis tm_conv : forall {l l' Γ t u A B},
    RedTyEq l Γ A B -> RedTmEq l' Γ t u B -> RedTmEq l Γ t u A.
  Hypothesis redSubstTm : forall {l Γ A B R t u v},
    LogRel l Γ A B R -> R u v -> [Γ |- t ⤳* u : A] -> R t v.
  Hypothesis redSubstTmEq : forall {l Γ A B R tl tr ul ur},
    LogRel l Γ A B R -> R ul ur -> [Γ |- tl ⤳* ul : A] -> [Γ |- tr ⤳* ur : B] -> R tl tr.

  (** The relation's inversion at Π and Σ types, and that a type of
      their form reduces only to itself. *)
  Hypothesis prod_inv : forall {l Γ F G B R}, LogRel l Γ (Prod F G) B R ->
    exists (P : ParamRedTy Prod Γ (Prod F G) B) (RA : DomRel Γ) (RB : CodRel Γ),
      domL P = F /\ codL P = G /\
      (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> LogRel l Δ F⟨ρ⟩ (domR P)⟨ρ⟩ (RA Δ ρ)) /\
      (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
        LogRel l Δ G[a .: (ρ >> ids)] (codR P)[b .: (ρ >> ids)] (RB Δ ρ a b)) /\
      RelEquiv R (PiRedTmEq P RA RB).
  Hypothesis sig_inv : forall {l Γ F G B R}, LogRel l Γ (Sig F G) B R ->
    exists (P : ParamRedTy Sig Γ (Sig F G) B) (RA : DomRel Γ) (RB : CodRel Γ),
      domL P = F /\ codL P = G /\
      (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> LogRel l Δ F⟨ρ⟩ (domR P)⟨ρ⟩ (RA Δ ρ)) /\
      (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
        LogRel l Δ G[a .: (ρ >> ids)] (codR P)[b .: (ρ >> ids)] (RB Δ ρ a b)) /\
      RelEquiv R (SigRedTmEq P RA RB).
  Hypothesis prod_red_inj : forall {Γ F G F' G'},
    [Γ |- Prod F G :⤳*: Prod F' G'] -> F = F' /\ G = G'.
  Hypothesis sig_red_inj : forall {Γ F G F' G'},
    [Γ |- Sig F G :⤳*: Sig F' G'] -> F = F' /\ G = G'.

  (** The typed reductions under the eliminations. *)
  Hypothesis redtm_app : forall {Γ A B f f' t},
    [Γ |- f ⤳* f' : Prod A B] -> [Γ |- t : A] -> [Γ |- App f t ⤳* App f' t : B[t..]].
  Hypothesis redtm_fst : forall {Γ A B p p'},
    [Γ |- p ⤳* p' : Sig A B] -> [Γ |- Fst p ⤳* Fst p' : A].
  Hypothesis redtm_snd : forall {Γ A B p p'},
    [Γ |- p ⤳* p' : Sig A B] -> [Γ |- Snd p ⤳* Snd p' : B[(Fst p)..]].

  (** ** Application *)

  Theorem RedTmEq_app_prop {l Γ F G t t' u u'} :
    RedTmEq l Γ t t' (Prod F G) -> RedTmEq l Γ u u' F ->
    RedTmEq l Γ (App t u) (App t' u') G[u..].
  Proof.
    intros [R [h htt']] huu'.
    destruct (prod_inv h) as [P [RA [RB [eD [eC [hdom [hcod hE]]]]]]].
    destruct (prod_red_inj (redR _ _ _ _ P)) as [eDR eCR].
    apply hE in htt'; destruct htt' as [nfL nfR redt redt' _ _ _ eqApp].
    destruct (escape_tm huu') as [[tyu tyu' _]].
    pose proof (wfc_ty tyu) as wfΓ.
    pose proof (hdom Γ wk_id wfΓ) as hF.
    rewrite <- eDR, !wk_id_ren_on in hF.
    pose proof (tm_irrel huu' hF) as hu.
    pose proof (hcod Γ u u' wk_id wfΓ hu) as hc.
    pose proof (eqApp Γ u u' wk_id wfΓ hu) as happ.
    rewrite <- eCR, !subst_scons_wk_id in hc.
    rewrite !wk_id_ren_on in happ.
    pose proof (proj1 (LogRel_trans hc (LogRel_sym hc))) as hc'.
    destruct (escape hc) as [[_ _ cG]].
    unfold outTy in redt, redt'; rewrite eD, eC in redt, redt'.
    exists (RB Γ wk_id u u'); split; [exact hc'|].
    eapply (redSubstTmEq hc' happ).
    - eapply redtm_app; [exact (tmr_wf_red redt)|exact tyu].
    - eapply redtm_conv; [eapply redtm_app; [exact (tmr_wf_red redt')|exact tyu']|].
      symmetry; exact cG.
  Qed.

  (** ** Projections *)

  (** The parts of a derivation at a Σ type relating it to itself, at
      the identity weakening, with the projections of reducibly equal
      pairs. *)
  Lemma sig_parts_prop {l Γ F G p p'} :
    RedTmEq l Γ p p' (Sig F G) ->
    exists (RA : term -> term -> Prop) (RB : term -> term -> term -> term -> Prop)
      (nfL nfR : term),
      LogRel l Γ F F RA /\
      (forall a b, RA a b -> LogRel l Γ G[a..] G[b..] (RB a b)) /\
      inhabited ([Γ |- p :⤳*: nfL : Sig F G]) /\
      inhabited ([Γ |- p' :⤳*: nfR : Sig F G]) /\
      RA (Fst nfL) (Fst nfR) /\ RB (Fst nfL) (Fst nfR) (Snd nfL) (Snd nfR).
  Proof.
    intros [R [h hpp']].
    destruct (sig_inv h) as [P [RA [RB [eD [eC [hdom [hcod hE]]]]]]].
    destruct (sig_red_inj (redR _ _ _ _ P)) as [eDR eCR].
    apply hE in hpp'; destruct hpp' as [nfL nfR redt redt' _ _ _ eqFst eqSnd].
    pose proof (wfc_redtm (tmr_wf_red redt)) as wfΓ.
    exists (RA Γ wk_id), (RB Γ wk_id), nfL, nfR.
    pose proof (hdom Γ wk_id wfΓ) as hF.
    rewrite <- eDR, !wk_id_ren_on in hF.
    unfold outTy in redt, redt'; rewrite eD, eC in redt, redt'.
    pose proof (eqFst Γ wk_id wfΓ) as hfst; pose proof (eqSnd Γ wk_id wfΓ) as hsnd.
    rewrite !wk_id_ren_on in hfst, hsnd.
    split; [exact hF|]; split; [|split; [constructor; exact redt|split;
      [constructor; exact redt'|split; assumption]]].
    intros a b hab; pose proof (hcod Γ a b wk_id wfΓ hab) as hc.
    rewrite <- eCR, !subst_scons_wk_id in hc.
    exact hc.
  Qed.

  Theorem RedTmEq_fst_prop {l Γ F G p p'} :
    RedTmEq l Γ p p' (Sig F G) -> RedTmEq l Γ (Fst p) (Fst p') F.
  Proof.
    intros hp; destruct (sig_parts_prop hp)
      as [RA [RB [nfL [nfR [hF [_ [[redt] [[redt'] [hfst _]]]]]]]]].
    exists RA; split; [exact hF|].
    exact (redSubstTmEq hF hfst (redtm_fst (tmr_wf_red redt))
      (redtm_fst (tmr_wf_red redt'))).
  Qed.

  Theorem RedTmEq_snd_prop {l Γ F G p p'} :
    RedTmEq l Γ p p' (Sig F G) -> RedTmEq l Γ (Snd p) (Snd p') G[(Fst p)..].
  Proof.
    intros hp; destruct (sig_parts_prop hp)
      as [RA [RB [nfL [nfR [hF [hG [[redt] [[redt'] [hfst hsnd]]]]]]]]].
    pose proof (redtm_fst (tmr_wf_red redt)) as rf.
    pose proof (redtm_fst (tmr_wf_red redt')) as rf'.
    (* The first projections of [p], [p'] and the normal form of [p]
       are related. *)
    pose proof (redSubstTm hF
      (proj2 (LogRel_trans hF hF) _ _ _ hfst (tm_sym hF hfst)) rf) as h1.
    pose proof (redSubstTmEq hF hfst rf rf') as h2.
    pose proof (hG _ _ hfst) as hc.
    assert (hnf : RedTmEq l Γ (Snd nfL) (Snd nfR) G[(Fst nfL)..]).
    { eexists; split; [exact (proj1 (LogRel_trans hc (LogRel_sym hc)))|].
      exact hsnd. }
    destruct (escape (hG _ _ h2)) as [[_ _ c2]].
    destruct (tm_conv (ex_intro _ _ (hG _ _ h1)) hnf) as [R [hR hR']].
    exists R; split; [exact hR|].
    eapply (redSubstTmEq hR hR').
    - exact (redtm_snd (tmr_wf_red redt)).
    - eapply redtm_conv; [exact (redtm_snd (tmr_wf_red redt'))|].
      symmetry; exact c2.
  Qed.

End IntroParamElimProp.
