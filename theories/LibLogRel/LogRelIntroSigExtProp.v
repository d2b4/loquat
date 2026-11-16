(** Extensionality of pairs in the Prop-valued logical relations of D3
    and D5, generic over the terms and over the relation: reducible
    terms of a Σ type whose projections are reducibly equal are
    reducibly equal. The relation's inversion at Σ types, its
    irrelevance, symmetry, transitivity, escape, conversion and
    weakening, its rules at the parts and projections of Σ types, and
    the conversion by η, are hypotheses, which each system proves of its
    own relation and typing.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Sigma.v at commit 9ca549d
    (sigEtaRed), with the projections given at the identity weakening
    and transported to every weakening through the normal forms, here
    over the Prop-valued relation. Moved here from D3's
    LogicalRelation/Introductions/SigmaEta.v and its copy in MLTTTarget,
    with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  GenericProperties WellTypedForms LogRelPreludeProp LogRelPiProp LogRelSigProp
  LogRelIntroSigmaEtaProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  WellWeakening WellWeakeningLemmas WeakeningSubstLemmas SigIdLaws.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section IntroSigExtProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {whnf : term -> Type}
    `{Rel : HasRel term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term} `{Snd : HasSnd term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}.

  Local Notation SigRedTmEq := (SigRedTmEq (Pair := Pair) (Fst := Fst) (Snd := Snd)).

  (** The relation, at a level, between two types in a context, with
      its term relation. *)
  Variable LogRel : nat -> list term -> term -> term -> (term -> term -> Prop) -> Prop.

  (** Reducibly convertible types and reducibly equal terms, as the
      systems define them. *)
  Local Definition RedTyEq l Γ A B : Prop := exists R, LogRel l Γ A B R.
  Local Definition RedTmEq l Γ t u A B : Prop := exists R, LogRel l Γ A B R /\ R t u.

  Hypothesis irrel : forall {l l' Γ A B B' R R'},
    LogRel l Γ A B R -> LogRel l' Γ A B' R' -> RelEquiv R R'.
  Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
  Hypothesis escape_tm : forall {l Γ t u A},
    RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u).
  Hypothesis tm_refl_l : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ t t A A.
  Hypothesis tm_sym : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ u t A A.
  Hypothesis tm_trans : forall {l Γ t u v A},
    RedTmEq l Γ t u A A -> RedTmEq l Γ u v A A -> RedTmEq l Γ t v A A.
  Hypothesis tm_conv : forall {l Γ t u A B},
    RedTyEq l Γ A B -> RedTmEq l Γ t u B B -> RedTmEq l Γ t u A A.
  Hypothesis ty_wk : forall {l Γ Δ A B} (ρ : Δ ≤ Γ), [|- Δ] ->
    RedTyEq l Γ A B -> RedTyEq l Δ A⟨ρ⟩ B⟨ρ⟩.
  Hypothesis tm_wk : forall {l Γ Δ t u A} (ρ : Δ ≤ Γ), [|- Δ] ->
    RedTmEq l Γ t u A A -> RedTmEq l Δ t⟨ρ⟩ u⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.

  (** The codomain at a term and the identity weakening. *)
  Local Lemma subst_wk_id {Γ} a (B : term) : B[a .: (wk_id (Γ := Γ)) >> ids] = B[a..].
  Proof. rewrite (eq_subst_scons (Γ := Γ) a B), wk_id_ren_on; reflexivity. Qed.

  (** ** Extensionality of pairs *)

  Section SigExt.
    Context `{Id : HasId term} `{Refl : HasRefl term} `{IdElim : HasIdElim term}
      {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
      (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}.
    Hypothesis sig_inv : forall {l Γ F G B R}, LogRel l Γ (Sig F G) B R ->
      exists (P : ParamRedTy Sig Γ (Sig F G) B) (RA : DomRel Γ) (RB : CodRel Γ),
        domL P = F /\ codL P = G /\
        (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> LogRel l Δ F⟨ρ⟩ (domR P)⟨ρ⟩ (RA Δ ρ)) /\
        (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
          LogRel l Δ G[a .: (ρ >> ids)] (codR P)[b .: (ρ >> ids)] (RB Δ ρ a b)) /\
        RelEquiv R (SigRedTmEq P RA RB).
    Hypothesis sig_red_inj : forall {Γ F G F' G'},
      [Γ |- Sig F G :⤳*: Sig F' G'] -> F = F' /\ G = G'.
    Hypothesis sig_dom : forall {l Γ F F' G G'},
      RedTyEq l Γ (Sig F G) (Sig F' G') -> RedTyEq l Γ F F'.
    Hypothesis sig_cod : forall {l Γ F F' G G' u u'},
      RedTyEq l Γ (Sig F G) (Sig F' G') -> RedTmEq l Γ u u' F F ->
      RedTyEq l Γ G[u..] G'[u'..].
    Hypothesis sig_wf : forall {l Γ A A' B B'},
      RedTyEq l Γ (Sig A B) (Sig A' B') -> inhabited ([Γ ,, A |- B]).
    Hypothesis tm_fst : forall {l Γ F G p p'},
      RedTmEq l Γ p p' (Sig F G) (Sig F G) -> RedTmEq l Γ (Fst p) (Fst p') F F.
    Hypothesis tm_snd : forall {l Γ F G p p'},
      RedTmEq l Γ p p' (Sig F G) (Sig F G) ->
      RedTmEq l Γ (Snd p) (Snd p') G[(Fst p)..] G[(Fst p)..].
    Hypothesis pair_whnf : forall {Γ A B} {ΣA : ParamRedTy Sig Γ A B} {RA RB p},
      isLRPairProp (Pair := Pair) ΣA RA RB p -> inhabited (whnf p).
    Hypothesis red_det : forall {Γ t u u' A A'}, whnf u -> whnf u' ->
      [Γ |- t :⤳*: u : A] -> [Γ |- t :⤳*: u' : A'] -> u = u'.
    Hypothesis red_wf_refl : forall {Γ t A}, [Γ |- t : A] -> [Γ |- t :⤳*: t : A].
    Hypothesis conv_eta_sig : forall {Γ p p' A B},
      [Γ |- A] -> [Γ ,, A |- B] ->
      [Γ |- p : Sig A B] -> isWfPair Γ A B p ->
      [Γ |- p' : Sig A B] -> isWfPair Γ A B p' ->
      [Γ |- Fst p ≅ Fst p' : A] -> [Γ |- Snd p ≅ Snd p' : B[(Fst p)..]] ->
      [Γ |- p ≅ p' : Sig A B].

    (** Projections of terms reducibly equal to related ones are
        related. *)
    Local Lemma sig_ext_parts {l Γ F G p q np nq} :
      RedTyEq l Γ (Sig F G) (Sig F G) ->
      RedTmEq l Γ p np (Sig F G) (Sig F G) -> RedTmEq l Γ q nq (Sig F G) (Sig F G) ->
      RedTmEq l Γ (Fst p) (Fst q) F F ->
      RedTmEq l Γ (Snd p) (Snd q) G[(Fst p)..] G[(Fst p)..] ->
      RedTmEq l Γ (Fst np) (Fst nq) F F /\
      RedTmEq l Γ (Snd np) (Snd nq) G[(Fst np)..] G[(Fst np)..].
    Proof.
      exact (sig_ext_parts_prop RedTyEq RedTmEq (@tm_sym) (@tm_trans) (@tm_conv)
        (@sig_cod) (@tm_fst) (@tm_snd)).
    Qed.

    Theorem RedTmEq_sig_ext_prop {l Γ F G p q} :
      RedTmEq l Γ p p (Sig F G) (Sig F G) -> RedTmEq l Γ q q (Sig F G) (Sig F G) ->
      RedTmEq l Γ (Fst p) (Fst q) F F ->
      RedTmEq l Γ (Snd p) (Snd q) G[(Fst p)..] G[(Fst p)..] ->
      RedTmEq l Γ p q (Sig F G) (Sig F G).
    Proof.
      intros hp hq hfst hsnd.
      pose proof hp as [R [h hRp]].
      assert (hΣ : RedTyEq l Γ (Sig F G) (Sig F G)) by (exists R; exact h).
      assert (hRq : R q q) by (destruct hq as [R' [h' hq']]; exact (proj1 (irrel h' h _ _) hq')).
      destruct (sig_inv h) as [ΣA [RA [RB [eD [eC [hdom [hcod hE]]]]]]].
      destruct (sig_red_inj (redR _ _ _ _ ΣA)) as [eDR eCR].
      (* The relations of the parts are reducible equality. *)
      assert (hRA : forall Δ (ρ : Δ ≤ Γ) a b, [|- Δ] -> RA Δ ρ a b ->
        RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩).
      { intros Δ ρ a b wfΔ hab; pose proof (hdom Δ ρ wfΔ) as hd.
        rewrite <- eDR in hd; exists (RA Δ ρ); exact (conj hd hab). }
      assert (hRA' : forall Δ (ρ : Δ ≤ Γ) a b, [|- Δ] ->
        RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ -> RA Δ ρ a b).
      { intros Δ ρ a b wfΔ [R' [h' hab]]; pose proof (hdom Δ ρ wfΔ) as hd.
        rewrite <- eDR in hd; exact (proj1 (irrel h' hd _ _) hab). }
      assert (hRB : forall Δ (ρ : Δ ≤ Γ) a b x y (wfΔ : [|- Δ]) (hab : RA Δ ρ a b),
        RedTmEq l Δ x y G[a .: (ρ >> ids)] G[a .: (ρ >> ids)] -> RB Δ ρ a b x y).
      { intros Δ ρ a b x y wfΔ hab [R' [h' hxy]]; pose proof (hcod Δ a b ρ wfΔ hab) as hc.
        rewrite <- eCR in hc; exact (proj1 (irrel h' hc _ _) hxy). }
      assert (hRB' : forall Δ (ρ : Δ ≤ Γ) a b x y (wfΔ : [|- Δ]) (hab : RA Δ ρ a b),
        RB Δ ρ a b x y -> RedTmEq l Δ x y G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]).
      { intros Δ ρ a b x y wfΔ hab hxy.
        pose proof (hRA' _ _ _ _ wfΔ (tm_refl_l (hRA _ _ _ _ wfΔ hab))) as haa.
        pose proof (hcod Δ a b ρ wfΔ hab) as hc; pose proof (hcod Δ a a ρ wfΔ haa) as hc'.
        rewrite <- eCR in hc, hc'.
        exists (RB Δ ρ a a); split; [exact hc'|].
        apply (irrel hc hc'); exact hxy. }
      (* A reducible term of the Σ type is reducibly equal to its normal
         form. *)
      assert (hnf : forall t, R t t -> exists nt,
        inhabited ([Γ |- t :⤳*: nt : Sig F G]) /\ isLRPairProp (Pair := Pair) ΣA RA RB nt /\
        RedTmEq l Γ t nt (Sig F G) (Sig F G)).
      { intros t ht; pose proof ht as ht'; apply hE in ht'.
        destruct ht' as [nt nt' redt redt' pairt pairt' eqt fstt sndt].
        assert (e : nt = nt').
        { destruct (pair_whnf pairt) as [w]; destruct (pair_whnf pairt') as [w'].
          eapply red_det; eassumption. }
        subst nt'; exists nt; split; [|split; [exact pairt|]].
        - unfold outTy in redt; rewrite eD, eC in redt; constructor; exact redt.
        - exists R; split; [exact h|]; apply hE; exists nt nt.
          + exact redt.
          + exact (red_wf_refl (tmr_wf_r redt)).
          + exact pairt.
          + exact pairt.
          + exact eqt.
          + exact fstt.
          + exact sndt. }
      destruct (hnf p hRp) as [np [[redp] [pairp hpnp]]].
      destruct (hnf q hRq) as [nq [[redq] [pairq hqnq]]].
      (* The projections of the normal forms, in every weakening. *)
      assert (hparts : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
        RedTmEq l Δ (Fst np⟨ρ⟩) (Fst nq⟨ρ⟩) F⟨ρ⟩ F⟨ρ⟩ /\
        RedTmEq l Δ (Snd np⟨ρ⟩) (Snd nq⟨ρ⟩) G[Fst np⟨ρ⟩ .: (ρ >> ids)]
          G[Fst np⟨ρ⟩ .: (ρ >> ids)]).
      { intros Δ ρ wfΔ.
        pose proof (tm_wk ρ wfΔ hpnp) as hp1.
        pose proof (tm_wk ρ wfΔ hqnq) as hq1.
        pose proof (tm_wk ρ wfΔ hfst) as hf1.
        pose proof (tm_wk ρ wfΔ hsnd) as hs1.
        pose proof (ty_wk ρ wfΔ hΣ) as hΣ1.
        rewrite <- wk_sig in hp1, hq1, hΣ1.
        rewrite <- !wk_fst in hf1.
        rewrite <- !wk_snd, (subst_ren_wk_up (A := F)), <- wk_fst in hs1.
        rewrite (subst1_ren_wk_up (A := F)).
        exact (sig_ext_parts hΣ1 hp1 hq1 hf1 hs1). }
      (* Reducible pairs are well-typed ones. *)
      destruct (escape_ty (sig_dom hΣ)) as [[tyF _ _]].
      destruct (sig_wf hΣ) as [tyG].
      pose proof (wfc_wft tyF) as wfΓ.
      assert (hwf : forall k, isLRPairProp (Pair := Pair) ΣA RA RB k ->
        inhabited (isWfPair Γ F G k)).
      { intros k [A' B' a b tyA' cA' tyB' cB' ha hb|k' hk].
        - pose proof (ha Γ wk_id wfΓ) as ra.
          pose proof (hRA _ _ _ _ wfΓ ra) as ha0.
          pose proof (hRB' _ _ _ _ _ _ wfΓ ra (hb Γ wk_id wfΓ)) as hb0.
          rewrite !wk_id_ren_on in ha0, hb0.
          rewrite subst_wk_id in hb0.
          destruct (escape_tm ha0) as [[tya _ _]].
          destruct (escape_tm hb0) as [[tyb _ _]].
          destruct (escape_ty (sig_cod hΣ ha0)) as [[tyGa _ _]].
          rewrite eD in cA'; rewrite eC in cB'.
          constructor; apply PairWfPair; assumption.
        - unfold outTy in hk; rewrite eD, eC in hk.
          constructor; apply NeWfPair; exact hk. }
      destruct (hwf _ pairp) as [wfp]; destruct (hwf _ pairq) as [wfq].
      destruct (sig_ext_parts hΣ hpnp hqnq hfst hsnd) as [hf0 hs0].
      destruct (escape_tm hf0) as [[_ _ cf]].
      destruct (escape_tm hs0) as [[_ _ cs]].
      exists R; split; [exact h|]; apply hE; exists np nq.
      all: try (unfold outTy; rewrite eD, eC).
      - exact redp.
      - exact redq.
      - exact pairp.
      - exact pairq.
      - exact (conv_eta_sig tyF tyG (tmr_wf_r redp) wfp (tmr_wf_r redq) wfq cf cs).
      - intros Δ ρ wfΔ; exact (hRA' _ _ _ _ wfΔ (proj1 (hparts Δ ρ wfΔ))).
      - intros Δ ρ wfΔ.
        apply (hRB _ _ _ _ _ _ wfΔ (hRA' _ _ _ _ wfΔ (proj1 (hparts Δ ρ wfΔ)))).
        exact (proj2 (hparts Δ ρ wfΔ)).
    Qed.
  End SigExt.

End IntroSigExtProp.
