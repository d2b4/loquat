(** Function extensionality in the Prop-valued logical relations of D3
    and D5, generic over the terms and over the relation: reducible
    functions whose applications to reducibly equal arguments are
    reducibly equal, in every weakening, are reducibly equal. The
    relation's inversion at Π types, its irrelevance, symmetry,
    transitivity, escape, conversion, weakening, closure under typed
    reduction and reflection of the last variable, its rules at the
    parts of Π types, and the conversion by η, are hypotheses, which
    each system proves of its own relation and typing.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d
    (isLRFun_isWfFun, redtm_app_helper, ηeqEqTerm), here over the
    Prop-valued relation. Moved here from D3's
    LogicalRelation/Introductions/Eta.v and its copy in MLTTTarget, with
    the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  GenericProperties WellTypedForms LogRelPreludeProp LogRelPiProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  WellWeakening WellWeakeningLemmas WeakeningSubstLemmas PiLaws.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section IntroFunextProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}.

  Local Notation PiRedTmEq := (PiRedTmEq (Lam := Lam) (App := App)).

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
  Hypothesis tm_redSubst : forall {l Γ A tl tr ul ur},
    RedTmEq l Γ ul ur A A -> [Γ |- tl ⤳* ul : A] -> [Γ |- tr ⤳* ur : A] ->
    RedTmEq l Γ tl tr A A.
  Hypothesis ty_wk : forall {l Γ Δ A B} (ρ : Δ ≤ Γ), [|- Δ] ->
    RedTyEq l Γ A B -> RedTyEq l Δ A⟨ρ⟩ B⟨ρ⟩.
  Hypothesis tm_var0 : forall {l Γ A A'}, RedTyEq l (Γ ,, A) A' A' ->
    [Γ ,, A |- A⟨↑⟩ ≅ A'] -> [Γ |- A] -> RedTmEq l (Γ ,, A) (Rel 0) (Rel 0) A' A'.
  Hypothesis red_refl : forall {Γ t A}, [Γ |- t : A] -> [Γ |- t ⤳* t : A].

  (** ** Function extensionality *)

  Section Funext.
    Hypothesis prod_inv : forall {l Γ F G B R}, LogRel l Γ (Prod F G) B R ->
      exists (P : ParamRedTy Prod Γ (Prod F G) B) (RA : DomRel Γ) (RB : CodRel Γ),
        domL P = F /\ codL P = G /\
        (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> LogRel l Δ F⟨ρ⟩ (domR P)⟨ρ⟩ (RA Δ ρ)) /\
        (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
          LogRel l Δ G[a .: (ρ >> ids)] (codR P)[b .: (ρ >> ids)] (RB Δ ρ a b)) /\
        RelEquiv R (PiRedTmEq P RA RB).
    Hypothesis prod_red_inj : forall {Γ F G F' G'},
      [Γ |- Prod F G :⤳*: Prod F' G'] -> F = F' /\ G = G'.
    Hypothesis prod_dom : forall {l Γ F F' G G'},
      RedTyEq l Γ (Prod F G) (Prod F' G') -> RedTyEq l Γ F F'.
    Hypothesis cod_wk : forall {l Γ Δ F G a b} (ρ : Δ ≤ Γ), [|- Δ] ->
      RedTyEq l Γ (Prod F G) (Prod F G) -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
      RedTyEq l Δ G[a .: (ρ >> ids)] G[b .: (ρ >> ids)].
    Hypothesis red_app_wk : forall {Γ Δ F G f nf a} (ρ : Δ ≤ Γ), [|- Δ] ->
      [Γ |- f ⤳* nf : Prod F G] -> [Δ |- a : F⟨ρ⟩] ->
      [Δ |- App f⟨ρ⟩ a ⤳* App nf⟨ρ⟩ a : G[a .: (ρ >> ids)]].
    Hypothesis conv_eta : forall {Γ f g A B},
      [Γ |- A] -> [Γ ,, A |- B] ->
      [Γ |- f : Prod A B] -> isWfFun Γ A B f ->
      [Γ |- g : Prod A B] -> isWfFun Γ A B g ->
      [Γ ,, A |- App f⟨↑⟩ (Rel 0) ≅ App g⟨↑⟩ (Rel 0) : B] ->
      [Γ |- f ≅ g : Prod A B].

    Theorem RedTmEq_funext_prop {l Γ F G f g} :
      RedTmEq l Γ f f (Prod F G) (Prod F G) -> RedTmEq l Γ g g (Prod F G) (Prod F G) ->
      (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
        RedTmEq l Δ (App f⟨ρ⟩ a) (App g⟨ρ⟩ b) G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]) ->
      RedTmEq l Γ f g (Prod F G) (Prod F G).
    Proof.
      intros hf hg hfg.
      pose proof hf as [R [h hRf]].
      assert (hΠ : RedTyEq l Γ (Prod F G) (Prod F G)) by (exists R; exact h).
      assert (hRg : R g g) by (destruct hg as [R' [h' hg']]; exact (proj1 (irrel h' h _ _) hg')).
      exists R; split; [exact h|].
      destruct (prod_inv h) as [ΠA [RA [RB [eD [eC [hdom [hcod hE]]]]]]].
      destruct (prod_red_inj (redR _ _ _ _ ΠA)) as [eDR eCR].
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
      apply hE in hRf, hRg.
      destruct hRf as [nf nf' redf redf' funf funf' _ eqAppf].
      destruct hRg as [ng' ng redg' redg fung' fung _ eqAppg].
      unfold outTy in redf, redf', redg, redg'; rewrite eD, eC in redf, redf', redg, redg'.
      (* The applications of the normal forms. *)
      assert (happ : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
        RedTmEq l Δ (App nf⟨ρ⟩ a) (App ng⟨ρ⟩ b) G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]).
      { intros Δ a b ρ wfΔ hab.
        pose proof (tm_refl_l hab) as haa.
        pose proof (tm_refl_l (tm_sym hab)) as hbb.
        pose proof (hRA' _ _ _ _ wfΔ haa) as raa; pose proof (hRA' _ _ _ _ wfΔ hbb) as rbb.
        pose proof (hRB' _ _ _ _ _ _ wfΔ raa (eqAppf Δ a a ρ wfΔ raa)) as A1.
        pose proof (hRB' _ _ _ _ _ _ wfΔ rbb (eqAppg Δ b b ρ wfΔ rbb)) as B1.
        destruct (escape_tm haa) as [[tya _ _]].
        destruct (escape_tm hbb) as [[tyb _ _]].
        destruct (escape_tm A1) as [[_ tyA1 _]].
        destruct (escape_tm B1) as [[_ tyB1 _]].
        pose proof (tm_redSubst A1 (red_app_wk ρ wfΔ (tmr_wf_red redf) tya)
          (red_refl tyA1)) as A2.
        pose proof (tm_redSubst B1 (red_app_wk ρ wfΔ (tmr_wf_red redg') tyb)
          (red_refl tyB1)) as B2.
        refine (tm_trans (tm_trans A1 (tm_sym A2)) (tm_trans (hfg _ _ _ ρ wfΔ hab) _)).
        exact (tm_conv (cod_wk ρ wfΔ hΠ hab) B2). }
      (* At the last variable, for the conversion by η. *)
      pose proof (prod_dom hΠ) as hF.
      destruct (escape_ty hF) as [[tyF _ _]].
      assert (wfΓF : [|- Γ ,, F]) by (apply wfc_cons; [eapply wfc_wft|]; exact tyF).
      pose proof (ty_wk (@wk1 _ _ _ Γ F) wfΓF hF) as hF1.
      destruct (escape_ty hF1) as [[_ _ c1]].
      assert (c : [Γ ,, F |- F⟨↑⟩ ≅ F⟨@wk1 _ _ _ Γ F⟩]) by (rewrite wk1_ren_on in *; exact c1).
      pose proof (tm_var0 hF1 c tyF) as hv.
      pose proof (happ _ _ _ (@wk1 _ _ _ Γ F) wfΓF hv) as hη.
      destruct (escape_tm hη) as [[_ _ cη]].
      destruct (escape_ty (cod_wk (@wk1 _ _ _ Γ F) wfΓF hΠ hv)) as [[tyG _ _]].
      rewrite Rel_ids, var0_wk1_id in tyG.
      rewrite Rel_ids, var0_wk1_id, <- Rel_ids in cη.
      rewrite 2!wk1_ren_on in cη.
      (* Reducible functions are well-typed ones. *)
      assert (hwf : forall k, isLRFunProp (Lam := Lam) ΠA RA RB k -> inhabited (isWfFun Γ F G k)).
      { intros k [A' t tyA' cA' hbody|k' hk].
        - pose proof (hRA' _ _ _ _ wfΓF hv) as rv.
          pose proof (hRB' _ _ _ _ _ _ wfΓF rv (hbody _ _ _ (@wk1 _ _ _ Γ F) wfΓF rv)) as hb.
          rewrite Rel_ids, 2!var0_wk1_id in hb.
          destruct (escape_tm hb) as [[tyt _ _]].
          rewrite eD in cA'; constructor; exact (LamWfFun _ _ _ _ _ tyA' cA' tyt).
        - unfold outTy in hk; rewrite eD, eC in hk.
          constructor; exact (NeWfFun _ _ _ _ hk). }
      destruct (hwf _ funf) as [wff]; destruct (hwf _ fung) as [wfg].
      apply hE; exists nf ng.
      all: try (unfold outTy; rewrite eD, eC).
      - exact redf.
      - exact redg.
      - exact funf.
      - exact fung.
      - exact (conv_eta tyF tyG (tmr_wf_r redf) wff (tmr_wf_r redg) wfg cη).
      - intros Δ a b ρ wfΔ hab; apply (hRB _ _ _ _ _ _ wfΔ hab).
        exact (happ _ _ _ ρ wfΔ (hRA _ _ _ _ wfΔ hab)).
    Qed.
  End Funext.

End IntroFunextProp.
