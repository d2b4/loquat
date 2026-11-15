(** η for functions in the Prop-valued logical relations of D3 and D5,
    generic over the terms and over the relation: application under a
    weakening, of reducibly equal functions and of a typed reduction,
    and the η-expansion of a reducible function reducibly equal to it.
    The relation's escape, weakening, application, abstraction,
    function extensionality and closure under typed reduction, its Π
    types' domains, the well-typedness of a related abstraction's body
    and β-reduction under a weakening are hypotheses, which each system
    proves of its own relation and typing.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d
    (redtm_app_helper, ηeqEqTerm, etaValid), here over the
    Prop-valued relation. Moved here from D3's
    LogicalRelation/Introductions/Eta.v and its copy in MLTTTarget,
    with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  GenericProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws
  RawWeakening WellWeakening WeakeningSubstLemmas.
Import UnscopedNotations.

Section IntroEtaProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** ** Application under a weakening *)

  Section App.
    Hypothesis tm_wk : forall {l Γ Δ t u A} (ρ : Δ ≤ Γ), [|- Δ] ->
      RedTmEq l Γ t u A A -> RedTmEq l Δ t⟨ρ⟩ u⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.
    Hypothesis tm_app : forall {l Γ F G f f' a b},
      RedTmEq l Γ f f' (Prod F G) (Prod F G) -> RedTmEq l Γ a b F F ->
      RedTmEq l Γ (App f a) (App f' b) G[a..] G[a..].

    Lemma RedTmEq_app_wk_prop {l Γ Δ F G f f' a b} (ρ : Δ ≤ Γ) :
      [|- Δ] -> RedTmEq l Γ f f' (Prod F G) (Prod F G) -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
      RedTmEq l Δ (App f⟨ρ⟩ a) (App f'⟨ρ⟩ b) G[a .: (ρ >> ids)] G[a .: (ρ >> ids)].
    Proof.
      intros wfΔ hf hab; pose proof (tm_wk ρ wfΔ hf) as hfρ.
      rewrite <- (wk_prod ρ) in hfρ.
      rewrite (subst1_ren_wk_up (A := F) ρ); exact (tm_app hfρ hab).
    Qed.
  End App.

  Section RedApp.
    Hypothesis red_wk : forall {Γ Δ t u A} (ρ : Δ ≤ Γ), [|- Δ] ->
      [Γ |- t ⤳* u : A] -> [Δ |- t⟨ρ⟩ ⤳* u⟨ρ⟩ : A⟨ρ⟩].
    Hypothesis red_app : forall {Γ A B f f' t},
      [Γ |- f ⤳* f' : Prod A B] -> [Γ |- t : A] -> [Γ |- App f t ⤳* App f' t : B[t..]].

    Lemma redtm_app_wk_prop {Γ Δ F G f nf a} (ρ : Δ ≤ Γ) :
      [|- Δ] -> [Γ |- f ⤳* nf : Prod F G] -> [Δ |- a : F⟨ρ⟩] ->
      [Δ |- App f⟨ρ⟩ a ⤳* App nf⟨ρ⟩ a : G[a .: (ρ >> ids)]].
    Proof.
      intros wfΔ hr tya; pose proof (red_wk ρ wfΔ hr) as hrρ.
      rewrite <- (wk_prod ρ) in hrρ.
      rewrite (subst1_ren_wk_up (A := F) ρ); exact (red_app hrρ tya).
    Qed.
  End RedApp.

  (** ** η *)

  (** The body of an η-expansion at an argument under a weakening. *)
  Lemma eta_expand_subst_wk_prop {Γ Δ} (ρ : Δ ≤ Γ) f a :
    (App f⟨↑⟩ (Rel 0))[a .: (ρ >> ids)] = App f⟨ρ⟩ a.
  Proof. rewrite App_subst, Rel_subst, shift_subst_scons; reflexivity. Qed.

  Section Eta.
    Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
    Hypothesis escape_tm : forall {l Γ t u A}, RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u).
    Hypothesis tm_wk : forall {l Γ Δ t u A} (ρ : Δ ≤ Γ), [|- Δ] ->
      RedTmEq l Γ t u A A -> RedTmEq l Δ t⟨ρ⟩ u⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.
    Hypothesis tm_app : forall {l Γ F G f f' a b},
      RedTmEq l Γ f f' (Prod F G) (Prod F G) -> RedTmEq l Γ a b F F ->
      RedTmEq l Γ (App f a) (App f' b) G[a..] G[a..].
    (** The type of related terms is related to itself. *)
    Hypothesis tm_ty : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTyEq l Γ A A.
    Hypothesis prod_dom : forall {l Γ F G}, RedTyEq l Γ (Prod F G) (Prod F G) -> RedTyEq l Γ F F.
    (** A body that maps related arguments to related results is typed
        under the domain. *)
    Hypothesis body_wf : forall {l Γ F G t u},
      RedTyEq l Γ (Prod F G) (Prod F G) ->
      (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
        RedTmEq l Δ t[a .: (ρ >> ids)] u[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]) ->
      forall {A}, [Γ |- A] -> [Γ |- F ≅ A] -> inhabited ([A :: Γ |- t : G]).
    Hypothesis lam_intro : forall {l Γ F G A A' t u},
      RedTyEq l Γ (Prod F G) (Prod F G) -> [Γ |- A] -> [Γ |- A'] ->
      [Γ |- F ≅ A] -> [Γ |- F ≅ A'] ->
      (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
        RedTmEq l Δ t[a .: (ρ >> ids)] u[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]) ->
      RedTmEq l Γ (Lam A t) (Lam A' u) (Prod F G) (Prod F G).
    Hypothesis funext : forall {l Γ F G f g},
      RedTmEq l Γ f f (Prod F G) (Prod F G) -> RedTmEq l Γ g g (Prod F G) (Prod F G) ->
      (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
        RedTmEq l Δ (App f⟨ρ⟩ a) (App g⟨ρ⟩ b) G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]) ->
      RedTmEq l Γ f g (Prod F G) (Prod F G).
    Hypothesis beta_wk : forall {Γ Δ A t G a} (ρ : Δ ≤ Γ),
      [|- Δ] -> [Γ |- A] -> [A :: Γ |- t : G] -> [Δ |- a : A⟨ρ⟩] ->
      [Δ |- App (Lam A t)⟨ρ⟩ a ⤳* t[a .: (ρ >> ids)] : G[a .: (ρ >> ids)]].
    Hypothesis red_subst : forall {l Γ A tl tr ul ur},
      RedTmEq l Γ ul ur A A -> [Γ |- tl ⤳* ul : A] -> [Γ |- tr ⤳* ur : A] ->
      RedTmEq l Γ tl tr A A.
    Hypothesis red_refl : forall {Γ A t}, [Γ |- t : A] -> [Γ |- t ⤳* t : A].

    (** The η-expansion of a reducible function is reducibly equal to
        it. *)
    Theorem RedTmEq_eta_prop {l Γ F G f} :
      RedTmEq l Γ f f (Prod F G) (Prod F G) ->
      RedTmEq l Γ (Lam F (App f⟨↑⟩ (Rel 0))) f (Prod F G) (Prod F G).
    Proof.
      intros hf.
      pose proof (tm_ty hf) as hΠ.
      destruct (escape_ty (prod_dom hΠ)) as [[tyF _ cF]].
      assert (hbody : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
        RedTmEq l Δ (App f⟨↑⟩ (Rel 0))[a .: (ρ >> ids)] (App f⟨↑⟩ (Rel 0))[b .: (ρ >> ids)]
          G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]).
      { intros Δ a b ρ wfΔ hab; rewrite 2!eta_expand_subst_wk_prop.
        exact (RedTmEq_app_wk_prop (@tm_wk) (@tm_app) ρ wfΔ hf hab). }
      destruct (body_wf hΠ hbody tyF cF) as [tyt].
      pose proof (lam_intro hΠ tyF tyF cF cF hbody) as hlam.
      apply (funext hlam hf).
      intros Δ a b ρ wfΔ hab.
      destruct (escape_tm hab) as [[tya _ _]].
      pose proof (RedTmEq_app_wk_prop (@tm_wk) (@tm_app) ρ wfΔ hf hab) as happ.
      destruct (escape_tm happ) as [[_ tyr _]].
      pose proof (beta_wk ρ wfΔ tyF tyt tya) as hβ.
      rewrite eta_expand_subst_wk_prop in hβ.
      exact (red_subst happ hβ (red_refl tyr)).
    Qed.
  End Eta.

End IntroEtaProp.
