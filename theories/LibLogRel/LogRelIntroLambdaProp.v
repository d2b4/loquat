(** Abstractions in the Prop-valued logical relations of D3 and D5,
    generic over the terms and over the relation: β-reduction under a
    weakening; the bodies of an abstraction whose bodies map related
    arguments to related results, well-typed and convertible over any
    type convertible to the domain; and the applications under a
    weakening, and the η-expansions, of two such abstractions. The
    relation's escape, weakening, symmetry, transitivity, conversion
    and closure under typed reduction, its Π types' domains and
    codomains, the type of related terms, the reducibility of the first
    variable, and the typing rules these proofs use are hypotheses,
    which each system proves of its own relation and typing.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d
    (lamPiRedTm, lamPiRedTm', lamCongValid), here over the
    Prop-valued relation. Moved here from D3's
    LogicalRelation/Introductions/Lambda.v and its copy in MLTTTarget,
    with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils TermFormers JudgmentNotations GenericJudgments
  GenericProperties LogRelIntroPiProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws
  RawWeakening WellWeakening WellWeakeningLemmas WeakeningSubstLemmas.
Import UnscopedNotations.

Section IntroLambdaProp.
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

  (** The typing rules used below. *)
  Hypothesis wft_wk : forall {Γ Δ A} (ρ : Δ ≤ Γ), [|- Δ] -> [Γ |- A] -> [Δ |- A⟨ρ⟩].
  Hypothesis ty_wk : forall {Γ Δ t A} (ρ : Δ ≤ Γ), [|- Δ] -> [Γ |- t : A] ->
    [Δ |- t⟨ρ⟩ : A⟨ρ⟩].
  Hypothesis ty_conv : forall {Γ t A B}, [Γ |- t : A] -> [Γ |- A ≅ B] -> [Γ |- t : B].
  Hypothesis convty_wk : forall {Γ Δ A B} (ρ : Δ ≤ Γ), [|- Δ] -> [Γ |- A ≅ B] ->
    [Δ |- A⟨ρ⟩ ≅ B⟨ρ⟩].
  Hypothesis convty_sym : forall {Γ A B}, [Γ |- A ≅ B] -> [Γ |- B ≅ A].
  Hypothesis redtm_beta : forall {Γ A B t u}, [Γ |- A] -> [A :: Γ |- t : B] -> [Γ |- u : A] ->
    [Γ |- App (Lam A t) u ⤳* t[u..] : B[u..]].
  Hypothesis redtm_conv : forall {Γ t u A A'}, [Γ |- t ⤳* u : A] -> [Γ |- A ≅ A'] ->
    [Γ |- t ⤳* u : A'].

  (** ** β-reduction under a weakening *)

  Lemma redtm_beta_wk_prop {Γ Δ A t G a} (ρ : Δ ≤ Γ) :
    [|- Δ] -> [Γ |- A] -> [A :: Γ |- t : G] -> [Δ |- a : A⟨ρ⟩] ->
    [Δ |- App (Lam A t)⟨ρ⟩ a ⤳* t[a .: (ρ >> ids)] : G[a .: (ρ >> ids)]].
  Proof.
    intros wfΔ tyA tyt tya.
    pose proof (wft_wk ρ wfΔ tyA) as tyAρ.
    assert (wfΔA : [|- A⟨ρ⟩ :: Δ]) by (apply wfc_cons; assumption).
    pose proof (ty_wk (wk_up A ρ) wfΔA tyt) as tytρ.
    rewrite <- (wk_lam ρ), (subst1_ren_wk_up (P := t) (A := A) ρ),
      (subst1_ren_wk_up (P := G) (A := A) ρ).
    exact (redtm_beta tyAρ tytρ tya).
  Qed.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
  Hypothesis escape_tm : forall {l Γ t u A}, RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u).
  Hypothesis rty_wk : forall {l Γ Δ A B} (ρ : Δ ≤ Γ), [|- Δ] ->
    RedTyEq l Γ A B -> RedTyEq l Δ A⟨ρ⟩ B⟨ρ⟩.
  (** The type of related terms is related to itself. *)
  Hypothesis tm_ty : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTyEq l Γ A A.
  Hypothesis prod_dom : forall {l Γ F G}, RedTyEq l Γ (Prod F G) (Prod F G) -> RedTyEq l Γ F F.
  (** The codomains of related Π types at related arguments. *)
  Hypothesis cod_subst : forall {l Γ F F' G G' u u'},
    RedTyEq l Γ (Prod F G) (Prod F' G') -> RedTmEq l Γ u u' F F ->
    RedTyEq l Γ G[u..] G'[u'..].
  (** The first variable, at a type convertible to the context's last. *)
  Hypothesis var0 : forall {l Γ A A'}, RedTyEq l (A :: Γ) A' A' -> [A :: Γ |- A⟨↑⟩ ≅ A'] ->
    [Γ |- A] -> RedTmEq l (A :: Γ) (Rel 0) (Rel 0) A' A'.
  Hypothesis red_subst : forall {l Γ A tl tr ul ur},
    RedTmEq l Γ ul ur A A -> [Γ |- tl ⤳* ul : A] -> [Γ |- tr ⤳* ur : A] ->
    RedTmEq l Γ tl tr A A.

  Section Body.
    Context {l Γ F G t u} (hΠ : RedTyEq l Γ (Prod F G) (Prod F G))
      (htu : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
        RedTmEq l Δ t[a .: (ρ >> ids)] u[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]).

    (** ** The bodies *)

    (** The bodies are well-typed and convertible over any type
        convertible to the domain. *)
    Lemma lam_body_wf_prop {A} : [Γ |- A] -> [Γ |- F ≅ A] ->
      inhabited ([A :: Γ |- G] × [A :: Γ |- G ≅ G] × [A :: Γ |- t : G]
        × [A :: Γ |- u : G] × [A :: Γ |- t ≅ u : G]).
    Proof.
      intros tyA cFA.
      assert (wfΓA : [|- A :: Γ]) by (apply wfc_cons; [eapply wfc_wft|]; exact tyA).
      pose proof (rty_wk (@wk1 _ _ _ Γ A) wfΓA (prod_dom hΠ)) as hF1.
      assert (c : [A :: Γ |- A⟨↑⟩ ≅ F⟨@wk1 _ _ _ Γ A⟩]).
      { pose proof (convty_sym (convty_wk (@wk1 _ _ _ Γ A) wfΓA cFA)) as c.
        rewrite wk1_ren_on in c; exact c. }
      pose proof (htu _ _ _ (@wk1 _ _ _ Γ A) wfΓA (var0 hF1 c tyA)) as h.
      rewrite (Rel_ids 0), !var0_wk1_id in h.
      destruct (escape_tm h) as [[tyt tyu ctu]].
      destruct (escape_ty (tm_ty h)) as [[tyG _ cG]].
      constructor; exact (tyG, cG, tyt, tyu, ctu).
    Qed.

    (** ** Applications *)

    Context {A A'} (tyA : [Γ |- A]) (tyA' : [Γ |- A'])
      (cFA : [Γ |- F ≅ A]) (cFA' : [Γ |- F ≅ A']).

    (** The two abstractions applied under a weakening to related
        arguments are related at the codomain. *)
    Lemma lam_app_wk_prop {Δ a b} (ρ : Δ ≤ Γ) :
      [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
      RedTmEq l Δ (App (Lam A t)⟨ρ⟩ a) (App (Lam A' u)⟨ρ⟩ b)
        G[a .: (ρ >> ids)] G[a .: (ρ >> ids)].
    Proof.
      intros wfΔ hab.
      destruct (lam_body_wf_prop tyA cFA) as [[_ [_ [tytA _]]]].
      destruct (lam_body_wf_prop tyA' cFA') as [[_ [_ [_ [tyuA' _]]]]].
      destruct (escape_tm hab) as [[tya tyb _]].
      destruct (escape_ty (RedTyEq_cod_wk_prop RedTyEq RedTmEq (@rty_wk) (@cod_subst)
        ρ wfΔ hΠ hab)) as [[_ _ cG]].
      apply (red_subst (htu _ _ _ ρ wfΔ hab)).
      - exact (redtm_beta_wk_prop ρ wfΔ tyA tytA (ty_conv tya (convty_wk ρ wfΔ cFA))).
      - apply (redtm_conv (A := G[b .: (ρ >> ids)])); [|exact (convty_sym cG)].
        exact (redtm_beta_wk_prop ρ wfΔ tyA' tyuA' (ty_conv tyb (convty_wk ρ wfΔ cFA'))).
    Qed.

    (** Their η-expansions are convertible under the domain. *)
    Lemma lam_eta_conv_prop :
      inhabited ([F :: Γ |- App (Lam A t)⟨↑⟩ (Rel 0) ≅ App (Lam A' u)⟨↑⟩ (Rel 0) : G]).
    Proof.
      pose proof (prod_dom hΠ) as hF.
      destruct (escape_ty hF) as [[tyF _ _]].
      assert (wfΓF : [|- F :: Γ]) by (apply wfc_cons; [eapply wfc_wft|]; exact tyF).
      pose proof (rty_wk (@wk1 _ _ _ Γ F) wfΓF hF) as hF1.
      destruct (escape_ty hF1) as [[_ _ c1]].
      assert (c : [F :: Γ |- F⟨↑⟩ ≅ F⟨@wk1 _ _ _ Γ F⟩]) by (rewrite wk1_ren_on in *; exact c1).
      pose proof (lam_app_wk_prop (@wk1 _ _ _ Γ F) wfΓF (var0 hF1 c tyF)) as h.
      destruct (escape_tm h) as [[_ _ ch]].
      rewrite (Rel_ids 0), var0_wk1_id, <- (Rel_ids 0), 2!wk1_ren_on in ch.
      constructor; exact ch.
    Qed.

    (** Both, as the relation's case at abstractions takes them. *)
    Lemma lam_app_eta_prop :
      (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
        RedTmEq l Δ (App (Lam A t)⟨ρ⟩ a) (App (Lam A' u)⟨ρ⟩ b)
          G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]) /\
      inhabited ([F :: Γ |- App (Lam A t)⟨↑⟩ (Rel 0) ≅ App (Lam A' u)⟨↑⟩ (Rel 0) : G]).
    Proof. exact (conj (fun Δ a b ρ => lam_app_wk_prop ρ) lam_eta_conv_prop). Qed.

  End Body.

End IntroLambdaProp.
