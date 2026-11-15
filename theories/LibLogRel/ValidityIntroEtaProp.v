(** Validity of η for functions, for the Prop-valued logical relations
    of D3 and D5, generic over the terms and over the relation: the
    η-expansion of a valid function is valid-equal to it
    ([VTmEq_eta_prop]), from the relation's η under each pair of related
    substitutions. The relation's η and transitivity, and the
    reflexivity on the left of the relation of a valid context, are
    hypotheses, which each system proves of its own relation (its
    LogicalRelation/Introductions/Eta.v, LogicalRelation/Transitivity.v
    and Validity/Properties.v).

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d
    (etaValid). Moved here from D3's Validity/Introductions/Eta.v and its
    copy in MLTTTarget, with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations ValidityProp.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import SubstitutionLaws PiLaws.
Import UnscopedNotations.

Section ValidityIntroEtaProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    `{ta : tag} `{!WfContext term ta}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).

  Hypothesis tm_eta : forall {l Γ F G f},
    RedTmEq l Γ f f (Prod F G) (Prod F G) ->
    RedTmEq l Γ (Lam F (App f⟨↑⟩ (Rel 0))) f (Prod F G) (Prod F G).
  Hypothesis tm_trans : forall {l Γ t u v A},
    RedTmEq l Γ t u A A -> RedTmEq l Γ u v A A -> RedTmEq l Γ t v A A.
  Hypothesis ctx_refl_l : forall {Γ S Δ σ σ'},
    VCtx RedTyEq RedTmEq Γ S -> S Δ σ σ' -> S Δ σ σ.

  (** An η-expansion, substituted. *)
  Lemma eta_expand_subst_prop (F f : term) (σ : nat -> term) :
    (Lam F (App f⟨↑⟩ (Rel 0)))[σ] = Lam F[σ] (App f[σ]⟨↑⟩ (Rel 0)).
  Proof.
    rewrite Lam_subst, App_subst, Rel_subst; cbn; f_equal; f_equal.
    rewrite !ren_as_subst, !subst_comp; apply subst_ext; intros n; unfold funcomp.
    rewrite subst_var; cbn; rewrite ren_as_subst; reflexivity.
  Qed.

  (** The η-expansion of a valid function is valid-equal to it. *)
  Theorem VTmEq_eta_prop {l Γ F G f} :
    VTmEq l Γ f f (Prod F G) -> VTmEq l Γ (Lam F (App f⟨↑⟩ (Rel 0))) f (Prod F G).
  Proof.
    intros [S [h hf]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (hf _ _ _ hσ) as [hΠ hfσ]; split; [exact hΠ|].
    destruct (hf _ _ _ (ctx_refl_l h hσ)) as [_ hfσσ].
    rewrite (Prod_subst (PiLaws := PLaws)) in hfσ, hfσσ |- *; rewrite eta_expand_subst_prop.
    exact (tm_trans (tm_eta hfσσ) hfσ).
  Qed.

End ValidityIntroEtaProp.
