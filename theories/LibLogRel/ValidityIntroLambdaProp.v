(** Validity of abstractions and of β-conversion, for the Prop-valued
    logical relations of D3 and D5, generic over the terms and over the
    relation: abstractions of valid-equal bodies, annotated by types
    valid-convertible to the domain, are valid-equal at the Π type
    ([VTmEq_lam_prop]), and a β-redex of valid terms is valid-equal to
    its contraction ([VTmEq_beta_prop]). The validity of Π types, the
    relation's rules for abstractions and for expanding a β-redex, its
    escape into the typing judgments, and the laws of ValidityProp,
    ValidityStructuralProp and ValiditySubstitutionProp that the proofs
    read are hypotheses, which each system proves of its own relation
    (its Validity/Introductions/Pi.v, LogicalRelation/Introductions/Lambda.v,
    LogicalRelation/Reduction.v and LogicalRelation/Escape.v).

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d
    (lamCongValid, lamValid, betaValid). Moved here from D3's
    Validity/Introductions/Lambda.v and its copy in MLTTTarget, with the
    terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments GenericProperties
  ValidityProp ValidityStructuralProp ValiditySubstitutionProp ValidityIntroPiProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws SubstLemmas PiLaws
  RawWeakening WellWeakening.
Import UnscopedNotations.

Section ValidityIntroLambdaProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {subst_fun : (nat -> term) -> term -> term} {up_ren_fun : (nat -> nat) -> nat -> nat}
    {up_subst_fun : (nat -> term) -> nat -> term}
    {SFLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}
    `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** The laws of ValidityProp, ValidityStructuralProp and
      ValiditySubstitutionProp that the proofs read. *)
  Hypothesis tm_level : forall {l l' Γ t u A},
    RedTmEq l Γ t u A A -> RedTyEq l' Γ A A -> RedTmEq l' Γ t u A A.
  Hypothesis ty_refl_l : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ A A.
  Hypothesis ty_sym : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ B A.
  Hypothesis tm_sym : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ u t A A.
  Hypothesis tm_trans : forall {l Γ t u v A},
    RedTmEq l Γ t u A A -> RedTmEq l Γ u v A A -> RedTmEq l Γ t v A A.
  Hypothesis tm_conv : forall {l l' Γ t u A B},
    RedTyEq l Γ A B -> RedTmEq l' Γ t u B B -> RedTmEq l Γ t u A A.
  Hypothesis ty_trans : forall {l l' Γ A B C},
    RedTyEq l Γ A B -> RedTyEq l' Γ B C -> RedTyEq l Γ A C.
  Hypothesis tm_wk : forall {l Γ Δ t u A} (ρ : Δ ≤ Γ),
    [|- Δ] -> RedTmEq l Γ t u A A -> RedTmEq l Δ t⟨ρ⟩ u⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.
  Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
  Hypothesis escape_tm : forall {l Γ t u A},
    RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u).
  Hypothesis var0 : forall {l Γ A A'}, RedTyEq l (A :: Γ) A' A' -> [A :: Γ |- A⟨↑⟩ ≅ A'] ->
    [Γ |- A] -> RedTmEq l (A :: Γ) (ids 0) (ids 0) A' A'.

  (** Π types are valid, and the relation's rules for abstractions and
      the expansion of a β-redex. *)
  Hypothesis prod_valid : forall {l Γ F G},
    VTyEq RedTyEq RedTmEq l Γ F F -> VTyEq RedTyEq RedTmEq l (F :: Γ) G G ->
    VTyEq RedTyEq RedTmEq l Γ (Prod F G) (Prod F G).
  Hypothesis tm_lam : forall {l Γ F G A A'} {t u : term},
    RedTyEq l Γ (Prod F G) (Prod F G) -> [Γ |- A] -> [Γ |- A'] -> [Γ |- F ≅ A] -> [Γ |- F ≅ A'] ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
      RedTmEq l Δ t[a .: (ρ >> ids)] u[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]) ->
    RedTmEq l Γ (Lam A t) (Lam A' u) (Prod F G) (Prod F G).
  Hypothesis tm_beta : forall {l Γ F G} {t a u : term},
    [Γ |- F] -> [F :: Γ |- t : G] -> [Γ |- a : F] -> [Γ |- u : G[a..]] ->
    RedTmEq l Γ t[a..] u G[a..] G[a..] -> RedTmEq l Γ (App (Lam F t) a) u G[a..] G[a..].

  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).
  Local Notation VAt X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).
  Local Notation VSym X := (X RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_conv)).
  Local Notation VLaws X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l) (@ty_sym) (@tm_sym)
    (@tm_trans) (@tm_conv)).
  Local Notation crefl := (VCtx_refl_l_prop RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_trans) (@tm_conv)).
  Local Notation VCtx_wk := (VCtx_wk_prop RedTyEq RedTmEq (@tm_wk)).
  Local Notation singleSubstComm' :=
    (@singleSubstComm' term RenT SubstT VarT SLaws subst_fun up_ren_fun up_subst_fun SFLaws).

  (** Abstractions. *)
  Theorem VTmEq_lam_prop {l Γ F F' F'' G t u} :
    VTyEq l Γ F F' -> VTyEq l Γ F F'' -> VTmEq l (F :: Γ) t u G ->
    VTmEq l Γ (Lam F' t) (Lam F'' u) (Prod F G).
  Proof.
    intros hF' hF'' htu.
    pose proof (prod_valid (VLaws VTyEq_refl_l_prop (@ty_trans) hF')
      (VTmEq_ty_prop RedTyEq RedTmEq htu)) as hΠ.
    destruct (VTmEq_ctx_prop RedTyEq RedTmEq htu) as [S' h'].
    destruct (VTyEq_ctx_prop RedTyEq RedTmEq hF') as [S h]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; split; [exact (VAt VTyEq_at_prop hΠ h _ _ _ hσ)|].
    pose proof (VAt VTyEq_at_prop hΠ h _ _ _ (crefl h hσ)) as hΠσ.
    destruct (escape_ty (VAt VTyEq_at_prop hF' h _ _ _ (crefl h hσ))) as [[_ tyF' cF']].
    destruct (escape_ty (VAt VTyEq_at_prop hF'' h _ _ _ hσ)) as [[_ tyF'' cF'']].
    rewrite (Prod_subst (PiLaws := PLaws)) in hΠσ |- *; rewrite 2!(Lam_subst (PiLaws := PLaws)).
    apply (tm_lam hΠσ tyF' tyF'' cF' cF'').
    intros Δ' a b ρ wfΔ' hab.
    rewrite (subst_wk_prop ρ) in hab; rewrite 3!(up_subst_scons_wk_prop ρ).
    exact (proj2 (VAt VTmEq_at_prop htu h' _ _ _
      (VAt VCtx_scons_prop h' h (VCtx_wk ρ h wfΔ' hσ) hab))).
  Qed.

  (** β-conversion. *)
  Theorem VTmEq_beta_prop {l Γ F G t a} :
    VTmEq l (F :: Γ) t t G -> VTmEq l Γ a a F ->
    VTmEq l Γ (App (Lam F t) a) t[a..] G[a..].
  Proof.
    intros ht ha.
    destruct (VTmEq_ctx_prop RedTyEq RedTmEq ht) as [S' h'].
    destruct (VLaws VTmEq_subst1_prop ht ha) as [S [h hta]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (hta _ _ _ hσ) as [hG htaσ]; split; [exact hG|].
    destruct (VLaws VCtx_up_prop (@tm_wk) (@escape_ty) (@var0) h' h hσ) as [_ hup].
    destruct (escape_tm (proj2 (VAt VTmEq_at_prop ht h' _ _ _ (crefl h' hup)))) as [[tyt _ _]].
    destruct (VAt VTmEq_at_prop ha h _ _ _ (crefl h hσ)) as [hFσ haσ].
    destruct (escape_ty hFσ) as [[tyF _ _]].
    destruct (escape_tm haσ) as [[tya _ _]].
    destruct (escape_tm htaσ) as [[_ tyr _]].
    rewrite (singleSubstComm' G a σ) in htaσ, tyr |- *.
    rewrite (singleSubstComm' t a σ) in htaσ.
    rewrite (App_subst (PiLaws := PLaws)), (subst_lam subst_fun up_ren_fun up_subst_fun).
    exact (tm_beta tyF tyt tya tyr htaσ).
  Qed.

End ValidityIntroLambdaProp.
