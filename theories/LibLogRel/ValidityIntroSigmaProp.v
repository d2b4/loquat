(** Validity of Σ types, for the Prop-valued logical relations of D3
    and D5, generic over the terms and over the relation: the Σ type of
    a valid domain and a codomain valid over it is valid
    ([VTyEq_sig_prop]), and so are the projections of valid terms of a
    Σ type ([VTmEq_fst_prop], [VTmEq_snd_prop]). The relation's rules
    for Σ types, their domain and codomain and the projections, and the
    laws of ValidityProp and ValidityStructuralProp that the proofs
    read, are hypotheses, which each system proves of its own relation.
    The substitution lemmas are ValidityIntroPiProp's, and so is the
    validity of the code of Σ types, its [VTmEq_code_prod_prop] holding
    of any code of that shape.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Sigma.v at commit 9ca549d
    (SigValid, fstValid, sndValid). Moved here from D3's
    Validity/Introductions/Sigma.v and its copy in MLTTTarget, with the
    terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations ValidityProp
  ValidityStructuralProp ValiditySubstitutionProp.
From Loquat.LibLogRel Require ValidityIntroPiProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws
  SigIdLaws RawWeakening WellWeakening.
Import UnscopedNotations.

Section ValidityIntroSigmaProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term} `{IdElim : HasIdElim term}
    {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst) (Snd := Snd)
      (Id := Id) (Refl := Refl) (IdElim := IdElim)}
    `{ta : tag} `{!WfContext term ta}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** The laws of ValidityProp and ValidityStructuralProp that the
      proofs read. *)
  Hypothesis tm_level : forall {l l' Γ t u A},
    RedTmEq l Γ t u A A -> RedTyEq l' Γ A A -> RedTmEq l' Γ t u A A.
  Hypothesis ty_refl_l : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ A A.
  Hypothesis ty_sym : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ B A.
  Hypothesis tm_sym : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ u t A A.
  Hypothesis tm_trans : forall {l Γ t u v A},
    RedTmEq l Γ t u A A -> RedTmEq l Γ u v A A -> RedTmEq l Γ t v A A.
  Hypothesis tm_conv : forall {l l' Γ t u A B},
    RedTyEq l Γ A B -> RedTmEq l' Γ t u B B -> RedTmEq l Γ t u A A.
  Hypothesis tm_wk : forall {l Γ Δ t u A} (ρ : Δ ≤ Γ),
    [|- Δ] -> RedTmEq l Γ t u A A -> RedTmEq l Δ t⟨ρ⟩ u⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.

  (** The relation's rules for Σ types, their domain and codomain and
      the projections. *)
  Hypothesis ty_sig : forall {l Γ F F' G G'}, [|- Γ] ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
      RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]) ->
    RedTyEq l Γ (Sig F G) (Sig F' G').
  Hypothesis ty_sig_dom : forall {l Γ F F' G G'},
    RedTyEq l Γ (Sig F G) (Sig F' G') -> RedTyEq l Γ F F'.
  Hypothesis ty_sig_cod : forall {l Γ F F' G G' u u'},
    RedTyEq l Γ (Sig F G) (Sig F' G') -> RedTmEq l Γ u u' F F -> RedTyEq l Γ G[u..] G'[u'..].
  Hypothesis tm_fst : forall {l Γ F G p p'},
    RedTmEq l Γ p p' (Sig F G) (Sig F G) -> RedTmEq l Γ (Fst p) (Fst p') F F.
  Hypothesis tm_snd : forall {l Γ F G p p'},
    RedTmEq l Γ p p' (Sig F G) (Sig F G) ->
    RedTmEq l Γ (Snd p) (Snd p') G[(Fst p)..] G[(Fst p)..].

  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).
  Local Notation VAt X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).
  Local Notation VSym X := (X RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_conv)).
  Local Notation VLaws X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l) (@ty_sym) (@tm_sym)
    (@tm_trans) (@tm_conv)).
  Local Notation VCtx_wf := (VCtx_wf_prop RedTyEq RedTmEq).
  Local Notation VCtx_wk := (VCtx_wk_prop RedTyEq RedTmEq (@tm_wk)).
  Local Notation VCtx_scons := (VCtx_scons_prop RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).
  Local Notation Sig_subst' := (Sig_subst (SigIdLaws := SILaws)).
  Local Notation Fst_subst' := (Fst_subst (SigIdLaws := SILaws)).
  Local Notation Snd_subst' := (Snd_subst (SigIdLaws := SILaws)).
  Local Notation subst_wk := ValidityIntroPiProp.subst_wk_prop.
  Local Notation up_subst_scons_wk := (ValidityIntroPiProp.up_subst_scons_wk_prop (PLaws := PLaws)).
  Local Notation subst1_subst := (ValidityIntroPiProp.subst1_subst_prop (PLaws := PLaws)).

  Theorem VTyEq_sig_prop {l Γ F F' G G'} :
    VTyEq l Γ F F' -> VTyEq l (F :: Γ) G G' -> VTyEq l Γ (Sig F G) (Sig F' G').
  Proof.
    intros [S [h hF]] [S' [h' hG]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    rewrite 2!Sig_subst'; apply (ty_sig wfΔ).
    - intros Δ' ρ wfΔ'; rewrite 2!(subst_wk ρ).
      exact (hF _ _ _ (VCtx_wk ρ h wfΔ' hσ)).
    - intros Δ' a b ρ wfΔ' hab.
      rewrite (subst_wk ρ) in hab; rewrite 2!(up_subst_scons_wk ρ).
      exact (hG _ _ _ (VCtx_scons h' h (VCtx_wk ρ h wfΔ' hσ) hab)).
  Qed.

  (** ** Projections *)

  Theorem VTmEq_fst_prop {l Γ F G p p'} :
    VTmEq l Γ p p' (Sig F G) -> VTmEq l Γ (Fst p) (Fst p') F.
  Proof.
    intros [S [h hp]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (hp _ _ _ hσ) as [hΣ hpσ].
    rewrite 2!Sig_subst' in hΣ; rewrite Sig_subst' in hpσ; rewrite !Fst_subst'.
    exact (conj (ty_sig_dom hΣ) (tm_fst hpσ)).
  Qed.

  Theorem VTmEq_snd_prop {l Γ F G p p'} :
    VTmEq l Γ p p' (Sig F G) -> VTmEq l Γ (Snd p) (Snd p') G[(Fst p)..].
  Proof.
    intros hpp'.
    pose proof (VLaws VTmEq_trans_prop hpp' (VSym VTmEq_sym_prop hpp')) as hpp.
    destruct hpp' as [S [h hp]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (hp _ _ _ hσ) as [hΣ hpσ].
    destruct (VAt VTmEq_at_prop hpp h _ _ _ hσ) as [_ hppσ].
    rewrite 2!Sig_subst' in hΣ; rewrite Sig_subst' in hpσ, hppσ.
    rewrite 2!subst1_subst, !Fst_subst', !Snd_subst'.
    exact (conj (ty_sig_cod hΣ (tm_fst hppσ)) (tm_snd hpσ)).
  Qed.

End ValidityIntroSigmaProp.
