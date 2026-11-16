(** Validity of Π types, for the Prop-valued logical relations of D3
    and D5, generic over the terms and over the relation: the Π type of
    a valid domain and a codomain valid over it is valid
    ([VTyEq_prod_prop]), and so are simple arrows of valid types
    ([VTyEq_arr_prop]), applications of valid functions to valid
    arguments ([VTmEq_app_prop]) and the code of Π types at valid codes
    ([VTmEq_code_prod_prop]). The relation's rules for the universe, Π
    types, arrows, applications and the code, and the laws of
    ValidityProp and ValidityStructuralProp that the proofs read, are
    hypotheses, which each system proves of its own relation; so are
    the substitution laws of decodings and the code.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/Validity/Introductions/Pi.v, Application.v and SimpleArr.v
    at commit 9ca549d (PiValid, PiValidU, appcongValid,
    simpleArrValid). Moved here from D3's Validity/Introductions/Pi.v
    and its copy in MLTTTarget, with the terms and the relation made
    parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations ValidityProp
  ValidityStructuralProp ValiditySubstitutionProp.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws FormerLaws PiLaws RawWeakening
  WellWeakening WeakeningSubstLemmas.
Import UnscopedNotations.

Section ValidityIntroPiProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    `{Sort : HasSort term} {FLaws : FormerLaws (Sort := Sort)} `{El : HasEl term}
    `{ta : tag} `{!WfContext term ta}.

  (** The code of Π types, at a code and a code over its decoding. *)
  Variable code : term -> term -> term.

  Hypothesis El_subst : forall a (σ : nat -> term), (El a)[σ] = El a[σ].
  Hypothesis code_subst : forall a b (σ : nat -> term),
    (code a b)[σ] = code a[σ] b[Rel 0 .: σ >> ren1 ↑].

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

  (** The relation's rules for the universe, Π types, arrows,
      applications and the code. *)
  Hypothesis ty_U : forall {l Γ j},
    [|- Γ] -> j < l -> RedTyEq l Γ (Sort j) (Sort j).
  Hypothesis ty_prod : forall {l Γ F F' G G'}, [|- Γ] ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
      RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]) ->
    RedTyEq l Γ (Prod F G) (Prod F' G').
  Hypothesis ty_arr : forall {l Γ A A' B B'},
    RedTyEq l Γ A A' -> RedTyEq l Γ B B' -> RedTyEq l Γ (Prod A B⟨↑⟩) (Prod A' B'⟨↑⟩).
  Hypothesis cod_subst : forall {l Γ F F' G G' u u'},
    RedTyEq l Γ (Prod F G) (Prod F' G') -> RedTmEq l Γ u u' F F -> RedTyEq l Γ G[u..] G'[u'..].
  Hypothesis tm_app : forall {l Γ F G t t' u u'},
    RedTmEq l Γ t t' (Prod F G) (Prod F G) -> RedTmEq l Γ u u' F F ->
    RedTmEq l Γ (App t u) (App t' u') G[u..] G[u..].
  Hypothesis tm_code : forall {l j Γ a a' b b'}, [|- Γ] -> j < l ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a⟨ρ⟩ a'⟨ρ⟩ (Sort j) (Sort j)) ->
    (forall Δ t u (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq j Δ t u (El a)⟨ρ⟩ (El a)⟨ρ⟩ ->
      RedTmEq l Δ b[t .: (ρ >> ids)] b'[u .: (ρ >> ids)] (Sort j) (Sort j)) ->
    RedTmEq l Γ (code a b) (code a' b') (Sort j) (Sort j).

  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).
  Local Notation VAt X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).
  Local Notation VSym X := (X RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_conv)).
  Local Notation VLaws X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l) (@ty_sym) (@tm_sym)
    (@tm_trans) (@tm_conv)).
  Local Notation VCtx_wf := (VCtx_wf_prop RedTyEq RedTmEq).
  Local Notation VCtx_wk := (VCtx_wk_prop RedTyEq RedTmEq (@tm_wk)).
  Local Notation VCtx_scons := (VCtx_scons_prop RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).

  (** ** Substitutions and weakenings *)

  (** Renaming by a well-formed weakening is a substitution. *)
  Lemma ren_wk_prop {Δ Δ'} (ρ : Δ' ≤ Δ) (t : term) : t⟨ρ⟩ = t[ρ >> ids].
  Proof. exact (ren_as_subst _ t). Qed.

  (** A substituted term weakened is the term at the weakened
      substitution. *)
  Lemma subst_wk_prop {Δ Δ'} (ρ : Δ' ≤ Δ) (t : term) (σ : nat -> term) :
    t[σ]⟨ρ⟩ = t[fun n => (σ n)⟨ρ⟩].
  Proof.
    rewrite ren_wk_prop, subst_comp; apply subst_ext; intros n; unfold funcomp.
    now rewrite ren_wk_prop.
  Qed.

  (** The codomain of a Π type under a weakened substitution. *)
  Lemma up_subst_scons_wk_prop {Δ Δ'} (ρ : Δ' ≤ Δ) (t a : term) (σ : nat -> term) :
    t[Rel 0 .: σ >> ren1 ↑][a .: (ρ >> ids)] = t[a .: fun n => (σ n)⟨ρ⟩].
  Proof.
    rewrite subst_comp; apply subst_ext; intros [|n]; unfold funcomp; cbn.
    - now rewrite Rel_subst.
    - rewrite ren_as_subst, subst_comp, ren_wk_prop; apply subst_ext; intros m.
      unfold funcomp; cbn; now rewrite subst_var.
  Qed.

  (** A single substitution under a substitution. *)
  Lemma subst1_subst_prop (G u : term) (σ : nat -> term) :
    G[u..][σ] = G[Rel 0 .: σ >> ren1 ↑][u[σ]..].
  Proof.
    rewrite !subst_comp; apply subst_ext; intros [|n]; unfold funcomp; cbn.
    - now rewrite Rel_subst.
    - now rewrite subst_var, shift_subst1.
  Qed.

  (** ** Π types, arrows and applications *)

  Theorem VTyEq_prod_prop {l Γ F F' G G'} :
    VTyEq l Γ F F' -> VTyEq l (F :: Γ) G G' -> VTyEq l Γ (Prod F G) (Prod F' G').
  Proof.
    intros [S [h hF]] [S' [h' hG]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    rewrite 2!Prod_subst; apply (ty_prod wfΔ).
    - intros Δ' ρ wfΔ'; rewrite 2!(subst_wk_prop ρ).
      exact (hF _ _ _ (VCtx_wk ρ h wfΔ' hσ)).
    - intros Δ' a b ρ wfΔ' hab.
      rewrite (subst_wk_prop ρ) in hab; rewrite 2!(up_subst_scons_wk_prop ρ).
      exact (hG _ _ _ (VCtx_scons h' h (VCtx_wk ρ h wfΔ' hσ) hab)).
  Qed.

  (** Simple arrows. *)
  Theorem VTyEq_arr_prop {l Γ A A' B B'} :
    VTyEq l Γ A A' -> VTyEq l Γ B B' -> VTyEq l Γ (Prod A B⟨↑⟩) (Prod A' B'⟨↑⟩).
  Proof.
    intros [S [h hA]] hB; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    rewrite 2!subst_arr.
    exact (ty_arr (hA _ _ _ hσ) (VAt VTyEq_at_prop hB h _ _ _ hσ)).
  Qed.

  (** Application. *)
  Theorem VTmEq_app_prop {l Γ F G t t' u u'} :
    VTmEq l Γ t t' (Prod F G) -> VTmEq l Γ u u' F -> VTmEq l Γ (App t u) (App t' u') G[u..].
  Proof.
    intros htt' huu'.
    pose proof (VLaws VTmEq_trans_prop huu' (VSym VTmEq_sym_prop huu')) as huu.
    destruct htt' as [S [h htt']]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (htt' _ _ _ hσ) as [hΠ htσ].
    destruct (VAt VTmEq_at_prop huu' h _ _ _ hσ) as [_ huσ].
    destruct (VAt VTmEq_at_prop huu h _ _ _ hσ) as [_ huuσ].
    rewrite (Prod_subst (PiLaws := PLaws) F G σ), (Prod_subst (PiLaws := PLaws) F G σ') in hΠ.
    rewrite (Prod_subst (PiLaws := PLaws) F G σ) in htσ.
    rewrite 2!subst1_subst_prop, 2!App_subst.
    exact (conj (cod_subst hΠ huuσ) (tm_app htσ huσ)).
  Qed.

  (** The code of Π types. *)
  Theorem VTmEq_code_prod_prop {l Γ j a a' b b'} :
    VTmEq l Γ a a' (Sort j) -> VTmEq l (El a :: Γ) b b' (Sort j) -> j < l ->
    VTmEq l Γ (code a b) (code a' b') (Sort j).
  Proof.
    intros [S [h ha]] [S' [h' hb]] hj; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    rewrite !Sort_subst, !code_subst.
    split; [exact (ty_U wfΔ hj)|apply (tm_code wfΔ hj)].
    - intros Δ' ρ wfΔ'.
      destruct (ha _ _ _ (VCtx_wk ρ h wfΔ' hσ)) as [_ haρ]; revert haρ.
      now rewrite 2!(subst_wk_prop ρ), Sort_subst.
    - intros Δ' t u ρ wfΔ' htu.
      rewrite <- El_subst, (subst_wk_prop ρ) in htu; rewrite 2!(up_subst_scons_wk_prop ρ).
      pose proof (proj2 (hb _ _ _ (VCtx_scons h' h (VCtx_wk ρ h wfΔ' hσ) htu))) as hbσ.
      now rewrite Sort_subst in hbσ.
  Qed.

End ValidityIntroPiProp.
