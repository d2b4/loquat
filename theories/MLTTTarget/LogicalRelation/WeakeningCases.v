(** The cases of D5's logical relation under a well-formed weakening,
    but for Π, Σ, unit, booleans and sums: the reducibility data of
    universes, neutral types, natural numbers, the empty type and
    identity types, and their term relations, weakened.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Weakening.v at commit 9ca549d: wkU,
    wkURedTerm, the weakening of neutral types and of natural numbers,
    and wkIdRedTy with the weakening of its terms, here over term
    relations in place of reducibility packs.

    The file is D3's MLTTUniverses.LogicalRelation.WeakeningCases,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def, Stdlib.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.

Section WeakeningCases.
  Context `{GenericTypingProperties}.

  Variables (Γ Δ : context) (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]).

  (** ** Universes *)

  Definition URedTy_wk {l A B} (h : URedTy l Γ A B) : URedTy l Δ A⟨ρ⟩ B⟨ρ⟩ :=
    {| URedTy_level := URedTy_level h; URedTy_lt := URedTy_lt h;
       URedTy_redL := redtywf_wk ρ wfΔ (URedTy_redL h);
       URedTy_redR := redtywf_wk ρ wfΔ (URedTy_redR h) |}.

  Definition URedTm_wk {j t} (h : URedTm j Γ t) : URedTm j Δ t⟨ρ⟩.
  Proof.
    destruct h as [te red code]; exists te⟨ρ⟩.
    - exact (redtmwf_wk ρ wfΔ red).
    - apply isCode_ren; exact code.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  (** Reducibly equal codes stay so, when the relation of their level
      is stable under the weakening. *)
  Lemma UCodeEq_wk {j t u} : UCodeEq j Γ t u -> UCodeEq j Δ t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros [redL redR eq].
    destruct redL as [teL redL codeL], redR as [teR redR codeR].
    apply (Build_UCodeEq _ _ _ _
      (URedTm_wk {| URedTm_te := teL; URedTm_red := redL; URedTm_code := codeL |})
      (URedTm_wk {| URedTm_te := teR; URedTm_red := redR; URedTm_code := codeR |})).
    exact (convtm_wk ρ wfΔ eq).
  Qed.

  Lemma URedTmEq_wk {rec rec' : RedRel} {j t u} :
    (forall A B R, rec Γ A B R -> exists R', rec' Δ A⟨ρ⟩ B⟨ρ⟩ R') ->
    URedTmEq rec j Γ t u -> URedTmEq rec' j Δ t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros hrec [code rel]; constructor.
    - intros n; rewrite <- !lifts_wk; exact (UCodeEq_wk (code n)).
    - intros n m; rewrite <- !lifts_wk; destruct (rel n m) as [R hR].
      exact (hrec _ _ _ hR).
  Qed.

  (** ** Neutral types *)

  Definition neRedTy_wk {A B} (neA : neRedTy Γ A B) : neRedTy Δ A⟨ρ⟩ B⟨ρ⟩.
  Proof.
    destruct neA as [tyL tyR redL redR liftL liftR jL neL jR neR eq].
    refine {| neRedTy_tyL := tyL⟨ρ⟩; neRedTy_tyR := tyR⟨ρ⟩;
      neRedTy_levelL := jL; neRedTy_levelR := jR |}.
    - exact (redtywf_wk ρ wfΔ redL).
    - exact (redtywf_wk ρ wfΔ redR).
    - exact (eq_trans (isLift_ren _ _) liftL).
    - exact (eq_trans (isLift_ren _ _) liftR).
    - exact (convneu_wk ρ wfΔ neL).
    - exact (convneu_wk ρ wfΔ neR).
    - exact (convty_wk ρ wfΔ eq).
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma neRedTy_ty_wk {A B} (neA : neRedTy Γ A B) :
    neRedTy_ty (neRedTy_wk neA) = (neRedTy_ty neA)⟨ρ⟩.
  Proof. destruct neA; reflexivity. Qed.

  Lemma neRedTmEq_wk {ty t u} :
    neRedTmEq Γ ty t u -> neRedTmEq Δ ty⟨ρ⟩ t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros [tL tR redL redR eq].
    exact (Build_neRedTmEq _ _ _ _ tL⟨ρ⟩ tR⟨ρ⟩ (redtmwf_wk ρ wfΔ redL)
      (redtmwf_wk ρ wfΔ redR) (convneu_wk ρ wfΔ eq)).
  Qed.

  (** ** Natural numbers and the empty type *)

  Definition NatRedTy_wk {A B} (h : NatRedTy Γ A B) : NatRedTy Δ A⟨ρ⟩ B⟨ρ⟩ :=
    {| NatRedTy_redL := redtywf_wk ρ wfΔ (NatRedTy_redL _ _ _ h);
       NatRedTy_redR := redtywf_wk ρ wfΔ (NatRedTy_redR _ _ _ h) |}.

  Lemma NatRedTmEq_wk {t u} :
    NatRedTmEq Γ t u -> NatRedTmEq Δ t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    revert t u.
    apply (NatRedTmEq_mut_ind Γ (fun t u _ => NatRedTmEq Δ t⟨ρ⟩ u⟨ρ⟩)
      (fun t u _ => NatPropEq Δ t⟨ρ⟩ u⟨ρ⟩)).
    - intros t u nfL nfR redL redR eq prop ihprop.
      exact (Build_NatRedTmEq _ nfL⟨ρ⟩ nfR⟨ρ⟩ (redtmwf_wk ρ wfΔ redL)
        (redtmwf_wk ρ wfΔ redR) (convtm_wk ρ wfΔ eq) ihprop).
    - constructor.
    - intros n n' hn ihn; constructor; exact ihn.
    - intros n n' tyn tyn' hn.
      constructor; [exact (ty_wk ρ wfΔ tyn)|exact (ty_wk ρ wfΔ tyn')
        |exact (convneu_wk ρ wfΔ hn)].
  Qed.

  Definition EmptyRedTy_wk {A B} (h : EmptyRedTy Γ A B) :
    EmptyRedTy Δ A⟨ρ⟩ B⟨ρ⟩ :=
    {| EmptyRedTy_redL := redtywf_wk ρ wfΔ (EmptyRedTy_redL _ _ _ h);
       EmptyRedTy_redR := redtywf_wk ρ wfΔ (EmptyRedTy_redR _ _ _ h) |}.

  Lemma EmptyRedTmEq_wk {t u} :
    EmptyRedTmEq Γ t u -> EmptyRedTmEq Δ t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros [nfL nfR redL redR tyL tyR eq].
    econstructor; [exact (redtmwf_wk ρ wfΔ redL)|exact (redtmwf_wk ρ wfΔ redR)
      |exact (ty_wk ρ wfΔ tyL)|exact (ty_wk ρ wfΔ tyR)|exact (convneu_wk ρ wfΔ eq)].
  Qed.

  (** ** Identity types *)

  Definition IdRedTy_wk {A B} (IA : IdRedTy Γ A B) : IdRedTy Δ A⟨ρ⟩ B⟨ρ⟩ :=
    {| IdRedTy_redL := redtywf_wk ρ wfΔ (IdRedTy_redL _ _ _ IA);
       IdRedTy_redR := redtywf_wk ρ wfΔ (IdRedTy_redR _ _ _ IA);
       IdRedTy_eq := convty_wk ρ wfΔ (IdRedTy_eq _ _ _ IA) |}.

  Lemma IdRedTmEq_wk {A B} (IA : IdRedTy Γ A B) (RT RT' : term -> term -> Prop) :
    (forall t u, RT t u -> RT' t⟨ρ⟩ u⟨ρ⟩) ->
    forall t u, IdRedTmEq IA RT t u -> IdRedTmEq (IdRedTy_wk IA) RT' t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros hRT t u [nfL nfR redL redR eq prop].
    econstructor; [exact (redtmwf_wk ρ wfΔ redL)|exact (redtmwf_wk ρ wfΔ redR)
      |exact (convtm_wk ρ wfΔ eq)|].
    destruct prop as [A' A'' x x' hA' hA'' hx hx' eA eA' hl hl' hr hr'
      |n n' tyn tyn' hn].
    - constructor; cbn.
      + exact (wft_wk ρ wfΔ hA').
      + exact (wft_wk ρ wfΔ hA'').
      + exact (ty_wk ρ wfΔ hx).
      + exact (ty_wk ρ wfΔ hx').
      + exact (convty_wk ρ wfΔ eA).
      + exact (convty_wk ρ wfΔ eA').
      + apply hRT; exact hl.
      + apply hRT; exact hl'.
      + apply hRT; exact hr.
      + apply hRT; exact hr'.
    - constructor; [exact (ty_wk ρ wfΔ tyn)|exact (ty_wk ρ wfΔ tyn')
        |exact (convneu_wk ρ wfΔ hn)].
  Qed.

End WeakeningCases.
