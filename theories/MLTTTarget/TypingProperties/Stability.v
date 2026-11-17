(** Stability of the declarative judgments of D5 under context
    conversion, with the well-formedness of the contexts as premises:
    D5's boundary lemmas for conversions are [inhabited] statements, so
    the premises stand in for them and the results stay derivations.
    Also reflexivity, symmetry and transitivity of context conversion,
    the variables of convertible contexts, the conversion
    of the last type of a context, and the type of the successor case
    of the recursor. The versions without the premises, as [inhabited]
    statements, are in MLTTTarget.TypingProperties.ConvCtx.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/SubstConsequences.v at commit 9ca549d,
    ctx_refl, conv_well_subst1, _stability1 and _conv_well_subst and
    its sections Stability and ElimSuccHyp, as adapted for D2 in
    MLTTSigmaId.TypingProperties.SubstConsequences and
    MLTTSigmaId.TypingProperties.Stability; here they follow from D5's
    substitution theorem, by induction on derivations, so they take no
    class of properties as a parameter. All but the section ElimSuccHyp
    are instances of LibLogRel's SubstStability, where their proofs
    are, generic over the terms.

    The file is D3's MLTTUniverses.TypingProperties.Stability,
    unchanged but for its imports, which give D5's judgments.

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTTarget.TypingProperties Require Import
  WeakDeclarativeInstance SubstitutionBasics Substitution.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

From Loquat.LibLogRel Require SubstStability.

(** The library's hypotheses at the declarative rules and D3's
    substitution theorem. *)
Local Notation h_var := (fun _ _ _ wfΓ hin => wfVar wfΓ hin).
Local Notation h_cons := SubstitutionBasics.h_cons.
Local Notation h_refl := (fun _ _ h => TypeRefl h).
Local Notation h_ty :=
  (fun _ _ _ _ wfΔ hσ h => fst (snd typing_subst) _ _ h _ _ wfΔ hσ).
Local Notation h_tm :=
  (fun _ _ _ _ _ wfΔ hσ h => fst (snd (snd typing_subst)) _ _ _ h _ _ wfΔ hσ).
Local Notation h_tyeq :=
  (fun _ _ _ _ _ wfΔ hσ h =>
    fst (snd (snd (snd typing_subst))) _ _ _ h _ _ wfΔ hσ).
Local Notation h_tmeq :=
  (fun _ _ _ _ _ _ wfΔ hσ h =>
    snd (snd (snd (snd typing_subst))) _ _ _ _ h _ _ wfΔ hσ).
Local Notation Stab X :=
  (X h_var h_cons h_refl h_ty h_tm h_tyeq h_tmeq).
Local Notation Basic X := (X h_var h_cons h_refl).

(** ** The identity substitution between convertible contexts *)

Lemma ctx_refl Γ :
  [|- Γ] ->
  [|- Γ ≅ Γ].
Proof. exact (Basic SubstStability.ctx_refl). Qed.

Lemma _conv_well_subst (Γ Δ : context) :
  [|- Γ] ->
  [ |- Γ ≅ Δ] ->
  [Γ |-s tRel : Δ].
Proof. exact (Basic SubstStability.conv_well_subst). Qed.

Lemma conv_well_subst1 (Γ : context) A A' :
  [Γ |- A] ->
  [Γ |- A ≅ A'] ->
  [Γ,, A |-s tRel : Γ,, A'].
Proof. exact (Basic SubstStability.conv_well_subst1). Qed.

(** ** Stability *)

Section Stability.

  Let PCon (Γ : context) := True.
  Let PTy (Γ : context) (A : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- A].
  Let PTm (Γ : context) (A t : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- t : A].
  Let PTyEq (Γ : context) (A B : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- A ≅ B].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- t ≅ u : A].

  Theorem _stability : WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq.
  Proof.
    red; prod_splitter.
    - intros; exact I.
    - intros * h; exact (Stab SubstStability.stability_ty h).
    - intros * h; exact (Stab SubstStability.stability_tm h).
    - intros * h; exact (Stab SubstStability.stability_tyeq h).
    - intros * h; exact (Stab SubstStability.stability_tmeq h).
  Qed.

  Definition _convCtxSym {Γ Δ} : [|- Δ] -> [|- Γ] -> [|- Δ ≅ Γ] -> [|- Γ ≅ Δ].
  Proof. exact (Stab SubstStability.conv_ctx_sym). Qed.

End Stability.

(** Transitivity of context conversion and the variables of convertible
    contexts, with redundant hypotheses on the well-formed contexts. *)
Lemma _convCtxTrans {Γ1 Γ2 Γ3} : [|- Γ1] -> [|- Γ1 ≅ Γ2] -> [|- Γ2 ≅ Γ3] -> [|- Γ1 ≅ Γ3].
Proof. exact (Stab SubstStability.conv_ctx_trans). Qed.

Lemma _in_ctx_conv_r {Γ' Γ n decl} : [|- Γ'] -> [|- Γ' ≅ Γ] -> in_ctx Γ n decl ->
  ∑ decl', (in_ctx Γ' n decl') × [Γ' |- decl' ≅ decl].
Proof. exact (Basic SubstStability.in_ctx_conv_r). Qed.

(** Changing the last type of a context to a convertible one. *)
Theorem _stability1 (Γ : context) A A' :
  [Γ |- A] ->
  [Γ |- A ≅ A'] ->
  (forall (T : term), [Γ,, A' |-[de] T] -> [Γ,, A |-[de] T])
  × (forall (T t : term), [Γ,, A' |-[ de ] t : T] -> [Γ,, A |-[de] t : T])
  × (forall (T T' : term), [Γ,, A' |-[ de ] T ≅ T'] -> [Γ,, A |-[de] T ≅ T'])
  × (forall (T t u : term),
        [Γ,, A' |-[ de ] t ≅ u : T] -> [Γ,, A |-[de] t ≅ u : T]).
Proof. exact (Stab SubstStability.stability1). Qed.

(** ** The successor case of the recursor *)

Lemma elimSuccHyp_well_subst Γ :
  [|- Γ] ->
  [Γ,, tNat |-s ((tSucc (tRel 0)) .: (↑ >> tRel)) : Γ,, tNat].
Proof.
  intros HΓ.
  econstructor.
  - bsimpl.
    eapply well_subst_ext.
    2: eapply well_subst_up.
    3: eapply id_subst ; tea.
    2: now econstructor.
    now bsimpl.
  - cbn.
    econstructor.
    eapply typing_meta_conv.
    1: now do 2 econstructor ; tea ; econstructor.
    reflexivity.
Qed.

Lemma elimSuccHypTy_ty Γ P :
  [|- Γ] ->
  [Γ,, tNat |- P] ->
  [Γ |-[ de ] elimSuccHypTy P].
Proof.
  intros HΓ HP.
  destruct typing_subst as (_ & hty & _).
  unfold elimSuccHypTy.
  econstructor.
  1: now econstructor.
  eapply wft_simple_arr.
  1: now eapply HP.
  eapply hty ; eauto.
  1: gen_typing.
  now eapply elimSuccHyp_well_subst.
Qed.

Lemma elimSuccHypTy_conv Γ P P' :
  [|- Γ] ->
  [Γ,, tNat |- P] ->
  [Γ,, tNat |- P ≅ P' ] ->
  [Γ |- elimSuccHypTy P ≅ elimSuccHypTy P'].
Proof.
  intros HΓ HP HPP'.
  destruct typing_subst as (_ & _ & _ & htyeq & _).
  unfold elimSuccHypTy.
  constructor.
  2: constructor.
  1-2: now constructor.
  eapply convty_simple_arr; tea.
  eapply htyeq ; tea.
  1: gen_typing.
  now eapply elimSuccHyp_well_subst.
Qed.
