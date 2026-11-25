(** D5's logical relation is stable under well-formed weakenings:
    types related at level [l] stay related at level [l] in every
    context that weakens theirs, and terms related by the first term
    relation are related, weakened, by the second.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Weakening.v at commit 9ca549d, its wkLR
    and wkLRTm, by induction on the derivation with the lower levels by
    well-founded induction on the level, and with the term relation of
    the weakened derivation given by an existential, the relation being
    in Prop. The relation is D3's MLTTUniverses.LogicalRelation.Weakening,
    with the cases of unit, booleans and sums.

    The cases but for Π and Σ come from
    LibLogRel.LogRelWeakeningCasesProp, which follows the same file's
    wkU, wkURedTerm, the weakening of neutral types and of natural
    numbers, and wkIdRedTy with the weakening of its terms; the
    renaming laws of D5's formers that it takes are instances here.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Symmetry
  Transitivity.
From Loquat.LibLogRel Require Import LogRelUnitBoolSumCasesProp.
From Loquat.LibLogRel Require Import LogRelWeakeningCasesProp
  LogRelWeakeningParamProp.

(** The renaming laws of the formers, of the test for a code and of the
    test for a lift, which LogRelWeakeningCasesProp's cases take as
    classes, by computation on the terms. *)
#[local] Instance ClosedRen_tNat : ClosedRen tNat := fun _ => eq_refl.
#[local] Instance ClosedRen_tZero : ClosedRen tZero := fun _ => eq_refl.
#[local] Instance ClosedRen_tEmpty : ClosedRen tEmpty := fun _ => eq_refl.
#[local] Instance UnaryRen_tSucc : UnaryRen tSucc := fun _ _ => eq_refl.
#[local] Instance UnaryRen_tEl : UnaryRen tEl := fun _ _ => eq_refl.
#[local] Instance BinaryRen_tRefl : BinaryRen tRefl := fun _ _ _ => eq_refl.
#[local] Instance TernaryRen_tId : TernaryRen tId := fun _ _ _ _ => eq_refl.
#[local] Instance CodeRen_isCode : CodeRen isCode.
Proof. intros a ρ code; apply isCode_ren; exact code. Defined. (* data: a code in Set *)
#[local] Instance LiftTestRen_isLift : LiftTestRen isLift :=
  fun t ρ => isLift_ren ρ t.

Section Weakening.
  Context `{GenericTypingProperties}.

  (** What weakening says of one derivation. *)
  Definition WkAt (l : nat) (Γ : context) (A B : term)
    (R : term -> term -> Prop) : Prop :=
    forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
      exists R', LogRel l Δ A⟨ρ⟩ B⟨ρ⟩ R' /\
        (forall t u, R t u -> R' t⟨ρ⟩ u⟨ρ⟩).

  (** ** Weakening at one level, given it below *)

  Lemma LR_wk {l} :
    (forall j, j < l -> forall Γ A B R, LogRel j Γ A B R -> WkAt j Γ A B R) ->
    forall Γ A B R, LR l (LogRelBelow l) Γ A B R -> WkAt l Γ A B R.
  Proof.
    intros hlow Γ A B R h; unfold WkAt, LogRel.
    induction h as [Γ A B R hU hE|Γ A B R neA hE
      |Γ A B R ΠA RA RB hdom ihdom hcod ihcod hE
      |Γ A B R ΣA RA RB hdom ihdom hcod ihcod hE
      |Γ A B R NA hE|Γ A B R NA hE
      |Γ A B R IA RT hT ihT hPER hlhs hrhs hE
      |Γ A B R UA hE|Γ A B R BA hE
      |Γ A B R SA RL RR hL ihL hR ihR hE];
      intros Δ ρ wfΔ.
    (* Universes: the codes' decodings are weakened at the lower level. *)
    - exists (URedTmEq (LogRelBelow l (URedTy_level hU)) (URedTy_level hU) Δ).
      split.
      + apply (LRU (URedTy_wk _ _ ρ wfΔ hU)); apply RelEquiv_refl.
      + intros t u htu; apply hE in htu.
        refine (URedTmEq_wk _ _ ρ wfΔ _ htu).
        intros A' B' R0 h0.
        rewrite (LogRelBelow_lt l _ (URedTy_lt hU)) in h0 |- *.
        destruct (hlow _ (URedTy_lt hU) _ _ _ _ h0 Δ ρ wfΔ) as [R' [h' _]].
        exists R'; exact h'.
    (* Neutral types. *)
    - exists (neRedTmEq Δ (neRedTy_ty (neRedTy_wk _ _ ρ wfΔ neA))); split.
      + apply (LRne _ _ (neRedTy_wk _ _ ρ wfΔ neA)); apply RelEquiv_refl.
      + intros t u htu; apply hE in htu; rewrite neRedTy_ty_wk.
        exact (neRedTmEq_wk _ _ ρ wfΔ htu).
    (* Π and Σ: the relations of the parts are composed with [ρ]. *)
    - exists (PiRedTmEq (PiRedTy_wk _ _ ρ wfΔ ΠA) (DomRel_wk _ _ ρ RA)
        (CodRel_wk _ _ ρ RB)); split.
      + apply (LRPi _ _ (PiRedTy_wk _ _ ρ wfΔ ΠA) (DomRel_wk _ _ ρ RA)
          (CodRel_wk _ _ ρ RB)).
        * exact (dom_wk _ _ ρ wfΔ (wk_prod' _ _ ρ) ΠA RA _ hdom).
        * exact (cod_wk _ _ ρ wfΔ (wk_prod' _ _ ρ) ΠA RA RB _ hcod).
        * apply RelEquiv_refl.
      + intros t u htu; apply hE in htu.
        exact (PiRedTmEq_wk _ _ ρ wfΔ ΠA RA RB t u htu).
    - exists (SigRedTmEq (SigRedTy_wk _ _ ρ wfΔ ΣA) (DomRel_wk _ _ ρ RA)
        (CodRel_wk _ _ ρ RB)); split.
      + apply (LRSig _ _ (SigRedTy_wk _ _ ρ wfΔ ΣA) (DomRel_wk _ _ ρ RA)
          (CodRel_wk _ _ ρ RB)).
        * exact (dom_wk _ _ ρ wfΔ (wk_sig' _ _ ρ) ΣA RA _ hdom).
        * exact (cod_wk _ _ ρ wfΔ (wk_sig' _ _ ρ) ΣA RA RB _ hcod).
        * apply RelEquiv_refl.
      + intros t u htu; apply hE in htu.
        exact (SigRedTmEq_wk _ _ ρ wfΔ ΣA RA RB t u htu).
    (* Natural numbers and the empty type. *)
    - exists (NatRedTmEq Δ); split.
      + apply (LRNat _ _ (NatRedTy_wk _ _ ρ wfΔ NA)); apply RelEquiv_refl.
      + intros t u htu; apply hE in htu; exact (NatRedTmEq_wk _ _ ρ wfΔ htu).
    - exists (EmptyRedTmEq Δ); split.
      + apply (LREmpty _ _ (EmptyRedTy_wk _ _ ρ wfΔ NA)); apply RelEquiv_refl.
      + intros t u htu; apply hE in htu; exact (EmptyRedTmEq_wk _ _ ρ wfΔ htu).
    (* Identity types: the carrier by induction; its weakened relation is
       a partial equivalence, since the carrier is related to itself by
       symmetry and transitivity. *)
    - destruct (ihT Δ ρ wfΔ) as [RT' [hT' hRT']].
      assert (hPER' : RelationClasses.PER RT')
        by exact (LogRel_PER (proj1 (LogRel_trans hT' (LogRel_sym hT')))).
      exists (IdRedTmEq (IdRedTy_wk _ _ ρ wfΔ IA) RT'); split.
      + apply (LRId _ _ (IdRedTy_wk _ _ ρ wfΔ IA) RT' hT' hPER').
        * apply hRT'; exact hlhs.
        * apply hRT'; exact hrhs.
        * apply RelEquiv_refl.
      + intros t u htu; apply hE in htu.
        exact (IdRedTmEq_wk _ _ ρ wfΔ IA RT RT' hRT' t u htu).
    (* Unit and booleans. *)
    - exists (UnitRedTmEq Δ); split.
      + apply (LRUnit _ _ (UnitRedTy_wk _ _ ρ wfΔ UA)); apply RelEquiv_refl.
      + intros t u htu; apply hE in htu; exact (UnitRedTmEq_wk _ _ ρ wfΔ htu).
    - exists (BoolRedTmEq Δ); split.
      + apply (LRBool _ _ (BoolRedTy_wk _ _ ρ wfΔ BA)); apply RelEquiv_refl.
      + intros t u htu; apply hE in htu; exact (BoolRedTmEq_wk _ _ ρ wfΔ htu).
    (* Sums: the summands by induction, as the carrier of an identity
       type. *)
    - destruct (ihL Δ ρ wfΔ) as [RL' [hL' hRL']].
      destruct (ihR Δ ρ wfΔ) as [RR' [hR' hRR']].
      exists (SumRedTmEq (SumRedTy_wk _ _ ρ wfΔ SA) RL' RR'); split.
      + apply (LRSum _ _ (SumRedTy_wk _ _ ρ wfΔ SA) RL' RR' hL' hR').
        apply RelEquiv_refl.
      + intros t u htu; apply hE in htu.
        exact (SumRedTmEq_wk _ _ ρ wfΔ SA RL RL' RR RR' hRL' hRR' t u htu).
  Qed.

  (** ** Weakening *)

  Theorem LogRel_wk {l Γ Δ A B R} (ρ : Δ ≤ Γ) :
    [|- Δ] -> LogRel l Γ A B R ->
    exists R', LogRel l Δ A⟨ρ⟩ B⟨ρ⟩ R' /\
      (forall t u, R t u -> R' t⟨ρ⟩ u⟨ρ⟩).
  Proof.
    intros wfΔ h; revert Γ A B R h Δ ρ wfΔ.
    induction l as [l ih] using lt_wf_ind.
    intros Γ A B R h; apply (LR_wk (l := l)); [|exact h].
    intros j hj; exact (ih j hj).
  Qed.

  Lemma RedTyEq_wk {l Γ Δ A B} (ρ : Δ ≤ Γ) :
    [|- Δ] -> [Γ ||-<l> A ≅ B] -> [Δ ||-<l> A⟨ρ⟩ ≅ B⟨ρ⟩].
  Proof.
    intros wfΔ [R h]; destruct (LogRel_wk ρ wfΔ h) as [R' [h' _]].
    exists R'; exact h'.
  Qed.

  Lemma RedTmEq_wk {l Γ Δ t u A} (ρ : Δ ≤ Γ) :
    [|- Δ] -> [Γ ||-<l> t ≅ u : A] -> [Δ ||-<l> t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩].
  Proof.
    intros wfΔ [R [h htu]]; destruct (LogRel_wk ρ wfΔ h) as [R' [h' hR']].
    exists R'; split; [exact h'|]; apply hR'; exact htu.
  Qed.

End Weakening.
