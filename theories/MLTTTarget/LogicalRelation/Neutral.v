(** Reflection of neutrals into D5's logical relation: convertible
    neutrals that are not lifts are related by the term relation of
    every reducible type, the decodings of such neutral codes are
    reducible types, and the last variable is reducible. With the
    relation's weakening (Weakening.v), the last variable gives the
    instance of LibLogRel's class LogRelPropLaws.RedRelWkVar, which its
    Validity*Prop.v files take.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Neutral.v at commit 9ca549d: reflectLR,
    neNfTermEq, var0conv and neu, by induction on the derivation, with
    the side condition that the neutrals are not lifts
    (NeutralCases.v). The file is D3's
    MLTTUniverses.LogicalRelation.Neutral, with the cases of unit,
    booleans and sums.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Symmetry
  Transitivity NeutralCases Weakening.
From Loquat.LibLogRel Require Import LogRelUnitBoolSumNeutralProp.
From Loquat.LibLogRel Require LogRelNeutralParamProp.
From Loquat.LibLogRel Require Import LogRelPropLaws.

Section Neutral.
  Context `{GenericTypingProperties}.

  (** LibLogRel's reflection at Π and Σ, at this system's relation. *)
  Local Notation PiRedTmEq_reflect := (LogRelNeutralParamProp.PiRedTmEq_reflect LogRel isLift
    (fun _ _ _ _ _ h => LogRel_sym h) (fun _ _ _ _ _ _ _ _ h h' => LogRel_trans h h')
    (fun _ _ _ _ h => LogRel_PER h) (fun _ => eq_refl) (fun _ _ => eq_refl)
    (fun _ _ _ _ _ h => escape h) (fun _ _ _ _ _ _ _ h r => escapeTm h r)).
  Local Notation SigRedTmEq_reflect := (LogRelNeutralParamProp.SigRedTmEq_reflect LogRel isLift
    (fun _ _ _ _ _ h => LogRel_sym h) (fun _ _ _ _ _ _ _ _ h h' => LogRel_trans h h')
    (fun _ _ _ _ h => LogRel_PER h) (fun _ => eq_refl) (fun _ => eq_refl)
    (fun _ _ _ _ _ h => escape h) (fun _ _ _ _ _ _ _ h r => escapeTm h r)).

  (** ** Reflection *)

  Theorem LogRel_reflect {l Γ A B R} :
    LogRel l Γ A B R -> Reflects Γ A R.
  Proof.
    unfold LogRel; intros h.
    induction h as [Γ A B R [j hj redA redB] hE|Γ A B R neA hE
      |Γ A B R ΠA RA RB hdom ihdom hcod ihcod hE
      |Γ A B R ΣA RA RB hdom ihdom hcod ihcod hE
      |Γ A B R [redA redB] hE|Γ A B R [redA redB] hE
      |Γ A B R IA RT hT ihT hPER hx hy hE
      |Γ A B R [redA redB] hE|Γ A B R [redA redB] hE
      |Γ A B R SA RL RR hL ihL hR ihR hE];
      intros n n' ln ln' tyn tyn' hc; apply hE.
    - exact (URedTmEq_reflect hj redA n n' ln ln' tyn tyn' hc).
    - exact (neRedTmEq_reflect neA n n' ln ln' tyn tyn' hc).
    - exact (PiRedTmEq_reflect l Γ A B ΠA RA RB hdom hcod ihdom ihcod
        n n' ln ln' tyn tyn' hc).
    - exact (SigRedTmEq_reflect l Γ A B ΣA RA RB hdom hcod ihdom ihcod
        n n' ln ln' tyn tyn' hc).
    - exact (NatRedTmEq_reflect redA n n' ln ln' tyn tyn' hc).
    - exact (EmptyRedTmEq_reflect redA n n' ln ln' tyn tyn' hc).
    - exact (IdRedTmEq_reflect IA RT n n' ln ln' tyn tyn' hc).
    - exact (UnitRedTmEq_reflect redA n n' ln ln' tyn tyn' hc).
    - exact (BoolRedTmEq_reflect BoolPos redA n n' ln ln' tyn tyn' hc).
    - exact (SumRedTmEq_reflect (@SumPos) SA RL RR n n' ln ln' tyn tyn' hc).
  Qed.

  Lemma RedTmEq_neu {l Γ A n n'} :
    [Γ ||-<l> A] -> isLift n = false -> isLift n' = false ->
    [Γ |- n : A] -> [Γ |- n' : A] -> [Γ |- n ~ n' : A] ->
    [Γ ||-<l> n ≅ n' : A].
  Proof.
    intros [R h] ln ln' tyn tyn' hc; exists R; split; [exact h|].
    exact (LogRel_reflect h n n' ln ln' tyn tyn' hc).
  Qed.

  (** ** Neutral types *)

  Lemma RedTyEq_neu {l Γ a a' j} :
    isLift a = false -> isLift a' = false ->
    [Γ |- a : U j] -> [Γ |- a' : U j] -> [Γ |- a ~ a' : U j] ->
    [Γ ||-<l> tEl a ≅ tEl a'].
  Proof.
    intros la la' ha ha' h; eexists; exact (LR_neu la la' ha ha' h).
  Qed.

  (** ** The last variable *)

  Lemma RedTmEq_var0 {l Γ A A'} :
    [Γ ,, A ||-<l> A'] -> [Γ ,, A |- A⟨↑⟩ ≅ A'] -> [Γ |- A] ->
    [Γ ,, A ||-<l> tRel 0 : A'].
  Proof.
    intros hA' conv hA.
    pose proof (ty_conv (ty_var0 hA) conv) as hv.
    exact (RedTmEq_neu (n := tRel 0) (n' := tRel 0) hA' eq_refl eq_refl hv hv
      (convneu_var hv)).
  Qed.

End Neutral.

(** The weakening of the relation and its last variable, as LibLogRel's
    class LogRelPropLaws.RedRelWkVar. *)

#[export] Instance RedRelWkVar_LR `{GenericTypingProperties} :
  RedRelWkVar RedTyEq RedTmEq := {|
  rr_ty_wk _ _ _ _ _ ρ := RedTyEq_wk ρ ;
  rr_tm_wk _ _ _ _ _ _ ρ := RedTmEq_wk ρ ;
  rr_var0 _ _ _ _ := RedTmEq_var0 |}.
