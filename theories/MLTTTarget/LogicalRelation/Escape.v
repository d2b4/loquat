(** Escape for D5's logical relation: reducibly convertible types are
    well-formed and convertible, and reducibly equal terms are well-typed
    and convertible. The relation is in [Prop] and the judgments in
    [Set], so the judgments come out under [inhabited].

    The cases it shares with D3 are LibLogRel.LogRelEscapeCasesProp's,
    at this system's formers.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Escape.v at commit 9ca549d, its escape and
    escapeEqTerm, proved here by cases on the relation without its
    access to weak-head normal forms.
    The proof is D3's MLTTUniverses.LogicalRelation.Escape, with the
    cases of unit, booleans and sums.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.LibLogRel Require Import LogRelEscapeCasesProp.

Section Escape.
  Context `{GenericTypingProperties}.

  (** ** Escape *)

  (** Escape holds at any level and for any relation of the lower
      levels, since no case looks into them. The cases shared with
      D3 are LibLogRel.LogRelEscapeCasesProp's, at this system's
      conversions of its formers and its positive types. *)
  Lemma escape {l rec Γ A B R} :
    LR l rec Γ A B R -> inhabited (TypeConvWf Γ A B).
  Proof.
    intros h; destruct h as [???? hU|???? hne|???? ΠA|???? ΣA|???? NA|???? NA|???? IA|???? []|???? []|???? [] ??];
      constructor.
    - exact (escape_U (fun _ _ h => convty_uni h) hU).
    - exact (escape_ne hne).
    - exact (escape_param ΠA).
    - exact (escape_param ΣA).
    - exact (escape_Nat (fun _ h => convty_nat h) NA).
    - exact (escape_Empty (fun _ h => convty_empty h) NA).
    - exact (escape_Id IA).
    (* Unit, booleans and sums. *)
    - eapply escape_red_ty; [eassumption|eassumption|].
      eapply convty_unit; eapply wfc_wft, tyr_wf_l; eassumption.
    - eapply escape_red_ty; [eassumption|eassumption|].
      eapply convty_bool; eapply wfc_wft, tyr_wf_l; eassumption.
    - eapply escape_red_ty; eassumption.
  Qed.

  Lemma escapeTm {l rec Γ A B R t u} :
    LR l rec Γ A B R -> R t u -> inhabited (TermConvWf Γ A t u).
  Proof.
    intros h hR; destruct h as [???? hU hE|???? hne hE
      |???? ΠA ?? ?? hE|???? ΣA ?? ?? hE|???? NA hE|???? NA hE
      |???? IA RT ???? hE|???? [redA] hE|???? [redA] hE|???? SA ?? ?? hE].
    all: apply hE in hR.
    - exact (escapeTm_U (fun _ _ h => convty_uni h) hU hR).
    - exact (escapeTm_ne (fun _ _ _ _ h => convty_el h) (fun _ => UnivPos)
        (fun _ w hl => NePos (whne_tEl w hl)) hne hR).
    - destruct hR as [nfL nfR redt redu ?? htu]; exact (escapeTm_param ΠA redt redu htu).
    - destruct hR as [nfL nfR redt redu ?? htu]; exact (escapeTm_param ΣA redt redu htu).
    - exact (escapeTm_Nat (fun _ h => convty_nat h) NA hR).
    - exact (escapeTm_Empty (fun _ h => convty_empty h) EmptyPos NA hR).
    - destruct hR as [nfL nfR redt redu htu]; exact (escapeTm_Id IA redt redu htu).
    (* Unit: η gives the conversion from the typing of the reducts. *)
    - destruct hR as [nfL nfR redt redu ??]; constructor.
      eapply escape_red_tm; [exact redA| |exact redt|exact redu|].
      + eapply convty_unit; eapply wfc_wft, tyr_wf_l; eassumption.
      + eapply convtm_eta_unit; eapply tmr_wf_r; eassumption.
    - destruct hR as [nfL nfR redt redu htu]; constructor.
      eapply escape_red_tm; [exact redA| |exact redt|exact redu|exact htu].
      eapply convty_bool; eapply wfc_wft, tyr_wf_l; eassumption.
    - destruct hR as [nfL nfR redt redu htu]; constructor.
      eapply escape_red_tm;
        [exact (SumRedTy_redL _ _ _ SA)| |exact redt|exact redu|exact htu].
      etransitivity;
        [exact (SumRedTy_eq _ _ _ SA)|symmetry; exact (SumRedTy_eq _ _ _ SA)].
  Qed.

  (** The same at the relation of each level. *)
  Lemma escape_RedTyEq {l Γ A B} :
    [Γ ||-<l> A ≅ B] -> inhabited (TypeConvWf Γ A B).
  Proof. intros [R h]; exact (escape h). Qed.

  Lemma escape_RedTmEq {l Γ t u A} :
    [Γ ||-<l> t ≅ u : A] -> inhabited (TermConvWf Γ A t u).
  Proof. intros [R [h hR]]; exact (escapeTm h hR). Qed.

End Escape.
