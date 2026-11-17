(** The first laws of the family's case of the logical relation of
    D5-Ind, generic over the terms, as LibLogRel's cases have them:
    escape, both types well-formed and convertible and related terms
    well-typed and convertible; the reflection of neutrals, two
    convertible neutrals of the family related; and closure under
    reduction, of the left type and of the left term. The family's
    neutrals' conversion at the family's former is a hypothesis, as
    the positive types' is in LibLogRel's cases.

    Source: Written here, following LibLogRel's escape_Id and
    escapeTm_Id (LibLogRel/LogRelEscapeCasesProp.v), IdRedTmEq_reflect
    (LogRelNeutralCasesProp.v), and IdRedTy_redSubst, IdRedTmEq_redSubst
    and IdRedTmEq_redSubstTm (LogRelReductionCasesProp.v), which follow
    LogRel-Coq at commit 9ca549d (docs/plans/d5-families.md, part
    (i5a)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  GenericProperties TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  ConvNeuBaseProperties RedTypeProperties RedTermBaseProperties
  LogRelPreludeProp LogRelNeutralParamProp LogRelNeutralCasesProp LogRelEscapeCasesProp.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema LogRelTele LogRelInd LogRelIndTm.

Section IndBase.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {whne : term -> Type}
  {isLift : term -> bool} {red : term -> term -> Set}
  {Ind : HasInd term} {Con : HasCon term} {App : HasApp term}
  `{ta : tag}
  `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  `{!RedType term ta} `{!RedTerm term ta}
  `{!WfContextProperties (term := term) (ta := ta)}
  `{!TypingBaseProperties (term := term) (ta := ta)}
  `{!ConvTypeBaseProperties (term := term) (ta := ta)}
  `{!ConvTermBaseProperties (term := term) (ta := ta)}
  `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
  `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
  `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
  (Σ : fsig term).

(** Convertible neutrals of a family's former are convertible terms,
    as LibLogRel's convtm_convneu gives at a positive type. *)
Hypothesis convtm_convneu_Ind : forall Γ n n' d ps is,
  [Γ |- n ~ n' : Ind d ps is] -> [Γ |- n ≅ n' : Ind d ps is].

Section Fixed.

Variables (Γ : list term) (A B : term) (IA : IndRedTy Σ Γ A B)
  (RI : TeleRel Γ) (RA : nat -> TeleRel Γ) (RD : nat -> nat -> TeleRel Γ).

Local Notation R := (IndRedTmEqTop (Con := Con) (App := App) IA RI RA RD).

(** A related pair's normal forms, at any weakening and indices. *)
Lemma IndRedTmEq_whnf {d D psL Δ} {ρ : Δ ≤ Γ} {is t u} :
  IndRedTmEq (Con := Con) (App := App) d D psL RI RA RD Δ ρ is t u ->
  exists nfL nfR, inhabited [Δ |- t :⤳*: nfL : tyAt d psL ρ is] /\
    inhabited [Δ |- u :⤳*: nfR : tyAt d psL ρ is] /\
    inhabited [Δ |- nfL ≅ nfR : tyAt d psL ρ is] /\
    IndPropEq (Con := Con) (App := App) d D psL RI RA RD Δ ρ is nfL nfR.
Proof.
  intros [? ? ? ? ? nfL nfR redt redu eq prop].
  exists nfL, nfR; split; [exact (inhabits redt)|].
  split; [exact (inhabits redu)|]; split; [exact (inhabits eq)|exact prop].
Qed.

(** The left type is convertible to the family's former. *)
Lemma IndRedTy_conv_out : [Γ |- A ≅ IndRedTy_outTy IA].
Proof. exact (red_whnf_conv (IndRedTy_redL _ _ _ _ IA) (IndRedTy_eq _ _ _ _ IA)). Qed.

(** ** Escape *)

Lemma escape_Ind : TypeConvWf Γ A B.
Proof.
  eapply escape_red_ty;
    [exact (IndRedTy_redL _ _ _ _ IA)|exact (IndRedTy_redR _ _ _ _ IA)|exact (IndRedTy_eq _ _ _ _ IA)].
Qed.

Lemma escapeTm_Ind {t u} : R t u -> inhabited (TermConvWf Γ A t u).
Proof.
  intros h; destruct (IndRedTmEq_whnf h) as (nfL & nfR & [redt] & [redu] & [eq] & _).
  rewrite tyAt_id in redt, redu, eq; constructor.
  eapply escape_red_tm; [exact (IndRedTy_redL _ _ _ _ IA)| |exact redt|exact redu|exact eq].
  etransitivity; [exact (IndRedTy_eq _ _ _ _ IA)|symmetry; exact (IndRedTy_eq _ _ _ _ IA)].
Qed.

(** ** Neutrals *)

Lemma IndRedTmEq_reflect : Reflects isLift Γ A R.
Proof.
  intros n n' _ _ tyn tyn' h.
  pose proof IndRedTy_conv_out as hA.
  pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
  pose proof (convneu_conv h hA) as hc.
  unfold IndRedTmEqTop; rewrite <- tyAt_id in hn, hn', hc.
  econstructor; [exact (redtmwf_refl hn)|exact (redtmwf_refl hn')| |].
  - apply convtm_convneu_Ind; exact hc.
  - constructor; assumption.
Qed.

(** ** Reduction *)

(** The left term may be replaced by one that reduces to it. *)
Lemma IndRedTmEq_redSubstTm {t u v} : R u v -> [Γ |- t ⤳* u : A] -> R t v.
Proof.
  intros h hred; destruct (IndRedTmEq_whnf h) as (nfL & nfR & [redt] & [redu] & [eq] & prop).
  econstructor; [|exact redu|exact eq|exact prop].
  eapply red_redtmwf_trans; [|exact hred|exact redt].
  rewrite tyAt_id; exact IndRedTy_conv_out.
Qed.

End Fixed.

(** The left type may be replaced by one that reduces to it, with the
    same term relation. *)
Definition IndRedTy_redSubst {Γ A A' B} (h : IndRedTy Σ Γ A B) (hred : [Γ |- A' ⤳* A]) :
  IndRedTy Σ Γ A' B :=
  {| IndRedTy_lookup := IndRedTy_lookup _ _ _ _ h ;
     IndRedTy_redL := red_redtywf_trans hred (IndRedTy_redL _ _ _ _ h) ;
     IndRedTy_redR := IndRedTy_redR _ _ _ _ h ;
     IndRedTy_eq := IndRedTy_eq _ _ _ _ h |}.

Lemma IndRedTmEq_redSubst {Γ A A' B} (h : IndRedTy Σ Γ A B) (hred : [Γ |- A' ⤳* A])
  RI RA RD :
  RelEquiv (IndRedTmEqTop (Con := Con) (App := App) h RI RA RD)
    (IndRedTmEqTop (Con := Con) (App := App) (IndRedTy_redSubst h hred) RI RA RD).
Proof. intros t u; split; exact (fun h => h). Qed.

End IndBase.
