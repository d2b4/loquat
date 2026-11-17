(** Irrelevance of the family's case of the logical relation of
    D5-Ind in its relations, generic over the terms: the term relation
    grows with the relations of the index telescope and of the
    constructors' arguments and shrinks with those of the infinitary
    domains, which it quantifies over; so equivalent relations give
    equivalent term relations, at every weakening and index list, and
    two records of one family with equivalent relations give equivalent
    relations of the case.

    Source: Written here, following LibLogRel's IdRedTmEq_irrel_impl
    (LibLogRel/LogRelIrrelevancePartsProp.v, from LogRel-Coq at commit
    9ca549d) and the experiment's IndRel_transport (the scratch
    ModelProps.v of docs/experiments/inductive-families.md, its batch
    4), by the mutual scheme of Families/LogRelIndTm.v
    (docs/plans/d5-families.md, part (i5b)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  LogRelPreludeProp.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema LogRelTele LogRelInd LogRelIndTm.

Section Irr.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {Ind : HasInd term} {Con : HasCon term}
  {App : HasApp term}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!RedType term ta}
  `{!ConvType term ta} `{!Typing term ta} `{!ConvNeuConv term ta}
  `{!ConvTerm term ta} `{!RedTerm term ta}
  {Γ : list term}.

(** [TeleRelImpl R R']: [R] relates no more than [R'], everywhere. *)
Definition TeleRelImpl (R R' : TeleRel Γ) : Prop :=
  forall Δ ρ ts us t u, R Δ ρ ts us t u -> R' Δ ρ ts us t u.

Section Impl.

Variables (d : nat) (D : decl term) (psL : list term)
  (RI RI' : TeleRel Γ) (RA RA' : nat -> TeleRel Γ) (RD RD' : nat -> nat -> TeleRel Γ)
  (hI : TeleRelImpl RI RI') (hA : forall k, TeleRelImpl (RA k) (RA' k))
  (hD : forall k r, TeleRelImpl (RD' k r) (RD k r)).

Lemma IndRedTmEq_impl :
  (forall Δ ρ is t u, IndRedTmEq d D psL RI RA RD Δ ρ is t u ->
     IndRedTmEq d D psL RI' RA' RD' Δ ρ is t u) /\
  (forall Δ ρ is t u, IndPropEq d D psL RI RA RD Δ ρ is t u ->
     IndPropEq d D psL RI' RA' RD' Δ ρ is t u).
Proof.
  apply (IndRedTmEq_IndPropEq_ind d D psL RI RA RD
    (fun Δ ρ is t u _ => IndRedTmEq d D psL RI' RA' RD' Δ ρ is t u)
    (fun Δ ρ is t u _ => IndPropEq d D psL RI' RA' RD' Δ ρ is t u)).
  - intros Δ ρ is t u nfL nfR redL redR eq _ IH; econstructor; eassumption.
  - intros Δ ρ is k c ps ps' xs xs' ys ys' hc pL pR aRel aLen rL rR lL lR _ IHfin _ IHinf.
    eapply conReq; try eassumption.
    + eapply PreRel_equiv; [|exact aRel]; intros; apply hA; assumption.
    + eapply PreRel_equiv; [|exact rL]; intros; apply hI; assumption.
    + eapply PreRel_equiv; [|exact rR]; intros; apply hI; assumption.
    + intros r T ix hr Δ' ρ' a a' h' hd.
      exact (IHinf r T ix hr Δ' ρ' a a' h' (hD _ _ _ _ _ _ _ _ hd)).
  - intros; apply neReq; assumption.
Qed.

End Impl.

(** Equivalent relations give equivalent term relations. *)
Lemma IndRedTmEq_equiv d D psL (RI RI' : TeleRel Γ) (RA RA' : nat -> TeleRel Γ)
  (RD RD' : nat -> nat -> TeleRel Γ) :
  TeleRelImpl RI RI' -> TeleRelImpl RI' RI ->
  (forall k, TeleRelImpl (RA k) (RA' k)) -> (forall k, TeleRelImpl (RA' k) (RA k)) ->
  (forall k r, TeleRelImpl (RD k r) (RD' k r)) -> (forall k r, TeleRelImpl (RD' k r) (RD k r)) ->
  forall Δ ρ is, RelEquiv (IndRedTmEq d D psL RI RA RD Δ ρ is)
    (IndRedTmEq d D psL RI' RA' RD' Δ ρ is).
Proof.
  intros hI hI' hA hA' hD hD' Δ ρ is t u; split.
  - apply (proj1 (IndRedTmEq_impl d D psL RI RI' RA RA' RD RD' hI hA hD')).
  - apply (proj1 (IndRedTmEq_impl d D psL RI' RI RA' RA RD' RD hI' hA' hD)).
Qed.

(** Two records of one family, with equivalent relations, give
    equivalent relations of the case. *)
Lemma IndRedTmEqTop_irrel {Σ A B A' B'} (IA : IndRedTy Σ Γ A B) (IA' : IndRedTy Σ Γ A' B')
  RI RI' RA RA' RD RD' :
  IndRedTy_dec IA = IndRedTy_dec IA' -> IndRedTy_decl IA = IndRedTy_decl IA' ->
  IndRedTy_parsL IA = IndRedTy_parsL IA' -> IndRedTy_idxL IA = IndRedTy_idxL IA' ->
  TeleRelImpl RI RI' -> TeleRelImpl RI' RI ->
  (forall k, TeleRelImpl (RA k) (RA' k)) -> (forall k, TeleRelImpl (RA' k) (RA k)) ->
  (forall k r, TeleRelImpl (RD k r) (RD' k r)) -> (forall k r, TeleRelImpl (RD' k r) (RD k r)) ->
  RelEquiv (IndRedTmEqTop (Con := Con) (App := App) IA RI RA RD)
    (IndRedTmEqTop (Con := Con) (App := App) IA' RI' RA' RD').
Proof.
  intros ed eD ep ei hI hI' hA hA' hD hD'; unfold IndRedTmEqTop.
  rewrite <- ed, <- eD, <- ep, <- ei.
  apply IndRedTmEq_equiv; assumption.
Qed.

End Irr.
