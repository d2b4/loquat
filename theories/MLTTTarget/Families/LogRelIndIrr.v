(** Irrelevance of the family's case of the logical relation of
    D5-Ind, generic over the terms. The term relation grows with the
    relations of the index telescope and of the constructors' arguments
    and shrinks with those of the infinitary domains, which it
    quantifies over; each needs to agree only where the case's premises
    (Families/LogRelInd.v's IndRedAdequate) give the relation a type,
    which is where the irrelevance of a reducibility relation can say
    anything of it: in a well-formed context, at a prefix related along
    its telescope and shorter than it, the index telescope's length
    being that of every constructor's return indices. So relations
    agreeing there give equivalent term relations, at every weakening
    and index list; and two records of one left type are of one family,
    by the reduction's determinism and the former's injectivity, so
    they give equivalent relations of the case.

    Source: Written here, following LibLogRel's IdRedTmEq_irrel_impl
    (LibLogRel/LogRelIrrelevancePartsProp.v, from LogRel-Coq at commit
    9ca549d) and the experiment's IndRel_transport (the scratch
    ModelProps.v of docs/experiments/inductive-families.md, its batch
    4), by the mutual scheme of Families/LogRelIndTm.v
    (docs/plans/d5-families.md, part (i5b)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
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

(** Where the case's premises give its relations a type: [IdxImpl D RI
    RI'], [RI] relates no more than [RI'] at the prefixes of the index
    telescope related at [RI] and shorter than it; [ArgImpl], the same
    for each constructor's non-recursive arguments; [DomImpl D RA RD
    RD'], [RD] relates no more than [RD'] at each infinitary argument
    and each full prefix of arguments related at [RA]. *)
Definition IdxImpl (D : decl term) (RI RI' : TeleRel Γ) : Prop :=
  forall Δ (ρ : Δ ≤ Γ) ts us t u, [ |- Δ ] -> length ts < length (d_idx D) ->
    PreRel RI ρ ts us -> RI Δ ρ ts us t u -> RI' Δ ρ ts us t u.

Definition ArgImpl (D : decl term) (RA RA' : nat -> TeleRel Γ) : Prop :=
  forall k c Δ (ρ : Δ ≤ Γ) ts us t u, nth_error (d_ctors D) k = Some c -> [ |- Δ ] ->
    length ts < length (c_args c) ->
    PreRel (RA k) ρ ts us -> RA k Δ ρ ts us t u -> RA' k Δ ρ ts us t u.

Definition DomImpl (D : decl term) (RA : nat -> TeleRel Γ) (RD RD' : nat -> nat -> TeleRel Γ) :
  Prop :=
  forall k c r T ix Δ (ρ : Δ ≤ Γ) xs xs' a a', nth_error (d_ctors D) k = Some c ->
    nth_error (c_recs c) r = Some (Some T, ix) -> [ |- Δ ] ->
    PreRel (RA k) ρ xs xs' -> length xs = length (c_args c) ->
    RD k r Δ ρ xs xs' a a' -> RD' k r Δ ρ xs xs' a a'.

(** Every constructor returns as many indices as the family has, as a
    well-formed declaration's do. *)
Definition RetLen (D : decl term) : Prop :=
  forall k c, nth_error (d_ctors D) k = Some c -> length (c_ret c) = length (d_idx D).

Section Impl.

Variables (d : nat) (D : decl term) (psL : list term)
  (RI RI' : TeleRel Γ) (RA RA' : nat -> TeleRel Γ) (RD RD' : nat -> nat -> TeleRel Γ)
  (hret : RetLen D) (hI : IdxImpl D RI RI') (hA : ArgImpl D RA RA')
  (hD : DomImpl D RA RD' RD).

Lemma IndRedTmEq_impl :
  (forall Δ ρ is t u, IndRedTmEq d D psL RI RA RD Δ ρ is t u -> [ |- Δ ] ->
     IndRedTmEq d D psL RI' RA' RD' Δ ρ is t u) /\
  (forall Δ ρ is t u, IndPropEq d D psL RI RA RD Δ ρ is t u -> [ |- Δ ] ->
     IndPropEq d D psL RI' RA' RD' Δ ρ is t u).
Proof.
  apply (IndRedTmEq_IndPropEq_ind d D psL RI RA RD
    (fun Δ ρ is t u _ => [ |- Δ ] -> IndRedTmEq d D psL RI' RA' RD' Δ ρ is t u)
    (fun Δ ρ is t u _ => [ |- Δ ] -> IndPropEq d D psL RI' RA' RD' Δ ρ is t u)).
  - intros Δ ρ is t u nfL nfR redL redR eq _ IH hΔ; econstructor; eauto.
  - intros Δ ρ is k c ps ps' xs xs' ys ys' hc pL pR aRel aWk aLen rL rR lL lR
      _ IHfin _ IHinf hΔ.
    eapply conReq; try eassumption.
    + eapply (PreRel_impl_lt _ _ ρ (length (c_args c))); [|exact aRel|lia].
      intros ts us t u hn hp r; exact (hA k c Δ ρ ts us t u hc hΔ hn hp r).
    + intros Δ' ρ' h'.
      eapply (PreRel_impl_lt _ _ (ρ' ∘w ρ) (length (c_args c))); [|exact (aWk Δ' ρ' h')|].
      * intros ts us t u hn hp r; exact (hA k c Δ' (ρ' ∘w ρ) ts us t u hc h' hn hp r).
      * rewrite length_map; lia.
    + eapply (PreRel_impl_lt _ _ ρ (length (d_idx D))); [|exact rL|].
      * intros ts us t u hn hp r; exact (hI Δ ρ ts us t u hΔ hn hp r).
      * erewrite PreRel_length by exact rL; now rewrite length_map, (hret k c hc).
    + eapply (PreRel_impl_lt _ _ ρ (length (d_idx D))); [|exact rR|].
      * intros ts us t u hn hp r; exact (hI Δ ρ ts us t u hΔ hn hp r).
      * erewrite PreRel_length by exact rR; now rewrite length_map, (hret k c hc).
    + intros r ix hr; exact (IHfin r ix hr hΔ).
    + intros r T ix hr Δ' ρ' a a' h' hd.
      apply (IHinf r T ix hr Δ' ρ' a a' h'); [|exact h'].
      eapply (hD k c r T ix); [exact hc|exact hr|exact h'|exact (aWk Δ' ρ' h')| |exact hd].
      now rewrite length_map.
  - intros; apply neReq; assumption.
Qed.

End Impl.

(** Relations agreeing where the case's premises give them a type give
    equivalent term relations. *)
Lemma IndRedTmEq_equiv d D psL (RI RI' : TeleRel Γ) (RA RA' : nat -> TeleRel Γ)
  (RD RD' : nat -> nat -> TeleRel Γ) :
  RetLen D -> IdxImpl D RI RI' -> IdxImpl D RI' RI -> ArgImpl D RA RA' -> ArgImpl D RA' RA ->
  DomImpl D RA RD' RD -> DomImpl D RA' RD RD' ->
  forall Δ ρ is, [ |- Δ ] -> RelEquiv (IndRedTmEq d D psL RI RA RD Δ ρ is)
    (IndRedTmEq d D psL RI' RA' RD' Δ ρ is).
Proof.
  intros hret hI hI' hA hA' hD hD' Δ ρ is hΔ t u; split; intros h.
  - exact (proj1 (IndRedTmEq_impl d D psL RI RI' RA RA' RD RD' hret hI hA hD) _ _ _ _ _ h hΔ).
  - exact (proj1 (IndRedTmEq_impl d D psL RI' RI RA' RA RD' RD hret hI' hA' hD') _ _ _ _ _ h hΔ).
Qed.

(** Two records of one family, with relations agreeing where the case's
    premises give them a type, give equivalent relations of the case. *)
Lemma IndRedTmEqTop_irrel {Σ A B A' B'} (IA : IndRedTy Σ Γ A B) (IA' : IndRedTy Σ Γ A' B')
  RI RI' RA RA' RD RD' :
  [ |- Γ ] ->
  IndRedTy_dec IA = IndRedTy_dec IA' -> IndRedTy_decl IA = IndRedTy_decl IA' ->
  IndRedTy_parsL IA = IndRedTy_parsL IA' -> IndRedTy_idxL IA = IndRedTy_idxL IA' ->
  let D := IndRedTy_decl IA in
  RetLen D -> IdxImpl D RI RI' -> IdxImpl D RI' RI -> ArgImpl D RA RA' -> ArgImpl D RA' RA ->
  DomImpl D RA RD' RD -> DomImpl D RA' RD RD' ->
  RelEquiv (IndRedTmEqTop (Con := Con) (App := App) IA RI RA RD)
    (IndRedTmEqTop (Con := Con) (App := App) IA' RI' RA' RD').
Proof.
  intros hΓ ed eD ep ei D; unfold IndRedTmEqTop.
  rewrite <- ed, <- eD, <- ep, <- ei.
  intros; apply IndRedTmEq_equiv; assumption.
Qed.

(** Two records of one left type are of one family: its declaration,
    left parameters and left indices, when the reduction to weak-head
    normal forms is deterministic and the former is injective. *)
Lemma IndRedTy_left_eq {Σ A B B'} (IA : IndRedTy Σ Γ A B) (IA' : IndRedTy Σ Γ A B') :
  (forall d ps is d' ps' is', [Γ |- A :⤳*: Ind d ps is] -> [Γ |- A :⤳*: Ind d' ps' is'] ->
     Ind d ps is = Ind d' ps' is') ->
  (forall d ps is d' ps' is', Ind d ps is = Ind d' ps' is' -> d = d' /\ ps = ps' /\ is = is') ->
  IndRedTy_dec IA = IndRedTy_dec IA' /\ IndRedTy_decl IA = IndRedTy_decl IA' /\
  IndRedTy_parsL IA = IndRedTy_parsL IA' /\ IndRedTy_idxL IA = IndRedTy_idxL IA'.
Proof.
  intros hdet hinj.
  destruct (hinj _ _ _ _ _ _
    (hdet _ _ _ _ _ _ (IndRedTy_redL _ _ _ _ IA) (IndRedTy_redL _ _ _ _ IA'))) as (ed & ep & ei).
  pose proof (IndRedTy_lookup _ _ _ _ IA) as l; pose proof (IndRedTy_lookup _ _ _ _ IA') as l'.
  rewrite ed, l' in l; injection l as eD.
  repeat split; congruence.
Qed.

End Irr.
