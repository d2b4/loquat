(** Transitivity of the family's case of the logical relation of D5-Ind,
    generic over the terms: the data [IndRedTy] of two types composed,
    the first's family at its left parameters and indices with the
    second's right ones; the case's premises at the composed data, from
    the premises of both and the reducibility relation's transitivity at
    the first's instances; and the term relations composed, the
    composite related at the first type's relations. The relation
    depends on the left type only, as D5's do, so a constructor's
    arguments, return indices and recursive arguments are related
    through the relations of the first type, which agree with the
    second's at the lists both relate; an infinitary argument's
    hypothesis, at two points related at the first type's domain
    relation, goes through the left point on both sides. The term
    relation's inversions are those of Families/LogRelIndInv.v.

    Source: Written here, following LibLogRel's IdRedTy_trans,
    IdPropEq_trans and IdRedTmEq_trans (LibLogRel/LogRelTransitivityCasesProp.v)
    and PiRedTmEq_trans (LibLogRel/LogRelTransitivityParamProp.v),
    adapted from LogRel-Coq at commit 9ca549d (its transIdRedTmEq and
    transΠ), by the mutual scheme of Families/LogRelIndTm.v, as
    Families/LogRelIndSym.v proves symmetry (docs/plans/d5-families.md,
    part (i5b)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia CRelationClasses.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  ConvNeuBaseProperties RedTermBaseProperties GenericDeterminism LogRelPreludeProp
  LogRelTransitivityParamProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema Congruence LogRelTele LogRelInd
  LogRelIndTm LogRelIndBase LogRelIndIrr LogRelIndInv.

Section IndTrans.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {isType whne : term -> Type} {red : term -> term -> Set}
  {whnf : term -> Set}
  {Ind : HasInd term} {Con : HasCon term} {App : HasApp term}
  `{ta : tag}
  `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  `{!RedType term ta} `{!RedTerm term ta}
  `{!TypingBaseProperties (term := term) (ta := ta)}
  `{!ConvTypeBaseProperties (term := term) (ta := ta)}
  `{!ConvTermBaseProperties (term := term) (ta := ta)}
  `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
  `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
  `{!WhRedLaws isType whnf whne red}
  (Σ : fsig term).

(** The family's former and its constructors are injective, and a
    constructor is a weak-head normal form and no neutral; the last
    three are those of Families/LogRelIndInv.v's inversions. *)
Hypothesis Ind_inj : forall d ps is d' ps' is', Ind d ps is = Ind d' ps' is' ->
  d = d' /\ ps = ps' /\ is = is'.
Hypothesis Con_inj : forall d k ps xs d' k' ps' xs', Con d k ps xs = Con d' k' ps' xs' ->
  d = d' /\ k = k' /\ ps = ps' /\ xs = xs'.
Hypothesis whnf_Con : forall d k ps xs, whnf (Con d k ps xs).
Hypothesis whne_Con : forall d k ps xs, whne (Con d k ps xs) -> False.

(** ** The composed data *)

Section Data.

Context {Γ A B C} (IA : IndRedTy Σ Γ A B) (IB : IndRedTy Σ Γ B C)
  (e : IndRedTy_outTy IB = Ind (IndRedTy_dec IA) (IndRedTy_parsR IA) (IndRedTy_idxR IA)).

(** The second type's family is the first's, at the first's right
    parameters and indices. *)
Lemma IndRedTy_trans_eqs : IndRedTy_dec IB = IndRedTy_dec IA /\
  IndRedTy_decl IB = IndRedTy_decl IA /\
  IndRedTy_parsL IB = IndRedTy_parsR IA /\ IndRedTy_idxL IB = IndRedTy_idxR IA.
Proof.
  pose proof e as e'; unfold IndRedTy_outTy in e'.
  destruct (Ind_inj _ _ _ _ _ _ e') as (ed & ep & ei).
  pose proof (IndRedTy_lookup _ _ _ _ IA) as l; pose proof (IndRedTy_lookup _ _ _ _ IB) as l'.
  rewrite ed, l in l'; injection l' as eD.
  repeat split; congruence.
Qed.

(** The data composed: the first's family at its left parameters and
    indices, with the second's right ones. *)
Definition IndRedTy_trans : IndRedTy Σ Γ A C.
Proof.
  refine {| IndRedTy_dec := IndRedTy_dec IA ; IndRedTy_decl := IndRedTy_decl IA ;
    IndRedTy_lookup := IndRedTy_lookup _ _ _ _ IA ;
    IndRedTy_parsL := IndRedTy_parsL IA ; IndRedTy_parsR := IndRedTy_parsR IB ;
    IndRedTy_idxL := IndRedTy_idxL IA ; IndRedTy_idxR := IndRedTy_idxR IB ;
    IndRedTy_redL := IndRedTy_redL _ _ _ _ IA ; IndRedTy_redR := _ ; IndRedTy_eq := _ |}.
  - destruct IndRedTy_trans_eqs as (ed & _).
    rewrite <- ed; exact (IndRedTy_redR _ _ _ _ IB).
  - destruct IndRedTy_trans_eqs as (ed & _ & ep & ei).
    etransitivity; [exact (IndRedTy_eq _ _ _ _ IA)|].
    rewrite <- ep, <- ei, <- ed; exact (IndRedTy_eq _ _ _ _ IB).
Defined. (* data: a witness in Type; matches and projections on it reduce *)

End Data.

(** Every recursive argument of every constructor has as many indices
    as the family, as a well-formed declaration's do. *)
Definition RecLen (D : decl term) : Prop :=
  forall k c r o ix, nth_error (d_ctors D) k = Some c -> nth_error (c_recs c) r = Some (o, ix) ->
    length ix = length (d_idx D).

Section Trans.

Variables (Γ : list term) (A B C : term) (IA : IndRedTy Σ Γ A B) (IB : IndRedTy Σ Γ B C)
  (e : IndRedTy_outTy IB = Ind (IndRedTy_dec IA) (IndRedTy_parsR IA) (IndRedTy_idxR IA))
  (RI RI' : TeleRel Γ) (RA RA' : nat -> TeleRel Γ) (RD RD' : nat -> nat -> TeleRel Γ)
  (L : RedRel term).

Let d := IndRedTy_dec IA.
Let D := IndRedTy_decl IA.
Let psL := IndRedTy_parsL IA.
Let psM := IndRedTy_parsR IA.
Let psR := IndRedTy_parsR IB.

(** ** The relations' properties *)

(** The lists related along the index telescope, and along each
    constructor's arguments, form partial equivalences below the
    telescopes' lengths, and the first type's relations relate the
    lists the second's do. *)
Hypothesis hIsym : forall Δ (ρ : Δ ≤ Γ) a b, [ |- Δ ] -> length a <= length (d_idx D) ->
  PreRel RI ρ a b -> PreRel RI ρ b a.
Hypothesis hItrans : forall Δ (ρ : Δ ≤ Γ) a b c, [ |- Δ ] -> length a <= length (d_idx D) ->
  PreRel RI ρ a b -> PreRel RI ρ b c -> PreRel RI ρ a c.
Hypothesis hIequiv : forall Δ (ρ : Δ ≤ Γ) a b, [ |- Δ ] -> length a <= length (d_idx D) ->
  PreRel RI ρ a b <-> PreRel RI' ρ a b.
Hypothesis hAsym : forall k c Δ (ρ : Δ ≤ Γ) a b, nth_error (d_ctors D) k = Some c ->
  [ |- Δ ] -> length a <= length (c_args c) -> PreRel (RA k) ρ a b -> PreRel (RA k) ρ b a.
Hypothesis hAtrans : forall k c Δ (ρ : Δ ≤ Γ) a b e, nth_error (d_ctors D) k = Some c ->
  [ |- Δ ] -> length a <= length (c_args c) ->
  PreRel (RA k) ρ a b -> PreRel (RA k) ρ b e -> PreRel (RA k) ρ a e.
Hypothesis hAequiv : forall k c Δ (ρ : Δ ≤ Γ) a b, nth_error (d_ctors D) k = Some c ->
  [ |- Δ ] -> length a <= length (c_args c) -> PreRel (RA k) ρ a b <-> PreRel (RA' k) ρ a b.

(** An infinitary argument's domain relation does not depend on the
    right prefix and is reflexive on the left; the second type's
    relates what the first's does, from its left prefix; and it is
    reflexive on the right. *)
Hypothesis hDrefl : forall k c r T ix Δ (ρ : Δ ≤ Γ) xs xs' xs'' a a',
  nth_error (d_ctors D) k = Some c -> nth_error (c_recs c) r = Some (Some T, ix) ->
  [ |- Δ ] -> length xs = length (c_args c) ->
  PreRel (RA k) ρ xs xs' -> PreRel (RA k) ρ xs xs'' ->
  RD k r Δ ρ xs xs'' a a' -> RD k r Δ ρ xs xs' a a.
Hypothesis hDequiv : forall k c r T ix Δ (ρ : Δ ≤ Γ) xs xs' xs'' a a',
  nth_error (d_ctors D) k = Some c -> nth_error (c_recs c) r = Some (Some T, ix) ->
  [ |- Δ ] -> length xs = length (c_args c) ->
  PreRel (RA k) ρ xs xs' -> PreRel (RA' k) ρ xs' xs'' ->
  RD k r Δ ρ xs xs'' a a' -> RD' k r Δ ρ xs' xs'' a a'.
Hypothesis hDright : forall k c r T ix Δ (ρ : Δ ≤ Γ) xs xs' a a',
  nth_error (d_ctors D) k = Some c -> nth_error (c_recs c) r = Some (Some T, ix) ->
  [ |- Δ ] -> length xs = length (c_args c) -> PreRel (RA k) ρ xs xs' ->
  RD k r Δ ρ xs xs' a a' -> RD' k r Δ ρ xs' xs' a' a'.

Lemma idx_refl_r Δ (ρ : Δ ≤ Γ) a b : [ |- Δ ] -> length a <= length (d_idx D) ->
  PreRel RI ρ a b -> PreRel RI ρ b b.
Proof.
  intros hΔ hl h; pose proof (PreRel_length _ _ _ _ h) as el.
  eapply hItrans; [exact hΔ|lia|apply hIsym; [exact hΔ|exact hl|exact h]|exact h].
Qed.

Lemma idx_trans_mix Δ (ρ : Δ ≤ Γ) a b c : [ |- Δ ] ->
  PreRel RI ρ a b -> PreRel RI' ρ b c -> length a <= length (d_idx D) -> PreRel RI ρ a c.
Proof.
  intros hΔ h h' hl; pose proof (PreRel_length _ _ _ _ h) as el.
  eapply hItrans; [exact hΔ|exact hl|exact h|].
  apply (hIequiv Δ ρ b c hΔ); [lia|exact h'].
Qed.

Lemma arg_refl_r k c Δ (ρ : Δ ≤ Γ) a b : nth_error (d_ctors D) k = Some c -> [ |- Δ ] ->
  length a <= length (c_args c) -> PreRel (RA k) ρ a b -> PreRel (RA k) ρ b b.
Proof.
  intros hc hΔ hl h; pose proof (PreRel_length _ _ _ _ h) as el.
  eapply (hAtrans k c); [exact hc|exact hΔ|lia|apply (hAsym k c); [exact hc|exact hΔ|exact hl|exact h]
    |exact h].
Qed.

Lemma arg_trans_mix k c Δ (ρ : Δ ≤ Γ) a b f : nth_error (d_ctors D) k = Some c -> [ |- Δ ] ->
  length a <= length (c_args c) -> PreRel (RA k) ρ a b -> PreRel (RA' k) ρ b f ->
  PreRel (RA k) ρ a f.
Proof.
  intros hc hΔ hl h h'; pose proof (PreRel_length _ _ _ _ h) as el.
  eapply (hAtrans k c); [exact hc|exact hΔ|exact hl|exact h|].
  apply (hAequiv k c Δ ρ b f hc hΔ); [lia|exact h'].
Qed.

(** ** The premises at the composed data *)

Lemma IndRedAdequate_trans (hΓ : [ |- Γ ]) (hlen : length (IndRedTy_idxL IA) <= length (d_idx D))
  (hret : RetLen D) (hrec : RecLen D) :
  IndRedAdequate IA RI RA RD L -> IndRedAdequate IB RI' RA' RD' L ->
  (forall Δ (ρ : Δ ≤ Γ) is is' T Z (R' : term -> term -> Prop), [ |- Δ ] ->
     PreRel RI ρ is is' -> nth_error (d_idx D) (length is) = Some T ->
     L Δ (subst1 (inst_at ρ psM is') T) Z R' ->
     L Δ (subst1 (inst_at ρ psL is) T) Z (RI Δ ρ is is')) ->
  (forall k c Δ (ρ : Δ ≤ Γ) xs xs' T Z (R' : term -> term -> Prop),
     nth_error (d_ctors D) k = Some c -> [ |- Δ ] -> PreRel (RA k) ρ xs xs' ->
     nth_error (c_args c) (length xs) = Some T ->
     L Δ (subst1 (inst_at ρ psM xs') T) Z R' ->
     L Δ (subst1 (inst_at ρ psL xs) T) Z (RA k Δ ρ xs xs')) ->
  (forall k c r T ix Δ (ρ : Δ ≤ Γ) xs xs' Z (R' : term -> term -> Prop),
     nth_error (d_ctors D) k = Some c -> nth_error (c_recs c) r = Some (Some T, ix) ->
     [ |- Δ ] -> PreRel (RA k) ρ xs xs' -> length xs = length (c_args c) ->
     L Δ (subst1 (inst_at ρ psM xs') T) Z R' ->
     L Δ (subst1 (inst_at ρ psL xs) T) Z (RD k r Δ ρ xs xs')) ->
  IndRedAdequate (IndRedTy_trans IA IB e) RI RA RD L.
Proof.
  destruct (IndRedTy_trans_eqs IA IB e) as (ed & eD & ep & ei).
  intros hAd hBd hI hA hD; split; cbn.
  - intros Δ ρ is is' T hΔ hp hT.
    assert (hl : length is < length (d_idx D)) by (apply nth_error_Some; unfold D; rewrite hT; discriminate).
    pose proof (PreRel_length _ _ _ _ hp) as el.
    assert (hpp : PreRel RI' ρ is' is')
      by (apply (hIequiv Δ ρ is' is' hΔ); [lia|exact (idx_refl_r Δ ρ is is' hΔ ltac:(lia) hp)]).
    eapply (hI Δ ρ is is' T _ _ hΔ hp hT).
    pose proof (idxRed _ _ _ _ _ _ _ _ _ hBd Δ ρ is' is' T hΔ hpp) as h.
    rewrite eD, ep in h; apply h; rewrite <- el; exact hT.
  - intros k c Δ ρ xs xs' T hc hΔ hp hT.
    assert (hl : length xs < length (c_args c)) by (apply nth_error_Some; unfold D; rewrite hT; discriminate).
    pose proof (PreRel_length _ _ _ _ hp) as el.
    assert (hpp : PreRel (RA' k) ρ xs' xs')
      by (apply (hAequiv k c Δ ρ xs' xs' hc hΔ); [lia|exact (arg_refl_r k c Δ ρ xs xs' hc hΔ ltac:(lia) hp)]).
    eapply (hA k c Δ ρ xs xs' T _ _ hc hΔ hp hT).
    pose proof (argRed _ _ _ _ _ _ _ _ _ hBd k c Δ ρ xs' xs' T) as h.
    rewrite eD, ep in h; apply h; [exact hc|exact hΔ|exact hpp|rewrite <- el; exact hT].
  - intros k c r T ix Δ ρ xs xs' hc hr hΔ hp hl.
    pose proof (PreRel_length _ _ _ _ hp) as el.
    assert (hpp : PreRel (RA' k) ρ xs' xs')
      by (apply (hAequiv k c Δ ρ xs' xs' hc hΔ); [lia|exact (arg_refl_r k c Δ ρ xs xs' hc hΔ ltac:(lia) hp)]).
    eapply (hD k c r T ix Δ ρ xs xs' _ _ hc hr hΔ hp hl).
    pose proof (domRed _ _ _ _ _ _ _ _ _ hBd k c r T ix Δ ρ xs' xs') as h.
    rewrite eD, ep in h; apply h; [exact hc|exact hr|exact hΔ|exact hpp|lia].
  - pose proof (idxRel _ _ _ _ _ _ _ _ _ hBd) as h; rewrite ei in h.
    exact (idx_trans_mix Γ wk_id _ _ _ hΓ (idxRel _ _ _ _ _ _ _ _ _ hAd) h hlen).
  - intros k c Δ ρ xs xs' hc hΔ hp hl.
    pose proof (PreRel_length _ _ _ _ hp) as el.
    assert (hpp : PreRel (RA' k) ρ xs' xs')
      by (apply (hAequiv k c Δ ρ xs' xs' hc hΔ); [lia|exact (arg_refl_r k c Δ ρ xs xs' hc hΔ ltac:(lia) hp)]).
    pose proof (retRel _ _ _ _ _ _ _ _ _ hBd k c Δ ρ xs' xs') as h.
    rewrite eD, ep in h.
    pose proof (retRel _ _ _ _ _ _ _ _ _ hAd k c Δ ρ xs xs' hc hΔ hp hl) as h0.
    apply (idx_trans_mix Δ ρ _ _ _ hΔ h0); [|rewrite length_map, (hret k c hc); lia].
    apply h; [exact hc|exact hΔ|exact hpp|lia].
  - intros k c r ix Δ ρ xs xs' hc hr hΔ hp hl.
    pose proof (PreRel_length _ _ _ _ hp) as el.
    assert (hpp : PreRel (RA' k) ρ xs' xs')
      by (apply (hAequiv k c Δ ρ xs' xs' hc hΔ); [lia|exact (arg_refl_r k c Δ ρ xs xs' hc hΔ ltac:(lia) hp)]).
    pose proof (finIdxRel _ _ _ _ _ _ _ _ _ hBd k c r ix Δ ρ xs' xs') as h.
    rewrite eD, ep in h.
    pose proof (finIdxRel _ _ _ _ _ _ _ _ _ hAd k c r ix Δ ρ xs xs' hc hr hΔ hp hl) as h0.
    apply (idx_trans_mix Δ ρ _ _ _ hΔ h0); [|rewrite length_map, (hrec k c r None ix hc hr); lia].
    apply h; [exact hc|exact hr|exact hΔ|exact hpp|lia].
  - intros k c r T ix Δ ρ xs xs' a a' hc hr hΔ hp hl hd.
    pose proof (PreRel_length _ _ _ _ hp) as el.
    assert (hpp : PreRel (RA' k) ρ xs' xs')
      by (apply (hAequiv k c Δ ρ xs' xs' hc hΔ); [lia|exact (arg_refl_r k c Δ ρ xs xs' hc hΔ ltac:(lia) hp)]).
    pose proof (infIdxRel _ _ _ _ _ _ _ _ _ hBd k c r T ix Δ ρ xs' xs' a' a') as h.
    rewrite eD, ep in h.
    pose proof (infIdxRel _ _ _ _ _ _ _ _ _ hAd k c r T ix Δ ρ xs xs' a a' hc hr hΔ hp hl hd) as h0.
    apply (idx_trans_mix Δ ρ _ _ _ hΔ h0); [|rewrite length_map, (hrec k c r (Some T) ix hc hr); lia].
    apply h; [exact hc|exact hr|exact hΔ|exact hpp|lia|].
    exact (hDright k c r T ix Δ ρ xs xs' a a' hc hr hΔ hl hp hd).
Qed.

(** ** The term relation *)

Section Tm.

Hypotheses (hAd : IndRedAdequate IA RI RA RD L) (hret : RetLen D).

(** The family's former at related indices is convertible from left to
    right, and the first type's parameters are convertible to its right
    ones. *)
Hypothesis hconvTy : forall Δ (ρ : Δ ≤ Γ) is is', [ |- Δ ] -> PreRel RI ρ is is' ->
  [Δ |- tyAt d psL ρ is ≅ tyAt d psM ρ is'].
Hypothesis hpar : forall Δ (ρ : Δ ≤ Γ) qs, [ |- Δ ] ->
  tele_conv Δ nil qs (map (ren1 ρ) psM) (d_pars D) ->
  tele_conv Δ nil qs (map (ren1 ρ) psL) (d_pars D).

Lemma IndRedTmEq_trans :
  (forall Δ ρ is t u, IndRedTmEq d D psL RI RA RD Δ ρ is t u -> [ |- Δ ] ->
     forall is' v, IndRedTmEq d D psM RI' RA' RD' Δ ρ is' u v -> PreRel RI ρ is is' ->
     IndRedTmEq d D psL RI RA RD Δ ρ is t v) /\
  (forall Δ ρ is t u, IndPropEq d D psL RI RA RD Δ ρ is t u -> [ |- Δ ] ->
     forall is' v, IndPropEq d D psM RI' RA' RD' Δ ρ is' u v -> PreRel RI ρ is is' ->
     IndPropEq d D psL RI RA RD Δ ρ is t v).
Proof.
  apply (IndRedTmEq_IndPropEq_ind d D psL RI RA RD
    (fun Δ ρ is t u _ => [ |- Δ ] -> forall is' v,
       IndRedTmEq d D psM RI' RA' RD' Δ ρ is' u v -> PreRel RI ρ is is' ->
       IndRedTmEq d D psL RI RA RD Δ ρ is t v)
    (fun Δ ρ is t u _ => [ |- Δ ] -> forall is' v,
       IndPropEq d D psM RI' RA' RD' Δ ρ is' u v -> PreRel RI ρ is is' ->
       IndPropEq d D psL RI RA RD Δ ρ is t v)).
  - intros Δ ρ is t u nfL nfR redL redR eq prop IH hΔ is' v h2 hii.
    pose proof (hconvTy Δ ρ is is' hΔ hii) as hT.
    destruct (IndRedTmEq_whnf Γ RI' RA' RD' h2) as (nfL' & nfR' & [redL'] & [redR'] & [eq'] & prop').
    assert (enf : nfR = nfL').
    { destruct (IndPropEq_whnf whnf_Con prop) as [_ [w]]; destruct (IndPropEq_whnf whnf_Con prop') as [[w'] _].
      exact (redtmwf_whnf_det w w' redR redL'). }
    subst nfL'.
    apply Build_IndRedTmEq with (nfL := nfL) (nfR := nfR').
    + exact redL.
    + eapply redtmwf_conv; [exact redR'|symmetry; exact hT].
    + etransitivity; [exact eq|eapply convtm_conv; [exact eq'|symmetry; exact hT]].
    + exact (IH hΔ is' nfR' prop' hii).
  - intros Δ ρ is k c ps ps' xs xs' ys ys' hc pL pR aRel aWk aLen rL rR lL lR
      _ IHfin _ IHinf hΔ is' v h2 hii.
    assert (aLen' : length xs' = length (c_args c))
      by (rewrite <- (PreRel_length _ _ _ _ aRel); exact aLen).
    destruct (IndPropEq_con_inv Con_inj whne_Con h2 k c ps' xs' ys' eq_refl hc aLen')
      as (ps3 & xs3 & ys3 & -> & [pR3] & aRel3 & aWk3 & rR3 & lR3 & fin3 & inf3).
    assert (hx3 : PreRel (RA k) ρ xs xs3)
      by (apply (arg_trans_mix k c Δ ρ xs xs' xs3 hc hΔ); [lia|exact aRel|exact aRel3]).
    assert (hwk3 : forall Δ' (ρ' : Δ' ≤ Δ), [ |- Δ' ] ->
      PreRel (RA k) (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs3)).
    { intros Δ' ρ' h'; apply (arg_trans_mix k c Δ' (ρ' ∘w ρ) _ (map (ren1 ρ') xs') _ hc h');
        [rewrite length_map; lia|exact (aWk Δ' ρ' h')|exact (aWk3 Δ' ρ' h')]. }
    apply (conReq d D psL RI RA RD Δ ρ is k c ps ps3 xs xs3 ys ys3 hc pL
      (hpar Δ ρ ps3 hΔ pR3) hx3 hwk3 aLen rL).
    + pose proof (PreRel_length _ _ _ _ rL) as er; rewrite length_map, (hret k c hc) in er.
      assert (aLen3 : length xs3 = length (c_args c))
        by (rewrite <- (PreRel_length _ _ _ _ hx3); exact aLen).
      pose proof (retRel _ _ _ _ _ _ _ _ _ hAd k c Δ ρ xs3 xs3 hc hΔ
        (arg_refl_r k c Δ ρ xs xs3 hc hΔ ltac:(lia) hx3) aLen3) as r33.
      eapply hItrans; [exact hΔ|lia|exact (idx_trans_mix Δ ρ _ _ _ hΔ hii rR3 ltac:(lia))|].
      apply hIsym; [exact hΔ|rewrite length_map, (hret k c hc); lia|exact r33].
    + exact lL.
    + exact lR3.
    + intros r ix hr.
      exact (IHfin r ix hr hΔ _ _ (fin3 r ix hr)
        (finIdxRel _ _ _ _ _ _ _ _ _ hAd k c r ix Δ ρ xs xs' hc hr hΔ aRel aLen)).
    + intros r T ix hr Δ' ρ' a a' h' hd.
      assert (hl' : length (map (ren1 ρ') xs) = length (c_args c)) by (rewrite length_map; exact aLen).
      pose proof (hDrefl k c r T ix Δ' (ρ' ∘w ρ) _ _ _ a a' hc hr h' hl' (aWk Δ' ρ' h')
        (hwk3 Δ' ρ' h') hd) as haa.
      pose proof (hDequiv k c r T ix Δ' (ρ' ∘w ρ) _ _ _ a a' hc hr h' hl' (aWk Δ' ρ' h')
        (aWk3 Δ' ρ' h') hd) as had.
      apply (IHinf r T ix hr Δ' ρ' a a h' haa h' _ _ (inf3 r T ix hr Δ' ρ' a a' h' had)).
      exact (infIdxRel _ _ _ _ _ _ _ _ _ hAd k c r T ix Δ' (ρ' ∘w ρ) _ _ a a hc hr h'
        (aWk Δ' ρ' h') hl' haa).
  - intros Δ ρ is n n' tn tn' hnn hΔ is' v h2 hii.
    pose proof (hconvTy Δ ρ is is' hΔ hii) as hT.
    destruct (IndPropEq_ne_inv whne_Con h2 (convneu_whne (symmetry hnn))) as [[tv] [hn'v]].
    apply neReq.
    + exact tn.
    + eapply ty_conv; [exact tv|symmetry; exact hT].
    + etransitivity; [exact hnn|eapply convneu_conv; [exact hn'v|symmetry; exact hT]].
Qed.

(** The relation of the case at the second type, composed after the
    first's, is the first's: the relation at the composed data. *)
Lemma IndRedTmEqTop_trans t u v : [ |- Γ ] ->
  IndRedTmEqTop (Con := Con) (App := App) IA RI RA RD t u ->
  IndRedTmEqTop (Con := Con) (App := App) IB RI' RA' RD' u v ->
  IndRedTmEqTop (Con := Con) (App := App) (IndRedTy_trans IA IB e) RI RA RD t v.
Proof.
  destruct (IndRedTy_trans_eqs IA IB e) as (ed & eD & ep & ei).
  intros hΓ h h'; unfold IndRedTmEqTop in h'; rewrite ed, eD, ep, ei in h'.
  exact (proj1 IndRedTmEq_trans _ _ _ _ _ h hΓ _ _ h' (idxRel _ _ _ _ _ _ _ _ _ hAd)).
Qed.

End Tm.

End Trans.

End IndTrans.
