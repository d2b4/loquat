(** The canonical relations of a telescope at two parameter lists, for
    the logical relation of D5-Ind, are reflexive on either side and
    close a zigzag, generic over the terms and over a Prop-valued
    reducibility relation at numbered levels in D5's form ([L], D5's
    LogRel), whose irrelevance across levels and right-hand types is a
    hypothesis and whose symmetry and transitivity are LibLogRel's
    class RedRelPER. A telescope's canonical relation at parameters
    [psL] and [psR] (LogRelIndRed.v's [teleRel]) relates two terms at
    an entry's left and right instances, so it is not a PER: its two
    sides take different parameters. Given that the entries' instances
    are reducibly convertible at related prefixes, as a valid
    declaration's are, related lists are related to themselves on the
    left ([tele_refl_l]) and on the right ([tele_refl_r]), and two
    lists related to one list on the right are related to each other
    ([tele_zigzag]). The constructor case's return indices on the right
    are taken at the left parameters (LogRelIndTm.v's [conReq]), which
    these give from a valid declaration's. Part (i6d2a) of
    docs/plans/d5-families.md.

    Source: Written here, for the canonical relations of
    Families/LogRelIndRed.v.

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import JudgmentNotations LogRelPreludeProp LogRelPropLaws.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema LogRelTele LogRelInd LogRelIndRed
  LogRelDeclTy.
Import UnscopedNotations.

Section TelePer.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  {Ind : HasInd term} `{ta : tag}
  `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  `{!RedType term ta} `{!RedTerm term ta}.

(** * Related lists ending in an entry *)

(** A list related to one ending in an entry ends in an entry, related
    to it, after related prefixes. *)
Lemma PreRel_snoc_r {Γ} (R : TeleRel Γ) {Δ} (ρ : Δ ≤ Γ) ts us u :
  PreRel R ρ ts (us ++ u :: nil) ->
  exists ts0 t, ts = ts0 ++ t :: nil /\ PreRel R ρ ts0 us /\ R Δ ρ ts0 us t u.
Proof.
  intros h; inversion h as [e1 e2|ts0 us0 t u0 h0 r e1 e2].
  - destruct us; discriminate.
  - apply app_inj_tail in e2 as [-> ->]; exists ts0, t; auto.
Qed.

(** The reducibility relation, its irrelevance and its laws. *)
Variable L : nat -> RedRel term.

Hypothesis L_irr : forall l l' Γ A B B' R R', L l Γ A B R -> L l' Γ A B' R' -> RelEquiv R R'.

Local Notation RedTyEq := (RedTyEqL L).
Local Notation RedTmEq := (RedTmEqL L).

Context {RP : RedRelPER RedTyEq RedTmEq}.

(** The telescope [Ts] at the parameters [psL] and [psR], in [Δ] along
    [ρ], its entries' instances reducibly convertible at related
    prefixes. *)
Variables (l : nat) (Γ Δ : list term) (ρ : Δ ≤ Γ) (Ts psL psR : list term).

Local Notation R := (teleRel L l Ts psL psR).

Hypothesis tyValid : forall xs xs' T, PreRel R ρ xs xs' -> nth_error Ts (length xs) = Some T ->
  RedTyEq l Δ (subst1 (inst_at ρ psL xs) T) (subst1 (inst_at ρ psR xs') T).

(** The relation holds only where the telescope has an entry. *)
Lemma tele_ent_some xs xs' a b : R Δ ρ xs xs' a b ->
  exists T, nth_error Ts (length xs) = Some T.
Proof.
  unfold teleRel, optRel; destruct (nth_error Ts (length xs)) as [T|]; [|contradiction].
  intros _; exists T; reflexivity.
Qed.

(** * Reflexivity on either side *)

Theorem tele_refl_l xs xs' : PreRel R ρ xs xs' -> PreRel R ρ xs xs.
Proof.
  induction 1 as [|ts us t u h IH r]; constructor; [exact IH|].
  destruct (tele_ent_some ts us t u r) as (T & hT).
  apply (teleRel_of_left L L_irr l Γ Ts psL psR Δ ρ ts ts T t t hT (tyValid ts ts T IH hT)).
  exact (rr_tm_refl_l (teleRel_left L L_irr l Γ Ts psL psR Δ ρ ts us T t u hT r)).
Qed.

Theorem tele_refl_r xs xs' : PreRel R ρ xs xs' -> PreRel R ρ xs' xs'.
Proof.
  induction 1 as [|ts us t u h IH r]; constructor; [exact IH|].
  destruct (tele_ent_some ts us t u r) as (T & hT).
  assert (hT' : nth_error Ts (length us) = Some T)
    by (rewrite <- (PreRel_length R ρ ts us h); exact hT).
  pose proof (tyValid us us T IH hT') as hu.
  pose proof (rr_ty_trans hu (rr_ty_sym (tyValid ts us T h hT))) as e.
  apply (teleRel_of_left L L_irr l Γ Ts psL psR Δ ρ us us T u u hT' hu).
  exact (rr_tm_conv e (rr_tm_refl_l (rr_tm_sym (teleRel_left L L_irr l Γ Ts psL psR Δ ρ ts us T t u hT r)))).
Qed.

(** * A zigzag *)

(** Two lists related on the right to one list are related to each
    other. *)
Theorem tele_zigzag xs zs' : PreRel R ρ xs zs' -> forall ys, PreRel R ρ ys zs' -> PreRel R ρ xs ys.
Proof.
  induction 1 as [|ts us t u h IH r]; intros ys hy.
  - inversion hy as [|ts0 us0 t0 u0 h0 r0 e1 e2]; [constructor|destruct us0; discriminate].
  - destruct (PreRel_snoc_r R ρ ys us u hy) as (ys0 & y & -> & hy0 & ry).
    pose proof (IH ys0 hy0) as hxy; constructor; [exact hxy|].
    destruct (tele_ent_some ts us t u r) as (T & hT).
    assert (hT' : nth_error Ts (length ys0) = Some T)
      by (rewrite (PreRel_length R ρ ys0 us hy0), <- (PreRel_length R ρ ts us h); exact hT).
    pose proof (tyValid ts us T h hT) as ht.
    pose proof (tyValid ys0 us T hy0 hT') as hy'.
    apply (teleRel_of_left L L_irr l Γ Ts psL psR Δ ρ ts ys0 T t y hT (tyValid ts ys0 T hxy hT)).
    pose proof (teleRel_left L L_irr l Γ Ts psL psR Δ ρ ts us T t u hT r) as htu.
    pose proof (teleRel_left L L_irr l Γ Ts psL psR Δ ρ ys0 us T y u hT' ry) as hyu.
    exact (rr_tm_trans htu (rr_tm_sym (rr_tm_conv (rr_ty_trans ht (rr_ty_sym hy')) hyu))).
Qed.

End TelePer.
