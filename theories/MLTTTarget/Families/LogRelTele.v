(** Related telescopes, for the case of inductive families in the
    logical relation of D5-Ind, generic over the terms. As D5's cases
    take the term relations of their components as arguments (the
    domain relation of a Π-type, LibLogRel's DomRel), the family's case
    takes one relation for each entry of a telescope, Kripke: in every
    context that weakens the family's and at every two prefixes, the
    relation of the next entry instantiated by them. Two lists are
    related along a telescope when each entry is related at the
    relation of the prefixes before it. The identity weakening renames
    a list to itself ([map_wk_id]).

    Source: Written here, following LibLogRel's DomRel
    (LibLogRel/LogRelPiProp.v, adapted from LogRel-Coq at commit
    9ca549d), and the relation of prefixes PreRel of the experiment
    "Inductive families on a small system"
    (docs/experiments/inductive-families.md, its scratch Model.v of
    batch 3), made Kripke (docs/plans/d5-families.md, part (i4a)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening WellWeakeningLemmas.

Section Tele.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}.

(** [TeleRel Γ]: a relation for each entry of a telescope, in each
    context that weakens [Γ], at the two prefixes of terms that
    instantiate the entries before it. *)
Definition TeleRel (Γ : list term) : Type :=
  forall Δ, Δ ≤ Γ -> list term -> list term -> term -> term -> Prop.

(** [PreRel R ρ ts us]: the lists [ts] and [us] are related along the
    telescope whose relations are [R], at the weakening [ρ]: each entry
    at the relation of the prefixes before it. *)
Inductive PreRel {Γ} (R : TeleRel Γ) {Δ} (ρ : Δ ≤ Γ) : list term -> list term -> Prop :=
| pre_nil : PreRel R ρ nil nil
| pre_snoc ts us t u :
    PreRel R ρ ts us -> R Δ ρ ts us t u -> PreRel R ρ (ts ++ t :: nil) (us ++ u :: nil).

(** Related lists have the same length. *)
Lemma PreRel_length {Γ} (R : TeleRel Γ) {Δ} (ρ : Δ ≤ Γ) ts us :
  PreRel R ρ ts us -> length ts = length us.
Proof.
  induction 1 as [|ts us t u _ IH _]; [reflexivity|].
  rewrite !length_app, IH; reflexivity.
Qed.

(** A telescope of one entry: two terms related at its relation, at
    the empty prefixes. *)
Example PreRel_one {Γ} (R : TeleRel Γ) {Δ} (ρ : Δ ≤ Γ) t u :
  R Δ ρ nil nil t u -> PreRel R ρ (t :: nil) (u :: nil).
Proof. intros h; exact (pre_snoc R ρ nil nil t u (pre_nil R ρ) h). Qed.

(** Related lists of a relation are related at an equivalent one. *)
Lemma PreRel_equiv {Γ} (R R' : TeleRel Γ) {Δ} (ρ : Δ ≤ Γ) :
  (forall ts us t u, R Δ ρ ts us t u -> R' Δ ρ ts us t u) ->
  forall ts us, PreRel R ρ ts us -> PreRel R' ρ ts us.
Proof.
  intros h ts us H; induction H; constructor; auto.
Qed.

(** Lists related along a telescope of at most [n] entries are related
    at a relation that agrees with [R] on related prefixes shorter than
    [n]. *)
Lemma PreRel_impl_lt {Γ} (R R' : TeleRel Γ) {Δ} (ρ : Δ ≤ Γ) n :
  (forall ts us t u, length ts < n -> PreRel R ρ ts us ->
     R Δ ρ ts us t u -> R' Δ ρ ts us t u) ->
  forall ts us, PreRel R ρ ts us -> length ts <= n -> PreRel R' ρ ts us.
Proof.
  intros h ts us H; induction H as [|ts us t u H IH r]; intros hn; [constructor|].
  rewrite length_app in hn; cbn in hn.
  constructor; [apply IH; lia|apply h; [lia|exact H|exact r]].
Qed.

(** Two relations equivalent at the prefixes related at both, below
    [n], relate the same lists of at most [n] entries: the form in which
    the irrelevance of a reducibility relation gives the agreement of
    two telescopes' relations. *)
Lemma PreRel_both {Γ} (R R' : TeleRel Γ) {Δ} (ρ : Δ ≤ Γ) n :
  (forall ts us, length ts < n -> PreRel R ρ ts us -> PreRel R' ρ ts us ->
     forall t u, R Δ ρ ts us t u -> R' Δ ρ ts us t u) ->
  forall ts us, PreRel R ρ ts us -> length ts <= n -> PreRel R' ρ ts us.
Proof.
  intros h ts us H; induction H as [|ts us t u H IH r]; intros hn; [constructor|].
  rewrite length_app in hn; cbn in hn.
  assert (H' : PreRel R' ρ ts us) by (apply IH; lia).
  constructor; [exact H'|apply h; [lia|exact H|exact H'|exact r]].
Qed.

(** Lists related along a telescope: each entry at the relation of
    the prefixes before it. *)
Lemma PreRel_nth {Γ} (R : TeleRel Γ) {Δ} (ρ : Δ ≤ Γ) ts us (dflt : term) : PreRel R ρ ts us ->
  forall j, j < length ts -> PreRel R ρ (firstn j ts) (firstn j us) /\
    R Δ ρ (firstn j ts) (firstn j us) (nth j ts dflt) (nth j us dflt).
Proof.
  induction 1 as [|ts us t u hp IH r]; intros j hj; cbn in hj; [lia|].
  assert (hl := PreRel_length R ρ ts us hp); rewrite length_app in hj; cbn in hj.
  destruct (Nat.lt_ge_cases j (length ts)) as [hj'|hj'].
  - rewrite !firstn_app, !app_nth1 by lia.
    replace (j - length ts) with 0 by lia; replace (j - length us) with 0 by lia.
    cbn [firstn]; rewrite !app_nil_r; apply IH; exact hj'.
  - replace j with (length ts) by lia.
    rewrite firstn_app, Nat.sub_diag, firstn_all, nth_middle, hl, firstn_app, Nat.sub_diag,
      firstn_all, nth_middle; cbn [firstn]; rewrite !app_nil_r; split; assumption.
Qed.


(** The prefixes of related lists of one length are related. *)
Lemma PreRel_firstn {Γ} (R : TeleRel Γ) {Δ} (ρ : Δ ≤ Γ) ts us j :
  PreRel R ρ ts us -> PreRel R ρ (firstn j ts) (firstn j us).
Proof.
  induction 1 as [|ts us t u H IH r]; [rewrite !firstn_nil; constructor|].
  pose proof (PreRel_length R ρ ts us H) as e.
  destruct (Nat.le_gt_cases j (length ts)) as [le|gt].
  - rewrite !firstn_app, <- e; replace (j - length ts) with 0 by lia.
    rewrite !app_nil_r; exact IH.
  - rewrite !firstn_all2 by (rewrite length_app; cbn; lia).
    constructor; [exact H|exact r].
Qed.

(** Conversely, two lists of one length are related when each entry is
    related at the relation of the prefixes before it, given that
    those prefixes are related. *)
Lemma PreRel_of_nth {Γ} (R : TeleRel Γ) {Δ} (ρ : Δ ≤ Γ) ts us (dflt : term) :
  length ts = length us ->
  (forall j, j < length ts -> PreRel R ρ (firstn j ts) (firstn j us) ->
    R Δ ρ (firstn j ts) (firstn j us) (nth j ts dflt) (nth j us dflt)) ->
  PreRel R ρ ts us.
Proof.
  intros e h.
  assert (snoc : forall (l : list term) j, j < length l -> firstn (S j) l = firstn j l ++ nth j l dflt :: nil).
  { induction l as [|x l IH]; intros [|j] hj; cbn in *; try lia; [reflexivity|].
    rewrite IH by lia; reflexivity. }
  assert (H : forall j, j <= length ts -> PreRel R ρ (firstn j ts) (firstn j us)).
  { induction j as [|j IH]; intros hj; [constructor|].
    rewrite !snoc by lia; constructor; [apply IH; lia|apply h; [lia|apply IH; lia]]. }
  rewrite <- (firstn_all ts), <- (firstn_all us), <- e; exact (H _ (le_n _)).
Qed.

(** [TeleFlip R]: the relations [R] with their two sides swapped, the
    prefixes as the terms. *)
Definition TeleFlip {Γ} (R : TeleRel Γ) : TeleRel Γ :=
  fun Δ ρ us ts u t => R Δ ρ ts us t u.

(** Lists related along a telescope are related, swapped, along the
    flipped one. *)
Lemma PreRel_flip {Γ} (R : TeleRel Γ) {Δ} (ρ : Δ ≤ Γ) ts us :
  PreRel R ρ ts us -> PreRel (TeleFlip R) ρ us ts.
Proof.
  induction 1 as [|ts us t u _ IH r]; constructor; [exact IH|exact r].
Qed.

End Tele.

Section WkId.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {RLaws : RenamingLaws term}.

(** The identity renames a list to itself. *)
Lemma map_wk_id {Δ : list term} (ps : list term) : map (ren1 (wk_id (Γ := Δ))) ps = ps.
Proof. rewrite <- (map_id ps) at 2; apply map_ext; intros t; apply wk_id_ren_on. Qed.

End WkId.
