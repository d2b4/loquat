(** Computations whose codes are at their heads in C4's completeness
    model (C4's Norm, part (n3d8h2b1), docs/plans/c4-norm.md). Every
    code that evaluation reads decodes to a type former, never to a
    decoding, and to a Glue type only where its cofibration fails, since
    a Glue code whose cofibration holds reads its part's code
    (Evaluation.v); NbePer.v's [chead] says so of one decoding and
    [cheads] of every code a computation reads. The property moves
    along equal, cofinal, shifted, renamed and similar computations
    ([cheads_ext], [cheads_cle], [cheads_shift], [cheads_ren],
    [cheads_sim], [cheads_sim_r]), and holds of the codes of the type
    formers other than Glue types ([cheads_former]), as the laws and
    producers of the relations that will ask it must give it (the
    decision of 2026-11-05 on the route of part (n3d8h2b)). A decoding
    at its head related to a Glue type off its cofibration is a Glue
    type off its cofibration ([teq_glue_off_chead]), so that the Kan
    predicate there needs no induction on the right side's layers.

    Source: Written here, for C4's codes; C3 (CartesianCircle) has no
    universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSimNe,
    CartesianUniverses.NbeCofReadings, CartesianUniverses.NbeRenLaws,
    CartesianInterval.Decision, CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision StageDecisions.
From Loquat.CartesianUniverses Require Import NbeSimNe NbeCofReadings NbeRenLaws.
Import ListNotations.

(** * One decoding *)

(** At pointwise equal stages. *)
Lemma chead_seq A d d' : seq d d' -> chead A d -> chead A d'.
Proof. intros S; destruct A; cbn [chead]; try tauto; rewrite (decide_seq _ _ _ S); tauto. Qed.

(** Renamed and substituted, at a stage composed with the
    substitution. *)
Lemma chead_sim xi tau A d d' : seq (dcomp d tau) d' ->
  chead (ty_ren xi (ty_dsubst tau A)) d <-> chead A d'.
Proof. intros S; destruct A; cbn [ty_dsubst ty_ren chead]; try tauto; rewrite (decide_sim _ _ _ _ S); tauto. Qed.

(** Lifted. *)
Lemma chead_lift A d : chead (ty_lift A) d <-> chead A d.
Proof. destruct A; cbn [ty_lift chead]; tauto. Qed.

(** * The codes of a computation *)

Lemma cheads_ext c d : comp_eq c d -> cheads d -> cheads c.
Proof.
  intros Q H sigma A1 d1 Hc; destruct (ccode_ext _ _ _ _ _ Q Hc) as (d2 & Hd & S).
  exact (chead_seq _ _ _ (seq_sym _ _ S) (H _ _ _ Hd)).
Qed.

Lemma cheads_cle c d : cle c d -> cheads d -> cheads c.
Proof.
  intros Q H sigma A1 d1 Hc; destruct (ccode_cle _ _ _ _ _ Q Hc) as (d2 & Hd & S).
  exact (chead_seq _ _ _ (seq_sym _ _ S) (H _ _ _ Hd)).
Qed.

Lemma cheads_shift tau c : cheads c -> cheads (comp_shift tau c).
Proof. intros H sigma A1 d1 Hc; exact (H (dcomp sigma tau) A1 d1 Hc). Qed.

Lemma cheads_ren xi c : cheads (cren xi c) <-> cheads c.
Proof.
  split; intros H sigma A1 d1 Hc.
  - exact (H sigma _ _ (proj2 (ccode_ren _ _ _ _ _) Hc)).
  - exact (H sigma _ _ (proj1 (ccode_ren _ _ _ _ _) Hc)).
Qed.

Lemma cheads_sim c d : csim c d -> cheads d -> cheads c.
Proof.
  intros Q H sigma A1 d1 Hc; destruct (ccode_sim _ _ _ _ _ Q Hc) as (A2 & d2 & xi & tau & Hd & -> & S).
  exact (proj2 (chead_sim _ _ _ _ _ S) (H _ _ _ Hd)).
Qed.

Lemma cheads_sim_r c d : csim c d -> cheads c -> cheads d.
Proof.
  intros Q H sigma A2 d2 Hd; destruct (ccode_sim_r _ _ _ _ _ Q Hd) as (A1 & d1 & xi & tau & Hc & EA & S).
  apply (proj1 (chead_sim xi tau _ _ _ S)); rewrite <- EA; exact (H _ _ _ Hc).
Qed.

(** * Against a Glue type off its cofibration *)

(** A decoding at its head related to a Glue type whose cofibration
    fails is one too: [teq_glue_l] asks the cofibration to hold,
    [teq_glue_r] the right side's to hold, and [teq_el_r] a decoding on
    the right. *)
Lemma teq_glue_off_chead l U a T f B rho delta A1 rho1 delta1 R :
  decide [] (csubst delta a) = false -> chead A1 delta1 ->
  teq_ l U (TGlue a T f B) rho delta A1 rho1 delta1 R ->
  exists a1 T1 f1 B1, A1 = TGlue a1 T1 f1 B1 /\ decide [] (csubst delta1 a1) = false.
Proof.
  intros Ha Hh D; inversion D; subst; cbn [chead] in Hh;
    first [contradiction | congruence | (do 4 eexists; split; [reflexivity | eassumption])].
Qed.

(** * The codes of the type formers *)

(** A code of a type former other than a Glue type reads its decoding,
    at its head. *)
Lemma cheads_former t rho delta :
  match t with cU _ _ | cbool _ | cs1 _ | cpi _ _ | csigma _ _ | cpath _ _ _ => True | _ => False end ->
  cheads (ceval t rho delta).
Proof.
  intros Ht sigma A1 d1 (m & r & H); destruct m as [| n]; [discriminate H |].
  destruct t; try contradiction; unfold ceval in H; cbn [eval] in H; unfold vcode in H;
    injection H as <- _ _; exact I.
Qed.
