(** Codes at their heads in C4's completeness model (C4's Norm, parts
    (n3d8h2b1) and (n3d8h2b2), docs/plans/c4-norm.md). Every code that
    evaluation reads decodes to a type former, never to a decoding, and
    to a Glue type only where its cofibration fails, since a Glue code
    whose cofibration holds reads its part's code (Evaluation.v);
    NbePer.v's [chead] says so of one decoding and [cheads] of every
    code a computation reads, which [unat] asks (the decision of
    2026-11-05 on the route of part (n3d8h2b)). The codes of the type
    formers are at their heads (NbeSemCodes.v's [ccon_cheads]), and the
    moves of [cheads] are beside those of [ccode] (NbeExtReadings.v,
    NbeCofReadings.v, NbeRenLaws.v, NbeSimNe.v). A decoding at its head
    related to a Glue type off its cofibration is a Glue type off its
    cofibration ([teq_glue_off_chead]), so that the Kan predicate there
    needs no induction on the right side's layers.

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

(** * Against a Glue type off its cofibration *)

(** A decoding at its head related to a Glue type whose cofibration
    fails is one too: [teq_glue_l] asks the cofibration to hold,
    [teq_glue_r] the right side's to hold, and [teq_el_r] a decoding on
    the right. *)
(** A code at its head equal to a Π type is a Π type. *)
Lemma teq_pi_chead l U A B rho delta A1 rho1 delta1 R :
  chead A1 delta1 -> teq_ l U (TPi A B) rho delta A1 rho1 delta1 R -> exists A2 B2, A1 = TPi A2 B2.
Proof.
  intros Hh D; inversion D; subst; cbn [chead] in Hh;
    first [contradiction | congruence | (do 2 eexists; reflexivity)].
Qed.

(** A code at its head equal to a Σ type is a Σ type. *)
Lemma teq_sigma_chead l U A B rho delta A1 rho1 delta1 R :
  chead A1 delta1 -> teq_ l U (TSigma A B) rho delta A1 rho1 delta1 R -> exists A2 B2, A1 = TSigma A2 B2.
Proof.
  intros Hh D; inversion D; subst; cbn [chead] in Hh;
    first [contradiction | congruence | (do 2 eexists; reflexivity)].
Qed.

(** A code at its head equal to a path type is a path type. *)
Lemma teq_path_chead l U A a0 a1 rho delta A1 rho1 delta1 R :
  chead A1 delta1 -> teq_ l U (TPath A a0 a1) rho delta A1 rho1 delta1 R -> exists A2 x0 x1, A1 = TPath A2 x0 x1.
Proof.
  intros Hh D; inversion D; subst; cbn [chead] in Hh;
    first [contradiction | congruence | (do 3 eexists; reflexivity)].
Qed.

Lemma teq_glue_off_chead l U a T f B rho delta A1 rho1 delta1 R :
  decide [] (csubst delta a) = false -> chead A1 delta1 ->
  teq_ l U (TGlue a T f B) rho delta A1 rho1 delta1 R ->
  exists a1 T1 f1 B1, A1 = TGlue a1 T1 f1 B1 /\ decide [] (csubst delta1 a1) = false.
Proof.
  intros Ha Hh D; inversion D; subst; cbn [chead] in Hh;
    first [contradiction | congruence | (do 4 eexists; split; [reflexivity | eassumption])].
Qed.
