(** The rules of cofibrations in the semantic judgments of C1c's gluing
    relation (GluingSemantic.v): [abort], which no glued substitution
    reaches, since its stage satisfies hypotheses that entail no
    [0 = 1], and the split on a disjunction, whose value at a stage is
    that of the branch whose cofibration the stage decides, and which
    equals that branch there.

    Source: Written here, following C1b's GluingCof.v (CartesianPaths),
    and through it Hu, Jang and Pientka, Normalization by evaluation
    for modal dependent type theory, JFP 33, 2023, §7.4 (Definition
    7.5, the semantic judgments, p. 36). Departure from C1b's: the
    judgments are shown at the identity stage (GluingSemantic.v), so
    only the branch decided there is read, and the branches' equation
    where both cofibrations hold, which C1b takes from NbE's model, is
    not needed.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingSemantic, CartesianPiSigma.CofStability,
    CartesianInterval.InstanceLaws, CartesianInterval.Entailment, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Entailment InstanceLaws.
From Loquat.CartesianPiSigma Require Export GluingSemantic.
From Loquat.CartesianPiSigma Require Import CofStability.
Import ListNotations.

Lemma glued_T_abort phi Gamma A : entails phi cbot -> glued_has_ty phi Gamma abort A.
Proof. intros H Delta tau rho delta (Hs & _); destruct (sat_absurd _ _ Hs H). Qed.

Lemma glued_T_split phi Gamma A a t b u :
  entails phi (cor a b) -> wf_ty phi Gamma A ->
  has_ty (a :: phi) Gamma t A -> has_ty (b :: phi) Gamma u A ->
  tm_eq (b :: a :: phi) Gamma t u A ->
  glued_has_ty (a :: phi) Gamma t A -> glued_has_ty (b :: phi) Gamma u A ->
  glued_has_ty phi Gamma (tsplit a t b u) A.
Proof.
  intros Hab HA Ht Hu Htu Gt Gu.
  pose proof (T_split _ _ _ _ _ _ _ Hab HA Ht Hu Htu) as Hsp.
  apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_bot _ _ _ _ _ _ _ _ _ Hg Hsp) |].
  pose proof Hg as (Hs & HD & Hr & H); cbn [eval].
  rewrite (csubst_ext (dcomp dvar delta) delta a) by (intros i; apply dsubst_id).
  destruct (split_stage _ _ _ _ Hs Hab) as [[E Hc] | [E Hc]]; rewrite E.
  - (* [a] holds at the stage: the first branch. *)
    assert (Hg' : glue_env (a :: phi) Gamma Delta tau rho delta)
      by exact (conj Hc (conj HD (conj Hr H))).
    pose proof (has_ty_cof_weaken _ a _ _ _ Hsp) as Hsp'.
    pose proof (glue_env_tm_eq _ _ _ _ _ _ Hg' _ _ _
      (E_split_l _ _ _ _ _ _ _ Hsp' ltac:(apply E_hyp; now left))) as Esp.
    exact (rglue_tm_eq _ _ _ _ _ _ (glued_at _ _ _ _ _ _ _ _ n Gt Hg') (E_sym _ _ _ _ _ Esp)
      (glue_env_has_ty _ _ _ _ _ _ Hg' _ _ Hsp')).
  - (* Otherwise [b] holds there: the second branch. *)
    assert (Hg' : glue_env (b :: phi) Gamma Delta tau rho delta)
      by exact (conj Hc (conj HD (conj Hr H))).
    pose proof (has_ty_cof_weaken _ b _ _ _ Hsp) as Hsp'.
    pose proof (glue_env_tm_eq _ _ _ _ _ _ Hg' _ _ _
      (E_split_r _ _ _ _ _ _ _ Hsp' ltac:(apply E_hyp; now left))) as Esp.
    exact (rglue_tm_eq _ _ _ _ _ _ (glued_at _ _ _ _ _ _ _ _ n Gu Hg') (E_sym _ _ _ _ _ Esp)
      (glue_env_has_ty _ _ _ _ _ _ Hg' _ _ Hsp')).
Qed.
