(** The stages that satisfy a list of C1a-Conj's cofibrations, for the
    semantic judgments of C5's completeness model (NbeSemJudg.v): each
    cofibration holds at the stage in C1a-Conj's semantics ([csat]); so
    a stage satisfies what its hypotheses entail, by the soundness of
    entailment, and so one side of each disjunction they entail, with
    no decision of which; it satisfies them at every later stage and,
    weakened, at a stage consed with a dimension; and it agrees on the
    dimensions they equate. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's InstanceLaws.v
    (CartesianInterval), whose [sat] asks each instance entailed
    without hypotheses, over C1a-Conj's Semantics.v.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Semantics Stability.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianInterval_Conj Require Import Entailment.
Import ListNotations.

(** * Stages that satisfy hypotheses *)

(** [csat δ φ]: the stage [δ] satisfies each cofibration of [φ]. *)
Definition csat (delta : nat -> dim) (phi : list cof) : Prop :=
  forall c, In c phi -> CartesianInterval_Conj.Semantics.sat delta c.

Lemma csat_nil delta : csat delta [].
Proof. intros c []. Qed.

(** A stage that satisfies hypotheses satisfies those they entail. *)
Lemma csat_cof_le delta psi phi :
  CartesianInterval_Conj.Stability.cof_le psi phi -> csat delta psi -> csat delta phi.
Proof.
  intros H Hs c Hc; exact (CartesianInterval_Conj.Semantics.entails_sound _ _ (H c Hc) delta Hs).
Qed.

(** A stage that satisfies hypotheses satisfies them at every stage
    after it, entails no absurdity, and satisfies one side of each
    disjunction they entail. *)
Lemma csat_comp delta sigma phi : csat delta phi -> csat (dcomp sigma delta) phi.
Proof. intros H c Hc; exact (CartesianInterval_Conj.Semantics.sat_mono _ sigma c (H c Hc)). Qed.

(** A stage consed with a dimension satisfies the hypotheses weakened
    under a dimension binder that the stage satisfies. *)
Lemma csat_shift delta r phi : csat delta phi -> csat (dscons r delta) (cshift_ctx phi).
Proof.
  intros H c Hc; unfold cshift_ctx in Hc; apply in_map_iff in Hc; destruct Hc as (c' & <- & Hc').
  unfold cshift; apply CartesianInterval_Conj.Semantics.sat_csubst; exact (H c' Hc').
Qed.

(** A stage that satisfies hypotheses agrees on two dimensions they
    equate. *)
Lemma csat_entails_eq delta phi r r' : csat delta phi -> entails phi (ceq r r') ->
  dsubst delta r = dsubst delta r'.
Proof. intros H He; exact (CartesianInterval_Conj.Semantics.entails_sound _ _ He delta H). Qed.

Lemma csat_absurd delta phi : csat delta phi -> entails phi cbot -> False.
Proof. intros H Hb; discriminate (CartesianInterval_Conj.Semantics.entails_sound _ _ Hb delta H). Qed.

Lemma csat_split delta phi a b : csat delta phi -> entails phi (cor a b) ->
  csat delta (a :: phi) \/ csat delta (b :: phi).
Proof.
  intros H Hab; destruct (CartesianInterval_Conj.Semantics.entails_sound _ _ Hab delta H) as [Ha | Hb];
    [left | right]; intros c [<- | Hc]; auto.
Qed.

(** * Examples *)

(** No stage satisfies the absurd cofibration. *)
Example csat_bot delta : ~ csat delta [cbot].
Proof. intros H; exact (csat_absurd _ _ H (entails_head _ _)). Qed.
