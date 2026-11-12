(** The stages that satisfy a list of C1a-Conj's cofibrations, for the
    semantic judgments of C5's completeness model (NbeSemJudg.v): each
    cofibration holds at the stage in C1a-Conj's semantics ([csat]); so
    a stage satisfies what its hypotheses entail, by the soundness of
    entailment, and so one side of each disjunction they entail, the
    first exactly where it is decided at the stage; what it satisfies
    is entailed there without hypotheses, so satisfaction is decided;
    it satisfies them at every later stage and, weakened, at a stage
    consed with a dimension; and it agrees on the dimensions they
    equate. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's InstanceLaws.v
    (CartesianInterval), whose [sat] asks each instance entailed
    without hypotheses and whose [split_stage] decides the side, over
    C1a-Conj's Semantics.v.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Semantics Stability Decision.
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

(** Hypotheses with one more cofibration: their tail, and their
    extension by a cofibration the stage satisfies. *)
Lemma csat_tl delta c phi : csat delta (c :: phi) -> csat delta phi.
Proof. intros H c' Hc; apply H; right; exact Hc. Qed.

Lemma csat_cons delta c phi :
  csat delta phi -> CartesianInterval_Conj.Semantics.sat delta c -> csat delta (c :: phi).
Proof. intros H Hc c' [<- | Hc']; [exact Hc | exact (H c' Hc')]. Qed.

(** A stage satisfies what its hypotheses entail, and it satisfies
    exactly what is entailed, without hypotheses, at the stage. *)
Lemma csat_entails delta phi a :
  csat delta phi -> entails phi a -> CartesianInterval_Conj.Semantics.sat delta a.
Proof. intros H Ha; exact (CartesianInterval_Conj.Semantics.entails_sound _ _ Ha delta H). Qed.

Lemma sat_entails_nil delta a :
  CartesianInterval_Conj.Semantics.sat delta a -> entails [] (csubst delta a).
Proof.
  intros H; apply CartesianInterval_Conj.Decision.entails_complete; intros sigma _.
  apply CartesianInterval_Conj.Semantics.sat_csubst, CartesianInterval_Conj.Semantics.sat_mono, H.
Qed.

Lemma entails_nil_sat delta a :
  entails [] (csubst delta a) -> CartesianInterval_Conj.Semantics.sat delta a.
Proof.
  intros H; pose proof (CartesianInterval_Conj.Semantics.entails_sound _ _ H dvar
                          (fun c (Hc : In c []) => match Hc with end)) as S.
  apply CartesianInterval_Conj.Semantics.sat_csubst in S.
  exact (proj1 (CartesianInterval_Conj.Semantics.sat_ext _ _ _ (fun n => dsubst_id (delta n))) S).
Qed.

(** Whether a stage satisfies a cofibration is decided. *)
Lemma sat_stage_dec delta a :
  {CartesianInterval_Conj.Semantics.sat delta a} + {~ CartesianInterval_Conj.Semantics.sat delta a}.
Proof.
  destruct (CartesianInterval_Conj.Decision.decide [] (csubst delta a)) eqn:E; [left | right].
  - apply entails_nil_sat, CartesianInterval_Conj.Decision.decide_sound, E.
  - intros H; rewrite (CartesianInterval_Conj.Decision.decide_complete _ _ (sat_entails_nil _ _ H)) in E;
      discriminate.
Qed.

(** At a stage where [a ∨ b] holds, [a] is decided true there and
    holds, or it is decided false and [b] holds. *)
Lemma csat_split_stage delta phi a b : csat delta phi -> entails phi (cor a b) ->
  (CartesianInterval_Conj.Decision.decide [] (csubst delta a) = true /\ csat delta (a :: phi)) \/
  (CartesianInterval_Conj.Decision.decide [] (csubst delta a) = false /\ csat delta (b :: phi)).
Proof.
  intros Hs Hab; destruct (CartesianInterval_Conj.Decision.decide [] (csubst delta a)) eqn:E.
  - left; split; [reflexivity |]; apply csat_cons;
      [exact Hs | apply entails_nil_sat, CartesianInterval_Conj.Decision.decide_sound, E].
  - right; split; [reflexivity |]; apply csat_cons; [exact Hs |].
    destruct (csat_entails _ _ _ Hs Hab) as [Ha | Hb]; [| exact Hb].
    rewrite (CartesianInterval_Conj.Decision.decide_complete _ _ (sat_entails_nil _ _ Ha)) in E;
      discriminate.
Qed.

(** * Examples *)

(** No stage satisfies the absurd cofibration. *)
Example csat_bot delta : ~ csat delta [cbot].
Proof. intros H; exact (csat_absurd _ _ H (entails_head _ _)). Qed.
