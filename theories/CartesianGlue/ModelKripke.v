(** The relations of C2's model (Model.v) after every substitution of
    dimensions, [kteq] and [ksty], which the domain of a Π type asks:
    their closure under substitution, their instance at the identity,
    and their PER properties and invariance, from ModelPer.v's
    [core_all] at every instance.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §3 (pp. 6–8), whose forcing relations
    are closed under substitutions of dimension names by its Lemma 3.6
    (Monotonicity/Substitution, p. 10), which their clauses'
    quantification over substitutions makes immediate, and C1c's ModelPer.v (CartesianPiSigma), whose consequences of
    [core_all] these restate. Here only the domain of a Π type asks
    for every substitution: [com] in a Π type relates [fill], whose
    base is shifted past the line's variable (Syntax.v), so an
    argument must stay related under that shift.

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require Export ModelPer.

(** * Closure under substitution *)

Lemma kteq_dsubst tau A A' :
  kteq A A' -> kteq (ty_dsubst tau A) (ty_dsubst tau A').
Proof. intros H sigma; rewrite !ty_dsubst_comp; apply H. Qed.

Lemma ksty_dsubst tau A t t' :
  ksty A t t' -> ksty (ty_dsubst tau A) (tm_dsubst tau t) (tm_dsubst tau t').
Proof. intros H sigma; rewrite ty_dsubst_comp, !tm_dsubst_comp; apply H. Qed.

(** The instance at the identity. *)
Lemma kteq_teq A A' : kteq A A' -> teq A A'.
Proof. intros H; specialize (H dvar); rewrite !ty_dsubst_id in H; exact H. Qed.

Lemma ksty_sty A t t' : ksty A t t' -> sty A t t'.
Proof. intros H; specialize (H dvar); rewrite ty_dsubst_id, !tm_dsubst_id in H; exact H. Qed.

(** * Symmetry, transitivity and invariance *)

Corollary kcore_all A A' :
  kteq A A' ->
  (forall t t', ksty A t t' <-> ksty A' t t') /\ kteq A' A /\
  (forall A'', kteq A' A'' -> kteq A A'') /\ ksty_per A.
Proof. apply kcore; intros; apply core_all. Qed.

Corollary kteq_ksty A A' t t' : kteq A A' -> ksty A t t' <-> ksty A' t t'.
Proof. intros H; exact (proj1 (kcore_all A A' H) t t'). Qed.

Corollary kteq_sym A A' : kteq A A' -> kteq A' A.
Proof. intros H; exact (proj1 (proj2 (kcore_all A A' H))). Qed.

Corollary kteq_trans A A' A'' : kteq A A' -> kteq A' A'' -> kteq A A''.
Proof. intros H; exact (proj1 (proj2 (proj2 (kcore_all A A' H))) A''). Qed.

Corollary kteq_refl_l A A' : kteq A A' -> kteq A A.
Proof. intros H; exact (kteq_trans _ _ _ H (kteq_sym _ _ H)). Qed.

Corollary kteq_per A A' : kteq A A' -> ksty_per A.
Proof. intros H; exact (proj2 (proj2 (proj2 (kcore_all A A' H)))). Qed.

Corollary ksty_sym A A' t t' : kteq A A' -> ksty A t t' -> ksty A t' t.
Proof. intros H; exact (proj1 (kteq_per _ _ H) t t'). Qed.

Corollary ksty_trans A A' t t' t'' :
  kteq A A' -> ksty A t t' -> ksty A t' t'' -> ksty A t t''.
Proof. intros H; exact (proj2 (kteq_per _ _ H) t t' t''). Qed.

(** * Examples *)

(** [bool] is equal to itself after every substitution, and [true] is
    related to itself there. *)
Example kteq_bool : kteq TBool TBool.
Proof. intros sigma; exact teq_bool. Qed.

Example ksty_true : ksty TBool ttrue ttrue.
Proof.
  intros sigma; cbn [ty_dsubst tm_dsubst]; apply sty_bool.
  exists ttrue; split; [left; reflexivity | split; apply whs_refl].
Qed.
