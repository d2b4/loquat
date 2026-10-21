(** Filling and coercion in C1c: when a [com] has its premises, so
    does the filling of its tube and base to a fresh dimension, which
    has the type of the line and is the base at [r], the tube on [α],
    and the [com] to [s] at [s]; coercion, the [com] with an empty
    tube, has its premises when its base has the line's type at [r].

    Source: Written here, for the filling and coercion of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.7 (pp. 442 and
    444), which defines them by [com] and lists the three boundaries of
    filling (p. 442) that [fill_base], [fill_dsubst1] and [fill_tube]
    prove here.

    System: CartesianPiSigma. Layer: syntactic metatheory.
    Dependencies: CartesianPiSigma.KanTyping, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export KanTyping.
Import ListNotations.

(** * Filling and coercion *)

Lemma kan_ok_fill phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  kan_ok (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst (dup dshift) A)
    (dshift_dim r) (dvar 0) (cshift a) (tm_dsubst (dup dshift) t) (tm_dshift b).
Proof. intros H; exact (kan_ok_dsubst dshift _ _ _ _ _ _ _ _ H). Qed.

Lemma ty_dsubst1_fill A : ty_dsubst1 (dvar 0) (ty_dsubst (dup dshift) A) = A.
Proof.
  unfold ty_dsubst1; rewrite ty_dsubst_comp; etransitivity; [| apply ty_dsubst_id];
    apply ty_dsubst_ext; intros [|n]; reflexivity.
Qed.

Lemma has_ty_fill phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) A.
Proof.
  intros H; pose proof (has_ty_kan _ _ _ _ _ _ _ _ (kan_ok_fill _ _ _ _ _ _ _ _ H)) as Hf.
  now rewrite ty_dsubst1_fill in Hf.
Qed.

Lemma fill_dsubst1 A r a t b s :
  tm_dsubst1 s (fill A r a t b) = com A r s a t b.
Proof.
  unfold fill, tm_dsubst1; cbn [tm_dsubst].
  change (tm_dsubst (dscons s dvar) (tm_dshift b)) with (tm_dsubst1 s (tm_dshift b)).
  rewrite tm_dsubst1_shift, csubst1_dshift_dim; unfold cshift; rewrite csubst_comp; cbn.
  f_equal; [rewrite ty_dsubst_comp | apply csubst_id | rewrite tm_dsubst_comp];
    try (etransitivity; [| first [apply ty_dsubst_id | apply tm_dsubst_id]];
         first [apply ty_dsubst_ext | apply tm_dsubst_ext]; intros [|n]; reflexivity).
Qed.

Lemma tm_dsubst1_fill_tube t : tm_dsubst1 (dvar 0) (tm_dsubst (dup dshift) t) = t.
Proof.
  unfold tm_dsubst1; rewrite tm_dsubst_comp; etransitivity; [| apply tm_dsubst_id];
    apply tm_dsubst_ext; intros [|n]; reflexivity.
Qed.

(** At [r] the filler is the base, and on [α] the tube. *)
Lemma fill_base phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  tm_eq phi Gamma (tm_dsubst1 r (fill A r a t b)) b (ty_dsubst1 r A).
Proof.
  intros H; rewrite fill_dsubst1.
  apply E_com_refl; [exact (has_ty_kan phi Gamma A r r a t b H) | apply Entailment.E_refl].
Qed.

Lemma fill_tube phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) t A.
Proof.
  intros H; assert (Hf : has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma)
    (fill A r a t b) (ty_dsubst1 (dvar 0) (ty_dsubst (dup dshift) A)))
    by (rewrite ty_dsubst1_fill; apply has_ty_cof_weaken, (has_ty_fill _ _ _ _ _ _ _ _ H)).
  pose proof (E_com_tube _ _ _ _ _ _ _ _ Hf (E_hyp _ _ (in_eq _ _))) as He.
  rewrite tm_dsubst1_fill_tube, ty_dsubst1_fill in He; exact He.
Qed.

Lemma kan_ok_coe phi Gamma A r r' b :
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> has_ty phi Gamma b (ty_dsubst1 r A) ->
  kan_ok phi Gamma A r r' cbot abort b.
Proof.
  intros HA Hb; repeat split; [exact HA | | exact Hb |].
  - apply T_abort; [apply E_hyp; now left |].
    apply (proj1 (proj2 judg_cof_le) _ _ _ HA); apply cof_le_incl; intros c Hc; now right.
  - apply E_sym, E_absurd; [apply E_hyp; now left | now apply has_ty_cof_weaken].
Qed.

Lemma has_ty_coe phi Gamma A r r' b :
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> has_ty phi Gamma b (ty_dsubst1 r A) ->
  has_ty phi Gamma (coe A r r' b) (ty_dsubst1 r' A).
Proof. intros HA Hb; exact (has_ty_kan _ _ _ _ _ _ _ _ (kan_ok_coe _ _ _ _ r' _ HA Hb)). Qed.
