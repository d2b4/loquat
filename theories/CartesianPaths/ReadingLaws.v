(** Equality of readings for the evaluation of C1b and C1b-SNe:
    readings compared pointwise form an equivalence that reflection,
    renaming, [if] and readback respect, and renaming commutes with the
    lines and endpoints of readings of types. Equality of stages is in
    StageLaws.v.

    Source: Written here, following the laws of C1b-SNe's domain, first
    written in CartesianPaths_SNe, extended with renaming. C1b-SNe uses
    this file.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.Domain, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export Domain.
Import ListNotations.

(** * Equality of readings *)

Lemma req_refl a : req a a.
Proof. induction a; simpl; auto. Qed.

Lemma req_sym a b : req a b -> req b a.
Proof. revert b; induction a; intros []; simpl; auto. Qed.

Lemma req_trans a b c : req a b -> req b c -> req a c.
Proof.
  revert b c; induction a; intros [] []; simpl; intros; try contradiction;
    [congruence | eauto].
Qed.

Lemma rteq_refl A : rteq A A.
Proof. induction A; simpl; auto using req_refl. Qed.

Lemma rteq_sym A B : rteq A B -> rteq B A.
Proof. revert B; induction A; intros []; simpl; intuition auto using req_sym. Qed.

Lemma rteq_trans A B C : rteq A B -> rteq B C -> rteq A C.
Proof.
  revert B C; induction A; intros [] []; simpl; intros; try contradiction; auto.
  intuition eauto using req_trans.
Qed.

Lemma rapp_req a b r : req a b -> req (rapp a r) (rapp b r).
Proof. destruct a, b; simpl; intros; try contradiction; congruence || auto. Qed.

Lemma rline_rteq A B r : rteq A B -> rteq (rline A r) (rline B r).
Proof. destruct A, B; simpl; intuition. Qed.

Lemma rend0_rteq A B : rteq A B -> req (rend0 A) (rend0 B).
Proof. destruct A, B; simpl; intuition. Qed.

Lemma rend1_rteq A B : rteq A B -> req (rend1 A) (rend1 B).
Proof. destruct A, B; simpl; intuition. Qed.

Lemma rnf_req a b : req a b -> rnf a = rnf b.
Proof. destruct a, b; simpl; intros; try contradiction; auto. Qed.

Lemma rd_ren_req xi a b : req a b -> req (rd_ren xi a) (rd_ren xi b).
Proof. revert b; induction a; intros []; simpl; intros; try contradiction; [congruence | auto]. Qed.

Lemma rline_ren xi A r : rty_ren xi (rline A r) = rline (rty_ren xi A) r.
Proof. destruct A; reflexivity. Qed.

Lemma rend0_ren xi A : rd_ren xi (rend0 A) = rend0 (rty_ren xi A).
Proof. destruct A; reflexivity. Qed.

Lemma rend1_ren xi A : rd_ren xi (rend1 A) = rend1 (rty_ren xi A).
Proof. destruct A; reflexivity. Qed.

Lemma rreflect_rteq A B e : rteq A B -> req (rreflect A e) (rreflect B e).
Proof.
  revert B e; induction A as [| L IH a0 a1]; intros [| L' a0' a1'] e;
    simpl; try contradiction; auto.
  intros (HL & H0 & H1) [| | j]; auto.
Qed.

(** * [if] *)

Lemma rif_req b b' a1 a1' a2 a2' n n' :
  req b b' -> req a1 a1' -> req a2 a2' -> (forall e, req (n e) (n' e)) ->
  req (rif b a1 a2 n) (rif b' a1' a2' n').
Proof.
  destruct b, b'; simpl; intros; try contradiction; subst; [| reflexivity].
  destruct t0; auto.
Qed.

(** [rif] on a normal form: a branch, or the neutral case. *)
Lemma rif_cases c a1 a2 neu :
  (c = ttrue /\ rif (RNf c) a1 a2 neu = a1) \/ (c = tfalse /\ rif (RNf c) a1 a2 neu = a2) \/
  rif (RNf c) a1 a2 neu = neu c.
Proof. destruct c; simpl; auto. Qed.

(** * Readback respects equality *)

Lemma readback_ext s v w :
  (forall sigma, req (v sigma) (w sigma)) -> readback s v = readback s w.
Proof.
  revert v w; induction s as [| s IH]; intros v w H; simpl.
  - apply rnf_req, H.
  - f_equal; apply IH; intros sigma; apply rapp_req, H.
Qed.

Lemma readback_ty_ext s T T' :
  (forall sigma, rteq (T sigma) (T' sigma)) -> readback_ty s T = readback_ty s T'.
Proof.
  revert T T'; induction s as [| s IH]; intros T T' H; simpl; [reflexivity |].
  f_equal; [apply IH; intros sigma; apply rline_rteq, H | apply readback_ext ..];
    intros sigma; [apply rend0_rteq | apply rend1_rteq]; apply H.
Qed.
