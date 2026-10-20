(** Renaming of the term variables of readings: it respects equality,
    composes, and commutes with application, reflection, readback,
    [if] and Kan composition.

    Source: Written here, for the motive of C1b's [if], which
    Evaluation.v reads under the binder of its variable. A stuck
    composition at [bool] stays stuck under renaming, since renaming
    changes no boolean into another term.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.VcomLaws, CartesianPaths.SyntaxLaws,
    CartesianInterval.Faces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianPaths Require Export VcomLaws SyntaxLaws.
Import ListNotations.

(** * Renaming of readings *)

Lemma rd_ren_ext xi zeta a : (forall n, xi n = zeta n) -> req (rd_ren xi a) (rd_ren zeta a).
Proof. intros H; induction a; simpl; auto; apply tm_ren_ext, H. Qed.

Lemma rd_ren_comp xi zeta a :
  req (rd_ren xi (rd_ren zeta a)) (rd_ren (fun n => xi (zeta n)) a).
Proof. induction a; simpl; auto; apply tm_ren_comp. Qed.

Lemma rteq_ren xi A B : rteq A B -> rteq (rty_ren xi A) (rty_ren xi B).
Proof.
  revert B; induction A; intros []; simpl; try contradiction; auto.
  intros (HL & H0 & H1); split; [| split]; auto using rd_ren_req.
Qed.

Lemma trel_ren xi T T' : trel T T' -> trel (tren xi T) (tren xi T').
Proof. intros H s s' Hs; apply rteq_ren, H, Hs. Qed.

Lemma rapp_ren xi a r : rd_ren xi (rapp a r) = rapp (rd_ren xi a) r.
Proof. destruct a; reflexivity. Qed.

Lemma rline_ren xi A r : rty_ren xi (rline A r) = rline (rty_ren xi A) r.
Proof. destruct A; reflexivity. Qed.

Lemma rend0_ren xi A : rd_ren xi (rend0 A) = rend0 (rty_ren xi A).
Proof. destruct A; reflexivity. Qed.

Lemma rend1_ren xi A : rd_ren xi (rend1 A) = rend1 (rty_ren xi A).
Proof. destruct A; reflexivity. Qed.

Lemma rnf_ren xi a : rnf (rd_ren xi a) = tm_ren xi (rnf a).
Proof. destruct a; reflexivity. Qed.

Lemma rreflect_ren xi A e :
  req (rd_ren xi (rreflect A e)) (rreflect (rty_ren xi A) (tm_ren xi e)).
Proof.
  revert e; induction A as [| L IH a0 a1]; intros e; simpl; [reflexivity |].
  intros [| | j]; [apply req_refl | apply req_refl | apply IH].
Qed.

(** * Readback and [if] *)

Lemma readback_ren xi s v : readback s (vren xi v) = tm_ren xi (readback s v).
Proof.
  revert v; induction s as [| s IH]; intros v; simpl; [apply rnf_ren |].
  f_equal; rewrite <- IH; apply readback_ext; intros sigma.
  unfold vren; rewrite rapp_ren; apply req_refl.
Qed.

Lemma readback_ty_ren xi s T : readback_ty s (tren xi T) = ty_ren xi (readback_ty s T).
Proof.
  revert T; induction s as [| s IH]; intros T; simpl; [reflexivity |].
  rewrite <- IH, <- !readback_ren; f_equal; [apply readback_ty_ext | apply readback_ext ..];
    intros sigma; unfold tren, vren;
    first [rewrite rline_ren; apply rteq_refl | rewrite rend0_ren; apply req_refl
          | rewrite rend1_ren; apply req_refl].
Qed.

Lemma rif_ren xi b a1 a2 n n' :
  (forall e, req (rd_ren xi (n e)) (n' (tm_ren xi e))) ->
  req (rd_ren xi (rif b a1 a2 n)) (rif (rd_ren xi b) (rd_ren xi a1) (rd_ren xi a2) n').
Proof.
  intros H; destruct b as [t |]; simpl; [| reflexivity].
  destruct t; simpl; try apply req_refl; apply H.
Qed.

(** * Kan composition *)

Lemma bool_eqb_ren xi c t : bool_eqb (tm_ren xi c) (tm_ren xi t) = bool_eqb c t.
Proof. destruct c, t; reflexivity. Qed.

Lemma rsys_ren xi F f : tm_ren xi (rsys F f) = rsys F (fun e => tm_ren xi (f e)).
Proof. induction F as [| e F IH]; simpl; [reflexivity | now rewrite IH]. Qed.

Lemma rstuck_ren xi r r' a t bn :
  rd_ren xi (rstuck r r' a t bn) = rstuck r r' a (vren xi t) (tm_ren xi bn).
Proof.
  unfold rstuck; cbv zeta; unfold vren.
  rewrite bool_eqb_ren.
  rewrite (forallb_in_ext (fun e => bool_eqb (tm_ren xi bn) (rnf (rd_ren xi (t (dup (face_mgu e))))))
    (fun e => bool_eqb bn (rnf (t (dup (face_mgu e))))))
    by (intros e _; now rewrite rnf_ren, bool_eqb_ren).
  rewrite (rsys_ext _ (fun e => rnf (rd_ren xi (t (dup (face_mgu e)))))
    (fun e => tm_ren xi (rnf (t (dup (face_mgu e)))))) by (intros e _; apply rnf_ren).
  destruct (_ && _); simpl; [reflexivity |]; now rewrite rsys_ren.
Qed.

Lemma vcom_ren xi s T r r' a t b :
  req (rd_ren xi (vcom s T r r' a t b)) (vcom s (tren xi T) r r' a (vren xi t) (vren xi b)).
Proof.
  revert T a t b; induction s as [| s IH]; intros T a t b; simpl.
  - destruct (dim_eqb r r'); [apply req_refl |].
    destruct (decide [] a); [apply req_refl |].
    rewrite rstuck_ren; unfold vren; rewrite rnf_ren; apply req_refl.
  - intros x; eapply req_trans; [apply IH |]; apply vcom_ext; intros tau.
    + unfold tren; rewrite rline_ren; apply rteq_refl.
    + intros _; unfold vren, tren; cbv zeta.
      destruct (decide [] (csubst tau (cshift a))); [rewrite rapp_ren; apply req_refl |].
      match goal with |- context [decide [] ?c] => destruct (decide [] c) end;
        [rewrite rend0_ren | rewrite rend1_ren]; apply req_refl.
    + unfold vren; rewrite rapp_ren; apply req_refl.
Qed.
