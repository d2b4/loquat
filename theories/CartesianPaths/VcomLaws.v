(** Kan composition and [if] on readings respect equality: [vcom]
    reads its tube only at stages where the tube's cofibration holds,
    so tubes equal there give equal compositions.

    Source: Written here, for Evaluation.v's [vcom] and [rif]; the
    tube of a stuck composition is read at the unifiers of the faces
    of its cofibration, which satisfy it (CartesianInterval's
    Faces.v).

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.Evaluation, CartesianPaths.ReadingLaws,
    CartesianInterval.Faces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianPaths Require Export Evaluation ReadingLaws.
Import ListNotations.

(** * [if] *)

Lemma rif_req b b' a1 a1' a2 a2' n n' :
  req b b' -> req a1 a1' -> req a2 a2' -> (forall e, req (n e) (n' e)) ->
  req (rif b a1 a2 n) (rif b' a1' a2' n').
Proof.
  destruct b, b'; simpl; intros; try contradiction; subst; [| reflexivity].
  destruct t0; auto.
Qed.

(** * Kan composition respects equality *)

(** The tube is read only at stages where its cofibration holds. *)
Definition tube_rel (a : cof) (t t' : val) : Prop :=
  forall tau, decide [] (csubst tau (cshift a)) = true -> req (t tau) (t' tau).

Lemma forallb_in_ext {X} (f g : X -> bool) l :
  (forall x, In x l -> f x = g x) -> forallb f l = forallb g l.
Proof.
  induction l as [| x l IH]; simpl; intros H; [reflexivity |].
  rewrite (H x (or_introl eq_refl)), IH; auto.
Qed.

Lemma rsys_ext F f g : (forall e, In e F -> f e = g e) -> rsys F f = rsys F g.
Proof.
  induction F as [| e F IH]; simpl; intros H; [reflexivity |].
  rewrite (H e (or_introl eq_refl)), IH; auto.
Qed.

Lemma csubst_dscons_cshift r a : csubst (dscons r dvar) (cshift a) = a.
Proof.
  unfold cshift; rewrite csubst_comp; transitivity (csubst dvar a); [| apply csubst_id].
  apply csubst_ext; intros n; reflexivity.
Qed.

(** A face's unifier makes the cofibration hold. *)
Lemma face_tube a e :
  In e (faces a) -> decide [] (csubst (dup (face_mgu e)) (cshift a)) = true.
Proof.
  intros H; apply sat_dvar_decide, sat_csubst.
  apply (sat_ext (dup (face_mgu e))); [intros n; symmetry; apply dsubst_id |].
  apply sat_shift, face_mgu_sat_cof, H.
Qed.

Lemma rstuck_ext r r' a t t' bn :
  tube_rel a t t' -> rstuck r r' a t bn = rstuck r r' a t' bn.
Proof.
  intros H.
  assert (Hf : forall e, In e (faces a) ->
    rnf (t (dup (face_mgu e))) = rnf (t' (dup (face_mgu e))))
    by (intros e He; apply rnf_req, H, face_tube, He).
  unfold rstuck; cbv zeta.
  rewrite (forallb_in_ext (fun e => bool_eqb bn (rnf (t (dup (face_mgu e)))))
    (fun e => bool_eqb bn (rnf (t' (dup (face_mgu e))))))
    by (intros e He; now rewrite Hf).
  now rewrite (rsys_ext _ _ _ Hf).
Qed.

Lemma vcom_ext s T T' r r' a t t' b b' :
  (forall tau, rteq (T tau) (T' tau)) -> tube_rel a t t' ->
  (forall tau, req (b tau) (b' tau)) ->
  req (vcom s T r r' a t b) (vcom s T' r r' a t' b').
Proof.
  revert T T' a t t' b b'; induction s as [| s IH]; intros T T' a t t' b b' HT Ht Hb; simpl.
  - destruct (dim_eqb r r'); [apply Hb |].
    destruct (decide [] a) eqn:Ha.
    + apply Ht; now rewrite csubst_dscons_cshift.
    + rewrite (rnf_req _ _ (Hb dvar)), (rstuck_ext _ _ _ _ _ _ Ht); apply req_refl.
  - intros x; apply IH; [intros tau; apply rline_rteq, HT | | intros tau; apply rapp_req, Hb].
    intros tau _; cbv zeta; destruct (decide [] (csubst tau (cshift a))) eqn:Ha.
    + apply rapp_req, Ht, Ha.
    + match goal with |- context [decide [] ?c] => destruct (decide [] c) end;
        [apply rend0_rteq | apply rend1_rteq]; apply HT.
Qed.
