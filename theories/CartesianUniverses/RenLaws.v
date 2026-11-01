(** Renaming of the term variables of C4's readings commutes with the
    lift of a code, with the neutral code a decoding is read by, and
    with the stuck composition at [bool], up to the pointwise equality
    [req] of ReadingLaws.v, and respects it; a stuck composition depends
    only on the normal forms of its base and of its tube on the faces;
    the laws that EvalRen.v's commutation of evaluation with renaming
    uses. The circle's readings and codes need no law here: [RHcom] and
    [RCode] rename as their parts do.

    Source: Written here, following C3's RenLaws.v (CartesianCircle),
    and through it C2's, C1c's and C1b's, and Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München, §3.2 (p. 21). Departure for the universes:
    reflection and the projections are by fuel and read codes by
    evaluation (Evaluation.v), so their commutation with renaming,
    C3's here, joins EvalRen.v's induction.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.ReadingLaws, CartesianUniverses.SyntaxLaws,
    CartesianInterval.Faces, CartesianInterval.Decision,
    LibRen.Renamings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.LibRen Require Import Renamings.
From Loquat.CartesianUniverses Require Export ReadingLaws.
From Loquat.CartesianUniverses Require Import SyntaxLaws.

(** * Renaming of readings *)

Lemma env_req_venv xi tau rho rho' :
  env_req (renv xi rho) rho' -> env_req (renv xi (venv tau rho)) (venv tau rho').
Proof. intros H k sigma; apply H. Qed.

Lemma env_req_econs xi v v' rho rho' :
  vreq (vren xi v) v' -> env_req (renv xi rho) rho' ->
  env_req (renv xi (econs v rho)) (econs v' rho').
Proof. intros Hv H [| k]; simpl; [exact Hv | apply H]. Qed.

(** Past a binder, the renaming is lifted. *)
Lemma req_ren_up xi a b :
  req (rd_ren xi a) b -> req (rd_ren (up_ren xi) (rd_ren S a)) (rd_ren S b).
Proof.
  intros H; eapply req_trans; [apply rd_ren_comp |].
  eapply req_trans; [apply (rd_ren_ext _ (fun n => S (xi n))); reflexivity |].
  eapply req_trans; [apply req_sym, (rd_ren_comp S xi) |].
  apply req_ren, H.
Qed.

Lemma env_req_up xi rho rho' :
  env_req (renv xi rho) rho' -> env_req (renv (up_ren xi) (renv S rho)) (renv S rho').
Proof. intros H k sigma; apply req_ren_up, H. Qed.

Lemma rd_ren_lift xi a : rd_ren xi (rlift a) = rlift (rd_ren xi a).
Proof. destruct a; reflexivity. Qed.

Lemma req_ren_lift xi a b : req (rd_ren xi a) b -> req (rd_ren xi (rlift a)) (rlift b).
Proof. intros H; rewrite rd_ren_lift; apply req_lift, H. Qed.

Lemma unlift_ren xi e : unlift (tm_ren xi e) = tm_ren xi (unlift e).
Proof. induction e; try reflexivity; exact IHe. Qed.

Lemma nflift_ren xi t : nflift (tm_ren xi t) = tm_ren xi (nflift t).
Proof. revert xi; induction t; intros xi; simpl; rewrite ?IHt1, ?IHt2, ?IHt3, ?IHt; reflexivity. Qed.

Lemma pushlift_ren xi e : pushlift (tm_ren xi e) = tm_ren xi (pushlift e).
Proof. revert xi; induction e; intros xi; try reflexivity; simpl; rewrite IHe, nflift_ren; reflexivity. Qed.

Lemma rnfo_ren xi a : rnfo (rd_ren xi a) = option_map (tm_ren xi) (rnfo a).
Proof. destruct a; reflexivity. Qed.

(** ** Composition at [bool] *)

Lemma bool_eqb_ren xi c t : bool_eqb (tm_ren xi c) (tm_ren xi t) = bool_eqb c t.
Proof. destruct c; simpl; try reflexivity; destruct t; reflexivity. Qed.

Lemma rsys_ext F f g : (forall e, In e F -> f e = g e) -> rsys F f = rsys F g.
Proof.
  induction F as [| e F IH]; intros H; simpl; [reflexivity |].
  rewrite (H e (or_introl eq_refl)), IH; [reflexivity |]; intros e' He; apply H; right; exact He.
Qed.

(** A stuck composition depends only on the normal forms of its base
    and of its tube on the faces. *)
Lemma rstuck_ext R R' A T T' bv bv' : rnfo bv = rnfo bv' ->
  (forall e, In e (faces A) -> rnfo (T (dup (face_mgu e))) = rnfo (T' (dup (face_mgu e)))) ->
  rstuck R R' A T bv = rstuck R R' A T' bv'.
Proof.
  intros Hb Hf; unfold rstuck; cbv zeta; rewrite Hb, (rsys_ext _ _ _ Hf).
  destruct (rnfo bv') as [bn |]; [| reflexivity].
  destruct (rsys _ _); [| reflexivity].
  erewrite (forallb_in_ext _ _ (faces A)); [reflexivity |].
  intros e He; rewrite (Hf e He); reflexivity.
Qed.

Lemma rsys_ren xi F f :
  rsys F (fun e => option_map (tm_ren xi) (f e)) = option_map (tm_ren xi) (rsys F f).
Proof.
  induction F as [| e F IH]; simpl; [reflexivity |].
  rewrite IH; destruct (f e), (rsys F f); reflexivity.
Qed.

Lemma req_ren_stuck xi r r' a t t' b b' :
  vreq (vren xi t) t' -> req (rd_ren xi b) b' ->
  req (rd_ren xi (rstuck r r' a t b)) (rstuck r r' a t' b').
Proof.
  intros Ht Hb; unfold rstuck; cbv zeta.
  rewrite <- (rnfo_req _ _ Hb), rnfo_ren.
  assert (Hf : forall e, rnfo (t' (dup (face_mgu e)))
                         = option_map (tm_ren xi) (rnfo (t (dup (face_mgu e)))))
    by (intros e; rewrite <- (rnfo_req _ _ (Ht _)); apply rnfo_ren).
  rewrite (rsys_ext _ (fun e => rnfo (t' (dup (face_mgu e)))) _ (fun e _ => Hf e)), rsys_ren.
  destruct (rnfo b) as [bn |]; simpl; [| apply req_refl].
  destruct (rsys _ _) as [T |]; simpl; [| apply req_refl].
  rewrite bool_eqb_ren.
  rewrite (forallb_in_ext
    (fun e => match rnfo (t' (dup (face_mgu e))) with
              | Some n => bool_eqb (tm_ren xi bn) n | None => false end)
    (fun e => match rnfo (t (dup (face_mgu e))) with
              | Some n => bool_eqb bn n | None => false end));
    [| intros e _; rewrite Hf; destruct (rnfo _); simpl; [apply bool_eqb_ren | reflexivity]].
  destruct (_ && _); apply req_refl.
Qed.
