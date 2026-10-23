(** Renaming of the term variables of C2's readings commutes with
    reflection, the projections, [unglue] off the cofibration and C1b's
    stuck composition at [bool], up to the pointwise equality [req] of
    ReadingLaws.v, and respects it; a stuck composition depends only on
    the normal forms of its base and of its tube on the faces; the laws
    that EvalRen.v's commutation of evaluation with renaming uses.

    Source: Written here, following C1c's RenLaws.v (CartesianPiSigma),
    with the readings of Glue types, and C1b's RenLaws.v (CartesianPaths),
    which keeps these laws apart from the commutation in its EvalRen.v,
    and Abel, Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU München, §3.2 (p. 21).
    C2's reflection recurs on the type, so its commutation with
    renaming is by induction on the type.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.ReadingLaws, CartesianGlue.SyntaxLaws,
    CartesianInterval.Faces, CartesianInterval.Decision,
    LibRen.Renamings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.LibRen Require Import Renamings.
From Loquat.CartesianGlue Require Export ReadingLaws.
From Loquat.CartesianGlue Require Import SyntaxLaws.

(** * Renaming of readings *)

Lemma rd_ren_reflect xi A rho delta e :
  rd_ren xi (rreflect A rho delta e) = rreflect A (renv xi rho) delta (tm_ren xi e).
Proof.
  induction A; try reflexivity; simpl; destruct (decide _ _); [apply IHA1 | reflexivity].
Qed.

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

Lemma req_ren_reflect xi A rho rho' delta delta' e :
  env_req (renv xi rho) rho' -> seq delta delta' ->
  req (rd_ren xi (rreflect A rho delta e)) (rreflect A rho' delta' (tm_ren xi e)).
Proof. rewrite rd_ren_reflect; apply req_reflect. Qed.

Lemma vreq_ren_reflect xi A rho rho' delta delta' e :
  env_req (renv xi rho) rho' -> seq delta delta' ->
  vreq (vren xi (vreflect A rho delta e)) (vreflect A rho' delta' (tm_ren xi e)).
Proof.
  intros H Hd sigma; unfold vren, vreflect; rewrite tm_dsubst_ren.
  apply req_ren_reflect; [apply env_req_venv, H | exact (dcomp_seq _ _ _ _ (seq_refl _) Hd)].
Qed.

Lemma rd_ren_fst xi a : rd_ren xi (vfst a) = vfst (rd_ren xi a).
Proof. destruct a; try reflexivity; destruct t; try reflexivity; apply rd_ren_reflect. Qed.

Lemma req_ren_snd xi a x : req (rd_ren xi (vsnd a x)) (vsnd (rd_ren xi a) (vren xi x)).
Proof.
  destruct a; try apply req_refl; destruct t; try apply req_refl; simpl vsnd.
  apply req_ren_reflect; [| apply seq_refl].
  intros [| k] sigma; apply req_refl.
Qed.

Lemma rd_ren_unglue xi a : rd_ren xi (vunglue a) = vunglue (rd_ren xi a).
Proof. destruct a; try reflexivity; destruct t; try reflexivity; apply rd_ren_reflect. Qed.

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
