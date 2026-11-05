(** The readings of a code of a Glue type in C4's completeness model
    (C4's Norm, part (n3d8g7c4a2b2), docs/plans/c4-norm.md).
    Evaluation.v evaluates a code of a Glue type, at the stages where
    its cofibration holds, as its part's value, and elsewhere as the
    code. From such a stage on, the code is cofinal with its part
    ([ccof_cglue_on]); elsewhere it reads the code, whose decoding is
    the Glue type, under an environment cofinal with its own
    ([ccode_cglue_off], [cenv_cof_cglue_off]); and its lift is cofinal
    with the code of the lifted part and base ([ccof_clift_cglue]).
    With two helpers for NbeGlueCodes.v: the clause of [univ_rel] at a
    stage from the shifts there ([univ_at_shift]), and the inversion
    of [teq_] at a decoding whose term reads a code ([teq_el_inv]).

    Source: Written here. C3 (CartesianCircle) has no universes; the
    readings off the cofibration follow NbeSemElCodes.v's
    [cenv_cof_ccon] and NbeSemLiftCon.v's [ccof_clift_ccon].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Decision, CartesianInterval.StageDecisions,
    CartesianUniverses.NbeSemElCodes, CartesianUniverses.NbeUnatStages,
    CartesianUniverses.NbeLiftReadings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision StageDecisions.
From Loquat.CartesianUniverses Require Import NbeUnatStages NbeLiftReadings.
From Loquat.CartesianUniverses Require Export NbeSemElCodes.
Import ListNotations.

(** * The readings of a code of a Glue type *)

Lemma eval_cglue n c t f b r delta : eval (S n) (cglue c t f b) r delta =
  fun sigma => if decide [] (csubst (dcomp sigma delta) c) then eval n t r delta sigma
               else vcode (TGlue c (TEl t) f (TEl b)) r delta sigma.
Proof. reflexivity. Qed.

Section Readings.

Variables (c : cof) (t f b : tm) (rho : cenv) (delta : stage).
Hypothesis G : cereg rho.

Let X := ceval (cglue c t f b) rho delta.
Let T := ceval t rho delta.
Let A := TGlue c (TEl t) f (TEl b).

(** From a stage where its cofibration holds, the code is cofinal with
    its part. *)
Lemma ccof_cglue_on sigma : decide [] (csubst (dcomp sigma delta) c) = true ->
  ccof (comp_shift sigma X) (comp_shift sigma T).
Proof.
  intros D.
  assert (Ds : forall tau, decide [] (csubst (dcomp (dcomp tau sigma) delta) c) = true)
    by (intros tau; rewrite <- decide_assoc; apply decide_dcomp, D).
  split; intros [| n].
  - exists 0; intros s; exact I.
  - exists (S n); intros s; unfold comp_shift, vshift, X, ceval; rewrite eval_cglue, Ds.
    apply eval_le; [lia | apply env_le_refl].
  - exists 0; intros s; exact I.
  - exists (S (S n)); intros s; unfold comp_shift, vshift, X, T, ceval; rewrite eval_cglue, Ds.
    apply eval_le; [lia |]; intros k; apply (cereg_mono _ G); lia.
Qed.

(** Off its cofibration, the code reads the Glue type, under an
    environment cofinal with the shift of [ρ]. *)
Lemma ccode_cglue_off sigma : decide [] (csubst (dcomp sigma delta) c) = false ->
  ccode X sigma A (dcomp sigma delta).
Proof.
  intros D; exists 1, (venv sigma (cat rho 1)).
  unfold X, ceval; rewrite eval_cglue, D; reflexivity.
Qed.

Lemma ccode_cglue_off_eq sigma A1 delta1 : decide [] (csubst (dcomp sigma delta) c) = false ->
  ccode X sigma A1 delta1 -> A1 = A /\ delta1 = dcomp sigma delta.
Proof.
  intros D ([| n] & r & E); [discriminate |].
  unfold X, ceval in E; rewrite eval_cglue, D in E; injection E as <- _ <-; split; reflexivity.
Qed.

Lemma cenv_cof_cglue_off sigma : decide [] (csubst (dcomp sigma delta) c) = false ->
  cenv_cof (ccode_env X sigma) (cenv_shift sigma rho).
Proof.
  intros D; split; intros m.
  - exists m; intros k s; destruct m as [| n]; [cbn; exact I |].
    unfold cat, ccode_env, X, ceval; rewrite eval_cglue, D; apply rle_refl.
  - exists (S m); intros k s; unfold cat, ccode_env, X, ceval; rewrite eval_cglue, D; cbn.
    apply (cereg_mono _ G); lia.
Qed.

End Readings.

(** The lift of a code of a Glue type is cofinal with the code of the
    lifted part and base. *)
Lemma ccof_clift_cglue c t f b rho delta : cereg rho ->
  ccof (ceval (clift (cglue c t f b)) rho delta) (ceval (cglue c (clift t) f (clift b)) rho delta).
Proof.
  intros G; split; intros m.
  - exists m; destruct m as [| [| n]]; intros s; unfold ceval; [exact I | rewrite eval_clift; exact I |].
    rewrite eval_clift, eval_cglue, eval_cglue; cbv beta.
    destruct (decide _ _); [rewrite eval_clift |]; apply rle_refl.
  - exists (S m); destruct m as [| n]; intros s; unfold ceval; [exact I |].
    rewrite eval_clift, eval_cglue, eval_cglue; cbv beta.
    destruct (decide _ _).
    + destruct n as [| k]; [exact I |]; rewrite eval_clift; apply rle_lift, eval_le; [lia |].
      intros i; apply (cereg_mono _ G); lia.
    + cbn; split; [reflexivity | split; [intros i; reflexivity |]].
      intros k sigma; apply (cereg_mono _ G); lia.
Qed.

(** * Helpers *)

(** Computations whose shifts by [σ] are related at a universe read the
    same neutral code at [σ], or codes with equal decodings there. *)
Lemma univ_at_shift j c c' sigma xi : creg c -> creg c' ->
  univ_rel (teq j) (comp_shift sigma c) (comp_shift sigma c') ->
  (exists e, ccne c sigma e /\ ccne c' sigma e) \/
  (exists A d A' d' R, ccode c sigma A d /\ ccode c' sigma A' d' /\
     teq j A (cenv_ren xi (ccode_env c sigma)) d A' (cenv_ren xi (ccode_env c' sigma)) d' R).
Proof.
  intros C C' (_ & _ & U).
  destruct (U xi dvar) as [(e & He & He') | (A & d & A' & d' & R & K & K' & D)].
  - left; exists e; split;
      [exact (ccne_seq _ _ _ _ C (dcomp_id_l sigma) He) | exact (ccne_seq _ _ _ _ C' (dcomp_id_l sigma) He')].
  - right; destruct (ccode_shift_id _ _ _ _ C K) as (d1 & K1 & S1).
    destruct (ccode_shift_id _ _ _ _ C' K') as (d1' & K1' & S1').
    exists A, d1, A', d1', R; split; [exact K1 | split; [exact K1' |]].
    exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D (cereg_ren xi _ (cereg_code _ dvar (creg_shift sigma _ C)))
                    (cereg_ren xi _ (cereg_code _ dvar (creg_shift sigma _ C'))))
             _ _ _ _ (cereg_ren xi _ (cereg_code _ sigma C)) (cereg_ren xi _ (cereg_code _ sigma C'))
             (ceenv_ren _ _ _ (ceenv_code_seq c _ _ C (dcomp_id_l sigma))) S1
             (ceenv_ren _ _ _ (ceenv_code_seq c' _ _ C' (dcomp_id_l sigma))) S1').
Qed.

(** A decoding whose term reads a code at the identity stage is equal
    to what the code's decoding is equal to. *)
Lemma teq_el_inv l t rho delta Z rZ dZ R A1 d1 : cereg rho ->
  teq l (TEl t) rho delta Z rZ dZ R -> ccode (ceval t rho delta) dvar A1 d1 ->
  teq l A1 (ccode_env (ceval t rho delta) dvar) d1 Z rZ dZ R.
Proof.
  intros G D K; pose proof (creg_mono _ (creg_eval t _ delta G)) as M.
  unfold teq in D |- *; inversion D; subst;
    try match goal with Hl : lhead (TEl t) rho delta |- _ => destruct (Hl _ _ K) end.
  - match goal with Hp : forall A1 delta1, ccode _ dvar A1 delta1 -> teq_ _ _ A1 _ _ _ _ _ _ |- _ =>
      exact (Hp _ _ K) end.
  - match goal with Hn : exists e e', ccne _ dvar e /\ _ |- _ =>
      destruct Hn as (e & _ & He & _ & _); destruct (ccne_ccode _ _ _ _ _ M He K) end.
Qed.

(** * Examples *)

(** A code of a Glue type whose cofibration always holds reads its
    part's code, [bool]'s. *)
Example ccode_cglue_top rho :
  ccode (ceval (cglue (ceq d0 d0) (cbool 0) abort (cs1 0)) rho dvar) dvar TBool (dcomp dvar dvar).
Proof. exists 2; eexists; reflexivity. Qed.
