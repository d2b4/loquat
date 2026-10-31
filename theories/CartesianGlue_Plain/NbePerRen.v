(** The relation [cper] of C2-Plain's completeness model (NbePer.v) is
    Kripke under renamings of term variables: renaming a closure's
    environment and its computations keeps [cper].

    Source: Written here, following C2's NbePerRen.v (CartesianGlue) for
    the fragment. C2-Plain's [unglue] evaluates the function of its
    equivalence in its environment, so its renaming is evaluation's
    (EvalRen.v).

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbePerShift, CartesianGlue_Plain.EvalRen,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianGlue_Plain Require Import EvalRen.
From Loquat.CartesianGlue_Plain Require Export NbePerShift.
Import ListNotations.

(** * Renaming of computations *)

Lemma comp_eq_ren_comp xi zeta c :
  comp_eq (cren xi (cren zeta c)) (cren (fun n => xi (zeta n)) c).
Proof. intros m s; apply rd_ren_comp. Qed.

Lemma ceenv_ren_comp xi zeta rho :
  ceenv (cenv_ren xi (cenv_ren zeta rho)) (cenv_ren (fun n => xi (zeta n)) rho).
Proof. intros k; apply comp_eq_ren_comp. Qed.

Lemma comp_eq_ren_eval xi t rho delta :
  comp_eq (cren xi (ceval t rho delta)) (ceval t (cenv_ren xi rho) delta).
Proof. intros m s; apply eval_vren. Qed.

Lemma comp_eq_ren_unglue xi a e rho delta c :
  comp_eq (cren xi (cunglue a e rho delta c)) (cunglue a e (cenv_ren xi rho) delta (cren xi c)).
Proof.
  intros m s; unfold cren, cunglue.
  apply (proj1 (proj2 (eval_rd_ren m))); [intros k s'; apply req_refl | apply seq_refl |].
  intros s'; apply req_refl.
Qed.

Lemma comp_eq_ren_apply xi f rho delta x :
  comp_eq (cren xi (capply f rho delta x)) (capply f (cenv_ren xi rho) delta (cren xi x)).
Proof.
  intros m s; unfold capply, ceval.
  apply (proj1 (eval_rd_ren m)); [intros [| k] s'; apply req_refl | apply seq_refl].
Qed.

(** * Renaming of term variables *)

(** Renaming fixes [true] and [false], so it keeps stability. *)
Local Lemma cstable_ren xi c : cmono c -> cstable c -> cstable (cren xi c).
Proof.
  intros M S sigma s t Ht (m & Hm).
  assert (Et : tm_ren xi t = t) by (destruct Ht as [-> | ->]; reflexivity).
  assert (H0 : rnfo (c m sigma) = Some t).
  { specialize (Hm m (le_n m)); unfold cren, vren in Hm; rewrite rnfo_ren in Hm.
    destruct (rnfo (c m sigma)) as [t0 |]; [| discriminate]; f_equal.
    injection Hm; destruct Ht as [-> | ->]; destruct t0; try discriminate; reflexivity. }
  destruct (S sigma s t Ht (cnf_mono _ _ _ _ M H0)) as (k & Hk).
  exists k; intros k' Hl; unfold cren, vren; rewrite rnfo_ren, (Hk k' Hl); simpl; f_equal; exact Et.
Qed.

Lemma cbool_ren xi c : cmono c -> cbool c -> cbool (cren xi c).
Proof.
  intros M (B & S); split; [| exact (cstable_ren xi c M S)].
  intros m sigma; unfold cren, vren; destruct (B m sigma) as [-> | (t & ->)];
    [left | right; eexists]; reflexivity.
Qed.

Theorem cper_ren A : forall rho delta c c' xi, cereg rho -> cper A rho delta c c' ->
  cper A (cenv_ren xi rho) delta (cren xi c) (cren xi c').
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT e B IHB];
    intros rho delta c c' xi Gr (Rc & Rc' & H);
    (split; [apply creg_ren, Rc | split; [apply creg_ren, Rc' |]]); try contradiction.
  - destruct H as (S & S' & H).
    split; [apply cbool_ren; [apply Rc | exact S] |].
    split; [apply cbool_ren; [apply Rc' | exact S'] |].
    intros sigma. destruct (H sigma) as (t & (m & Ht) & (m' & Ht')).
    exists (tm_ren xi t); split; [exists m | exists m']; intros k Hk;
      unfold cren, vren; rewrite rnfo_ren; [rewrite (Ht k Hk) | rewrite (Ht' k Hk)]; reflexivity.
  - (* A Glue type: on its cofibration by its [T]; off it, by [unglue]
       renamed, and at later stages by [T], renaming commuting with
       shifting. *)
    cbn [cper] in H |- *.
    destruct (decide [] (csubst delta a)); [exact (IHT _ _ _ _ xi Gr H) |].
    destruct H as (H1 & H2); split.
    + exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_ren _ _ Gr) (cereg_ren _ _ Gr) (ceenv_refl _)
        (seq_refl _) (comp_eq_ren_unglue _ _ _ _ _ _) (comp_eq_ren_unglue _ _ _ _ _ _)
        (creg_unglue _ _ _ _ _ (cereg_ren _ _ Gr) (creg_ren _ _ Rc))
        (creg_unglue _ _ _ _ _ (cereg_ren _ _ Gr) (creg_ren _ _ Rc'))
        (IHB _ _ _ _ xi Gr H1)).
    + intros sigma Hs; exact (IHT _ _ _ _ xi (cereg_shift _ _ Gr) (H2 sigma Hs)).
Qed.
