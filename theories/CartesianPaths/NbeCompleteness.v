(** Completeness of C1b's normalization function by evaluation:
    judgmentally equal terms without cofibration hypotheses have the
    same normal form, and so do judgmentally equal types, by the
    fundamental lemma of NbeFundamental.v and the environment of
    reflected variables.

    Source: Written here, following CartesianPaths_SNe's Completeness.v
    (C1b-SNe), whose source is Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §6.4,
    Theorem 6.8 (completeness), p. 29. Departures from C1b-SNe: the
    environment of reflected variables fits a context under any
    hypotheses, and is natural, since a neutral variable is no
    canonical boolean; completeness is stated without hypotheses,
    where every stage satisfies them, since the normalization function
    reads a term at every stage.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.NbeFundamental, CartesianPaths.Normalization,
    CartesianPaths.Reflection, CartesianPaths.Fundamental, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export NbeFundamental.
From Loquat.CartesianPaths Require Import Normalization Reflection Fundamental.
Import ListNotations.

(** * The environment of a context *)

Lemma env_nbe phi Gamma : wf_ctx phi Gamma -> forall xi, nbe_env phi Gamma (env Gamma xi) dvar.
Proof.
  induction 1 as [phi | phi Gamma A HG IH HA]; intros xi.
  - split; [split; [apply env_ext |] |]; intros n A Hin; inversion Hin.
  - pose proof (proj1 (proj2 nbe_fundamental) _ _ _ HA _ _ (IH (fun n => xi (S n)))) as [W N].
    set (T := evalty A (env Gamma (fun n => xi (S n))) dvar) in W, N.
    assert (Hv : vrel (fun sigma => rreflect (T sigma) (var (xi 0)))
                   (fun sigma => rreflect (T sigma) (var (xi 0)))).
    { intros sigma sigma' Hs; apply rreflect_rteq, evalty_ext; [apply env_ext | apply seq_refl
        | exact Hs]. }
    destruct (IH (fun n => xi (S n))) as [Hg Hn]; simpl; split.
    + apply nbe_good_econs; [exact Hg | exact Hv |].
      intros sigma Hs; apply rreflect_typed, W, Hs.
    + apply nbe_natural_econs; [exact Hn |].
      intros sigma tau Hs; eapply rreflect_nat; [split; discriminate | apply N, Hs
        | apply W, sat_refine, Hs | apply rreflect_typed, W, sat_refine, Hs].
Qed.

(** * Completeness *)

Theorem nbe_complete Gamma t u A : tm_eq [] Gamma t u A -> norm Gamma A t = norm Gamma A u.
Proof.
  intros H; unfold norm; apply readback_ext; intros sigma.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_wf_ctx))) _ _ _ _ _ H) as HG.
  destruct (proj2 (proj2 (proj2 (proj2 nbe_fundamental))) _ _ _ _ _ H _ _ (env_nbe _ _ HG (fun n => n)))
    as (_ & _ & E).
  apply E, Instances.sat_nil.
Qed.

Theorem nbe_complete_ty Gamma A B : ty_eq [] Gamma A B -> normty Gamma A = normty Gamma B.
Proof.
  intros H; unfold normty; rewrite (ty_eq_shape_of _ _ _ H); apply readback_ty_ext; intros sigma.
  pose proof (proj1 (proj2 (proj2 (proj2 judg_wf_ctx))) _ _ _ _ H) as HG.
  destruct (proj1 (proj2 (proj2 (proj2 nbe_fundamental))) _ _ _ _ H _ _ (env_nbe _ _ HG (fun n => n)))
    as (_ & _ & E).
  apply E, Instances.sat_nil.
Qed.
