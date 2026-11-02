(** Soundness of (a′)'s readback on C2-Plain: under no cofibration
    hypotheses, every typed term is related to its normal form by
    [nf_of] (NfOf.v), and every well-formed type to its normal type by
    [nfty_of], at every fuel that suffices. The environment of a
    context, which reflects each variable at its type, is a glued
    substitution of the variables themselves, at the identity stage;
    the fundamental lemma (GluingFundamental.v) glues the term to its
    value and the type to its closure there, and reification reads the
    relation off. With completeness (NbeCompleteness.v), judgmentally
    equal terms share a normal form that both are related to. Part (q6)
    of the experiment "Soundness of (a′) on C2-Plain"
    (docs/experiments/plainness-soundness.md), concluding it.

    Source: Written here, following the soundness half of C2's
    Decision.v (CartesianGlue) for the fragment, without its
    plainness, after Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP
    33, 2023, §7.5 (Theorem 7.5, soundness, p. 36).

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.GluingFundamental,
    CartesianGlue_Plain.NbeCompleteness, CartesianGlue_Plain.EvalStage,
    CartesianGlue_Plain.Inversion, CartesianGlue_Plain.Presupposition,
    CartesianGlue_Plain.Examples, CartesianGlue_Plain.NormExamples,
    CartesianGlue.ContextLaws, CartesianGlue.SyntaxLaws,
    CartesianGlue.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue_Plain Require Export GluingFundamental.
From Loquat.CartesianGlue_Plain Require Import NbeCompleteness EvalStage Inversion Presupposition
  Examples NormExamples.
From Loquat.CartesianGlue Require Import ContextLaws SyntaxLaws SubstLaws.
Import ListNotations.

(** * The environment of a context *)

Lemma glued_env_ext phi Gamma Delta tau tau' rho delta :
  (forall n, tau n = tau' n) -> glued_env phi Gamma Delta tau rho delta ->
  glued_env phi Gamma Delta tau' rho delta.
Proof.
  intros E (Hs & HD & Hr & H); split; [exact Hs | split; [exact HD | split; [exact Hr |]]].
  intros n A Hn; rewrite <- E, <- (ty_subst_ext (ty_dsubst delta A) _ _ E); exact (H n A Hn).
Qed.

(** The environment of [Γ] along a renaming into [Δ] is glued to the
    renaming's variables. *)
Theorem glued_env_var Gamma : forall xi Delta,
  ren_ok xi Gamma Delta -> wf_ctx [] Gamma -> wf_ctx [] Delta ->
  glued_env [] Gamma Delta (fun k => var (xi k)) (env Gamma xi) dvar.
Proof.
  induction Gamma as [| A Gamma IH]; intros xi Delta Hxi HG HD.
  - split; [intros c [] | split; [exact HD | split]].
    + intros k; apply vrel_nf.
    + intros n A Hn; inversion Hn.
  - inversion HG as [| ? ? ? HG' HA]; subst.
    assert (Hxi' : ren_ok (fun k => xi (S k)) Gamma Delta).
    { intros n B Hn; pose proof (Hxi (S n) (ty_ren S B) (in_there _ _ _ _ Hn)) as H.
      now rewrite ty_ren_comp in H. }
    pose proof (IH _ _ Hxi' HG' HD) as Gr.
    pose proof (glued_wf_ty_of _ _ _ HA _ _ _ _ Gr) as GA.
    assert (Hv : has_ty [] Delta (var (xi 0))
                   (ty_subst (fun k => var (xi (S k))) (ty_dsubst dvar A))).
    { rewrite ty_dsubst_id, ty_subst_var_ren; apply T_var; [exact HD |].
      pose proof (Hxi 0 (ty_ren S A) (in_here _ _)) as H; now rewrite ty_ren_comp in H. }
    pose proof (glued_env_cons _ _ _ _ _ _ A _ _ Gr
      (vrel_reflect _ _ _ _ _ _ (proj1 (proj2 (proj2 Gr))) (seq_refl _))
      (glued_reflect_var _ _ _ _ _ _ GA Hv)) as G.
    refine (glued_env_ext _ _ _ _ _ _ _ _ G); intros [| k]; reflexivity.
Qed.

Corollary glued_env_id Gamma : wf_ctx [] Gamma -> glued_env [] Gamma Gamma var (env Gamma (fun k => k)) dvar.
Proof. intros HG; exact (glued_env_var Gamma (fun k => k) Gamma (ren_ok_id _) HG HG). Qed.

(** * Soundness *)

Theorem nbe_sound Gamma A t n t' :
  has_ty [] Gamma t A -> norm n Gamma A t = Some t' -> nf_of Gamma A t t'.
Proof.
  intros Ht Hn; pose proof (glued_env_id _ (has_ty_wf_ctx _ _ _ _ Ht)) as Hg.
  pose proof (glued_wf_ty_of _ _ _ (has_ty_wf_ty _ _ _ _ Ht) _ _ _ _ Hg) as GA.
  pose proof (glued_has_ty_of _ _ _ _ Ht _ _ _ _ Hg n) as G.
  rewrite ty_dsubst_id, ty_subst_id in GA, G; rewrite tm_dsubst_id, tm_subst_id in G.
  exact (glued_reify _ _ _ _ _ _ _ _ _ GA G
    (proj1 (eval_vrel n) t _ _ _ _ (env_erel _ _) (seq_refl _)) Hn).
Qed.

Theorem nbe_sound_ty Gamma A n A' :
  wf_ty [] Gamma A -> normty n Gamma A = Some A' -> nfty_of Gamma A A'.
Proof.
  intros HA Hn; pose proof (glued_env_id _ (wf_ty_wf_ctx _ _ _ HA)) as Hg.
  pose proof (glued_wf_ty_of _ _ _ HA _ _ _ _ Hg) as GA.
  rewrite ty_dsubst_id, ty_subst_id in GA; exact (glued_reify_ty_of _ _ _ _ _ _ _ GA Hn).
Qed.

(** * Equal terms share a normal form *)

Corollary nbe_common Gamma t u A :
  tm_eq [] Gamma t u A -> exists v, nf_of Gamma A t v /\ nf_of Gamma A u v.
Proof.
  intros H; destruct (nbe_complete _ _ _ _ H) as (v & (n & Hn) & (m & Hm)).
  destruct (tm_eq_has_ty _ _ _ _ _ H) as [Ht Hu].
  exists v; exact (conj (nbe_sound _ _ _ _ _ Ht Hn) (nbe_sound _ _ _ _ _ Hu Hm)).
Qed.

Corollary nbe_common_ty Gamma A B :
  ty_eq [] Gamma A B -> exists T, nfty_of Gamma A T /\ nfty_of Gamma B T.
Proof.
  intros H; destruct (nbe_complete_ty _ _ _ H) as (T & (n & Hn) & (m & Hm)).
  destruct (ty_eq_wf_ty _ _ _ _ H) as [HA HB].
  exists T; exact (conj (nbe_sound_ty _ _ _ _ HA Hn) (nbe_sound_ty _ _ _ _ HB Hm)).
Qed.

(** * Examples *)

(** The first term of the counterexample of "Lifting plainness from
    C2's Dec" (Examples.v) is related to its normal form under (a′),
    whose motive keeps its Glue parts (NormExamples.v). *)
Example t_w_sound : exists v, norm 8 [TBool] ty_w t_w = Some v /\ nf_of [TBool] ty_w t_w v.
Proof.
  destruct (norm 8 [TBool] ty_w t_w) as [v |] eqn:E; [| vm_compute in E; discriminate].
  exists v; exact (conj eq_refl (nbe_sound _ _ _ _ _ t_w_typed E)).
Qed.
