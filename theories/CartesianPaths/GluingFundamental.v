(** The fundamental lemma of C1b's gluing relation: a well-formed type
    is glued to its evaluation, and a well-typed term to its value, at
    every glued substitution (GluingSemantic.v), by induction on
    derivations with the rules of GluingSemantic.v, GluingPaths.v,
    GluingIf.v, GluingSemCom.v and GluingCof.v. Judgmental equalities
    need no case of their own: they enter through the gluing relation's
    closure under them.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §7.5
    (Theorem 7.4, the fundamental theorem, p. 36, whose proof the paper
    leaves to its Agda development), as NbeFundamental.v does for NbE's
    model.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.GluingSemantic, CartesianPaths.GluingPaths,
    CartesianPaths.GluingIf, CartesianPaths.GluingSemCom,
    CartesianPaths.GluingCof, CartesianPaths.KanTyping,
    CartesianPaths.Induction, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export GluingSemantic GluingPaths GluingIf GluingSemCom
  GluingCof.
From Loquat.CartesianPaths Require Import Gluing GluingReflection KanTyping Induction
  NbeCompleteness.
From Loquat.CartesianPaths Require Normalization.
Import ListNotations.

Theorem glue_fundamental :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> glued_wf_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> glued_has_ty phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> True) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> True).
Proof.
  apply judg_mut; auto.
  - (* W_bool *) intros; apply glued_W_bool.
  - (* W_path *)
    intros phi Gamma A a0 a1 HA' HA H0' H0 H1' H1; apply glued_W_path; auto.
    now apply W_path.
  - (* T_var *) intros phi Gamma n A _ _ Hin; now apply glued_T_var.
  - (* T_true *) intros; apply glued_T_true.
  - (* T_false *) intros; apply glued_T_false.
  - (* T_if *) intros; now apply glued_T_if.
  - (* T_plam *)
    intros phi Gamma A t a0 a1 Ht' Ht H0 _ H1 _; apply glued_T_plam; auto.
    now apply T_plam.
  - (* T_papp *) intros phi Gamma A a0 a1 t r _ Ht; exact (glued_T_papp _ _ _ _ _ _ _ Ht).
  - (* T_com *)
    intros phi Gamma A r r' a t b HA' HA Ht' Ht Hb' Hb Htb _; apply glued_T_com; auto.
    repeat split; assumption.
  - (* T_abort *) intros phi Gamma A Hc _ _; now apply glued_T_abort.
  - (* T_split *) intros; now apply glued_T_split.
  - (* T_conv *) intros phi Gamma t A B _ Ht HAB _; exact (glued_T_conv _ _ _ _ _ Ht HAB).
Qed.

(** * The environment of a context *)

Lemma ty_ren_as_subst xi A : ty_ren xi A = ty_subst (fun n => var (xi n)) A.
Proof. rewrite <- (ty_subst_id A) at 1; now rewrite ty_ren_subst. Qed.

(** A renaming of a context's variables is glued to the context's
    environment of reflected variables (Evaluation.v's [env]). *)
Lemma glue_env_env Gamma : wf_ctx [] Gamma ->
  forall Delta xi, wf_ctx [] Delta -> ren_ok xi Gamma Delta ->
  glue_env [] Gamma Delta (fun n => var (xi n)) (env Gamma xi) dvar.
Proof.
  intros HG; pose proof (env_nbe _ _ HG) as He; revert He.
  remember [] as phi eqn:Ephi; induction HG as [phi | phi Gamma A HG IH HA];
    intros He Delta xi HD Hxi; subst phi.
  - split; [apply Normalization.sat_nil | split; [exact HD | split; [apply He |]]].
    intros n A Hn; inversion Hn.
  - assert (Hxi' : ren_ok (fun n => xi (S n)) Gamma Delta).
    { intros n B Hn; rewrite <- ty_ren_comp; exact (Hxi _ _ (in_there _ _ _ _ Hn)). }
    pose proof (IH eq_refl (env_nbe _ _ HG) Delta _ HD Hxi') as Hg.
    pose proof (proj1 (proj2 glue_fundamental) _ _ _ HA _ _ _ _ Hg) as HT.
    split; [apply Normalization.sat_nil | split; [exact HD | split; [apply He |]]].
    intros n B Hn; inversion Hn; subst; simpl.
    + rewrite shape_of_ren, ty_dsubst_id, ty_subst_ren; rewrite ty_dsubst_id in HT.
      apply (glue_reflect _ _ _ _ (var (xi 0)) HT).
      apply T_var; [exact HD |]; pose proof (Hxi _ _ (in_here _ _)) as H0.
      rewrite ty_ren_comp, ty_ren_as_subst in H0; exact H0.
    + rewrite shape_of_ren, ty_dsubst_id, ty_subst_ren.
      destruct Hg as (_ & _ & _ & Hg); specialize (Hg _ _ H3).
      rewrite ty_dsubst_id in Hg; exact Hg.
Qed.
