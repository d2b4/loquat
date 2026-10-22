(** The semantic judgments of C1c's gluing relation (Gluing.v), toward
    the soundness of normalization by evaluation, and the rules of
    C1c's judgments that need no type former: variables, booleans and
    conversion. A substitution of terms is glued to an environment of
    values at a stage that satisfies the cofibration hypotheses when
    the values are regular and each variable's term is glued to its
    value; a type is then glued to its closure under the environment
    and the stage, and a term to its value at every fuel, at every glued
    substitution. Glued substitutions are closed under substitution of
    dimensions and renaming, and extend by a glued value. A term's
    gluing need only be shown at the identity stage.

    Source: Written here, following C1b's GluingSemantic.v
    (CartesianPaths), and through it Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP
    33, 2023, §7.4 (Definition 7.4, the gluing of substitutions and
    environments, p. 35; Definition 7.5, the semantic judgments, p. 36).
    Departures from the paper:
    - Only types and terms have semantic judgments here, without
      universes; judgmental equalities enter through the closure of the
      gluing relation under them (GluingConv.v).
    - A substitution is glued at a stage of the dimensions of its
      judgment that satisfies the judgment's cofibrations, and its
      terms are judged under no cofibration hypotheses.
    - Evaluation is by a fuel, and a term is glued to its value at
      each fuel, which the relation's partiality allows (Gluing.v).
    - C1b's glued environments are in NbE's model; C1c's need only be
      regular, since its glued types are closures (GluingTypes.v), not
      values whose equality the model would give.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingTypes, CartesianPiSigma.OpenSubst,
    CartesianPiSigma.EvalStage, CartesianPiSigma.ReadingLaws,
    CartesianPiSigma.Renaming, CartesianPiSigma.ContextLaws,
    CartesianPiSigma.DimStability, CartesianPiSigma.SubstLaws,
    CartesianInterval.Instances, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances Semantics.
From Loquat.CartesianPiSigma Require Export GluingTypes.
From Loquat.CartesianPiSigma Require Import OpenSubst EvalStage ReadingLaws Renaming
  ContextLaws DimStability SubstLaws.
Import ListNotations.

(** * Glued substitutions *)

(** [glue_env φ Γ Δ τ ρ δ]: the stage [δ] satisfies [φ], [ρ] is
    regular, and [τ] sends each variable of [Γ] at [δ] to a term of
    [Δ] glued to its value. *)
Definition glue_env (phi : list cof) (Gamma Delta : list ty) (tau : nat -> tm)
  (rho : nat -> val) (delta : stage) : Prop :=
  Instances.sat delta phi /\ wf_ctx [] Delta /\ erel rho rho /\
  forall n A, in_ctx Gamma n A ->
    glue (shape_of A) Delta (ty_subst tau (ty_dsubst delta A)) (tau n) (rho n).

Lemma glue_env_ok phi Gamma Delta tau rho delta :
  glue_env phi Gamma Delta tau rho delta -> subst_ok [] tau (dctx delta Gamma) Delta.
Proof.
  intros (_ & _ & _ & H) n B Hn; apply in_ctx_dsubst_inv in Hn as (A & HA & ->).
  exact (glue_typed _ _ _ _ _ (H n A HA)).
Qed.

(** ** Judgments at a glued substitution *)

Section Instances.

Variables (phi : list cof) (Gamma Delta : list ty) (tau : nat -> tm)
  (rho : nat -> val) (delta : stage).
Hypothesis (Hg : glue_env phi Gamma Delta tau rho delta).

Lemma glue_env_wf_ty A :
  wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst delta A)).
Proof. apply wf_ty_os; [apply Hg | exact (glue_env_ok _ _ _ _ _ _ Hg) | apply Hg]. Qed.

Lemma glue_env_has_ty t A :
  has_ty phi Gamma t A ->
  has_ty [] Delta (tm_subst tau (tm_dsubst delta t)) (ty_subst tau (ty_dsubst delta A)).
Proof. apply has_ty_os; [apply Hg | exact (glue_env_ok _ _ _ _ _ _ Hg) | apply Hg]. Qed.

Lemma glue_env_ty_eq A B :
  ty_eq phi Gamma A B ->
  ty_eq [] Delta (ty_subst tau (ty_dsubst delta A)) (ty_subst tau (ty_dsubst delta B)).
Proof. apply ty_eq_os; [apply Hg | exact (glue_env_ok _ _ _ _ _ _ Hg) | apply Hg]. Qed.

Lemma glue_env_tm_eq t u A :
  tm_eq phi Gamma t u A ->
  tm_eq [] Delta (tm_subst tau (tm_dsubst delta t)) (tm_subst tau (tm_dsubst delta u))
    (ty_subst tau (ty_dsubst delta A)).
Proof. apply tm_eq_os; [apply Hg | exact (glue_env_ok _ _ _ _ _ _ Hg) | apply Hg]. Qed.

(** Under the binder of a type of [Γ]. *)
Lemma glue_env_wf_ty_up A B :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  wf_ty [] (ty_subst tau (ty_dsubst delta A) :: Delta) (ty_subst (up tau) (ty_dsubst delta B)).
Proof.
  intros HA HB; pose proof (C_cons _ _ _ (proj1 (proj2 Hg)) (glue_env_wf_ty _ HA)) as HD.
  exact (wf_ty_subst _ _ _ _ _ (wf_ty_inst _ _ _ _ HB (proj1 Hg))
    (subst_ok_up _ _ _ _ _ (glue_env_ok _ _ _ _ _ _ Hg) HD) HD).
Qed.

Lemma glue_env_has_ty_up A t B :
  wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B ->
  has_ty [] (ty_subst tau (ty_dsubst delta A) :: Delta) (tm_subst (up tau) (tm_dsubst delta t))
    (ty_subst (up tau) (ty_dsubst delta B)).
Proof.
  intros HA Ht; pose proof (C_cons _ _ _ (proj1 (proj2 Hg)) (glue_env_wf_ty _ HA)) as HD.
  exact (has_ty_subst _ _ _ _ _ _ (has_ty_inst _ _ _ _ _ Ht (proj1 Hg))
    (subst_ok_up _ _ _ _ _ (glue_env_ok _ _ _ _ _ _ Hg) HD) HD).
Qed.

End Instances.

(** ** Closure *)

Lemma glue_env_dsubst sigma phi Gamma Delta tau rho delta :
  glue_env phi Gamma Delta tau rho delta ->
  glue_env phi Gamma (dctx sigma Delta) (fun n => tm_dsubst sigma (tau n)) (venv sigma rho)
    (dcomp sigma delta).
Proof.
  intros (Hs & HD & Hr & H); split; [| split; [| split]].
  - exact (Instances.sat_comp _ _ _ Hs).
  - exact (wf_ctx_dsubst sigma _ HD).
  - exact (erel_venv _ _ _ _ Hr (seq_refl sigma)).
  - intros n A Hn; pose proof (glue_dsubst sigma _ _ _ _ _ (H n A Hn)) as G.
    rewrite ty_dsubst_subst, ty_dsubst_comp in G; exact G.
Qed.

Lemma glue_env_ren xi Delta' phi Gamma Delta tau rho delta :
  glue_env phi Gamma Delta tau rho delta -> ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
  glue_env phi Gamma Delta' (fun n => tm_ren xi (tau n)) (renv xi rho) delta.
Proof.
  intros (Hs & _ & Hr & H) Hxi HD; split; [exact Hs | split; [exact HD | split]].
  - exact (erel_renv xi _ _ Hr).
  - intros n A Hn; pose proof (glue_ren xi _ _ _ _ _ _ Hxi HD (H n A Hn)) as G.
    rewrite ty_ren_subst in G; exact G.
Qed.

(** By a glued value. *)
Lemma glue_env_cons phi Gamma Delta tau rho delta A b x :
  glue_env phi Gamma Delta tau rho delta -> vrel x x ->
  glue (shape_of A) Delta (ty_subst tau (ty_dsubst delta A)) b x ->
  glue_env phi (A :: Gamma) Delta (scons b tau) (econs x rho) delta.
Proof.
  intros (Hs & HD & Hr & H) Hx Hb; split; [exact Hs | split; [exact HD | split]].
  - exact (erel_econs _ _ _ _ Hx Hr).
  - intros n B Hn; inversion Hn; subst; simpl;
      rewrite shape_of_ren, ty_dsubst_ren, ty_subst_ren; erewrite ty_subst_ext;
      [exact Hb | reflexivity | apply H; assumption | reflexivity].
Qed.

(** * Semantic judgments *)

Definition glued_wf_ty phi Gamma A : Prop :=
  forall Delta tau rho delta, glue_env phi Gamma Delta tau rho delta ->
  glue_ty (shape_of A) Delta (ty_subst tau (ty_dsubst delta A)) A rho delta.

Definition glued_has_ty phi Gamma t A : Prop :=
  forall Delta tau rho delta, glue_env phi Gamma Delta tau rho delta -> forall n,
  glue (shape_of A) Delta (ty_subst tau (ty_dsubst delta A))
    (tm_subst tau (tm_dsubst delta t)) (eval n t rho delta).

(** Each judgment need only be shown at the identity stage, since
    glued substitutions are closed under substitution of dimensions. *)
Lemma glued_wf_ty_intro phi Gamma A :
  (forall Delta tau rho delta, glue_env phi Gamma Delta tau rho delta ->
     rglue_ty (shape_of A) Delta (ty_subst tau (ty_dsubst delta A)) A rho delta) ->
  glued_wf_ty phi Gamma A.
Proof.
  intros H Delta tau rho delta Hg; split; [apply Hg |]; intros sigma.
  rewrite ty_dsubst_subst, ty_dsubst_comp; exact (H _ _ _ _ (glue_env_dsubst sigma _ _ _ _ _ _ Hg)).
Qed.

Lemma glued_has_ty_intro phi Gamma t A :
  (forall Delta tau rho delta, glue_env phi Gamma Delta tau rho delta -> forall n,
     rglue (shape_of A) Delta (ty_subst tau (ty_dsubst delta A))
       (tm_subst tau (tm_dsubst delta t)) (eval n t rho delta dvar)) ->
  glued_has_ty phi Gamma t A.
Proof.
  intros H Delta tau rho delta Hg n sigma.
  eapply rglue_req; [exact (rrel_req _ _ (eval_stage n t rho delta sigma (proj1 (proj2 (proj2 Hg)))))|].
  rewrite ty_dsubst_subst, ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp.
  exact (H _ _ _ _ (glue_env_dsubst sigma _ _ _ _ _ _ Hg) n).
Qed.

(** The glued value of a term, at the identity stage. *)
Lemma glued_at phi Gamma Delta tau rho delta t A n :
  glued_has_ty phi Gamma t A -> glue_env phi Gamma Delta tau rho delta ->
  rglue (shape_of A) Delta (ty_subst tau (ty_dsubst delta A))
    (tm_subst tau (tm_dsubst delta t)) (eval n t rho delta dvar).
Proof.
  intros Ht Hg; pose proof (Ht _ _ _ _ Hg n dvar) as G.
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in G; exact G.
Qed.

(** The value out of fuel. *)
Lemma glued_bot phi Gamma Delta tau rho delta t A n :
  glue_env phi Gamma Delta tau rho delta -> has_ty phi Gamma t A ->
  rglue (shape_of A) Delta (ty_subst tau (ty_dsubst delta A))
    (tm_subst tau (tm_dsubst delta t)) (eval 0 t rho delta n).
Proof.
  intros Hg Ht; apply rglue_bot; [now rewrite shape_of_subst, shape_of_dsubst |].
  exact (glue_env_has_ty _ _ _ _ _ _ Hg _ _ Ht).
Qed.

(** * Variables, booleans and conversion *)

Lemma glued_T_var phi Gamma n A : in_ctx Gamma n A -> glued_has_ty phi Gamma (var n) A.
Proof.
  intros Hn Delta tau rho delta Hg [| m]; pose proof (proj2 (proj2 (proj2 Hg)) n A Hn) as G;
    [| exact G].
  pose proof (glue_bot _ _ _ (glue_typed _ _ _ _ _ G)) as G0.
  rewrite shape_of_subst, shape_of_dsubst in G0; exact G0.
Qed.

Lemma glued_W_bool phi Gamma : glued_wf_ty phi Gamma TBool.
Proof.
  apply glued_wf_ty_intro; intros Delta tau rho delta (_ & HD & _).
  split; [apply W_bool, HD | exact I].
Qed.

Lemma glued_T_true phi Gamma : glued_has_ty phi Gamma ttrue TBool.
Proof.
  apply glued_has_ty_intro; intros Delta tau rho delta (_ & HD & _) n.
  split; [apply T_true, HD | split; [destruct n; exact I |]]; intros t Ht; destruct n;
    [discriminate |].
  injection Ht as <-; apply E_refl, T_true, HD.
Qed.

Lemma glued_T_false phi Gamma : glued_has_ty phi Gamma tfalse TBool.
Proof.
  apply glued_has_ty_intro; intros Delta tau rho delta (_ & HD & _) n.
  split; [apply T_false, HD | split; [destruct n; exact I |]]; intros t Ht; destruct n;
    [discriminate |].
  injection Ht as <-; apply E_refl, T_false, HD.
Qed.

(** Under hypotheses that a stage satisfies, equal types have one
    shape. *)
Lemma glued_T_conv phi Gamma t A B :
  glued_has_ty phi Gamma t A -> ty_eq phi Gamma A B -> glued_has_ty phi Gamma t B.
Proof.
  intros Ht HAB Delta tau rho delta Hg n.
  pose proof (glue_env_ty_eq _ _ _ _ _ _ Hg _ _ HAB) as E.
  destruct (ty_eq_shape _ _ _ _ E) as [Hc | Hs]; [destruct (Semantics.consistent Hc) |].
  rewrite !shape_of_subst, !shape_of_dsubst in Hs; rewrite <- Hs.
  exact (glue_conv _ _ _ _ _ _ (Ht _ _ _ _ Hg n) E).
Qed.

(** * Examples *)

(** The empty substitution is glued at the identity stage, so [true]
    is glued to its value in the empty context. *)
Example glue_env_nil : glue_env [] [] [] var (fun _ => vtrue) dvar.
Proof.
  split; [intros c Hc; destruct Hc | split; [constructor | split]].
  - intros k; apply vrel_nf.
  - intros n A Hn; inversion Hn.
Qed.

Example glued_true_nil n :
  glue SBool [] TBool ttrue (eval n ttrue (fun _ => vtrue) dvar).
Proof. exact (glued_T_true [] [] _ _ _ _ glue_env_nil n). Qed.
