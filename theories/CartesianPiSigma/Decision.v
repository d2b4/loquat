(** Decision of judgmental equality in C1c, under no cofibration
    hypotheses: a well-typed term is judgmentally equal to its normal
    form at every fuel at which normalization by evaluation
    (Evaluation.v) returns one, and so is a well-formed type; two
    well-typed terms are equal exactly when they normalize to the same
    term, and since a well-typed term normalizes at some fuel
    (NbeCompleteness.v), searching the fuels decides equality.

    Source: Written here, following C1b's Decision.v and
    GluingFundamental.v ([glue_env_env]) (CartesianPaths), after Hu,
    Jang and Pientka, Normalization by evaluation for modal dependent
    type theory, JFP 33, 2023, §7.5 (Theorem 7.5, soundness, p. 36):
    soundness reads the gluing fundamental lemma (GluingFundamental.v)
    at the context's environment of reflected variables, and reifies;
    and Sterling and Angiuli, Normalization for Cubical Type Theory,
    LICS 2021, arXiv 2101.11479v2, Corollary 47 (decidability of
    equality), p. 12, with completeness from NbeCompleteness.v.
    Departure from C1b: normalization is by a fuel, so the decision
    searches for one (Stdlib's [ConstructiveEpsilon]), which the
    completeness of normalization guarantees to exist.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingFundamental,
    CartesianPiSigma.NbeCompleteness, CartesianPiSigma.SyntaxDec,
    CartesianPiSigma.GluingReflection, CartesianPiSigma.Fuel,
    CartesianPiSigma.EvalStageExt, CartesianPiSigma.Presupposition,
    CartesianPiSigma.ContextLaws, CartesianPiSigma.SyntaxLaws,
    CartesianPiSigma.SubstLaws, CartesianPiSigma.NormalForms,
    CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List ConstructiveEpsilon.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianPiSigma Require Export GluingFundamental NbeCompleteness SyntaxDec.
From Loquat.CartesianPiSigma Require Import GluingReflection Fuel EvalStageExt Presupposition
  ContextLaws SyntaxLaws SubstLaws NormalForms.
Import ListNotations.

(** * The environment of a context *)

(** A renaming of a context's variables is glued to the context's
    environment of reflected variables (Evaluation.v's [env]). *)
Lemma glue_env_env Gamma : wf_ctx [] Gamma ->
  forall Delta xi, wf_ctx [] Delta -> ren_ok xi Gamma Delta ->
  glue_env [] Gamma Delta (fun n => var (xi n)) (env Gamma xi) dvar.
Proof.
  induction Gamma as [| A Gamma IH]; intros HG Delta xi HD Hxi.
  - split; [apply Instances.sat_nil | split; [exact HD | split; [apply env_erel |]]].
    intros n A Hn; inversion Hn.
  - inversion HG as [| ? ? ? HG' HA]; subst.
    assert (Hxi' : ren_ok (fun n => xi (S n)) Gamma Delta).
    { intros n B Hn; rewrite <- ty_ren_comp; exact (Hxi _ _ (in_there _ _ _ _ Hn)). }
    pose proof (IH HG' Delta _ HD Hxi') as Hg.
    pose proof (glued_wf_ty_of _ _ _ HA _ _ _ _ Hg) as HT; rewrite ty_dsubst_id in HT.
    split; [apply Instances.sat_nil | split; [exact HD | split; [apply env_erel |]]].
    intros n B Hn; inversion Hn as [? ? | ? ? B' ? Hn']; subst;
      rewrite shape_of_ren, ty_dsubst_id, ty_subst_ren.
    + refine (glue_of_reflect _ (proj1 (glue_reflect_reify _)) _ _ _ _ _ _ HT _).
      apply T_var; [exact HD |]; pose proof (Hxi _ _ (in_here _ _)) as H0.
      rewrite ty_ren_comp, <- (ty_subst_id (ty_ren _ A)), ty_subst_ren in H0; exact H0.
    + pose proof (proj2 (proj2 (proj2 Hg)) _ _ Hn') as G; rewrite ty_dsubst_id in G; exact G.
Qed.

Lemma glue_env_id Gamma :
  wf_ctx [] Gamma -> glue_env [] Gamma Gamma var (env Gamma (fun n => n)) dvar.
Proof. intros HG; exact (glue_env_env _ HG _ _ HG (ren_ok_id _)). Qed.

(** * Soundness *)

Theorem norm_sound Gamma t A n v :
  has_ty [] Gamma t A -> norm n Gamma A t = Some v -> tm_eq [] Gamma t v A.
Proof.
  intros H E; pose proof (glue_env_id _ (has_ty_wf_ctx _ _ _ _ H)) as Hg.
  pose proof (glued_has_ty_of _ _ _ _ H _ _ _ _ Hg n) as G.
  pose proof (glued_wf_ty_of _ _ _ (has_ty_wf_ty _ _ _ _ H) _ _ _ _ Hg) as GT.
  rewrite ty_dsubst_id, ty_subst_id in G, GT; rewrite tm_dsubst_id, tm_subst_id in G.
  refine (proj2 (glue_reflect_reify _) _ _ _ _ _ _ _ n v GT G _ E).
  exact (proj1 (eval_vrel n) t _ _ dvar dvar (env_erel _ _) (seq_refl _)).
Qed.

Theorem normty_sound Gamma A n T :
  wf_ty [] Gamma A -> normty n Gamma A = Some T -> ty_eq [] Gamma A T.
Proof.
  intros H E; pose proof (glue_env_id _ (wf_ty_wf_ctx _ _ _ H)) as Hg.
  pose proof (glued_wf_ty_of _ _ _ H _ _ _ _ Hg) as GT.
  rewrite ty_dsubst_id, ty_subst_id in GT; exact (glue_reify_ty _ _ _ _ _ _ n T GT E).
Qed.

(** * Equality by normal forms *)

Theorem tm_eq_norm Gamma t u A :
  has_ty [] Gamma t A -> has_ty [] Gamma u A ->
  tm_eq [] Gamma t u A <->
  exists v, (exists n, norm n Gamma A t = Some v) /\ (exists n, norm n Gamma A u = Some v).
Proof.
  intros Ht Hu; split; [apply nbe_complete |]; intros (v & (n & En) & (m & Em)).
  eapply E_trans; [exact (norm_sound _ _ _ _ _ Ht En) |].
  exact (E_sym _ _ _ _ _ (norm_sound _ _ _ _ _ Hu Em)).
Qed.

Theorem ty_eq_normty Gamma A B :
  wf_ty [] Gamma A -> wf_ty [] Gamma B ->
  ty_eq [] Gamma A B <->
  exists T, (exists n, normty n Gamma A = Some T) /\ (exists n, normty n Gamma B = Some T).
Proof.
  intros HA HB; split; [apply nbe_complete_ty |]; intros (T & (n & En) & (m & Em)).
  eapply TE_trans; [exact (normty_sound _ _ _ _ HA En) |].
  exact (TE_sym _ _ _ _ (normty_sound _ _ _ _ HB Em)).
Qed.

(** * Normal forms found by search *)

Definition norm_found Gamma A t : has_ty [] Gamma t A ->
  {v | exists n, norm n Gamma A t = Some v}.
Proof.
  intros H.
  assert (Ex : exists n, norm n Gamma A t <> None).
  { destruct (nbe_norm _ _ _ H) as (v & n & E); exists n; rewrite E; discriminate. }
  assert (Hd : forall n, {norm n Gamma A t <> None} + {~ norm n Gamma A t <> None}).
  { intros n; destruct (norm n Gamma A t); [left; discriminate | right; tauto]. }
  destruct (constructive_indefinite_ground_description_nat _ Hd Ex) as [n Hn].
  destruct (norm n Gamma A t) as [v |] eqn:E; [exact (exist _ v (ex_intro _ n E)) |].
  exfalso; exact (Hn eq_refl).
Defined. (* computes: a search, run by reduction *)

Definition normty_found Gamma A : wf_ty [] Gamma A ->
  {T | exists n, normty n Gamma A = Some T}.
Proof.
  intros H.
  assert (Ex : exists n, normty n Gamma A <> None).
  { destruct (nbe_norm_ty _ _ H) as (T & n & E); exists n; rewrite E; discriminate. }
  assert (Hd : forall n, {normty n Gamma A <> None} + {~ normty n Gamma A <> None}).
  { intros n; destruct (normty n Gamma A); [left; discriminate | right; tauto]. }
  destruct (constructive_indefinite_ground_description_nat _ Hd Ex) as [n Hn].
  destruct (normty n Gamma A) as [T |] eqn:E; [exact (exist _ T (ex_intro _ n E)) |].
  exfalso; exact (Hn eq_refl).
Defined. (* computes: a search, run by reduction *)

(** * Decision of equality *)

Theorem tm_eq_dec Gamma t u A :
  has_ty [] Gamma t A -> has_ty [] Gamma u A ->
  {tm_eq [] Gamma t u A} + {~ tm_eq [] Gamma t u A}.
Proof.
  intros Ht Hu; destruct (norm_found _ _ _ Ht) as [v Ev], (norm_found _ _ _ Hu) as [w Ew].
  destruct (tm_dec v w) as [<- | Hne]; [left | right].
  - apply (tm_eq_norm _ _ _ _ Ht Hu); exists v; exact (conj Ev Ew).
  - intros H; apply (tm_eq_norm _ _ _ _ Ht Hu) in H; destruct H as (x & (n & En) & (m & Em)).
    destruct Ev as (n' & Ev), Ew as (m' & Ew); apply Hne.
    rewrite (norm_fuel_irrel _ _ _ _ _ _ _ Ev En), (norm_fuel_irrel _ _ _ _ _ _ _ Ew Em).
    reflexivity.
Defined. (* computes: a decider, run by reduction *)

Theorem ty_eq_dec Gamma A B :
  wf_ty [] Gamma A -> wf_ty [] Gamma B -> {ty_eq [] Gamma A B} + {~ ty_eq [] Gamma A B}.
Proof.
  intros HA HB; destruct (normty_found _ _ HA) as [T ET], (normty_found _ _ HB) as [U EU].
  destruct (ty_dec T U) as [<- | Hne]; [left | right].
  - apply (ty_eq_normty _ _ _ HA HB); exists T; exact (conj ET EU).
  - intros H; apply (ty_eq_normty _ _ _ HA HB) in H; destruct H as (X & (n & En) & (m & Em)).
    destruct ET as (n' & ET), EU as (m' & EU); apply Hne.
    rewrite (normty_fuel_irrel _ _ _ _ _ _ ET En), (normty_fuel_irrel _ _ _ _ _ _ EU Em).
    reflexivity.
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** A β-redex is equal to its contractum, as their normal forms show. *)
Example beta_true_norm : tm_eq [] [] (app (lam (var 0)) ttrue) ttrue TBool.
Proof.
  assert (HG : wf_ctx [] [TBool]) by exact (C_cons _ _ _ (C_nil _) (W_bool _ _ (C_nil _))).
  assert (H : has_ty [] [] (app (lam (var 0)) ttrue) TBool).
  { refine (T_app _ _ TBool TBool _ _ _ (T_true _ _ (C_nil _))).
    exact (T_lam _ _ _ _ _ (W_bool _ _ (C_nil _)) (T_var _ _ _ _ HG (in_here [] TBool))). }
  apply tm_eq_norm; [exact H | exact (T_true _ _ (C_nil _)) |].
  exists ttrue; split; exists 10; reflexivity.
Qed.
