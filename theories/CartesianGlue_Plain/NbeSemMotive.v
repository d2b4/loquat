(** Families in C2-Plain's completeness model, as the motive of [if]:
    their instances move between a computation consed to the
    environment and a term substituted into the family, by related
    substitutions weakened on one side (NbeSubst.v); and computations
    that read one normal form, or one constant, at [bool].

    Source: Written here, following C2's NbeSemMotive.v (CartesianGlue),
    unchanged but for its imports, its laws of related substitutions
    being in C2-Plain's NbeSubst.v. C2's file follows Abel,
    Normalization by Evaluation: Dependent Types and Impredicativity,
    habilitation thesis, LMU München, §4.4 (p. 46), whose semantic
    judgments read a family under an environment extended by a value;
    here the family is also read under the substitution extended by a
    term related to the value, as the judgments of NbeSemJudg.v are
    closed under substitution.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbeNeIf, CartesianGlue_Plain.NbeSemForm,
    CartesianInterval.Instances, CartesianGlue.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianGlue Require Import SubstLaws.
From Loquat.CartesianGlue_Plain Require Export NbeNeIf NbeSemForm.
Import ListNotations.

(** * Computations reading a constant *)

Lemma cper_bool_const c t rho delta : t = ttrue \/ t = tfalse -> cereg rho -> creg c ->
  (forall m sigma, rnfs (c m sigma)) -> (forall sigma, cnf c sigma t) ->
  cper TBool rho delta c (ceval t rho delta).
Proof.
  intros Ht G Rc Bc Hc.
  destruct (cper_const t rho rho delta Ht G G) as (R & _ & B & _).
  assert (N : forall sigma, cnf (ceval t rho delta) sigma t).
  { intros sigma; exists 1; intros [| m] Hm; [lia |]; destruct Ht as [-> | ->]; reflexivity. }
  split; [exact Rc | split; [exact R |]].
  split; [| split; [exact B | intros sigma; exists t; split; [apply Hc | apply N]]].
  apply (cbool_same c (ceval t rho delta)); [| exact Bc | exact B].
  intros sigma; exists t; split; [apply Hc | apply N].
Qed.

(** A computation reading one normal form at every fuel and stage, as
    the fresh variable or a constant. *)
Lemma cper_rnf t rho delta : cper TBool rho delta (fun _ _ => RNf t) (fun _ _ => RNf t).
Proof.
  assert (R : creg (fun _ _ => RNf t))
    by (split; [intros m m' _ sigma; apply rle_refl | intros m; apply (vrel_nf t)]).
  assert (B : cbool (fun _ _ => RNf t))
    by (split; [intros m sigma; right; exists t; reflexivity
               | intros sigma s t' _ (m & H); exists m; exact H]).
  split; [exact R | split; [exact R |]]. split; [exact B | split; [exact B |]].
  intros sigma; exists t; split; exists 0; reflexivity.
Qed.

(** * The motive *)

(** The motive under a computation consed to the environment is its
    instance at a term related to the computation. *)
Lemma csem_motive phi Gamma A C C' delta tau rho tau' rho' x s :
  csem_ty_eq phi (A :: Gamma) C C' -> Instances.sat delta phi -> cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' -> cper (ty_subst tau A) rho delta x (ceval s rho' delta) ->
  cteq (ty_subst (up tau) C) (ccons x rho) delta (ty_subst (scons s tau') C') rho' delta.
Proof.
  intros (_ & HC) Hs G G' E Hx; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & _).
  apply HC; [exact Hs | apply cereg_ccons; assumption | exact G' |].
  exact (csub_per_up_l _ _ _ _ _ _ _ _ _ G E Hx).
Qed.

(** The motive under related computations consed to the environments. *)
Lemma csem_motive_up phi Gamma A C C' delta tau rho tau' rho' x x' :
  csem_ty_eq phi (A :: Gamma) C C' -> Instances.sat delta phi -> cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' -> cper (ty_subst tau A) rho delta x x' ->
  cteq (ty_subst (up tau) C) (ccons x rho) delta (ty_subst (up tau') C') (ccons x' rho') delta.
Proof.
  intros (_ & HC) Hs G G' E Hx; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
  apply HC; [exact Hs | apply cereg_ccons; assumption | apply cereg_ccons; assumption |].
  exact (csub_per_up _ _ _ _ _ _ A _ _ G G' E Hx).
Qed.

(** The motive at terms related at its domain. *)
Lemma csem_motive_scons phi Gamma A C C' delta tau rho tau' rho' s s' :
  csem_ty_eq phi (A :: Gamma) C C' -> Instances.sat delta phi -> cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' ->
  cper (ty_subst tau A) rho delta (ceval s rho delta) (ceval s' rho' delta) ->
  cteq (ty_subst (scons s tau) C) rho delta (ty_subst (scons s' tau') C') rho' delta.
Proof. intros (_ & HC) Hs G G' E Hx; apply HC; [exact Hs | exact G | exact G' | split; assumption]. Qed.
