(** Families in C2's completeness model, as the motive of [if] or a
    function's codomain: their instances move between a computation
    consed to the environment and a term substituted into the family,
    by related substitutions weakened on one side; related substitutions at a shifted stage; and
    computations that read one normal form, or one constant, at [bool].

    Source: Written here, following C1c's NbeSemMotive.v
    (CartesianPiSigma), unchanged but for its imports, since C2's
    completeness model keeps C1c's laws, with Glue cases, under the
    names its proofs use. C1c's file follows Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München, §4.4 (p. 46), whose semantic judgments read a
    family under an environment extended by a value; here the family is
    also read under the substitution extended by a term related to the
    value, as the judgments of NbeSemJudg.v are closed under
    substitution.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianGlue.NbeNeIf,
    CartesianGlue.NbeSemForm, CartesianGlue.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianGlue Require Export NbeNeIf NbeSemForm.
From Loquat.CartesianGlue Require Import SubstLaws.
Import ListNotations.

(** * Related substitutions weakened on one side *)

Lemma csub_per_wk_l Gamma delta tau rho tau' rho' a : cereg rho -> cereg rho' -> creg a ->
  csub_per Gamma delta tau rho tau' rho' ->
  csub_per Gamma delta (fun k => tm_ren S (tau k)) (ccons a rho) tau' rho'.
Proof.
  intros G G' Ra; revert tau tau'; induction Gamma as [| A Gamma IH];
    intros tau tau' H; [exact I |].
  destruct H as (H1 & H2); split; [apply IH, H1 |].
  assert (G1 : cereg (ccons a rho)) by (apply cereg_ccons; assumption).
  change (ty_subst (stl (fun k => tm_ren S (tau k))) A)
    with (ty_subst (fun k => tm_ren S (stl tau k)) A).
  rewrite <- ty_ren_subst; apply cper_ty_ren; [exact G1 |].
  refine (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ G1) _ H2); intros m; apply eval_ren_sim.
Qed.

(** The lifted substitution under a computation related at the
    substituted type to the term that the other substitution conses. *)
Lemma csub_per_up_l Gamma A delta tau rho tau' rho' x s : cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' -> cper (ty_subst tau A) rho delta x (ceval s rho' delta) ->
  csub_per (A :: Gamma) delta (up tau) (ccons x rho) (scons s tau') rho'.
Proof.
  intros G G' H Hx; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & _).
  assert (G1 : cereg (ccons x rho)) by (apply cereg_ccons; assumption).
  split; [exact (csub_per_wk_l _ _ _ _ _ _ _ G G' Rx H) |].
  change (stl (up tau)) with (fun k => tm_ren S (tau k)).
  rewrite <- ty_ren_subst; apply cper_ty_ren; [exact G1 |].
  exact (cper_l_ccof _ rho _ _ _ _ G (creg_eval _ _ _ G1) (ccof_sym _ _ (ccof_var 0 _ _ G1)) Hx).
Qed.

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

(** * Related substitutions at a shifted stage *)

Lemma csub_per_shift Gamma delta tau rho tau' rho' sigma : cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' ->
  csub_per Gamma (dcomp sigma delta) tau (cenv_shift sigma rho) tau' (cenv_shift sigma rho').
Proof.
  intros G G'; revert tau tau'; induction Gamma as [| A Gamma IH]; intros tau tau' H; [exact I |].
  destruct H as (H1 & H2); split; [apply IH, H1 |].
  assert (G1 : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (G1' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  exact (cper_ext _ _ _ _ _ _ _ _ _ G1 G1 (ceenv_refl _) (seq_refl _)
    (comp_eq_eval_shift _ _ _ _ G) (comp_eq_eval_shift _ _ _ _ G')
    (creg_eval _ _ _ G1) (creg_eval _ _ _ G1') (cper_shift _ _ _ _ _ sigma G H2)).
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
  exact (csub_per_up_l _ _ _ _ _ _ _ _ _ G G' E Hx).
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
