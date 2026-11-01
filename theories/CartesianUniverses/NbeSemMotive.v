(** A family of C4's completeness model at a term (C4's Norm, parts
    (n3d8d2a) and (n3d8d5a), docs/plans/c4-norm.md): related substitutions weakened
    on one side, the lifted substitution under a computation against
    the other substitution consing a term related to it, and so a
    family under a consed computation equal to its instance at a
    related term, at the level its judgment chose.

    Source: Written here, following C3's NbeSemMotive.v
    (CartesianCircle), its lemmas named above, unchanged but for the
    level: C3's types are equal at no level, while C4's judgment of a
    family chooses its level before the stages (NbeSemJudg.v), so each
    motive lemma gives that one level for every stage and every
    related substitution. C3's computations reading a constant and its
    related substitutions at a shifted stage, which its rules of [if]
    use, are not restated here: NbeSemForm.v's [csem_kripke] gives the
    shifted stage. The motive lemmas are restated at a named level
    ([csem_ty_lvl]: [cmot_up], [cmot], [cmot_scons]), for C4's rules of
    [if] (NbeSemIfStage.v), which read neutrals at one level for every
    stage.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianUniverses.NbeSemForm,
    CartesianUniverses.NbeCofReadings, CartesianUniverses.EvalSimilar,
    CartesianUniverses.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeSemForm.
From Loquat.CartesianUniverses Require Import NbeCofReadings EvalSimilar SubstLaws.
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

(** * The family at a term *)

(** The family under a computation consed to the environment is its
    instance at a term related to the computation. *)
Lemma csem_motive phi Gamma A C C' : csem_ty_eq phi (A :: Gamma) C C' ->
  exists l, forall delta tau rho tau' rho' x s,
    Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
    cper (ty_subst tau A) rho delta x (ceval s rho' delta) ->
    cteq l (ty_subst (up tau) C) (ccons x rho) delta (ty_subst (scons s tau') C') rho' delta.
Proof.
  intros (_ & l & HC); exists l; intros delta tau rho tau' rho' x s Hs G G' E Hx.
  destruct (cper_reg _ _ _ _ _ Hx) as (Rx & _).
  apply HC; [exact Hs | apply cereg_ccons; assumption | exact G' |].
  exact (csub_per_up_l _ _ _ _ _ _ _ _ _ G G' E Hx).
Qed.

(** The family under related computations consed to the
    environments. *)
Lemma csem_motive_up phi Gamma A C C' : csem_ty_eq phi (A :: Gamma) C C' ->
  exists l, forall delta tau rho tau' rho' x x',
    Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
    cper (ty_subst tau A) rho delta x x' ->
    cteq l (ty_subst (up tau) C) (ccons x rho) delta (ty_subst (up tau') C') (ccons x' rho') delta.
Proof.
  intros (_ & l & HC); exists l; intros delta tau rho tau' rho' x x' Hs G G' E Hx.
  destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
  apply HC; [exact Hs | apply cereg_ccons; assumption | apply cereg_ccons; assumption |].
  exact (csub_per_up _ _ _ _ _ _ A _ _ G G' E Hx).
Qed.

(** The family at terms related at its domain. *)
Lemma csem_motive_scons phi Gamma A C C' : csem_ty_eq phi (A :: Gamma) C C' ->
  exists l, forall delta tau rho tau' rho' s s',
    Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
    cper (ty_subst tau A) rho delta (ceval s rho delta) (ceval s' rho' delta) ->
    cteq l (ty_subst (scons s tau) C) rho delta (ty_subst (scons s' tau') C') rho' delta.
Proof.
  intros (_ & l & HC); exists l; intros delta tau rho tau' rho' s s' Hs G G' E Hx.
  apply HC; [exact Hs | exact G | exact G' | split; assumption].
Qed.

(** * A family at a named level *)

(** [A] and [B] are equal at [Γ] under [φ] at the level [l]: the second
    part of [csem_ty_eq] at that level. *)
Definition csem_ty_lvl (phi : list cof) (Gamma : list ty) (l : nat) (A B : ty) : Prop :=
  forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
    csub_per Gamma delta tau rho tau' rho' ->
    cteq l (ty_subst tau A) rho delta (ty_subst tau' B) rho' delta.

Lemma csem_ty_lvl_cumu phi Gamma l l' A B : l <= l' ->
  csem_ty_lvl phi Gamma l A B -> csem_ty_lvl phi Gamma l' A B.
Proof. intros Hl H delta tau rho tau' rho' Hs G G' E; exact (cteq_cumu _ _ _ _ _ _ _ _ Hl (H _ _ _ _ _ Hs G G' E)). Qed.

(** The family under related computations consed to the environments. *)
Lemma cmot_up phi Gamma A C C' l : csem_ty_lvl phi (A :: Gamma) l C C' ->
  forall delta tau rho tau' rho' x x',
    Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
    cper (ty_subst tau A) rho delta x x' ->
    cteq l (ty_subst (up tau) C) (ccons x rho) delta (ty_subst (up tau') C') (ccons x' rho') delta.
Proof.
  intros HC delta tau rho tau' rho' x x' Hs G G' E Hx; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
  apply HC; [exact Hs | apply cereg_ccons; assumption | apply cereg_ccons; assumption |].
  exact (csub_per_up _ _ _ _ _ _ A _ _ G G' E Hx).
Qed.

(** The family under a computation consed to the environment is its
    instance at a term related to the computation. *)
Lemma cmot phi Gamma A C C' l : csem_ty_lvl phi (A :: Gamma) l C C' ->
  forall delta tau rho tau' rho' x s,
    Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
    cper (ty_subst tau A) rho delta x (ceval s rho' delta) ->
    cteq l (ty_subst (up tau) C) (ccons x rho) delta (ty_subst (scons s tau') C') rho' delta.
Proof.
  intros HC delta tau rho tau' rho' x s Hs G G' E Hx; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & _).
  apply HC; [exact Hs | apply cereg_ccons; assumption | exact G' |].
  exact (csub_per_up_l _ _ _ _ _ _ _ _ _ G G' E Hx).
Qed.

(** The family at terms related at its domain. *)
Lemma cmot_scons phi Gamma A C C' l : csem_ty_lvl phi (A :: Gamma) l C C' ->
  forall delta tau rho tau' rho' s s',
    Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
    cper (ty_subst tau A) rho delta (ceval s rho delta) (ceval s' rho' delta) ->
    cteq l (ty_subst (scons s tau) C) rho delta (ty_subst (scons s' tau') C') rho' delta.
Proof. intros HC delta tau rho tau' rho' s s' Hs G G' E Hx; apply HC; [exact Hs | exact G | exact G' | split; assumption]. Qed.

(** * Examples *)

(** The family [bool] over [bool], at the constant [true], is
    [bool]. *)
Example csem_motive_bool : exists l, forall delta rho rho',
  cereg rho -> cereg rho' ->
  cteq l (ty_subst (scons ttrue var) TBool) rho delta (ty_subst (scons ttrue var) TBool) rho' delta.
Proof.
  assert (HB : csem_wf_ty [] [TBool] TBool)
    by (apply csem_bool, csem_ctx_cons; [apply csem_ctx_nil | apply csem_bool, csem_ctx_nil]).
  destruct (csem_motive_scons _ _ _ _ _ HB) as (l & H); exists l; intros delta rho rho' G G'.
  apply H; [apply Instances.sat_nil | exact G | exact G' | exact I |].
  apply cper_const; [left; reflexivity | exact G | exact G'].
Qed.
