(** Related substitutions for C4's completeness model (C4's Norm, part
    (n3d8b1), docs/plans/c4-norm.md): pairs of a substitution of terms
    and an environment of computations, related at a context when each
    substituted variable evaluates under its environment to
    computations related at the substituted type, read under the left
    environment; validity of a context for them, a level chosen for
    each type before them; their symmetry, transitivity and
    reflexivity; [cper] along pointwise equal computations; and their
    Kripke law, under a renaming and a shift of their environments, at
    a stage where the context is valid.

    Source: Written here, following C3's NbeSubst.v (CartesianCircle),
    its definitions and the laws named above. Departures: C3's [cper]
    is Kripke at every type; C4's moves to a renamed environment only
    along a derivation there ([cper_kripke]), since a derivation at
    renamed closures is not built from one at the closures (decision of
    2026-10-31 on the law under renamings), so the Kripke law of
    related substitutions asks the context valid at the shifted stage,
    whose types give those derivations.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeCtx, CartesianUniverses.NbePerShift,
    CartesianUniverses.NbePerRen, CartesianUniverses.NbeShiftLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianUniverses Require Import NbePerShift NbePerRen NbeShiftLaws.
From Loquat.CartesianUniverses Require Export NbeCtx.
Import ListNotations.

(** * The relation at a closure, moved *)

(** [cper] relates regular computations pointwise equal to related
    ones. *)
Lemma cper_ext A rho delta c c' d d' : cereg rho ->
  comp_eq c d -> comp_eq c' d' -> creg d -> creg d' ->
  cper A rho delta c c' -> cper A rho delta d d'.
Proof.
  intros G Ec Ec' Rd Rd' (l & R & D & H); exists l, R; split; [exact D |].
  exact (proj2 (teq_ext_lvl _ _ _ _ _ _ _ _ D G G) _ _ _ _ H Ec Ec' Rd Rd').
Qed.

(** The relation of a derivation at a shifted stage. *)
Lemma teq_shift_lvl l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' -> forall tau,
  exists R', teq l A (cenv_shift tau rho) (dcomp tau delta) A' (cenv_shift tau rho') (dcomp tau delta') R' /\
    forall c c', R c c' -> R' (comp_shift tau c) (comp_shift tau c').
Proof.
  apply teq_shift; [intros j _; apply uels_creg | intros j Hj; apply (uels_laws l j Hj)
    | intros j Hj; apply (uels_laws l j Hj) | intros j _; apply uels_shift].
Qed.

(** Related computations, shifted and renamed, are related at the
    shifted and renamed closure, given a derivation from it. *)
Lemma cper_kripke l A rho delta xi sigma Y rY dY c c' : cereg rho -> cereg rY ->
  cteq l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) Y rY dY ->
  cper A rho delta c c' ->
  cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c')).
Proof.
  intros G GY (R2 & D2) (l0 & R0 & D0 & H0).
  pose proof (cereg_shift sigma _ G) as Gs; pose proof (cereg_ren xi _ Gs) as Gx.
  destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D0 G G sigma) as (R1 & D1 & T1).
  apply (cper_iff _ _ _ _ _ _ _ _ _ _ Gx GY D2).
  refine (teq_ren_lvl (max l0 l) _ _ _ _ _ _ _ (teq_cumu_max_l _ l _ _ _ _ _ _ _ D1) Gs Gs xi _ _ _ _
            (teq_cumu_max_r l0 _ _ _ _ _ _ _ _ D2) GY _ _ (T1 _ _ H0)).
Qed.

(** Evaluation, shifted and renamed, is evaluation under the shifted
    and renamed environment. *)
Lemma comp_eq_eval_kripke t xi sigma rho delta : cereg rho ->
  comp_eq (cren xi (comp_shift sigma (ceval t rho delta)))
    (ceval t (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)).
Proof.
  intros G; eapply comp_eq_trans;
    [apply comp_eq_ren, comp_eq_shift_eval, G | apply comp_eq_ren_eval].
Qed.

(** * Related substitutions *)

Definition stl (tau : nat -> tm) : nat -> tm := fun k => tau (S k).

(** [csub_per Γ δ τ ρ τ' ρ']: [τ] under [ρ] and [τ'] under [ρ'] are
    equal at [Γ], each type substituted by the left substitution of the
    context before it and read under [ρ]. *)
Fixpoint csub_per (Gamma : list ty) (delta : stage) (tau : nat -> tm) (rho : cenv)
  (tau' : nat -> tm) (rho' : cenv) : Prop :=
  match Gamma with
  | nil => True
  | A :: Gamma =>
      csub_per Gamma delta (stl tau) rho (stl tau') rho' /\
      cper (ty_subst (stl tau) A) rho delta (ceval (tau 0) rho delta) (ceval (tau' 0) rho' delta)
  end.

(** [Γ] is valid at [δ] for related substitutions: each type,
    substituted by related substitutions of the context before it,
    gives equal closures at a level chosen before them. *)
Fixpoint csctx (Gamma : list ty) (delta : stage) : Prop :=
  match Gamma with
  | nil => True
  | A :: Gamma =>
      csctx Gamma delta /\
      exists l, forall tau rho tau' rho', cereg rho -> cereg rho' ->
        csub_per Gamma delta tau rho tau' rho' ->
        cteq l (ty_subst tau A) rho delta (ty_subst tau' A) rho' delta
  end.

Theorem csub_per_sym Gamma delta : csctx Gamma delta ->
  forall tau rho tau' rho', cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' -> csub_per Gamma delta tau' rho' tau rho.
Proof.
  induction Gamma as [| A Gamma IH]; intros HG tau rho tau' rho' G G' H; [exact I |].
  destruct HG as (HG & l & HA), H as (H1 & H2).
  split; [apply IH; assumption |].
  apply (cper_teq _ _ _ _ _ _ _ _ _ G G' (HA _ _ _ _ G G' H1)), cper_sym; assumption.
Qed.

Theorem csub_per_trans Gamma delta : csctx Gamma delta ->
  forall tau rho tau' rho' tau'' rho'', cereg rho -> cereg rho' -> cereg rho'' ->
  csub_per Gamma delta tau rho tau' rho' -> csub_per Gamma delta tau' rho' tau'' rho'' ->
  csub_per Gamma delta tau rho tau'' rho''.
Proof.
  induction Gamma as [| A Gamma IH]; intros HG tau rho tau' rho' tau'' rho'' G G' G'' H H';
    [exact I |].
  destruct HG as (HG & l & HA), H as (H1 & H2), H' as (H1' & H2').
  split; [exact (IH HG _ _ _ _ _ _ G G' G'' H1 H1') |].
  apply (cper_trans _ _ _ _ _ _ G H2).
  apply (cper_teq _ _ _ _ _ _ _ _ _ G G' (HA _ _ _ _ G G' H1)), H2'.
Qed.

Lemma csub_per_refl_l Gamma delta tau rho tau' rho' : csctx Gamma delta -> cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' -> csub_per Gamma delta tau rho tau rho.
Proof.
  intros HG G G' H; eapply csub_per_trans; [exact HG | exact G | exact G' | exact G | exact H |].
  apply csub_per_sym; assumption.
Qed.

Lemma csub_per_refl_r Gamma delta tau rho tau' rho' : csctx Gamma delta -> cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' -> csub_per Gamma delta tau' rho' tau' rho'.
Proof.
  intros HG G G' H; eapply csub_per_trans; [exact HG | exact G' | exact G | exact G' | | exact H].
  apply csub_per_sym; assumption.
Qed.

(** * The Kripke law *)

(** Related substitutions stay related under a renaming and a shift of
    their environments, at a stage where the context is valid. *)
Theorem csub_per_kripke Gamma delta tau rho tau' rho' xi sigma : cereg rho -> cereg rho' ->
  csctx Gamma (dcomp sigma delta) -> csub_per Gamma delta tau rho tau' rho' ->
  csub_per Gamma (dcomp sigma delta) tau (cenv_ren xi (cenv_shift sigma rho))
    tau' (cenv_ren xi (cenv_shift sigma rho')).
Proof.
  intros G G'; revert tau tau'; induction Gamma as [| A Gamma IH]; intros tau tau' HG H;
    [exact I |].
  destruct HG as (HG & l & HA), H as (H1 & H2).
  assert (G1 : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
  assert (G1' : cereg (cenv_ren xi (cenv_shift sigma rho')))
    by (apply cereg_ren, cereg_shift, G').
  pose proof (IH _ _ HG H1) as H1'; split; [exact H1' |].
  pose proof (cper_kripke _ _ _ _ _ _ _ _ _ _ _ G G1' (HA _ _ _ _ G1 G1' H1') H2) as H3.
  exact (cper_ext _ _ _ _ _ _ _ G1 (comp_eq_eval_kripke _ _ _ _ _ G)
    (comp_eq_eval_kripke _ _ _ _ _ G') (creg_eval _ _ _ G1) (creg_eval _ _ _ G1') H3).
Qed.

(** * Examples *)

(** Every pair of substitutions is related at the empty context. *)
Example csub_per_nil delta tau rho tau' rho' : csub_per [] delta tau rho tau' rho'.
Proof. exact I. Qed.
