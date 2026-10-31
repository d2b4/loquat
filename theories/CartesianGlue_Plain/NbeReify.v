(** Reflection, gluing, readback and eventual definedness in C2-Plain's
    completeness model at every type, by induction on the type from
    their cases at [bool] and at Glue types (NbeGlueBool.v,
    NbeGlueGlue.v, NbeGlueGlueRefl.v); the variable reflected at a
    closure, related to itself at equal closures; and readback of an
    open term of an equivalence from readback of its application to
    that variable, after the renaming [S]. Type readback is in
    NbeReifyTy.v.

    Source: Written here, following C2's NbeReify.v (CartesianGlue) for
    the fragment; the variable reflected at a closure and readback under
    a binder are C2's NbeGluePi.v's [cvar] and [crb_lam], here for the
    open terms of an equivalence, read at a type weakened past their
    argument (EvalSimilar.v's [readback_wk]). Π, Σ and path closures
    are equal to none, so the statements hold there vacuously. C2's
    file follows Abel, Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU München, §4.5
    (pp. 47–48), whose proofs show reflection and reification by
    induction on the type.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbeGlueBool,
    CartesianGlue_Plain.NbeGlueGlueRefl, CartesianGlue_Plain.EvalSimilar,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianGlue_Plain Require Import EvalSimilar.
From Loquat.CartesianGlue_Plain Require Export NbeGlueBool NbeGlueGlueRefl.

(** * At every type *)

(** Only [bool] and Glue closures are equal to some closure. *)
Lemma cteq_frag A rho delta A' rho' delta' : cteq A rho delta A' rho' delta' ->
  match A with TBool | TGlue _ _ _ _ => True | _ => False end.
Proof. destruct A; simpl; try (intros; exact I); destruct (ty_head A' delta'); tauto. Qed.

Theorem creify A : crefl_at A /\ cglue_at A /\ crb_at A /\ cdef_at A.
Proof.
  induction A as [| A _ B _ | A _ B _ | A _ a0 a1 | a T IHT f B IHB];
    try (repeat split; repeat intro; exfalso;
         match goal with H : cteq _ _ _ _ _ _ |- _ => exact (cteq_frag _ _ _ _ _ _ H) end).
  - exact (conj crefl_bool (conj cglue_bool (conj crb_bool cdef_bool))).
  - destruct IHT as (RT & GT & BT & DT), IHB as (RB & GB & BB & DB).
    split; [| split; [| split]];
      first [apply crefl_glue | apply cglue_glue | apply crb_glue | apply cdef_glue]; assumption.
Qed.

Corollary crefl A : crefl_at A.
Proof. apply creify. Qed.

Corollary cglue A : cglue_at A.
Proof. apply creify. Qed.

Corollary crb_rel A : crb_at A.
Proof. apply creify. Qed.

Corollary cdef A : cdef_at A.
Proof. apply creify. Qed.

(** * The fresh variable *)

(** The variable [var 0] reflected at the closure [(A, ρ, δ)]. *)
Definition cvar (A : ty) (rho : cenv) (delta : stage) : comp :=
  fun m => vreflect A (cat rho m) delta (var 0).

Lemma creg_cvar A rho delta : cereg rho -> creg (cvar A rho delta).
Proof.
  intros G; split.
  - intros m m' Hl; apply vle_reflect; [intros k; apply (cenv_mono_reg _ G k _ _ Hl) | apply seq_refl].
  - intros m; apply vrel_reflect; [intros k; apply (proj2 (G k)) | apply seq_refl].
Qed.

(** The variable reflected at equal closures is related to itself. *)
Lemma cvar_rel A rho delta A' rho' delta' : cereg rho -> cereg rho' ->
  cteq A rho delta A' rho' delta' -> cper A rho delta (cvar A rho delta) (cvar A' rho' delta').
Proof.
  intros Gr Gr' T.
  apply crefl; [exact Gr | exact (cteq_refl _ _ _ _ _ _ T) | apply creg_cvar, Gr
               | apply creg_cvar, Gr' |].
  intros sigma; left; exists (var 0); split; [intros [He | He]; discriminate | split].
  - exists A, (cenv_shift sigma rho), (dcomp sigma delta).
    split; [apply cereg_shift, Gr |].
    split; [exact (cteq_shift _ _ _ _ _ _ sigma Gr Gr (cteq_refl _ _ _ _ _ _ T)) |].
    exact (rcof_refl _).
  - exists A', (cenv_shift sigma rho'), (dcomp sigma delta').
    split; [apply cereg_shift, Gr' |].
    split; [exact (cteq_shift _ _ _ _ _ _ sigma Gr Gr' T) | exact (rcof_refl _)].
Qed.

(** * Readback of open terms *)

Corollary readback_open_le n m A B f rho rho' delta delta' x :
  n <= m -> env_le rho rho' -> seq delta delta' ->
  readback_open n A B f rho delta = Some x -> readback_open m A B f rho' delta' = Some x.
Proof. intros Hl; apply (proj1 (proj2 (proj2 (proj2 (proj2 (fuel_mono n m Hl)))))). Qed.

Lemma cat_le rho k m : cereg rho -> k <= m -> env_le (cat rho k) (cat rho m).
Proof. intros Gr Hl j; apply (cenv_mono_reg _ Gr j _ _ Hl). Qed.

(** An open term [f] from [A] to [B] reads back to [t] when [f] applied
    to the variable reflected at [A], after the renaming [S], reads back
    to [t] at [B]. *)
Lemma crb_open A B f rho delta t : cereg rho ->
  crb B (cenv_ren S rho) delta (capply f (cenv_ren S rho) delta (cvar A (cenv_ren S rho) delta)) t ->
  exists m, readback_open m A B f (cat rho m) delta = Some t.
Proof.
  intros Gr (k & E); exists (S k); cbn [readback_open]; rewrite readback_wk.
  assert (Hr : env_le (cat (cenv_ren S rho) k) (renv S (cat rho (S k))))
    by (intros j s; apply rle_ren, (cat_le _ k (S k) Gr ltac:(lia))).
  assert (Hx : env_le (cat (ccons (cvar A (cenv_ren S rho) delta) (cenv_ren S rho)) k)
                 (econs (vreflect A (renv S (cat rho (S k))) delta (var 0)) (renv S (cat rho (S k)))))
    by (intros [| j]; [apply vle_reflect; [exact Hr | apply seq_refl] | apply Hr]).
  revert E; apply readback_le; [lia | exact Hr | apply seq_refl |].
  apply (proj1 (fuel_mono k k (le_n k))); [exact Hx | apply seq_refl].
Qed.
