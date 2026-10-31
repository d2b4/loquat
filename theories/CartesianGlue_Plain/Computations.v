(** Computations of C2-Plain's normalization by evaluation: values
    indexed by the fuel, and environments of them; their monotonicity
    in the fuel, and a cofinal order, in which a computation is below
    another when each of its values is below some value of the other;
    evaluation and [unglue] lifted to computations, monotone and
    preserving the cofinal order; the open terms of an equivalence
    applied to a computation; and readback of a computation, once
    defined, the same at every larger fuel and at every computation
    above.

    Source: Written here, following C2's Computations.v (CartesianGlue)
    for the fragment, after Abel, Normalization by Evaluation: Dependent
    Types and Impredicativity, habilitation thesis, LMU München, §3.2
    (p. 21), whose evaluation is partial and defined by its graph.
    Departures: C2-Plain's [unglue] evaluates the function of its
    equivalence in its environment, so [cunglue] takes the equivalence
    as a term with the environment; and an open term of an equivalence
    is applied by evaluation in the environment extended by its
    argument ([capply]).

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.Fuel, CartesianGlue_Plain.ReadingLaws,
    CartesianGlue_Plain.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianGlue_Plain Require Import Typing.
From Loquat.CartesianGlue_Plain Require Export Fuel ReadingLaws.

(** * Computations *)

(** A computation gives a value at each fuel; an environment of
    computations gives one for each term variable. *)
Definition comp : Type := nat -> val.
Definition cenv : Type := nat -> comp.

(** The environment of values at the fuel [m]. *)
Definition cat (rho : cenv) (m : nat) : nat -> val := fun k => rho k m.

Definition cmono (c : comp) : Prop := forall m m', m <= m' -> vle (c m) (c m').
Definition cenv_mono (rho : cenv) : Prop := forall k, cmono (rho k).

(** The cofinal order, uniform over the variables of an environment. *)
Definition cle (c d : comp) : Prop := forall m, exists m', vle (c m) (d m').
Definition cenv_le (rho rho' : cenv) : Prop :=
  forall m, exists m', env_le (cat rho m) (cat rho' m').

Lemma vle_trans u v w : vle u v -> vle v w -> vle u w.
Proof. intros H1 H2 sigma; eapply rle_trans; [apply H1 | apply H2]. Qed.

Lemma env_le_trans rho rho' rho'' : env_le rho rho' -> env_le rho' rho'' -> env_le rho rho''.
Proof. intros H1 H2 k; eapply vle_trans; [apply H1 | apply H2]. Qed.

Lemma cle_refl c : cle c c.
Proof. intros m; exists m; apply vle_refl. Qed.

Lemma cle_trans c d e : cle c d -> cle d e -> cle c e.
Proof.
  intros H1 H2 m; destruct (H1 m) as (m1 & H1'); destruct (H2 m1) as (m2 & H2').
  exists m2; eapply vle_trans; eassumption.
Qed.

Lemma cenv_le_refl rho : cenv_le rho rho.
Proof. intros m; exists m; apply env_le_refl. Qed.

(** Above a fuel that suffices, any larger fuel does. *)
Lemma cle_up d m m' c : cmono d -> vle c (d m) -> m <= m' -> vle c (d m').
Proof. intros Hd H Hm; eapply vle_trans; [exact H | apply Hd, Hm]. Qed.

Lemma cenv_le_up rho' m m' rho : cenv_mono rho' -> env_le rho (cat rho' m) -> m <= m' ->
  env_le rho (cat rho' m').
Proof. intros Hr H Hm k; apply (cle_up (rho' k) m); [apply Hr | apply H | exact Hm]. Qed.

(** * Operations on computations *)

Definition ccons (x : comp) (rho : cenv) : cenv :=
  fun k => match k with 0 => x | S k => rho k end.
Definition comp_shift (tau : stage) (c : comp) : comp := fun m => vshift tau (c m).
Definition cren (xi : nat -> nat) (c : comp) : comp := fun m => vren xi (c m).
Definition cenv_shift (tau : stage) (rho : cenv) : cenv := fun k => comp_shift tau (rho k).
Definition cenv_ren (xi : nat -> nat) (rho : cenv) : cenv := fun k => cren xi (rho k).

Definition ceval (t : tm) (rho : cenv) (delta : stage) : comp :=
  fun m => eval m t (cat rho m) delta.

(** [unglue] along [a], with the equivalence [e] under [ρ], of [c]. *)
Definition cunglue (a : cof) (e : tm) (rho : cenv) (delta : stage) (c : comp) : comp :=
  fun m => vunglue_at m a e (cat rho m) delta (c m).

(** The open terms of an equivalence [qeqv f g]: [f] from [T] to [B]
    and [g] from [B] to [T]; [abort] for any other term. *)
Definition qfun (e : tm) : tm := match e with pair (lam f) _ => f | _ => abort end.
Definition qinv (e : tm) : tm := match e with pair _ (lam g) => g | _ => abort end.

Lemma qfun_qeqv f g : qfun (qeqv f g) = f.
Proof. reflexivity. Qed.

Lemma qinv_qeqv f g : qinv (qeqv f g) = g.
Proof. reflexivity. Qed.

(** An open term [f] applied to [x]: [f] evaluated with [x] for its
    variable. *)
Definition capply (f : tm) (rho : cenv) (delta : stage) (x : comp) : comp :=
  ceval f (ccons x rho) delta.

(** * Monotonicity *)

Lemma cmono_ccons x rho : cmono x -> cenv_mono rho -> cenv_mono (ccons x rho).
Proof. intros Hx Hr [| k]; [exact Hx | apply Hr]. Qed.

Lemma cmono_shift tau c : cmono c -> cmono (comp_shift tau c).
Proof. intros H m m' Hm sigma; apply H, Hm. Qed.

Lemma cmono_ren xi c : cmono c -> cmono (cren xi c).
Proof. intros H m m' Hm sigma; apply rle_ren, H, Hm. Qed.

Lemma cenv_mono_shift tau rho : cenv_mono rho -> cenv_mono (cenv_shift tau rho).
Proof. intros H k; apply cmono_shift, H. Qed.

Lemma cenv_mono_ren xi rho : cenv_mono rho -> cenv_mono (cenv_ren xi rho).
Proof. intros H k; apply cmono_ren, H. Qed.

Lemma cmono_eval t rho delta : cenv_mono rho -> cmono (ceval t rho delta).
Proof.
  intros H m m' Hm; apply (proj1 (fuel_mono m m' Hm)); [| apply seq_refl].
  intros k; apply H, Hm.
Qed.

Lemma cmono_unglue a e rho delta c : cenv_mono rho -> cmono c -> cmono (cunglue a e rho delta c).
Proof.
  intros Hr Hc m m' Hm; apply (proj1 (proj2 (fuel_mono m m' Hm)));
    [intros k; apply Hr, Hm | apply seq_refl | apply Hc, Hm].
Qed.

Lemma cmono_apply f rho delta x : cenv_mono rho -> cmono x -> cmono (capply f rho delta x).
Proof. intros Hr Hx; apply cmono_eval, cmono_ccons; assumption. Qed.

(** * The cofinal order *)

Lemma cle_shift tau c d : cle c d -> cle (comp_shift tau c) (comp_shift tau d).
Proof. intros H m; destruct (H m) as (m' & H'); exists m'; intros sigma; apply H'. Qed.

Lemma cle_ren xi c d : cle c d -> cle (cren xi c) (cren xi d).
Proof.
  intros H m; destruct (H m) as (m' & H'); exists m'; intros sigma; apply rle_ren, H'.
Qed.

Lemma cenv_le_ccons x x' rho rho' : cmono x' -> cenv_mono rho' ->
  cle x x' -> cenv_le rho rho' -> cenv_le (ccons x rho) (ccons x' rho').
Proof.
  intros Hx Hr H1 H2 m; destruct (H1 m) as (m1 & H1'); destruct (H2 m) as (m2 & H2').
  exists (Nat.max m1 m2); intros [| k]; unfold cat; simpl.
  - apply (cle_up x' m1); [exact Hx | exact H1' | lia].
  - apply (cenv_le_up rho' m2 _ _ Hr H2'); lia.
Qed.

Lemma cenv_le_shift tau rho rho' :
  cenv_le rho rho' -> cenv_le (cenv_shift tau rho) (cenv_shift tau rho').
Proof. intros H m; destruct (H m) as (m' & H'); exists m'; intros k sigma; apply H'. Qed.

Lemma cenv_le_ren xi rho rho' : cenv_le rho rho' -> cenv_le (cenv_ren xi rho) (cenv_ren xi rho').
Proof.
  intros H m; destruct (H m) as (m' & H'); exists m'; intros k sigma; apply rle_ren, H'.
Qed.

Lemma cle_eval t rho rho' delta : cenv_mono rho' -> cenv_le rho rho' ->
  cle (ceval t rho delta) (ceval t rho' delta).
Proof.
  intros Hr H m; destruct (H m) as (m' & H'); exists (Nat.max m m').
  apply (proj1 (fuel_mono m (Nat.max m m') ltac:(lia))); [| apply seq_refl].
  apply (cenv_le_up rho' m'); [exact Hr | exact H' | lia].
Qed.

Lemma cle_unglue a e rho rho' delta c c' : cenv_mono rho' -> cmono c' ->
  cenv_le rho rho' -> cle c c' -> cle (cunglue a e rho delta c) (cunglue a e rho' delta c').
Proof.
  intros Hr Hc H1 H2 m; destruct (H1 m) as (m1 & H1'); destruct (H2 m) as (m2 & H2').
  exists (Nat.max m (Nat.max m1 m2)); unfold cunglue.
  apply (proj1 (proj2 (fuel_mono m (Nat.max m (Nat.max m1 m2)) ltac:(lia))));
    [| apply seq_refl |].
  - apply (cenv_le_up rho' m1); [exact Hr | exact H1' | lia].
  - exact (cle_up c' m2 (Nat.max m (Nat.max m1 m2)) (c m) Hc H2' ltac:(lia)).
Qed.

Lemma cle_apply f rho rho' delta x x' : cenv_mono rho' -> cmono x' ->
  cenv_le rho rho' -> cle x x' -> cle (capply f rho delta x) (capply f rho' delta x').
Proof.
  intros Hr Hx H1 H2; apply cle_eval; [apply cmono_ccons; assumption |].
  apply cenv_le_ccons; assumption.
Qed.

(** * Readback *)

(** A normal form read back at some fuel is read back at every larger
    fuel, and from every computation above. *)
Lemma readback_cle A rho rho' delta c d m x :
  cenv_mono rho' -> cmono d -> cenv_le rho rho' -> cle c d ->
  readback m A (cat rho m) delta (c m) = Some x ->
  forall M, exists m', M <= m' /\ readback m' A (cat rho' m') delta (d m') = Some x.
Proof.
  intros Hr Hd H1 H2 E M; destruct (H1 m) as (m1 & H1'); destruct (H2 m) as (m2 & H2').
  exists (Nat.max M (Nat.max m (Nat.max m1 m2))); split; [lia |].
  revert E; apply readback_le; [lia | | apply seq_refl |].
  - apply (cenv_le_up rho' m1); [exact Hr | exact H1' | lia].
  - apply (cle_up d m2); [exact Hd | exact H2' | lia].
Qed.

Lemma readback_ty_cle A rho rho' delta m X :
  cenv_mono rho' -> cenv_le rho rho' ->
  readback_ty m A (cat rho m) delta = Some X ->
  forall M, exists m', M <= m' /\ readback_ty m' A (cat rho' m') delta = Some X.
Proof.
  intros Hr H E M; destruct (H m) as (m1 & H1).
  exists (Nat.max M (Nat.max m m1)); split; [lia |].
  revert E; apply readback_ty_le; [lia | | apply seq_refl].
  apply (cenv_le_up rho' m1); [exact Hr | exact H1 | lia].
Qed.

(** Two fuels that read back a computation give the same normal form. *)
Corollary readback_comp_unique A rho delta c m m' x y :
  cenv_mono rho -> cmono c ->
  readback m A (cat rho m) delta (c m) = Some x ->
  readback m' A (cat rho m') delta (c m') = Some y -> x = y.
Proof.
  intros Hr Hc Ex Ey; destruct (Nat.le_ge_cases m m') as [H | H].
  - rewrite (readback_le m m' A (cat rho m) (cat rho m') delta delta (c m) (c m') x H
               (fun k => Hr k m m' H) (seq_refl _) (Hc m m' H) Ex) in Ey; congruence.
  - rewrite (readback_le m' m A (cat rho m') (cat rho m) delta delta (c m') (c m) y H
               (fun k => Hr k m' m H) (seq_refl _) (Hc m' m H) Ey) in Ex; congruence.
Qed.
