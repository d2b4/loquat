(** Computations of C4's normalization by evaluation: values indexed by
    the fuel, and environments of them; their monotonicity in the fuel,
    and a cofinal order, in which a computation is below another when
    each of its values is below some value of the other; evaluation,
    [unglue], application, the projections, path application and
    readback lifted to computations, monotone and preserving the
    cofinal order; and readback of a computation, once defined, the same
    at every larger fuel and at every computation above.

    Source: Written here, following C3's Computations.v
    (CartesianCircle), and through it C2's and C1c's, after Abel,
    Normalization by Evaluation: Dependent Types and Impredicativity,
    habilitation thesis, LMU München, §3.2 (p. 21), whose evaluation is
    partial and defined by its graph; a computation stands for a
    partial value, defined where some fuel suffices. C3's departures
    stay. Departure for the universes: the projections are by fuel
    (Evaluation.v), so the projections of a computation read at its own
    fuel, and preserve the cofinal order only below a monotone
    computation, as path application does; monotonicity is by Fuel.v's
    named corollaries rather than the projections of [fuel_mono].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.Fuel, CartesianUniverses.ReadingLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Export ReadingLaws.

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

(** At the stage [σ], [f] applied to [x] read at [σ]. *)
Definition capp (f x : comp) : comp := fun m sigma => vapp m (f m sigma) (vshift sigma (x m)).
Definition cfst (c : comp) : comp := fun m sigma => vfst m (c m sigma).
Definition csnd (c : comp) : comp :=
  fun m sigma => vsnd m (c m sigma) (vshift sigma (cfst c m)).
(** The second projection of [c] at the first projection [a]: [csnd c]
    is [csnd_at c (cfst c)]. *)
Definition csnd_at (c a : comp) : comp :=
  fun m sigma => vsnd m (c m sigma) (vshift sigma (a m)).
(** At the stage [σ], [c] applied at the dimension [r] read at [σ]. *)
Definition cpapp (c : comp) (r : dim) : comp := fun m sigma => vpapp m (c m sigma) (dsubst sigma r).
(** [unglue] along [a] of [c], with the equivalence [wf]. *)
Definition cunglue (a : cof) (rho : cenv) (delta : stage) (wf c : comp) : comp :=
  fun m => vunglue_at m a (cat rho m) delta (wf m) (c m).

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
  intros H m m' Hm sigma; apply eval_le; [exact Hm |].
  intros k; apply H, Hm.
Qed.

Lemma cmono_app f x : cmono f -> cmono x -> cmono (capp f x).
Proof.
  intros Hf Hx m m' Hm sigma; apply vapp_le; [exact Hm | apply Hf, Hm |].
  intros s; apply Hx, Hm.
Qed.

Lemma cmono_fst c : cmono c -> cmono (cfst c).
Proof. intros H m m' Hm sigma; apply vfst_le; [exact Hm | apply H, Hm]. Qed.

Lemma cmono_snd c : cmono c -> cmono (csnd c).
Proof.
  intros H m m' Hm sigma; apply vsnd_le; [exact Hm | apply H, Hm |].
  intros s; apply vfst_le; [exact Hm | apply H, Hm].
Qed.

Lemma cmono_snd_at c a : cmono c -> cmono a -> cmono (csnd_at c a).
Proof. intros H Ha m m' Hm sigma; apply vsnd_le; [exact Hm | apply H, Hm | intros s; apply Ha, Hm]. Qed.

Lemma cmono_papp c r : cmono c -> cmono (cpapp c r).
Proof.
  intros H m m' Hm sigma; apply vpapp_le; [exact Hm | apply H, Hm].
Qed.

(** [unglue] reads no term variable of its environment. *)
Lemma vunglue_at_env n a rho rho' delta wf g :
  vunglue_at n a rho delta wf g = vunglue_at n a rho' delta wf g.
Proof. destruct n; reflexivity. Qed.

Lemma cmono_unglue a rho delta wf c : cmono wf -> cmono c -> cmono (cunglue a rho delta wf c).
Proof.
  intros Hw Hc m m' Hm; unfold cunglue; rewrite (vunglue_at_env m a (cat rho m) (cat rho m')).
  apply vunglue_at_le;
    [exact Hm | intros k; apply vle_refl | apply seq_refl | apply Hw, Hm | apply Hc, Hm].
Qed.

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
  intros sigma; apply eval_le; [lia |].
  apply (cenv_le_up rho' m'); [exact Hr | exact H' | lia].
Qed.

Lemma cle_app f f' x x' :
  cmono f' -> cmono x' -> cle f f' -> cle x x' -> cle (capp f x) (capp f' x').
Proof.
  intros Hf Hx H1 H2 m; destruct (H1 m) as (m1 & H1'); destruct (H2 m) as (m2 & H2').
  exists (Nat.max m (Nat.max m1 m2)); intros sigma.
  apply vapp_le; [lia | |].
  - exact (cle_up f' m1 (Nat.max m (Nat.max m1 m2)) (f m) Hf H1' ltac:(lia) sigma).
  - intros s; exact (cle_up x' m2 (Nat.max m (Nat.max m1 m2)) (x m) Hx H2' ltac:(lia) _).
Qed.

Lemma cle_fst c d : cmono d -> cle c d -> cle (cfst c) (cfst d).
Proof.
  intros Hd H m; destruct (H m) as (m' & H'); exists (Nat.max m m'); intros sigma.
  apply vfst_le; [lia |].
  exact (cle_up d m' (Nat.max m m') (c m) Hd H' ltac:(lia) sigma).
Qed.

Lemma cle_snd c d : cmono d -> cle c d -> cle (csnd c) (csnd d).
Proof.
  intros Hd H m; destruct (H m) as (m' & H'); exists (Nat.max m m').
  pose proof (cle_up d m' (Nat.max m m') (c m) Hd H' ltac:(lia)) as H''.
  intros sigma; apply vsnd_le; [lia | apply H'' |].
  intros s; apply vfst_le; [lia | apply H''].
Qed.

Lemma cle_snd_at c d a b : cmono d -> cmono b -> cle c d -> cle a b -> cle (csnd_at c a) (csnd_at d b).
Proof.
  intros Hd Hb H Ha m; destruct (H m) as (m1 & H1); destruct (Ha m) as (m2 & H2).
  exists (Nat.max m (Nat.max m1 m2)); intros sigma; apply vsnd_le; [lia | |].
  - exact (cle_up d m1 (Nat.max m (Nat.max m1 m2)) (c m) Hd H1 ltac:(lia) sigma).
  - intros s; exact (cle_up b m2 (Nat.max m (Nat.max m1 m2)) (a m) Hb H2 ltac:(lia) _).
Qed.

Lemma cle_papp c d r : cmono d -> cle c d -> cle (cpapp c r) (cpapp d r).
Proof.
  intros Hd H m; destruct (H m) as (m' & H'); exists (Nat.max m m'); intros sigma.
  apply vpapp_le; [lia |].
  exact (cle_up d m' (Nat.max m m') (c m) Hd H' ltac:(lia) sigma).
Qed.

Lemma cle_unglue a rho delta wf wf' c c' : cmono wf' -> cmono c' -> cle wf wf' -> cle c c' ->
  cle (cunglue a rho delta wf c) (cunglue a rho delta wf' c').
Proof.
  intros Hw Hc H1 H2 m; destruct (H1 m) as (m1 & H1'); destruct (H2 m) as (m2 & H2').
  exists (Nat.max m (Nat.max m1 m2)); unfold cunglue.
  rewrite (vunglue_at_env m a (cat rho m) (cat rho (Nat.max m (Nat.max m1 m2)))).
  apply vunglue_at_le; [lia | intros k; apply vle_refl | apply seq_refl | |].
  - exact (cle_up wf' m1 (Nat.max m (Nat.max m1 m2)) (wf m) Hw H1' ltac:(lia)).
  - exact (cle_up c' m2 (Nat.max m (Nat.max m1 m2)) (c m) Hc H2' ltac:(lia)).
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
