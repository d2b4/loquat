(** Computations of normalization by evaluation, over any cubical rung's
    fuel-indexed domain: values indexed by the fuel, and environments of
    them; their monotonicity in the fuel, and a cofinal order, in which
    a computation is below another when each of its values is below
    some value of the other; evaluation, [unglue], application, the
    projections, path application and readback lifted to computations,
    monotone and preserving the cofinal order; and readback of a
    computation, once defined, the same at every larger fuel and at
    every computation above. A module type [ComputationsDomain] holds
    the row's syntax, stages, readings and their order, the evaluation
    and readback functions, and the laws the proofs use, and a functor
    [Make] over it gives the definitions and proves the lemmas. A rung's
    `RowComputations.v` gives the fields, and its `Computations.v`
    includes [Make] at that row.

    Source: Written here, following C4's and C5's [Computations.v]
    (CartesianUniverses, CartesianTarget), whose definitions and proofs
    these are, after Abel, Normalization by Evaluation: Dependent Types
    and Impredicativity, habilitation thesis, LMU München, §3.2 (p. 21),
    whose evaluation is partial and defined by its graph; a computation
    stands for a partial value, defined where some fuel suffices. The
    module type and functor follow the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"). Departure: a
    value is a function from stages to readings, which the rungs name
    [val]; here that type is written out, and the order on values and
    environments, [vshift] and [vren] are fields whose definitions are
    laws, which the proofs rewrite by.

    System: LibCubical. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Arith Lia.

#[local] Set Default Proof Using "All".

(** The row's syntax, stages, readings and their order, evaluation and
    readback, and the laws the proofs of `Computations.v` use; [vle],
    [env_le], [vshift] and [vren] are fields whose definitions are laws,
    so that the lemmas of [Make] name a rung's own. *)
Module Type ComputationsDomain.
  Parameter Inline dim cof ty tm : Type.
  Parameter Inline stage : Type.
  Parameter Inline seq : stage -> stage -> Prop.
  Parameter Inline dcomp : stage -> stage -> stage.
  Parameter Inline dsubst : stage -> dim -> dim.
  Parameter Inline rd : Type.
  Parameter Inline rle : rd -> rd -> Prop.
  Parameter Inline rd_ren : (nat -> nat) -> rd -> rd.
  Parameter Inline vle : (stage -> rd) -> (stage -> rd) -> Prop.
  Parameter Inline env_le : (nat -> stage -> rd) -> (nat -> stage -> rd) -> Prop.
  Parameter Inline vshift : stage -> (stage -> rd) -> stage -> rd.
  Parameter Inline vren : (nat -> nat) -> (stage -> rd) -> stage -> rd.
  Parameter Inline eval : nat -> tm -> (nat -> stage -> rd) -> stage -> stage -> rd.
  Parameter Inline vapp : nat -> rd -> (stage -> rd) -> rd.
  Parameter Inline vfst : nat -> rd -> rd.
  Parameter Inline vsnd : nat -> rd -> (stage -> rd) -> rd.
  Parameter Inline vpapp : nat -> rd -> dim -> rd.
  Parameter Inline vunglue_at :
    nat -> cof -> (nat -> stage -> rd) -> stage -> (stage -> rd) -> (stage -> rd) -> stage -> rd.
  Parameter Inline readback : nat -> ty -> (nat -> stage -> rd) -> stage -> (stage -> rd) -> option tm.

  (** ** The row's definitions, which it proves by [eq_refl] *)
  Parameter Inline vle_def : forall v v', vle v v' = (forall sigma, rle (v sigma) (v' sigma)).
  Parameter Inline env_le_def : forall rho rho', env_le rho rho' = (forall k, vle (rho k) (rho' k)).
  Parameter Inline vshift_def : forall tau v sigma, vshift tau v sigma = v (dcomp sigma tau).
  Parameter Inline vren_def : forall xi v sigma, vren xi v sigma = rd_ren xi (v sigma).

  (** ** Laws of the order and of the fuel *)
  Parameter Inline seq_refl : forall sigma, seq sigma sigma.
  Parameter Inline rle_trans : forall a b c, rle a b -> rle b c -> rle a c.
  Parameter Inline rle_ren : forall xi a b, rle a b -> rle (rd_ren xi a) (rd_ren xi b).
  Parameter Inline vle_refl : forall v, vle v v.
  Parameter Inline env_le_refl : forall rho, env_le rho rho.
  Parameter Inline eval_le : forall n m t rho rho' delta sigma, n <= m -> env_le rho rho' ->
    rle (eval n t rho delta sigma) (eval m t rho' delta sigma).
  Parameter Inline vunglue_at_le : forall n m a rho rho' delta delta' wf wf' g g', n <= m ->
    env_le rho rho' -> seq delta delta' -> vle wf wf' -> vle g g' ->
    vle (vunglue_at n a rho delta wf g) (vunglue_at m a rho' delta' wf' g').
  Parameter Inline vunglue_at_env : forall n a rho rho' delta wf g,
    vunglue_at n a rho delta wf g = vunglue_at n a rho' delta wf g.
  Parameter Inline vapp_le : forall n m f f' a a', n <= m -> rle f f' -> vle a a' ->
    rle (vapp n f a) (vapp m f' a').
  Parameter Inline vpapp_le : forall n m p p' r, n <= m -> rle p p' -> rle (vpapp n p r) (vpapp m p' r).
  Parameter Inline vfst_le : forall n m a b, n <= m -> rle a b -> rle (vfst n a) (vfst m b).
  Parameter Inline vsnd_le : forall n m a b x y, n <= m -> rle a b -> vle x y ->
    rle (vsnd n a x) (vsnd m b y).
  Parameter Inline readback_le : forall n m A rho rho' delta delta' v v' x,
    n <= m -> env_le rho rho' -> seq delta delta' -> vle v v' ->
    readback n A rho delta v = Some x -> readback m A rho' delta' v' = Some x.
End ComputationsDomain.

Module Make (Import R : ComputationsDomain).

(** Reading the order on values and on environments at a point. *)
Local Lemma vle_at v v' sigma : vle v v' -> rle (v sigma) (v' sigma).
Proof. rewrite vle_def; intros H; apply H. Qed.

Local Lemma vle_intro v v' : (forall sigma, rle (v sigma) (v' sigma)) -> vle v v'.
Proof. rewrite vle_def; exact (fun H => H). Qed.

Local Lemma env_le_at rho rho' k : env_le rho rho' -> vle (rho k) (rho' k).
Proof. rewrite env_le_def; intros H; apply H. Qed.

Local Lemma env_le_intro rho rho' : (forall k, vle (rho k) (rho' k)) -> env_le rho rho'.
Proof. rewrite env_le_def; exact (fun H => H). Qed.

(** * Computations *)

(** A computation gives a value at each fuel; an environment of
    computations gives one for each term variable. *)
Definition comp : Type := nat -> stage -> rd.
Definition cenv : Type := nat -> comp.

(** The environment of values at the fuel [m]. *)
Definition cat (rho : cenv) (m : nat) : nat -> stage -> rd := fun k => rho k m.

Definition cmono (c : comp) : Prop := forall m m', m <= m' -> vle (c m) (c m').
Definition cenv_mono (rho : cenv) : Prop := forall k, cmono (rho k).

(** The cofinal order, uniform over the variables of an environment. *)
Definition cle (c d : comp) : Prop := forall m, exists m', vle (c m) (d m').
Definition cenv_le (rho rho' : cenv) : Prop :=
  forall m, exists m', env_le (cat rho m) (cat rho' m').

Lemma vle_trans u v w : vle u v -> vle v w -> vle u w.
Proof.
  intros H1 H2; apply vle_intro; intros sigma.
  eapply rle_trans; [apply vle_at, H1 | apply vle_at, H2].
Qed.

Lemma env_le_trans rho rho' rho'' : env_le rho rho' -> env_le rho' rho'' -> env_le rho rho''.
Proof.
  intros H1 H2; apply env_le_intro; intros k.
  eapply vle_trans; [apply env_le_at, H1 | apply env_le_at, H2].
Qed.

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
Proof.
  intros Hr H Hm; apply env_le_intro; intros k.
  apply (cle_up (rho' k) m); [apply Hr | apply (env_le_at _ _ k H) | exact Hm].
Qed.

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

(** [vshift] keeps the order on values. *)
Local Lemma vle_shift tau v v' : vle v v' -> vle (vshift tau v) (vshift tau v').
Proof.
  intros H; apply vle_intro; intros sigma; rewrite !vshift_def; apply vle_at, H.
Qed.

(** * Monotonicity *)

Lemma cmono_ccons x rho : cmono x -> cenv_mono rho -> cenv_mono (ccons x rho).
Proof. intros Hx Hr [| k]; [exact Hx | apply Hr]. Qed.

Lemma cmono_shift tau c : cmono c -> cmono (comp_shift tau c).
Proof. intros H m m' Hm; apply vle_shift, H, Hm. Qed.

Lemma cmono_ren xi c : cmono c -> cmono (cren xi c).
Proof.
  intros H m m' Hm; apply vle_intro; intros sigma; unfold cren; rewrite !vren_def.
  apply rle_ren, vle_at, H, Hm.
Qed.

Lemma cenv_mono_shift tau rho : cenv_mono rho -> cenv_mono (cenv_shift tau rho).
Proof. intros H k; apply cmono_shift, H. Qed.

Lemma cenv_mono_ren xi rho : cenv_mono rho -> cenv_mono (cenv_ren xi rho).
Proof. intros H k; apply cmono_ren, H. Qed.

Lemma cmono_eval t rho delta : cenv_mono rho -> cmono (ceval t rho delta).
Proof.
  intros H m m' Hm; apply vle_intro; intros sigma; apply eval_le; [exact Hm |].
  apply env_le_intro; intros k; apply H, Hm.
Qed.

Lemma cmono_app f x : cmono f -> cmono x -> cmono (capp f x).
Proof.
  intros Hf Hx m m' Hm; apply vle_intro; intros sigma.
  apply vapp_le; [exact Hm | apply vle_at, Hf, Hm | apply vle_shift, Hx, Hm].
Qed.

Lemma cmono_fst c : cmono c -> cmono (cfst c).
Proof.
  intros H m m' Hm; apply vle_intro; intros sigma.
  apply vfst_le; [exact Hm | apply vle_at, H, Hm].
Qed.

Lemma cmono_snd c : cmono c -> cmono (csnd c).
Proof.
  intros H m m' Hm; apply vle_intro; intros sigma.
  apply vsnd_le; [exact Hm | apply vle_at, H, Hm |].
  apply vle_shift, vle_intro; intros s; apply vfst_le; [exact Hm | apply vle_at, H, Hm].
Qed.

Lemma cmono_snd_at c a : cmono c -> cmono a -> cmono (csnd_at c a).
Proof.
  intros H Ha m m' Hm; apply vle_intro; intros sigma.
  apply vsnd_le; [exact Hm | apply vle_at, H, Hm | apply vle_shift, Ha, Hm].
Qed.

Lemma cmono_papp c r : cmono c -> cmono (cpapp c r).
Proof.
  intros H m m' Hm; apply vle_intro; intros sigma.
  apply vpapp_le; [exact Hm | apply vle_at, H, Hm].
Qed.

Lemma cmono_unglue a rho delta wf c : cmono wf -> cmono c -> cmono (cunglue a rho delta wf c).
Proof.
  intros Hw Hc m m' Hm; unfold cunglue; rewrite (vunglue_at_env m a (cat rho m) (cat rho m')).
  apply vunglue_at_le;
    [exact Hm | apply env_le_refl | apply seq_refl | apply Hw, Hm | apply Hc, Hm].
Qed.

(** * The cofinal order *)

Lemma cle_shift tau c d : cle c d -> cle (comp_shift tau c) (comp_shift tau d).
Proof. intros H m; destruct (H m) as (m' & H'); exists m'; apply vle_shift, H'. Qed.

Lemma cle_ren xi c d : cle c d -> cle (cren xi c) (cren xi d).
Proof.
  intros H m; destruct (H m) as (m' & H'); exists m'; apply vle_intro; intros sigma.
  unfold cren; rewrite !vren_def; apply rle_ren, vle_at, H'.
Qed.

Lemma cenv_le_ccons x x' rho rho' : cmono x' -> cenv_mono rho' ->
  cle x x' -> cenv_le rho rho' -> cenv_le (ccons x rho) (ccons x' rho').
Proof.
  intros Hx Hr H1 H2 m; destruct (H1 m) as (m1 & H1'); destruct (H2 m) as (m2 & H2').
  exists (Nat.max m1 m2); apply env_le_intro; intros [| k]; unfold cat; simpl.
  - apply (cle_up x' m1); [exact Hx | exact H1' | lia].
  - apply (env_le_at _ _ k (cenv_le_up rho' m2 (Nat.max m1 m2) _ Hr H2' ltac:(lia))).
Qed.

Lemma cenv_le_shift tau rho rho' :
  cenv_le rho rho' -> cenv_le (cenv_shift tau rho) (cenv_shift tau rho').
Proof.
  intros H m; destruct (H m) as (m' & H'); exists m'; apply env_le_intro; intros k.
  apply vle_shift, (env_le_at _ _ k H').
Qed.

Lemma cenv_le_ren xi rho rho' : cenv_le rho rho' -> cenv_le (cenv_ren xi rho) (cenv_ren xi rho').
Proof.
  intros H m; destruct (H m) as (m' & H'); exists m'; apply env_le_intro; intros k.
  apply vle_intro; intros sigma; unfold cat, cenv_ren, cren; rewrite !vren_def.
  apply rle_ren, vle_at, (env_le_at _ _ k H').
Qed.

Lemma cle_eval t rho rho' delta : cenv_mono rho' -> cenv_le rho rho' ->
  cle (ceval t rho delta) (ceval t rho' delta).
Proof.
  intros Hr H m; destruct (H m) as (m' & H'); exists (Nat.max m m').
  apply vle_intro; intros sigma; apply eval_le; [lia |].
  apply (cenv_le_up rho' m'); [exact Hr | exact H' | lia].
Qed.

Lemma cle_app f f' x x' :
  cmono f' -> cmono x' -> cle f f' -> cle x x' -> cle (capp f x) (capp f' x').
Proof.
  intros Hf Hx H1 H2 m; destruct (H1 m) as (m1 & H1'); destruct (H2 m) as (m2 & H2').
  exists (Nat.max m (Nat.max m1 m2)); apply vle_intro; intros sigma.
  apply vapp_le; [lia | |].
  - exact (vle_at _ _ sigma (cle_up f' m1 (Nat.max m (Nat.max m1 m2)) (f m) Hf H1' ltac:(lia))).
  - exact (vle_shift sigma _ _ (cle_up x' m2 (Nat.max m (Nat.max m1 m2)) (x m) Hx H2' ltac:(lia))).
Qed.

Lemma cle_fst c d : cmono d -> cle c d -> cle (cfst c) (cfst d).
Proof.
  intros Hd H m; destruct (H m) as (m' & H'); exists (Nat.max m m').
  apply vle_intro; intros sigma; apply vfst_le; [lia |].
  exact (vle_at _ _ sigma (cle_up d m' (Nat.max m m') (c m) Hd H' ltac:(lia))).
Qed.

Lemma cle_snd c d : cmono d -> cle c d -> cle (csnd c) (csnd d).
Proof.
  intros Hd H m; destruct (H m) as (m' & H'); exists (Nat.max m m').
  pose proof (cle_up d m' (Nat.max m m') (c m) Hd H' ltac:(lia)) as H''.
  apply vle_intro; intros sigma; apply vsnd_le; [lia | apply vle_at, H'' |].
  apply vle_shift, vle_intro; intros s; apply vfst_le; [lia | apply vle_at, H''].
Qed.

Lemma cle_snd_at c d a b : cmono d -> cmono b -> cle c d -> cle a b -> cle (csnd_at c a) (csnd_at d b).
Proof.
  intros Hd Hb H Ha m; destruct (H m) as (m1 & H1); destruct (Ha m) as (m2 & H2).
  exists (Nat.max m (Nat.max m1 m2)); apply vle_intro; intros sigma; apply vsnd_le; [lia | |].
  - exact (vle_at _ _ sigma (cle_up d m1 (Nat.max m (Nat.max m1 m2)) (c m) Hd H1 ltac:(lia))).
  - exact (vle_shift sigma _ _ (cle_up b m2 (Nat.max m (Nat.max m1 m2)) (a m) Hb H2 ltac:(lia))).
Qed.

Lemma cle_papp c d r : cmono d -> cle c d -> cle (cpapp c r) (cpapp d r).
Proof.
  intros Hd H m; destruct (H m) as (m' & H'); exists (Nat.max m m').
  apply vle_intro; intros sigma; apply vpapp_le; [lia |].
  exact (vle_at _ _ sigma (cle_up d m' (Nat.max m m') (c m) Hd H' ltac:(lia))).
Qed.

Lemma cle_unglue a rho delta wf wf' c c' : cmono wf' -> cmono c' -> cle wf wf' -> cle c c' ->
  cle (cunglue a rho delta wf c) (cunglue a rho delta wf' c').
Proof.
  intros Hw Hc H1 H2 m; destruct (H1 m) as (m1 & H1'); destruct (H2 m) as (m2 & H2').
  exists (Nat.max m (Nat.max m1 m2)); unfold cunglue.
  rewrite (vunglue_at_env m a (cat rho m) (cat rho (Nat.max m (Nat.max m1 m2)))).
  apply vunglue_at_le; [lia | apply env_le_refl | apply seq_refl | |].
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

(** Two fuels that read back a computation give the same normal form. *)
Corollary readback_comp_unique A rho delta c m m' x y :
  cenv_mono rho -> cmono c ->
  readback m A (cat rho m) delta (c m) = Some x ->
  readback m' A (cat rho m') delta (c m') = Some y -> x = y.
Proof.
  intros Hr Hc Ex Ey; destruct (Nat.le_ge_cases m m') as [H | H].
  - rewrite (readback_le m m' A (cat rho m) (cat rho m') delta delta (c m) (c m') x H
               (env_le_intro _ _ (fun k => Hr k m m' H)) (seq_refl _) (Hc m m' H) Ex) in Ey;
      congruence.
  - rewrite (readback_le m' m A (cat rho m') (cat rho m) delta delta (c m') (c m) y H
               (env_le_intro _ _ (fun k => Hr k m' m H)) (seq_refl _) (Hc m' m H) Ey) in Ex;
      congruence.
Qed.

End Make.
