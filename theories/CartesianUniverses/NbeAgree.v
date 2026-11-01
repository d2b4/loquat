(** Toward reflection and readback in C4's completeness model (C4's
    Norm, part (n3d7a), docs/plans/c4-norm.md): the agreement of
    readings up to the fuel ([rcof]), with its laws; the shape of a
    regular computation's neutral and code readings across fuels, one
    neutral or one decoding at pointwise equal stages, read where the
    reading is defined, with its environment; and the readback of a
    computation at a type closure ([crb]), monotone in the fuel and
    unique.

    Source: Written here, following C3's NbeGlue.v (CartesianCircle),
    whose [rcof], [ne_shape], [rcof_ne_self] and [crb] it restates,
    before the statements at one type, which in C4 are stated at a
    derivation of [teq_] in a later part. Departure: codes, which C3
    does not have, have the same shape as neutral readings
    ([ccode_shape], [rcof_code_self]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeCofReadings, CartesianUniverses.ReadingLaws,
    CartesianUniverses.Fuel, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import ReadingLaws Fuel.
From Loquat.CartesianUniverses Require Export NbeCofReadings.

(** * Agreement of readings up to the fuel *)

(** Two families of readings, indexed by the fuel, are cofinal: each is
    below some reading of the other. *)
Definition rcof (f g : nat -> rd) : Prop :=
  (forall m, exists m', rle (f m) (g m')) /\ (forall m, exists m', rle (g m) (f m')).

Lemma rcof_refl f : rcof f f.
Proof. split; intros m; exists m; apply rle_refl. Qed.

Lemma rcof_sym f g : rcof f g -> rcof g f.
Proof. intros []; split; assumption. Qed.

Lemma rcof_trans f g h : rcof f g -> rcof g h -> rcof f h.
Proof.
  intros (F1 & F2) (G1 & G2); split; intros m.
  - destruct (F1 m) as (m1 & H1), (G1 m1) as (m2 & H2); exists m2; exact (rle_trans _ _ _ H1 H2).
  - destruct (G2 m) as (m1 & H1), (F2 m1) as (m2 & H2); exists m2; exact (rle_trans _ _ _ H1 H2).
Qed.

(** The environments of cofinal neutral readings, and of cofinal
    codes, are cofinally equivalent. *)
Lemma rcof_env f g :
  rcof f g -> cenv_cof (fun k m => rd_env (f m) k) (fun k m => rd_env (g m) k).
Proof.
  intros (H1 & H2); split; intros m;
    [destruct (H1 m) as (m' & H) | destruct (H2 m) as (m' & H)];
    exists m'; intros k s; apply rd_env_rle, H.
Qed.

Lemma rcof_cenv f g :
  rcof f g -> cenv_cof (fun k m => rd_cenv (f m) k) (fun k m => rd_cenv (g m) k).
Proof.
  intros (H1 & H2); split; intros m;
    [destruct (H1 m) as (m' & H) | destruct (H2 m) as (m' & H)];
    exists m'; intros k s; apply rd_cenv_rle, H.
Qed.

(** A regular computation read at a stage agrees with its shift read
    at the identity stage. *)
Lemma rcof_shift_id c sigma : creg c ->
  rcof (fun m => c m sigma) (fun m => comp_shift sigma c m dvar).
Proof.
  intros (_ & H); split; intros m; exists m;
    [apply (proj1 (rrel_req _ _ (H m _ _ (seq_sym _ _ (dcomp_id_l sigma)))))
    | apply (proj2 (rrel_req _ _ (H m _ _ (seq_sym _ _ (dcomp_id_l sigma)))))].
Qed.

(** Cofinal computations read cofinally at each stage. *)
Lemma ccof_rcof c d sigma : ccof c d -> rcof (fun m => c m sigma) (fun m => d m sigma).
Proof.
  intros (H1 & H2); split; intros m;
    [destruct (H1 m) as (m' & H) | destruct (H2 m) as (m' & H)]; exists m'; apply H.
Qed.

(** Pointwise equal computations are cofinal. *)
Lemma ccof_comp_eq c d : comp_eq c d -> ccof c d.
Proof. intros E; split; intros m; exists m; intros s; apply (E m s). Qed.

(** * The shape of neutral readings and of codes *)

(** A computation that reads a neutral at some fuel reads, at every
    fuel, nothing or that neutral, at a pointwise equal stage. *)
Lemma ne_shape c sigma m1 A rho delta e : cmono c -> c m1 sigma = RNe A rho delta e ->
  forall m, c m sigma = RBot \/
    exists rho' delta', c m sigma = RNe A rho' delta' e /\ seq delta' delta.
Proof.
  intros Mc E m. destruct (Nat.le_ge_cases m m1) as [Hl | Hl].
  - pose proof (Mc _ _ Hl sigma) as H; rewrite E in H.
    destruct (c m sigma) as [| A' rho' delta' e' | | | | | | |]; simpl in H;
      try contradiction; try discriminate.
    + destruct H as (-> & Hd & -> & _); right; exists rho', delta'; split; [reflexivity | exact Hd].
    + left; reflexivity.
  - pose proof (Mc _ _ Hl sigma) as H; rewrite E in H.
    destruct (rle_ne_inv _ _ _ _ _ H) as (rho' & delta' & E' & Hd).
    right; exists rho', delta'; split; [exact E' | apply seq_sym, Hd].
Qed.

Lemma rcof_ne_self c sigma m1 A rho delta e : cmono c -> c m1 sigma = RNe A rho delta e ->
  rcof (fun m => c m sigma) (fun m => RNe A (cat (cne_env c sigma) m) delta e).
Proof.
  intros Mc E; split; intros m.
  - exists m; destruct (ne_shape _ _ _ _ _ _ _ Mc E m) as [E' | (rho' & delta' & E' & Hd)];
      unfold cat, cne_env; rewrite E'; simpl; [exact I |].
    repeat split; [exact Hd | intros k s; apply rle_refl].
  - exists (Nat.max m m1).
    destruct (ne_shape _ _ _ _ _ _ _ Mc E (Nat.max m m1)) as [E' | (rho' & delta' & E' & Hd)].
    + pose proof (Mc _ _ (Nat.le_max_r m m1) sigma) as H; rewrite E, E' in H; simpl in H;
        contradiction.
    + rewrite E'; simpl; repeat split; [intros i; symmetry; apply Hd |].
      intros k s.
      pose proof (rd_env_rle _ _ k s (Mc _ _ (Nat.le_max_l m m1) sigma)) as H.
      rewrite E' in H; exact H.
Qed.

(** The same of codes: one decoding, at pointwise equal stages. *)
Lemma ccode_shape c sigma m1 A rho delta : cmono c -> c m1 sigma = RCode A rho delta ->
  forall m, c m sigma = RBot \/
    exists rho' delta', c m sigma = RCode A rho' delta' /\ seq delta' delta.
Proof.
  intros Mc E m. destruct (Nat.le_ge_cases m m1) as [Hl | Hl].
  - pose proof (Mc _ _ Hl sigma) as H; rewrite E in H.
    destruct (c m sigma) as [| | | | | | | A' rho' delta' |]; simpl in H;
      try contradiction; try discriminate.
    + destruct H as (-> & Hd & _); right; exists rho', delta'; split; [reflexivity | exact Hd].
    + left; reflexivity.
  - pose proof (Mc _ _ Hl sigma) as H; rewrite E in H.
    destruct (rle_code_inv _ _ _ _ H) as (rho' & delta' & E' & Hd).
    right; exists rho', delta'; split; [exact E' | apply seq_sym, Hd].
Qed.

Lemma rcof_code_self c sigma m1 A rho delta : cmono c -> c m1 sigma = RCode A rho delta ->
  rcof (fun m => c m sigma) (fun m => RCode A (cat (ccode_env c sigma) m) delta).
Proof.
  intros Mc E; split; intros m.
  - exists m; destruct (ccode_shape _ _ _ _ _ _ Mc E m) as [E' | (rho' & delta' & E' & Hd)];
      unfold cat, ccode_env; rewrite E'; simpl; [exact I |].
    repeat split; [exact Hd | intros k s; apply rle_refl].
  - exists (Nat.max m m1).
    destruct (ccode_shape _ _ _ _ _ _ Mc E (Nat.max m m1)) as [E' | (rho' & delta' & E' & Hd)].
    + pose proof (Mc _ _ (Nat.le_max_r m m1) sigma) as H; rewrite E, E' in H; simpl in H;
        contradiction.
    + rewrite E'; simpl; repeat split; [intros i; symmetry; apply Hd |].
      intros k s.
      pose proof (rd_cenv_rle _ _ k s (Mc _ _ (Nat.le_max_l m m1) sigma)) as H.
      rewrite E' in H; exact H.
Qed.

(** * Readback of a computation *)

(** [c] reads back to [t] at the closure [(A, ρ, δ)], at some fuel. *)
Definition crb (A : ty) (rho : cenv) (delta : stage) (c : comp) (t : tm) : Prop :=
  exists m, readback m A (cat rho m) delta (c m) = Some t.

(** A readback at some fuel is the readback at every larger one. *)
Lemma crb_up A rho delta c t m m' : cenv_mono rho -> cmono c -> m <= m' ->
  readback m A (cat rho m) delta (c m) = Some t -> readback m' A (cat rho m') delta (c m') = Some t.
Proof.
  intros G Mc L H; apply (readback_le m m' A (cat rho m) (cat rho m') delta delta (c m) (c m') t L);
    [intros k; exact (G k _ _ L) | apply seq_refl | exact (Mc _ _ L) | exact H].
Qed.

(** A regular computation reads back to one normal form at a closure
    of a regular environment. *)
Lemma crb_unique A rho delta c t t' : cenv_mono rho -> cmono c ->
  crb A rho delta c t -> crb A rho delta c t' -> t = t'.
Proof.
  intros G Mc (m & H) (m' & H').
  pose proof (crb_up _ _ _ _ _ _ _ G Mc (Nat.le_max_l m m') H) as E.
  rewrite (crb_up _ _ _ _ _ _ _ G Mc (Nat.le_max_r m m') H') in E.
  congruence.
Qed.

(** * Examples *)

(** A neutral reading agrees with itself read with the computation's
    environment of neutral readings. *)
Example rcof_ne_const A rho delta e sigma :
  rcof (fun _ => RNe A rho delta e) (fun m => RNe A (cat (cne_env (fun _ _ => RNe A rho delta e) sigma) m) delta e).
Proof.
  apply (rcof_ne_self (fun _ _ => RNe A rho delta e) sigma 0 A rho delta e); [| reflexivity].
  intros m m' _ s; apply rle_refl.
Qed.
