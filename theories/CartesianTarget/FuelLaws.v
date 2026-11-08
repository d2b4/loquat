(** The components of C5's monotonicity in the fuel (Fuel.v), stated
    once, so that a conjunct added to it changes this file only; the
    environment of a context, which grows with the fuel; and its
    corollaries for the normalization function: a normal form found
    with some fuel is found with every larger fuel, so any two fuels
    that suffice give the same normal form; and the search of the fuels
    for one that suffices.

    Source: Written here, following C4's Fuel.v (CartesianUniverses),
    whose corollaries and search these are; the search is Stdlib's
    [ConstructiveEpsilon].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Arith ConstructiveEpsilon.
From Loquat.CartesianTarget Require Export Fuel.

(** * Components *)

Corollary eval_le n m t rho rho' delta sigma : n <= m -> env_le rho rho' ->
  rle (eval n t rho delta sigma) (eval m t rho' delta sigma).
Proof. intros Hl Hr; apply (proj1 (fuel_mono n m Hl)); [exact Hr | apply seq_refl]. Qed.

Corollary vcom_el_le n m ca ca' c rho rho' d d' r r' a T T' w w' : n <= m ->
  rle ca ca' -> env_le rho rho' -> seq d d' -> vle T T' -> vle w w' ->
  rle (vcom_el n ca c rho d r r' a T w) (vcom_el m ca' c rho' d' r r' a T' w').
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & H & _); apply H. Qed.

Corollary vcom_sum_le n m A B rho rho' d d' r r' a T T' w w' : n <= m ->
  env_le rho rho' -> seq d d' -> vle T T' -> vle w w' ->
  rle (vcom_sum n A B rho d r r' a T w) (vcom_sum m A B rho' d' r r' a T' w').
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & H & _); apply H. Qed.

Corollary vcom_id_le n m A a0 a1 rho rho' d d' r r' a T T' w w' : n <= m ->
  env_le rho rho' -> seq d d' -> vle T T' -> vle w w' ->
  rle (vcom_id n A a0 a1 rho d r r' a T w) (vcom_id m A a0 a1 rho' d' r r' a T' w').
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & H & _); apply H. Qed.

Corollary vnatrec_le n m C s rho rho' delta delta' wz wz' x x' : n <= m ->
  env_le rho rho' -> seq delta delta' -> vle wz wz' -> vle x x' ->
  rle (vnatrec n C s rho delta wz x) (vnatrec m C s rho' delta' wz' x').
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & H & _); apply H. Qed.

Corollary vemptyrec_le n m C rho rho' delta delta' x x' : n <= m ->
  env_le rho rho' -> seq delta delta' -> vle x x' ->
  rle (vemptyrec n C rho delta x) (vemptyrec m C rho' delta' x').
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & H & _); apply H. Qed.

Corollary vsumrec_le n m C l r rho rho' delta delta' x x' : n <= m ->
  env_le rho rho' -> seq delta delta' -> vle x x' ->
  rle (vsumrec n C l r rho delta x) (vsumrec m C l r rho' delta' x').
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & H & _); apply H. Qed.

Corollary vidJ_le n m A C c rho rho' delta delta' x x' : n <= m ->
  env_le rho rho' -> seq delta delta' -> vle x x' ->
  rle (vidJ n A C c rho delta x) (vidJ m A C c rho' delta' x').
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & H & _); apply H. Qed.

Corollary vunglue_at_le n m a rho rho' delta delta' wf wf' g g' : n <= m ->
  env_le rho rho' -> seq delta delta' -> vle wf wf' -> vle g g' ->
  vle (vunglue_at n a rho delta wf g) (vunglue_at m a rho' delta' wf' g').
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H. Qed.

Corollary vapp_le n m f f' a a' : n <= m -> rle f f' -> vle a a' ->
  rle (vapp n f a) (vapp m f' a').
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H. Qed.

Corollary vpapp_le n m p p' r : n <= m -> rle p p' -> rle (vpapp n p r) (vpapp m p' r).
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H. Qed.

Corollary reflect_le n m A rho rho' delta delta' e : n <= m ->
  env_le rho rho' -> seq delta delta' ->
  rle (reflect n A rho delta e) (reflect m A rho' delta' e).
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H. Qed.

Corollary vfst_le n m a b : n <= m -> rle a b -> rle (vfst n a) (vfst m b).
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H. Qed.

Corollary vsnd_le n m a b x y : n <= m -> rle a b -> vle x y ->
  rle (vsnd n a x) (vsnd m b y).
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H. Qed.

Corollary vunglue_le n m a b : n <= m -> rle a b -> rle (vunglue n a) (vunglue m b).
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H. Qed.

Corollary readback_le n m A rho rho' delta delta' v v' x :
  n <= m -> env_le rho rho' -> seq delta delta' -> vle v v' ->
  readback n A rho delta v = Some x -> readback m A rho' delta' v' = Some x.
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H. Qed.

Corollary readback_ty_le n m A rho rho' delta delta' X :
  n <= m -> env_le rho rho' -> seq delta delta' ->
  readback_ty n A rho delta = Some X -> readback_ty m A rho' delta' = Some X.
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H. Qed.

Corollary readback_code_le n m l A rho rho' delta delta' x :
  n <= m -> env_le rho rho' -> seq delta delta' ->
  readback_code n l A rho delta = Some x -> readback_code m l A rho' delta' = Some x.
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); apply H. Qed.

Corollary vreflect_le n m A rho rho' delta delta' e : n <= m ->
  env_le rho rho' -> seq delta delta' ->
  vle (vreflect n A rho delta e) (vreflect m A rho' delta' e).
Proof.
  intros Hl Hr Hd sigma; apply reflect_le;
    [exact Hl | apply env_le_venv, Hr | apply dcomp_seq; [apply seq_refl | exact Hd]].
Qed.

(** The environment of a context reflects its variables, so it grows
    with the fuel. *)
Lemma env_le_env n m Gamma xi : n <= m -> env_le (env n Gamma xi) (env m Gamma xi).
Proof.
  intros Hl; revert xi; induction Gamma as [| A Gamma IH]; intros xi; simpl.
  - apply env_le_refl.
  - apply env_le_econs; [apply vreflect_le; [exact Hl | apply IH | apply seq_refl] | apply IH].
Qed.

(** * The normalization function *)

Corollary norm_mono n m Gamma A t x :
  n <= m -> norm n Gamma A t = Some x -> norm m Gamma A t = Some x.
Proof.
  intros Hm; unfold norm; apply readback_le;
    [exact Hm | apply env_le_env, Hm | apply seq_refl |].
  intros sigma; apply eval_le; [exact Hm | apply env_le_env, Hm].
Qed.

Corollary normty_mono n m Gamma A X :
  n <= m -> normty n Gamma A = Some X -> normty m Gamma A = Some X.
Proof.
  intros Hm; unfold normty; apply readback_ty_le;
    [exact Hm | apply env_le_env, Hm | apply seq_refl].
Qed.

(** Two fuels that suffice give the same normal form. *)
Corollary norm_fuel_irrel n m Gamma A t x y :
  norm n Gamma A t = Some x -> norm m Gamma A t = Some y -> x = y.
Proof.
  intros Ex Ey; destruct (Nat.le_ge_cases n m) as [H | H].
  - rewrite (norm_mono _ _ _ _ _ _ H Ex) in Ey; congruence.
  - rewrite (norm_mono _ _ _ _ _ _ H Ey) in Ex; congruence.
Qed.

Corollary normty_fuel_irrel n m Gamma A X Y :
  normty n Gamma A = Some X -> normty m Gamma A = Some Y -> X = Y.
Proof.
  intros Ex Ey; destruct (Nat.le_ge_cases n m) as [H | H].
  - rewrite (normty_mono _ _ _ _ _ H Ex) in Ey; congruence.
  - rewrite (normty_mono _ _ _ _ _ H Ey) in Ex; congruence.
Qed.

(** * Search *)

(** A value found at some fuel is found by searching the fuels in
    order (Stdlib's [ConstructiveEpsilon]). *)
Definition fuel_search {X} (f : nat -> option X) :
  (exists n v, f n = Some v) -> {v | exists n, f n = Some v}.
Proof.
  intros Ex.
  assert (Hd : forall n, {f n <> None} + {~ f n <> None}).
  { intros n; destruct (f n); [left; discriminate | right; tauto]. }
  destruct (constructive_indefinite_ground_description_nat _ Hd) as [n Hn].
  { destruct Ex as (n & v & E); exists n; rewrite E; discriminate. }
  destruct (f n) as [v |] eqn:E; [exact (exist _ v (ex_intro _ n E)) |].
  exfalso; exact (Hn eq_refl).
Defined. (* computes: a search, run by reduction *)
