(** The Kan predicate of C5's gluing family (Gluing.v) at a fiber's closure
    ([gkan_hfiber]): a fiber is a Σ over [T] of paths in [B], so the
    predicate reads what [gkan_sigma] and [gkan_path] ask of its base
    and its path line ([gfiber_parts_kan]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingKanFiber.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export GluingKanPath GluingKanSigma.
From Loquat.CartesianTarget Require Import FiberTyping.

(** * The parts *)

(** What the cases at Σ and at path lines read of a fiber's base and its path line. *)
Definition gfiber_parts_kan (l : nat) (T B : ty) (rho : cenv) (delta : stage) : Prop :=
  let FL := ty_dsubst (dup dshift) T in
  let Eg := cenv_shift dshift rho in
  gkan l T rho delta /\
  (forall s, gkan l FL (cenv_shift s Eg) (dcomp s (dup delta))) /\
  gpath_parts_kan l (ty_dshift B) rho delta.

(** * The case *)

Theorem gkan_hfiber l T B F v rho delta : cereg rho -> gfiber_parts_kan l T B rho delta ->
  gkan l (hfiber T B F v) rho delta.
Proof.
  intros Gr HK; cbv zeta in HK; destruct HK as (G1 & GF & KP).
  unfold hfiber; apply gkan_sigma; [exact Gr |].
  refine (Logic.conj G1 (Logic.conj GF _)).
  intros u _; rewrite hfiber_path_ty; exact (gkan_path _ _ _ _ _ _ Gr KP).
Qed.

(** * Examples *)

(** The fiber of a function between booleans needs only what its parts read. *)
Example gkan_hfiber_bool l F v rho delta : cereg rho -> gfiber_parts_kan l TBool TBool rho delta ->
  gkan l (hfiber TBool TBool F v) rho delta.
Proof. apply gkan_hfiber. Qed.
