(** Total relations of C5's gluing family (Gluing.v): the family holds
    its relations up to sameness, and any derivation at a closure may
    be replaced by the one whose relations are what any derivation at
    the closure says. They stand in for a choice of derivations, where
    a clause holds a family of them and an induction gives each only
    as an existential. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingTotal.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import PeanoNat.
From Loquat.CartesianTarget Require Export GluingExt.

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).
  Hypothesis Gext : forall j, j < l -> forall A rho rho' delta delta' Gamma T,
    cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    G j A rho delta Gamma T -> G j A rho' delta' Gamma T.

  (** The family holds its relations up to sameness. *)
  Lemma glu_same A rho delta P E P' E' : glu_ l G A rho delta P E ->
    gty_same P P' -> gtm_same E E' -> glu_ l G A rho delta P' E'.
  Proof.
    assert (Ty : forall P P' Q : gtype, gty_same P P' -> gty_same P Q -> gty_same P' Q)
      by (intros P0 P1 Q S H; exact (gty_same_by _ _ _ _ (gty_same_sym _ _ S) (gty_same_refl _) H)).
    assert (Tm : forall E E' F : gterm, gtm_same E E' -> gtm_same E F -> gtm_same E' F)
      by (intros E0 E1 F S H; exact (gtm_same_by _ _ _ _ (gtm_same_sym _ _ S) (gtm_same_refl _) H)).
    intros D; revert P' E'; induction D; intros P' E' SP SE.
    - apply glu_bool; [exact (Ty _ _ _ SP H) | exact (Tm _ _ _ SE H0)].
    - apply glu_s1; [exact (Ty _ _ _ SP H) | exact (Tm _ _ _ SE H0)].
    - apply glu_nat; [exact (Ty _ _ _ SP H) | exact (Tm _ _ _ SE H0)].
    - apply glu_empty; [exact (Ty _ _ _ SP H) | exact (Tm _ _ _ SE H0)].
    - apply glu_unit; [exact (Ty _ _ _ SP H) | exact (Tm _ _ _ SE H0)].
    - apply glu_univ; [exact H | exact (Ty _ _ _ SP H0) | exact (Tm _ _ _ SE H1)].
    - refine (glu_pi _ _ _ _ _ _ PA EA PB EB _ _ H H1 _ _);
        [exact (Ty _ _ _ SP H3) | exact (Tm _ _ _ SE H4)].
    - refine (glu_sigma _ _ _ _ _ _ PA EA PB EB _ _ H H1 _ _);
        [exact (Ty _ _ _ SP H3) | exact (Tm _ _ _ SE H4)].
    - refine (glu_path _ _ _ _ _ _ _ PA EA _ _ H _ _);
        [exact (Ty _ _ _ SP H1) | exact (Tm _ _ _ SE H2)].
    - refine (glu_sum _ _ _ _ _ _ PA EA PB EB _ _ H H1 _ _);
        [exact (Ty _ _ _ SP H3) | exact (Tm _ _ _ SE H4)].
    - refine (glu_id _ _ _ _ _ _ _ PA EA PP EP _ _ H H1 _ _);
        [exact (Ty _ _ _ SP H3) | exact (Tm _ _ _ SE H4)].
    - refine (glu_glue _ _ _ _ _ _ _ _ PB EB PT ET PF EF _ _ H H0 H2 H4 _ _);
        [exact (Ty _ _ _ SP H6) | exact (Tm _ _ _ SE H7)].
    - apply glu_glue_on; [exact H | exact (IHD _ _ SP SE)].
    - apply (glu_el _ _ _ _ _ A1 delta1 _ _ H); exact (IHD _ _ SP SE).
    - apply (glu_ne _ _ _ _ _ e _ _ H); [exact (Ty _ _ _ SP H0) | exact (Tm _ _ _ SE H1)].
  Qed.

  Definition gtot A rho delta : gtype :=
    fun Gamma T => exists P E, glu_ l G A rho delta P E /\ P Gamma T.
  Definition etot A rho delta : gterm :=
    fun Gamma T u c => exists P E, glu_ l G A rho delta P E /\ E Gamma T u c.

  Lemma glu_total A rho delta P E : glu_ l G A rho delta P E -> cereg rho ->
    glu_ l G A rho delta (gtot A rho delta) (etot A rho delta).
  Proof.
    intros D Gr; apply (glu_same _ _ _ _ _ _ _ D).
    - intros Gamma T; split; [intros H; exists P, E; exact (Logic.conj D H) |].
      intros (P0 & E0 & D0 & H).
      exact (proj2 (proj1 (proj2 (glu_laws l G Gext _ _ _ _ _ D Gr) _ _ _ _ Gr (ceenv_refl _) (seq_refl _) D0) _ _) H).
    - intros Gamma T u c; split; [intros H; exists P, E; exact (Logic.conj D H) |].
      intros (P0 & E0 & D0 & H).
      exact (proj2 (proj2 (proj2 (glu_laws l G Gext _ _ _ _ _ D Gr) _ _ _ _ Gr (ceenv_refl _) (seq_refl _) D0) _ _ _ _) H).
  Qed.
End Family.

(** * Examples *)

(** The relations of [bool]'s derivation are the total ones at its closure. *)
Example glu_total_bool (rho : cenv) (Gr : cereg rho) delta :
  glu_ 0 (fun _ _ _ _ _ _ => False) TBool rho delta
    (gtot 0 (fun _ _ _ _ _ _ => False) TBool rho delta)
    (etot 0 (fun _ _ _ _ _ _ => False) TBool rho delta).
Proof.
  exact (glu_total 0 _ (fun j Hj => match Nat.nlt_0_r j Hj with end) _ _ _ _ _
    (glu_bool _ _ _ _ _ _ (gty_same_refl _) (gtm_same_refl _)) Gr).
Qed.
