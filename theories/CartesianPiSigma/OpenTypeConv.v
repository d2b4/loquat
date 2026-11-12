(** Closure of C1c's computability of types for open terms under
    judgmental equality: a type equal to a computable type is
    computable. By induction on the sum of the sizes of the two types,
    through the inversion of type equality (Injectivity.v), as
    [ocomp_conv] for terms (OpenConversion.v); the well-formedness of
    the new type, and of its family or line, comes from the
    presupposition of the equality (Presupposition.v).

    Source: Written here, beside Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Lemma 3.8 (1)(a) (p. 10), which carries
    the computability of terms along a forced equality of types; here
    the computability of the type itself is carried along a judgmental
    equality. The paper has no counterpart: its forced equality of
    types presupposes both types computable (p. 7), and C1c's predicates
    for types are unary, with judgmental equality standing for forced
    equality.

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Semantics.
From Loquat.CartesianPiSigma Require Export OpenConversion Presupposition.
From Loquat.CartesianPiSigma Require Import Injectivity Functionality.
Import ListNotations.

(** * The family of a Π or a Σ type *)

(** Two families equal at every stage, the second well-formed: if the
    first is computable, so is the second, given conversion at smaller
    sizes. *)
Lemma ocompfam_conv n Gamma A1 A2 B1 B2 :
  (forall Gamma A B, ty_size A + ty_size B < n -> ty_eq [] Gamma A B ->
     ocompty Gamma A -> ocompty Gamma B) ->
  ty_size A1 + ty_size B1 < n -> ty_size A2 + ty_size B2 < n ->
  (forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
     fam_eq [] Delta (ty_ren xi (ty_dsubst rho A1)) (ty_ren (up_ren xi) (ty_dsubst rho A2))
       (ty_ren xi (ty_dsubst rho B1)) (ty_ren (up_ren xi) (ty_dsubst rho B2)) /\
     wf_ty [] (ty_ren xi (ty_dsubst rho B1) :: Delta) (ty_ren (up_ren xi) (ty_dsubst rho B2))) ->
  ocompfam Gamma A1 A2 -> ocompfam Gamma B1 B2.
Proof.
  intros IH H1 H2 Hst HA rho xi Delta Hxi HD.
  destruct (Hst _ _ _ Hxi HD) as ((E1 & E2) & HB2).
  destruct (HA _ _ _ Hxi HD) as (F1 & F2 & _).
  split; [| split].
  - refine (IH _ _ _ _ E1 F1); rewrite ?ty_size_ren, ?ty_size_dsubst; lia.
  - intros a Ha; pose proof (ocomp_conv _ _ _ _ HD (TE_sym _ _ _ _ E1) Ha) as Ha'.
    refine (IH _ _ _ _ (E2 a HD (ocomp_typed _ _ _ Ha')) (F2 a Ha'));
      rewrite ?ty_size_subst1, ?ty_size_ren, ?ty_size_dsubst; lia.
  - intros a a' Ha _ Haa'; exact (ty_eq_subst1_arg _ _ _ _ _ _ HD HB2 (ocomp_typed _ _ _ Ha) Haa').
Qed.

(** * Conversion *)

Lemma ocompty_conv_n n Gamma A B :
  ty_size A + ty_size B < n -> ty_eq [] Gamma A B -> ocompty Gamma A -> ocompty Gamma B.
Proof.
  revert Gamma A B; induction n as [|n IH]; intros Gamma A B Hn HAB HA; [lia |].
  pose proof (proj1 (ocompty_wf _ _ HA)) as HG; pose proof (proj2 (ty_eq_wf_ty _ _ _ _ HAB)) as HB.
  (* The equality at a stage of the family. *)
  assert (Hst : forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
            ty_eq [] Delta (ty_ren xi (ty_dsubst rho A)) (ty_ren xi (ty_dsubst rho B)))
    by (intros rho xi Delta Hxi HD; exact (ty_eq_ren _ _ _ _ _ _ Hxi HD (ty_eq_dsubst rho _ _ _ HAB))).
  destruct (ty_eq_inv _ _ _ _ HAB) as [Hc | Hh]; [exfalso; exact (consistent Hc) |].
  destruct A as [| A1 A2 | A1 A2 | A a0 a1], B as [| B1 B2 | B1 B2 | B b0 b1];
    try (exfalso; exact Hh); cbn [ty_size] in Hn.
  - exact HA.
  - rewrite ocompty_pi in *; destruct HA as (_ & _ & H).
    split; [exact HG | split; [exact HB |]].
    refine (ocompfam_conv n _ _ _ _ _ IH _ _ _ H); [lia | lia |].
    intros rho xi Delta Hxi HD; pose proof (Hst _ _ _ Hxi HD) as E.
    split; [exact (pi_eq_inv _ _ _ _ _ _ consistent E) |].
    exact (proj2 (wf_pi_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E)))).
  - rewrite ocompty_sigma in *; destruct HA as (_ & _ & H).
    split; [exact HG | split; [exact HB |]].
    refine (ocompfam_conv n _ _ _ _ _ IH _ _ _ H); [lia | lia |].
    intros rho xi Delta Hxi HD; pose proof (Hst _ _ _ Hxi HD) as E.
    split; [exact (sigma_eq_inv _ _ _ _ _ _ consistent E) |].
    exact (proj2 (wf_sigma_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E)))).
  - rewrite ocompty_path in *; destruct HA as (_ & _ & HL & H0 & H1).
    destruct Hh as (EL & E0 & E1).
    destruct (wf_path_inv _ _ _ _ _ HB) as (_ & Hb0 & Hb1).
    (* The line, at every stage. *)
    assert (HL' : forall rho r, ocompty (dctx rho Gamma) (ty_dsubst (dscons r rho) B)).
    { intros rho r; refine (IH _ _ _ _ _ (HL rho r)); [rewrite !ty_size_dsubst; lia |].
      rewrite <- (dctx_dscons_dshift r rho Gamma); exact (ty_eq_dsubst _ _ _ _ EL). }
    (* An endpoint: converted along the line, then along its equality. *)
    assert (He : forall e c c', ocomp Gamma (ty_dsubst1 e A) c ->
                 tm_eq [] Gamma c c' (ty_dsubst1 e A) -> has_ty [] Gamma c' (ty_dsubst1 e B) ->
                 ocomp Gamma (ty_dsubst1 e B) c').
    { intros e c c' Hc Hcc' Hc'; pose proof (ty_eq_dsubst1 _ _ _ _ e EL) as Ee.
      pose proof (HL' dvar e) as HBe; rewrite dctx_id in HBe.
      apply ocomp_tm_eq with c; [exact HBe | exact (ocomp_conv _ _ _ _ HG Ee Hc) | | exact Hc'].
      exact (E_conv _ _ _ _ _ _ Hcc' Ee). }
    split; [exact HG | split; [exact HB | split; [exact HL' | split]]].
    + exact (He d0 a0 b0 H0 E0 Hb0).
    + exact (He d1 a1 b1 H1 E1 Hb1).
Qed.

Theorem ocompty_conv Gamma A B :
  ty_eq [] Gamma A B -> ocompty Gamma A -> ocompty Gamma B.
Proof. apply ocompty_conv_n with (n := S (ty_size A + ty_size B)); lia. Qed.

(** * Examples *)

(** A Π type equal to [bool → bool] by a trivial equality is
    computable. *)
Example ocompty_pi_refl :
  ocompty [] (TPi TBool TBool) -> ocompty [] (TPi TBool TBool).
Proof.
  intros H; apply (ocompty_conv _ _ _ (TE_refl _ _ _ (proj2 (ocompty_wf _ _ H))) H).
Qed.
