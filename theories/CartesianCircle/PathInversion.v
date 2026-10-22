(** Inversion of the judgmental equality of path types of C3 under any
    cofibrations: two path types equal under [φ], each well formed
    there, have lines equal under [φ] weakened by the path's dimension,
    and equal endpoints. Injectivity.v gives the same only under
    cofibrations with the disjunction property, since under arbitrary
    ones a case split can make a Glue type equal to a path type on one
    side; here the equality is read at each stage that satisfies [φ],
    where no hypotheses are left, and the instances are joined again
    over the faces of [φ] (Restriction.v).

    Source: Written here, following C2's PathInversion.v (CartesianGlue),
    and through it Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23), through
    Restriction.v, at each instance by Injectivity.v's [path_eq_inv].

    System: CartesianCircle. Layer: syntactic metatheory.
    Dependencies: CartesianCircle.Restriction, CartesianCircle.Injectivity,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export Restriction.
From Loquat.CartesianCircle Require Import Injectivity.
Import ListNotations.

(** Two path types equal under any hypotheses, each well formed, have
    equal lines and endpoints. *)
Theorem path_eq_inv_any phi Gamma A a0 a1 B b0 b1 :
  wf_ty phi Gamma (TPath A a0 a1) -> wf_ty phi Gamma (TPath B b0 b1) ->
  ty_eq phi Gamma (TPath A a0 a1) (TPath B b0 b1) -> path_eq phi Gamma A a0 a1 B b0 b1.
Proof.
  intros HP HQ E.
  destruct (wf_path_inv _ _ _ _ _ HP) as (HA & Ha0 & Ha1).
  destruct (wf_path_inv _ _ _ _ _ HQ) as (HB & Hb0 & Hb1).
  (* At a stage, the inversion without hypotheses. *)
  assert (Hat : forall theta, Instances.sat theta phi ->
    path_eq [] (dctx theta Gamma) (ty_dsubst (dup theta) A) (tm_dsubst theta a0)
      (tm_dsubst theta a1) (ty_dsubst (dup theta) B) (tm_dsubst theta b0) (tm_dsubst theta b1))
    by (intros theta Hs; exact (path_eq_inv _ _ _ _ _ _ _ (ty_eq_inst _ _ _ _ _ E Hs))).
  assert (EL : ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A B).
  { apply ty_eq_of_instances; [exact HA | exact HB |].
    intros theta Hs; set (theta' := fun n => theta (S n)).
    assert (Hs' : Instances.sat theta' phi).
    { intros c Hc; specialize (Hs (cshift c) (in_map _ _ _ Hc)).
      unfold cshift in Hs; rewrite csubst_comp in Hs; exact Hs. }
    destruct (Hat theta' Hs') as (EA & _ & _).
    pose proof (ty_eq_dsubst1 [] _ _ _ (theta 0) EA) as E0.
    rewrite !ty_dsubst1_dup in E0.
    assert (Hth : forall C, ty_dsubst (dscons (theta 0) theta') C = ty_dsubst theta C)
      by (intros C; apply ty_dsubst_ext; intros [|n]; reflexivity).
    rewrite !Hth in E0.
    replace (dctx theta (dshift_ctx Gamma)) with (dctx theta' Gamma); [exact E0 |].
    rewrite <- dctx_dshift, dctx_comp; reflexivity. }
  (* The instance of an endpoint's type at a stage. *)
  assert (Hend : forall theta r, ty_dsubst theta (ty_dsubst1 r A)
                                 = ty_dsubst1 (dsubst theta r) (ty_dsubst (dup theta) A)).
  { intros theta r; rewrite ty_dsubst1_dup; unfold ty_dsubst1; rewrite ty_dsubst_comp.
    apply ty_dsubst_ext; intros [|n]; reflexivity. }
  pose proof (ty_eq_dsubst1 _ _ _ _ d0 EL) as E0.
  pose proof (ty_eq_dsubst1 _ _ _ _ d1 EL) as E1.
  split; [exact EL | split].
  - apply tm_eq_of_instances;
      [exact (wf_ty_dsubst1 _ _ _ d0 HA) | exact Ha0 | exact (T_conv _ _ _ _ _ Hb0 (TE_sym _ _ _ _ E0)) |].
    intros theta Hs; rewrite Hend; exact (proj1 (proj2 (Hat theta Hs))).
  - apply tm_eq_of_instances;
      [exact (wf_ty_dsubst1 _ _ _ d1 HA) | exact Ha1 | exact (T_conv _ _ _ _ _ Hb1 (TE_sym _ _ _ _ E1)) |].
    intros theta Hs; rewrite Hend; exact (proj2 (proj2 (Hat theta Hs))).
Qed.
