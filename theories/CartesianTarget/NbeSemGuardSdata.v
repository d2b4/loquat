(** The data of a pair in the guarded judgments of C5's completeness
    model (NbeSemGuard.v): ScontrData.v's data, a path constant where a
    cofibration holds, as guarded judgments at every substitution of
    dimensions ([cgsdata], NbeSemGuardDc.v's [cgv_eq]), at every
    substitution of dimensions and at fewer hypotheses, and the path's
    instances, its ends and its constancy read off it. A part of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's ScontrData.v, restated over
    guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbePathEnds ScontrData.
From Loquat.CartesianTarget Require Export NbeSemGuardDc.
Import ListNotations.

(** * The data *)

(** ScontrData.v's [sdata] at every substitution of dimensions. *)
Definition cgsdata phi Gamma PT cg kg A a0 a1 a p : Prop :=
  cgv_eq phi Gamma PT cg kg a0 a0 A /\ cgv_eq phi Gamma PT cg kg a1 a1 A /\
  cgv_eq phi Gamma PT cg kg p p (TPath (ty_dshift A) a0 a1) /\
  cgv_eq (a :: phi) Gamma PT cg kg p (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1).

Lemma cgsdata_dsubst zeta phi Gamma PT cg kg A a0 a1 a p :
  cgsdata phi Gamma PT cg kg A a0 a1 a p ->
  cgsdata (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta PT) (csubst zeta cg)
    (tm_dsubst zeta kg) (ty_dsubst zeta A) (tm_dsubst zeta a0) (tm_dsubst zeta a1)
    (csubst zeta a) (tm_dsubst zeta p).
Proof.
  intros (H0 & H1 & Hp & E).
  assert (EP : ty_dsubst zeta (TPath (ty_dshift A) a0 a1)
    = TPath (ty_dshift (ty_dsubst zeta A)) (tm_dsubst zeta a0) (tm_dsubst zeta a1))
    by (cbn [ty_dsubst]; now rewrite ty_dsubst_up_shift).
  assert (EL : tm_dsubst zeta (plam (tm_dshift a0)) = plam (tm_dshift (tm_dsubst zeta a0)))
    by (cbn [tm_dsubst]; now rewrite tm_dsubst_up_shift).
  pose proof (cgv_dsubst zeta _ _ _ _ _ _ _ _ Hp) as Hp'.
  pose proof (cgv_dsubst zeta _ _ _ _ _ _ _ _ E) as E'.
  rewrite EP in Hp', E'; rewrite EL in E'.
  exact (Logic.conj (cgv_dsubst zeta _ _ _ _ _ _ _ _ H0)
    (Logic.conj (cgv_dsubst zeta _ _ _ _ _ _ _ _ H1) (Logic.conj Hp' E'))).
Qed.

Lemma cgsdata_shift phi Gamma PT cg kg A a0 a1 a p :
  cgsdata phi Gamma PT cg kg A a0 a1 a p ->
  cgsdata (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg)
    (ty_dshift A) (tm_dshift a0) (tm_dshift a1) (cshift a) (tm_dshift p).
Proof. exact (cgsdata_dsubst dshift phi Gamma PT cg kg A a0 a1 a p). Qed.

Lemma cgsdata_le psi phi Gamma PT cg kg A a0 a1 a p : cof_le psi phi ->
  cgsdata phi Gamma PT cg kg A a0 a1 a p -> cgsdata psi Gamma PT cg kg A a0 a1 a p.
Proof.
  intros Hi (H0 & H1 & Hp & E).
  exact (Logic.conj (cgv_le _ _ _ _ _ _ _ _ _ Hi H0) (Logic.conj (cgv_le _ _ _ _ _ _ _ _ _ Hi H1)
    (Logic.conj (cgv_le _ _ _ _ _ _ _ _ _ Hi Hp) (cgv_le _ _ _ _ _ _ _ _ _ (cof_le_cons _ _ a Hi) E)))).
Qed.

Section Data.

Variables (phi : list cof) (Gamma : list ty) (PT : ty) (cg : cof) (kg : tm)
  (A : ty) (a0 a1 : tm) (a : cof) (p : tm).
Hypothesis D : cgsdata phi Gamma PT cg kg A a0 a1 a p.

Local Notation J psi t u B := (cgsem_tm_eq psi Gamma PT cg kg t u B).

Lemma cgsdata_ty : cgsem_ty_eq phi Gamma PT cg kg A A.
Proof. exact (proj1 (cgv_at _ _ _ _ _ _ _ _ (proj1 D))). Qed.

Lemma cgsdata_papp r : J phi (papp p r) (papp p r) A.
Proof.
  pose proof (cgsem_papp _ _ _ _ _ _ _ _ _ _ r r (cgv_at _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 D))))
    (CartesianInterval_Conj.Entailment.E_refl _ _)) as H.
  now rewrite ty_dsubst1_shift in H.
Qed.

Lemma cgsdata_end1 : J phi (papp p d1) a1 A.
Proof.
  pose proof (cgsem_papp_end true _ _ _ _ _ _ _ _ _ (cgv_at _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 D)))))
    as H.
  cbn [dend tend] in H; now rewrite ty_dsubst1_shift in H.
Qed.

Lemma cgsdata_end0 : J phi (papp p d0) a0 A.
Proof.
  pose proof (cgsem_papp_end false _ _ _ _ _ _ _ _ _ (cgv_at _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 D)))))
    as H.
  cbn [dend tend] in H; now rewrite ty_dsubst1_shift in H.
Qed.

(** Under [α], the path is constant at [a0]. *)
Lemma cgsdata_const r : J (a :: phi) (papp p r) a0 A.
Proof.
  pose proof (cgv_at _ _ _ _ _ _ _ _ (proj2 (proj2 (proj2 D)))) as E.
  pose proof (cgsem_papp _ _ _ _ _ _ _ _ _ _ r r E (CartesianInterval_Conj.Entailment.E_refl _ _)) as E1.
  pose proof (cgsem_path_beta _ _ _ _ _ _ _ _ _ r
    (cgsem_tm_trans _ _ _ _ _ _ _ _ _ (cgsem_tm_sym _ _ _ _ _ _ _ _ E) E)) as E2.
  rewrite ty_dsubst1_shift in E1, E2; rewrite tm_dsubst1_shift in E2.
  exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _ E1 E2).
Qed.

(** Two instances of the path are equal under [α]. *)
Lemma cgsdata_const2 r r' : J (a :: phi) (papp p r) (papp p r') A.
Proof. exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _ (cgsdata_const r) (cgsem_tm_sym _ _ _ _ _ _ _ _ (cgsdata_const r'))). Qed.

End Data.

(** * Examples *)

(** The constant path at [true], guarded by [⊤], with a guarded boolean
    in the context. *)
Example cgsdata_refl_true : cgsdata [] [] TBool ctop ttrue TBool ttrue ttrue ctop (plam ttrue).
Proof.
  assert (H0 : csem_ctx [] []) by apply csem_ctx_nil.
  assert (H1 : csem_ctx [] [TBool]) by exact (csem_ctx_cons _ _ _ H0 (csem_bool _ _ H0)).
  assert (Ht : cgsem_tm_eq [] [] TBool ctop ttrue ttrue ttrue TBool)
    by exact (cgsem_tm_of _ _ _ _ _ _ _ _ (csem_true _ _ H1)).
  split; [| split; [| split]]; intros zeta; [exact Ht | exact Ht | exact cgsem_plam_true |].
  refine (cgsem_tm_le _ _ _ _ _ _ _ _ _ _ cgsem_plam_true); intros z [].
Qed.
