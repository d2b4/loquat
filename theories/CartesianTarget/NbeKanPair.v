(** Pairs of types in C5's completeness model that the motive of a type
    equality relates ([ckp]): equal at every substitution of dimensions
    ([csv]), Kan as a relation there at every level ([ckanv],
    NbeKanLineEq.v), the left side valid ([ckv]). A pair valid in
    [ckv] is one ([ckp_ckv]), and so is a pair that [cv_tyeq] relates,
    though [ckv] of a pair is not closed under [TE_split]. The laws are
    those of [ckv] that the congruences of [idJ] read of a pair: its
    equality, its Kan predicate along a line, its left side, and the
    pair under a shift or a substitution of dimensions, under weaker
    hypotheses and under weakening, the last through the Kan predicate
    under a semantic substitution of terms ([ckan_line_subst]). A part
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's [ckv] laws (NbeKanValid.v,
    NbeKanValidDsubst.v, NbeValidSubst.v's [ckv_subst],
    NbeSemGuardDc.v's [ckv_wk]) and C5's [ckanv] laws
    (NbeKanLineCong.v).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeKanLineCong.
From Loquat.CartesianTarget Require Import NbeValidSubst NbeSemEquiv ContextLaws.
Import ListNotations.

(** * The predicate *)

Definition ckp (phi : list cof) (Gamma : list ty) (A A' : ty) : Prop :=
  csv phi Gamma A A' /\ ckanv phi Gamma A A' /\ ckv phi Gamma A A.

Lemma ckp_ckv phi Gamma A A' :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv phi Gamma A A' -> ckp phi Gamma A A'.
Proof.
  intros HU K; exact (Logic.conj (ckv_csv _ _ _ _ K) (Logic.conj (ckanv_ckv _ _ _ _ HU K) (ckv_l _ _ _ _ K))).
Qed.

Lemma ckp_csv phi Gamma A A' : ckp phi Gamma A A' -> csv phi Gamma A A'.
Proof. intros K; exact (proj1 K). Qed.

Lemma ckp_l phi Gamma A A' : ckp phi Gamma A A' -> ckv phi Gamma A A.
Proof. intros K; exact (proj2 (proj2 K)). Qed.

Lemma ckp_eq phi Gamma A A' : ckp phi Gamma A A' -> csem_ty_eq phi Gamma A A'.
Proof. intros K; exact (csv_id _ _ _ _ (proj1 K)). Qed.

(** The Kan predicate of the pair along a line, at a level. *)
Lemma ckan_line_ckp phi Gamma l A A' : ckp phi Gamma A A' -> ckan_line phi Gamma l A A'.
Proof.
  intros (_ & K & _); pose proof (K dvar l) as H.
  rewrite (map_ext _ (fun z => z) csubst_id), map_id, (map_ext _ (fun z => z) ty_dsubst_id), map_id,
    !ty_dsubst_id in H; exact H.
Qed.

(** * Substitutions of dimensions and weaker hypotheses *)

Lemma ckp_dsubst zeta phi Gamma A A' : ckp phi Gamma A A' ->
  ckp (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A) (ty_dsubst zeta A').
Proof.
  intros (H & K & L); exact (Logic.conj (csv_dsubst _ _ _ _ _ H)
    (Logic.conj (ckanv_dsubst _ _ _ _ _ K) (ckv_dsubst _ zeta _ _ _ L))).
Qed.

Lemma ckp_dshift phi Gamma A A' : ckp phi Gamma A A' ->
  ckp (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A) (ty_dshift A').
Proof.
  intros (H & K & L); exact (Logic.conj (csv_dsubst dshift _ _ _ _ H)
    (Logic.conj (ckanv_dshift _ _ _ _ K) (ckv_dshift _ _ _ _ L))).
Qed.

Lemma ckp_le psi phi Gamma A A' : CartesianInterval_Conj.Stability.cof_le psi phi ->
  ckp phi Gamma A A' -> ckp psi Gamma A A'.
Proof.
  intros Hle (H & K & L); exact (Logic.conj (csv_le _ _ _ _ _ Hle H)
    (Logic.conj (ckanv_le _ _ _ _ _ Hle K) (ckv_le _ _ _ _ _ Hle L))).
Qed.

(** * Substitutions of terms *)

(** The Kan predicate along a line under a semantic substitution. *)
Lemma ckan_line_subst phi Gamma sigma Delta l A A' : csem_subst phi Gamma sigma Delta ->
  ckan_line phi Delta l A A' -> ckan_line phi Gamma l (ty_subst sigma A) (ty_subst sigma A').
Proof.
  intros (_ & S) K delta tau rho tau' rho' G G' Hs E.
  rewrite !ty_subst_comp; apply (K _ _ _ _ _ G G' Hs); intros s x.
  exact (S _ _ _ _ _ (Hs s x) (cereg_shift _ _ G) (cereg_shift _ _ G') (E s x)).
Qed.

Lemma ckanv_subst phi Gamma sigma Delta A A' : csem_subst_dc phi Gamma sigma Delta ->
  ckanv phi Delta A A' -> ckanv phi Gamma (ty_subst sigma A) (ty_subst sigma A').
Proof.
  intros S K zeta l; rewrite !ty_dsubst_subst; exact (ckan_line_subst _ _ _ _ _ _ _ (S zeta) (K zeta l)).
Qed.

Lemma ckp_subst phi Gamma sigma Delta A A' : csem_subst_dc phi Gamma sigma Delta ->
  ckp phi Delta A A' -> ckp phi Gamma (ty_subst sigma A) (ty_subst sigma A').
Proof.
  intros S (H & K & L); exact (Logic.conj (csem_ty_subst_dc _ _ _ _ _ _ S H)
    (Logic.conj (ckanv_subst _ _ _ _ _ _ S K) (ckv_subst _ _ _ _ _ _ S L))).
Qed.

(** * Examples *)

(** [bool] with itself is such a pair at the empty context. *)
Example ckp_bool : ckp [] [] TBool TBool.
Proof.
  assert (H : csv [] [] TBool TBool) by (intros zeta; apply csem_bool, csem_ctx_nil).
  exact (Logic.conj H (Logic.conj (ckanv_bool _ _) (Logic.conj H I))).
Qed.
