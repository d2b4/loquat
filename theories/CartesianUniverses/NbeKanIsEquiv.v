(** The Kan predicate of C4's completeness model ([ckan_at], NbeKan.v)
    at the type of proofs that a function between two decodings is an
    equivalence (C4's Norm, part (n3d8h2c2c3a), docs/plans/c4-norm.md).
    In the context of two codes of [TU j] and a function between their
    decodings ([cequiv_ctx]), [is_equiv] over the three variables is
    valid at every substitution of dimensions (NbeKanValidEquiv.v's
    [ckv_is_equiv]) and has no universe in it, so it is Kan along every
    line with no hypothesis on [com_u]'s codes (NbeKanLineAll.v's
    [ckan_line_ckv_free]). Instantiating the variables gives the
    predicate at [is_equiv (TEl X) (TEl Y) F] for codes and functions
    related along the line at the variables' types
    ([ckan_at_is_equiv]), as the line of [is_equiv] types that
    [coe_is_equiv] (ComU.v) coerces along needs.

    Source: Written here, following NbeSemIdEquiv.v's [csem_univ_inst],
    which instantiates a semantic judgment in the context of one code,
    for the paper's [isEquiv] and [e] (Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science
    31, 2021, published version, §2.7, p. 443, and §2.12, p. 450),
    read in the completeness model of NbeSemJudg.v. C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanValidEquiv,
    CartesianUniverses.NbeKanLineAll, CartesianUniverses.NbeSemIdFiber,
    CartesianUniverses.NbeSemEl, CartesianUniverses.IdentityEquiv,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeKanValidEquiv NbeKanLineAll.
From Loquat.CartesianUniverses Require Import NbeSemIdFiber NbeSemEl IdentityEquiv.
Import ListNotations.

(** * Over variables *)

(** [cequiv_ctx j]: two codes of [TU j] and a function from the first's
    decoding to the second's. *)
Definition cequiv_ctx (j : nat) : list ty := [TPi (TEl (var 1)) (TEl (var 1)); TU j; TU j].

Lemma cuniv_codes j : cuniv_tm [] [TU j; TU j] (var 1) /\ cuniv_tm [] [TU j; TU j] (var 0).
Proof.
  assert (C1 : csem_ctx [] [TU j]) by exact (csem_ctx_cons _ _ _ (csem_ctx_nil _) (csem_univ _ _ _ (csem_ctx_nil _))).
  assert (C2 : csem_ctx [] [TU j; TU j]) by exact (csem_ctx_cons _ _ _ C1 (csem_univ _ _ _ C1)).
  split; exists j; intros zeta; apply csem_var; try exact C2;
    [exact (in_there _ _ _ _ (in_here _ _)) | exact (in_here _ _)].
Qed.

Lemma ckv_is_equiv_var j :
  ckv [] (cequiv_ctx j) (is_equiv (TEl (var 2)) (TEl (var 1)) (var 0)) (is_equiv (TEl (var 2)) (TEl (var 1)) (var 0)).
Proof.
  destruct (cuniv_codes j) as (H1 & H0).
  assert (W : csv [] [TU j; TU j] (TPi (TEl (var 1)) (TEl (var 1))) (TPi (TEl (var 1)) (TEl (var 1))))
    by exact (csv_pi _ _ _ _ _ _ (cuniv_csv _ _ _ H1) (csv_wk _ _ _ _ _ (cuniv_csv _ _ _ H1) (cuniv_csv _ _ _ H0))).
  pose proof (cuniv_wk _ _ _ _ W H1) as H2; pose proof (cuniv_wk _ _ _ _ W H0) as H1'.
  apply ckv_is_equiv; [exact H2 | exact H1' | exact (cuniv_csv _ _ _ H2) | exact (cuniv_csv _ _ _ H1') |].
  intros zeta; apply csem_var; [exact (cuniv_ctx _ _ _ H2) | apply in_here].
Qed.

(** [is_equiv] over the variables is Kan along every line. *)
Theorem ckan_line_is_equiv_var j l :
  ckan_line [] (cequiv_ctx j) l (is_equiv (TEl (var 2)) (TEl (var 1)) (var 0))
    (is_equiv (TEl (var 2)) (TEl (var 1)) (var 0)).
Proof. apply ckan_line_ckv_free; [reflexivity | apply ckv_is_equiv_var]. Qed.

(** * Instances *)

(** [is_equiv (TEl X) (TEl Y) F] is Kan at a line along which [X] and
    [Y] are related at [TU j] and [F] at the functions between their
    decodings, at every later stage. *)
Theorem ckan_at_is_equiv j l X X' Y Y' F F' rho rho' delta : cereg rho -> cereg rho' ->
  (forall sigma x, cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     (ceval X (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
     (ceval X' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))) ->
  (forall sigma x, cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     (ceval Y (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
     (ceval Y' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))) ->
  (forall sigma x, cper (TPi (TEl X) (ty_ren S (TEl Y))) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     (ceval F (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
     (ceval F' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))) ->
  ckan_at l (is_equiv (TEl X) (TEl Y) F) (is_equiv (TEl X') (TEl Y') F') rho rho' delta.
Proof.
  intros G G' HX HY HF.
  pose proof (ckan_line_is_equiv_var j l delta (scons F (scons Y (scons X var))) rho
    (scons F' (scons Y' (scons X' var))) rho' G G') as K.
  rewrite !ty_subst_is_equiv in K; apply K; [intros sigma x a [] |].
  intros sigma x; split; [split; [split; [exact I | exact (HX sigma x)] | exact (HY sigma x)] | exact (HF sigma x)].
Qed.
