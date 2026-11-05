(** The line of [is_equiv] types along which [coe_is_equiv] (ComU.v)
    coerces, in C4's completeness model (C4's Norm, part
    (n3d8h2c2c3b1), docs/plans/c4-norm.md): its codes, the tube of a
    composition in a universe at the source [r'] weakened by the line's
    dimension, [tm_dshift (tm_dsubst1 r' t)], and the tube [t] itself,
    are related at [TU j] at every later stage and point of the line
    where the composition's cofibration [α] holds, as NbeKanIsEquiv.v's
    [ckan_at_is_equiv] asks of them. The relation at a universe does
    not depend on the closure (NbeKanU.v's [cper_univ_move]), and the
    first code evaluates, up to similarity, to the tube at [r']
    ([cper_univ_line_src]), as the part of [com_u] does
    ([cper_univ_dsubst1]). The line is then Kan given functions between
    the codes' decodings related along it ([ckan_at_line_is_equiv]),
    which [coe_fun] is to be.

    Source: Written here, following NbeKanU.v's [cper_univ_dsubst1].
    C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanIsEquiv,
    CartesianUniverses.NbeKanU, CartesianUniverses.EvalSimilar,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeRegular,
    CartesianUniverses.SyntaxLaws, CartesianUniverses.IdentityEquiv,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianUniverses Require Export NbeKanIsEquiv.
From Loquat.CartesianUniverses Require Import NbeKanU EvalSimilar NbeSubstWk NbeRegular SyntaxLaws
  IdentityEquiv.
Import ListNotations.

(** * The codes of the line *)

(** The tube at [r'], weakened by the line's dimension, is at every
    point of the line the tube at [r']. *)
Lemma cper_univ_line_src j t r' rho delta sigma x rho0 d0 c : cereg rho ->
  cper (TU j) rho0 d0 c (ctube t rho delta sigma (dsubst (dcomp sigma delta) r')) ->
  cper (TU j) rho0 d0 c (ceval (tm_dshift (tm_dsubst1 r' t)) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))).
Proof.
  intros G H; pose proof (cereg_shift sigma _ G) as Gs.
  apply (cper_univ_move _ (cenv_shift sigma rho) (dscons x (dcomp sigma delta))).
  apply (cper_univ_move _ _ _ (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) in H.
  unfold tm_dshift, tm_dsubst1; rewrite tm_dsubst_comp.
  refine (cper_r_sim _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (fun m => eval_dsubst_sim m t _ _ _) _).
  refine (cper_r_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) _) H).
  intros [| n]; [destruct r'; reflexivity | reflexivity].
Qed.

Section Line.

Variables (j : nat) (r' r1' : dim) (a : cof) (t t' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').
Hypothesis Er' : dsubst delta r' = dsubst delta r1'.
Hypothesis Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
  cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ctube t rho delta sigma x) (ctube t' rho' delta sigma x).

(** Where [α] holds, the line's source codes are related at every
    later stage and point of the line; its target codes are the tubes,
    related by [Ht]. *)
Lemma cper_line_src sigma x : Semantics.sat (dcomp sigma delta) a ->
  cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ceval (tm_dshift (tm_dsubst1 r' t)) (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
    (ceval (tm_dshift (tm_dsubst1 r1' t')) (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).
Proof.
  intros Hs; pose proof (cereg_shift sigma _ G) as Gs.
  pose proof (Ht sigma (dsubst (dcomp sigma delta) r') Hs) as H.
  apply (cper_univ_line_src _ _ _ _ _ _ _ _ _ _ G').
  rewrite dsubst_dcomp, <- Er', <- dsubst_dcomp.
  apply cper_sym; [exact Gs |].
  apply (cper_univ_line_src _ _ _ _ _ _ _ _ _ _ G).
  apply cper_sym; [exact Gs | exact (cper_univ_move _ _ _ _ _ _ _ H)].
Qed.

(** Where [α] holds, the line of [is_equiv] types over the codes is
    Kan, given functions [F], [F'] between the codes' decodings related
    along the line. *)
Theorem ckan_at_line_is_equiv l F F' : Semantics.sat delta a ->
  (forall sigma x, cper (TPi (TEl (tm_dshift (tm_dsubst1 r' t))) (ty_ren S (TEl t)))
     (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     (ceval F (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
     (ceval F' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))) ->
  ckan_at l (is_equiv (TEl (tm_dshift (tm_dsubst1 r' t))) (TEl t) F)
    (is_equiv (TEl (tm_dshift (tm_dsubst1 r1' t'))) (TEl t') F') rho rho' delta.
Proof.
  intros Ha HF; apply (ckan_at_is_equiv j); [exact G | exact G' | | exact (fun sigma x => Ht sigma x (sat_later sigma _ _ Ha)) | exact HF].
  intros sigma x; exact (cper_line_src sigma x (sat_later sigma _ _ Ha)).
Qed.

End Line.
