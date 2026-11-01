(** A code line's derivations moved to the abstraction its composition
    composes at, in C4's completeness model (C4's Norm, part
    (n3d8g6c4b), docs/plans/c4-norm.md): off its cofibration and along
    a direction not trivial, a composition at [TEl c] composes at the
    abstraction of the decoding of the code the line reads at the
    identity stage, under an environment whose slots are the paths of
    the decoding's term parts (Evaluation.v's [vcom_el], NbeComEl.v's
    [rcof_com_el_code]). A derivation at a point of the line moves to
    that abstraction at the point ([teq_el_abs]), through
    NbeElPoints.v's [teq_el_point], a move along [ty_dsubst]
    ([teq_dsubst_l], with its mirror [teq_dsubst_r]) and NbeAbsMove.v's [teq_abs] with NbeAbsSlots.v's
    [cabs_com_el]; so the abstraction is related to the line's
    decoding at each point, and the two relate the same values
    ([cper_el_abs]).

    Source: Written here, following C4's [cteq_ty_dsubst]
    (NbeSemDsubst.v) for the move along [ty_dsubst]; C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeElPoints, CartesianUniverses.NbeComEl,
    CartesianUniverses.NbeAbsSlots, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeSimLevels, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeElPoints.
From Loquat.CartesianUniverses Require Import NbeComEl NbeAbsSlots NbeSemDsubst NbeSimLevels.
Import ListNotations.

(** * Moving along a substitution of dimensions *)

(** A derivation whose left side is read at [δ ∘ ζ] holds of the left
    side substituted by [ζ] and read at [δ]. *)
Lemma teq_dsubst_l l A zeta rho delta Y rhoY deltaY R : cereg rho -> cereg rhoY ->
  teq l A rho (dcomp delta zeta) Y rhoY deltaY R ->
  teq l (ty_dsubst zeta A) rho delta Y rhoY deltaY R.
Proof.
  intros G GY D.
  exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D G GY) true _ _ _ _ _ _ G GY
           (cclo_sim_dsubst_r A zeta rho delta) (dclo_refl _ _ _ _)).
Qed.

(** A derivation whose right side is read at [δ ∘ ζ] holds of the
    right side substituted by [ζ] and read at [δ]. *)
Lemma teq_dsubst_r l Y rhoY deltaY A zeta rho delta R : cereg rhoY -> cereg rho ->
  teq l Y rhoY deltaY A rho (dcomp delta zeta) R ->
  teq l Y rhoY deltaY (ty_dsubst zeta A) rho delta R.
Proof.
  intros GY G D.
  exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D GY G) true _ _ _ _ _ _ GY G
           (dclo_refl _ _ _ _) (cclo_sim_dsubst_r A zeta rho delta)).
Qed.

(** * The line's derivations at the abstraction *)

Section ElAbs.

Variables (c : tm) (E : cenv) (D : stage) (A1 : ty) (delta1 : stage) (b T : comp).
Hypotheses (GE : cereg E) (Rb : creg b) (RT : creg T)
  (Hc : ccode (ceval c E D) dvar A1 delta1).

(** The composition's environment: its base, its tube and the paths of
    the decoding's term parts under the code's environment. *)
Let Ecl := ccons b (ccons T (fun j => cvtube
  (ceval (nth j (ty_parts [] (ty_dsubst delta1 A1)) abort) (ccode_env (ceval c E D) dvar) dvar))).

(** At a point [x, σ] of the line, a derivation at its decoding moves
    to the abstraction under the composition's environment shifted by
    [σ]. *)
Theorem teq_el_abs l Y0 rho0 delta0 R0 sigma x Y rhoY deltaY R : cereg rhoY ->
  teq l (TEl c) E D Y0 rho0 delta0 R0 ->
  teq l (TEl c) (cenv_shift (dscons x sigma) E) (dcomp (dscons x sigma) D) Y rhoY deltaY R ->
  exists R', teq l (ty_abs [] 2 (ty_dsubst delta1 A1)) (cenv_shift sigma Ecl) (dscons x sigma)
               Y rhoY deltaY R'.
Proof.
  intros GY D0 Dt.
  destruct (teq_el_point l c E D A1 delta1 _ _ _ _ (dscons x sigma) _ _ _ _ GE GY Hc D0 Dt)
    as (R' & DA).
  assert (Gk : cereg (ccode_env (ceval c E D) dvar)) by reg.
  assert (Gs : cereg (cenv_shift (dscons x sigma) (ccode_env (ceval c E D) dvar)))
    by (apply cereg_shift, Gk).
  exists R'; apply (teq_abs l (ty_dsubst delta1 A1) (cenv_shift (dscons x sigma) (ccode_env (ceval c E D) dvar))).
  - exact (teq_dsubst_l l A1 delta1 _ (dscons x sigma) Y rhoY deltaY R' Gs GY DA).
  - exact Gs.
  - exact GY.
  - apply cereg_shift; exact (cereg_Ecl _ _ _ _ Gk Rb RT).
  - exact (cabs_com_el _ _ _ _ Gk Rb RT sigma x).
Qed.

(** At a point of the line, the abstraction and the line's decoding
    relate the same values. *)
Corollary cper_el_abs l Y0 rho0 delta0 R0 sigma x Y rhoY deltaY R u v : cereg rhoY ->
  teq l (TEl c) E D Y0 rho0 delta0 R0 ->
  teq l (TEl c) (cenv_shift (dscons x sigma) E) (dcomp (dscons x sigma) D) Y rhoY deltaY R ->
  cper (ty_abs [] 2 (ty_dsubst delta1 A1)) (cenv_shift sigma Ecl) (dscons x sigma) u v <->
  cper (TEl c) (cenv_shift (dscons x sigma) E) (dcomp (dscons x sigma) D) u v.
Proof.
  intros GY D0 Dt.
  destruct (teq_el_abs _ _ _ _ _ _ _ _ _ _ _ GY D0 Dt) as (R' & DX).
  assert (GX : cereg (cenv_shift sigma Ecl))
    by (apply cereg_shift, cereg_Ecl; [reg | exact Rb | exact RT]).
  assert (Gt : cereg (cenv_shift (dscons x sigma) E)) by (apply cereg_shift, GE).
  rewrite (cper_teq l _ _ _ _ _ _ u v GX GY (ex_intro _ R' DX)).
  exact (iff_sym (cper_teq l _ _ _ _ _ _ u v Gt GY (ex_intro _ R Dt))).
Qed.

End ElAbs.
