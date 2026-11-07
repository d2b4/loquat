(** The Kan predicate of C4's completeness model at a path type, against every
    right side, given it at the line ([cpath_parts]) at the closure and at each
    instance at the identity stage ([ckan_at_path_parts_any]; C4's Norm, part
    (n4e8), docs/plans/c4-norm.md). The right side is Kan as its head along the
    line (NbeKanGlueOn.v's [ckan_at_head_r]). At a path type it is NbeKanPath.v's
    [ckan_at_path]; the endpoints ask nothing. At a decoding it is NbeKanElNe.v's
    [ckan_at_el_any] with the sides swapped, each code read, at its head, being a
    path type ([teq_path_chead]). Another head relates to no path type
    ([ckan_at_path_off_l]).

    Source: Written here, after NbeKanPiAny.v's [ckan_at_pi_parts_any]; C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeKanPiAny.
From Loquat.CartesianUniverses Require Import NbeKanPath NbeKanElNe
  NbeCanon NbeKanSelf NbeRegularRead.
Import ListNotations.

(** * Two path types *)

Lemma seq_swap_point x y s D : seq (dcomp (dscons x (dcomp s (dscons y D))) dswap) (dscons (dsubst s y) (dscons x (dcomp s D))).
Proof. intros [| [| n]]; reflexivity. Qed.

(** * Parts against every right side *)

(** What [ckan_at_path] asks of a line, against every right side. *)
Definition cpath_parts (l : nat) (A : ty) (rho : cenv) (delta : stage) : Prop :=
  forall sigma y A1 E1, cereg E1 ->
  ckan_at l (ty_dsubst dswap A) A1 (cenv_shift sigma rho) E1 (dscons y (dcomp sigma delta)).

(** * Two path types *)

Theorem ckan_at_path_parts l A A1 a0 a1 b0 b1 rho rho' delta : cereg rho -> cereg rho' ->
  cpath_parts l A rho delta -> ckan_at l (TPath A a0 a1) (TPath A1 b0 b1) rho rho' delta.
Proof.
  intros G G' K; apply ckan_at_path; [exact G | exact G' |]; intros sigma y; apply K, cereg_shift, G'.
Qed.

(** * Another head *)

Lemma ckan_at_path_off_l l A' A a0 a1 rho rho' delta :
  match A' with
  | TPath _ _ _ | TEl _ => False
  | TGlue c _ _ _ => decide [] (csubst delta (call c)) = false
  | _ => True
  end ->
  ckan_at l (TPath A a0 a1) A' rho rho' delta.
Proof.
  intros HA0 r r1 r' r1' a a' t t' b b' Er Er' Ea HA; exfalso.
  destruct (HA dshift (dvar 0)) as (R & D).
  destruct A'; try contradiction; try (rewrite decide_call_generic in HA0); inversion D; subst; congruence.
Qed.

(** * Against every right side *)

Section PathAny.

Variables (l : nat) (A : ty) (a0 a1 : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho') (KP : cpath_parts l A rho delta)
  (KI : forall sigma, cpath_parts l (ty_dsubst (dup (dup (dcomp sigma delta))) A) (cenv_shift sigma rho) dvar).

Lemma ckan_at_path_el_r c : ckan_at l (TPath A a0 a1) (TEl c) rho rho' delta.
Proof.
  apply (ckan_at_sym _ _ _ _ _ _ G' G), (ckan_at_el_any _ _ _ _ _ _ G' G).
  intros r r1 r2 r3 c1 c2 t t' b b' P sigma A1 d1 Hc.
  pose proof (cereg_shift sigma _ G) as Gs.
  pose proof (cereg_shift sigma _ G') as Gs'.
  pose proof (cereg_shift dshift _ Gs') as Gg'.
  assert (GE : cereg (el_env c t b (cenv_shift sigma rho') (dcomp sigma delta) A1 d1)).
  { apply cereg_abs_env; [apply creg_eval, Gs' | apply creg_cvtube, creg_eval, Gg' |].
    apply cereg_code, creg_eval, Gg'. }
  destruct (ckan_prem_el_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hc) as (Hh & R & D2).
  destruct (teq_path_chead _ _ _ _ _ _ _ _ _ _ _ Hh D2) as (A2 & x0 & x1 & ->).
  apply (ckan_at_sym _ _ _ _ _ _ Gs GE); cbn [ty_dsubst ty_abs].
  exact (ckan_at_path_parts _ _ _ _ _ _ _ _ _ _ Gs GE (KI sigma)).
Qed.

Theorem ckan_at_path_parts_any A' : ckan_at l (TPath A a0 a1) A' rho rho' delta.
Proof.
  apply (ckan_at_head_r _ _ _ _ _ _ G G').
  destruct (ty_head_line A' delta) eqn:Eh;
    try (apply ckan_at_path_off_l; exact I).
  - exact (ckan_at_path_parts _ _ _ _ _ _ _ _ _ _ G G' KP).
  - apply ckan_at_path_off_l; exact (ty_head_line_off _ _ _ _ _ _ Eh).
  - apply ckan_at_path_el_r.
Qed.

End PathAny.

(** * Examples *)

(** A path type at a decoding is Kan against [bool], to which it is not
    related. *)
Example ckan_at_path_bool_off l u a0 a1 rho rho' delta : ckan_at l (TPath (TEl u) a0 a1) TBool rho rho' delta.
Proof. apply ckan_at_path_off_l; exact I. Qed.
