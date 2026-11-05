(** The Kan predicate of C4's completeness model at a path type whose line
    is the decoding of a code related at [TU j], against every right side
    (C4's Norm, part (n3d8h3d1), docs/plans/c4-norm.md). The right side is
    Kan as its head along the line (NbeKanGlueOn.v's [ckan_at_head_r]). At
    a path type it is NbeKanPath.v's [ckan_at_path], whose line is a
    decoding, Kan against every right side by NbeKanLineEl.v's
    [ckan_at_el]; the endpoints ask nothing. At a decoding it is
    NbeKanElNe.v's [ckan_at_el_any] with the sides swapped, each code read,
    at its head, being a path type ([teq_path_chead]). Another head
    relates to no path type ([ckan_at_path_off_l]).

    Source: Written here, after NbeKanPiAny.v's [ckan_at_pi_any]; C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanPiAny, CartesianUniverses.NbeKanPath,
    CartesianUniverses.NbeReach, CartesianUniverses.NbeKanGlueOn,
    CartesianUniverses.NbeKanElNe, CartesianUniverses.NbeKanLineEl,
    CartesianUniverses.NbeKanLeftSubst, CartesianUniverses.NbeCanon,
    CartesianUniverses.NbeElPrem, CartesianUniverses.NbeKanSelf,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeKanFill,
    CartesianUniverses.SyntaxLaws,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions Stages.
From Loquat.CartesianUniverses Require Export NbeKanPiAny.
From Loquat.CartesianUniverses Require Import NbeKanPath NbeReach NbeKanGlueOn NbeKanElNe NbeKanLineEl NbeKanLeftSubst
  NbeCanon NbeElPrem NbeKanSelf NbeSubstWk NbeKanFill SyntaxLaws.
Import ListNotations.

(** * Two path types *)

Lemma seq_swap_point x y s D : seq (dcomp (dscons x (dcomp s (dscons y D))) dswap) (dscons (dsubst s y) (dscons x (dcomp s D))).
Proof. intros [| [| n]]; reflexivity. Qed.

Section PathPath.

Variables (l j : nat) (u a0 a1 : tm) (rho : cenv) (delta : stage).
Hypotheses (G : cereg rho)
  (UA : forall E1 D1 x r, kreach rho rho delta E1 E1 D1 ->
     exists c, cper (TU j) rho delta (ceval u E1 (dscons r (dscons x D1))) c).

Theorem ckan_at_path_path A1 b0 b1 rho' : cereg rho' ->
  ckan_at l (TPath (TEl u) a0 a1) (TPath A1 b0 b1) rho rho' delta.
Proof.
  intros G'; apply ckan_at_path; [exact G | exact G' |]; intros sigma y; cbn [ty_dsubst].
  apply (ckan_at_el l j); [apply cereg_shift, G | apply cereg_shift, G' |]; intros s x.
  pose proof (cereg_shift s _ (cereg_shift sigma _ G)) as GS.
  destruct (UA _ _ x (dsubst s y) (kreach_shift _ _ _ s _ _ _ (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _))))
    as (c & Hc).
  exists c; apply (cper_univ_move j rho delta).
  refine (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ GS) (csim_dsubst_at _ _ _ _) _).
  refine (cper_l_eq _ _ _ _ _ _ G (creg_eval _ _ _ GS) _ Hc).
  exact (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (seq_swap_point _ _ _ _))).
Qed.

End PathPath.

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

Variables (l j : nat) (u a0 a1 : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (UA : forall E1 D1 x r, kreach rho rho delta E1 E1 D1 ->
     exists c, cper (TU j) rho delta (ceval u E1 (dscons r (dscons x D1))) c).

Lemma ckan_at_path_el_r c : ckan_at l (TPath (TEl u) a0 a1) (TEl c) rho rho' delta.
Proof.
  apply (ckan_at_sym _ _ _ _ _ _ G' G), (ckan_at_el_any _ _ _ _ _ _ G' G).
  intros r r1 r2 r3 c1 c2 t t' b b' P sigma A1 d1 Hc.
  set (D := dcomp sigma delta) in *.
  pose proof (cereg_shift sigma _ G) as Gs.
  pose proof (cereg_shift sigma _ G') as Gs'.
  pose proof (cereg_shift dshift _ Gs') as Gg'.
  assert (GE : cereg (el_env c t b (cenv_shift sigma rho') D A1 d1)).
  { apply cereg_abs_env; [apply creg_eval, Gs' | apply creg_cvtube, creg_eval, Gg' |].
    apply cereg_code, creg_eval, Gg'. }
  destruct (ckan_prem_el_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hc) as (Hh & R & D2).
  destruct (teq_path_chead _ _ _ _ _ _ _ _ _ _ _ Hh D2) as (A2 & x0 & x1 & ->).
  apply (ckan_at_sym _ _ _ _ _ _ Gs GE); cbn [ty_dsubst ty_abs].
  apply (ckan_at_path_path l j _ _ _ _ _ Gs); [| exact GE].
  intros E1 D1 x y K; destruct (reach_later rho delta _ _ _ K) as (D3 & K3 & Q).
  destruct (UA _ _ x y K3) as (c0 & H0); exists c0; apply (cper_univ_move j rho delta).
  destruct (kreach_reg _ _ _ _ _ _ Gs Gs K) as (G1 & _).
  refine (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ G1) (csim_dsubst_at _ _ _ _) _).
  refine (cper_l_eq _ _ _ _ _ _ G (creg_eval _ _ _ G1) _ H0).
  refine (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (seq_point_dup_comp _ _ _ _ _))).
  exact (seq_sym _ _ (seq_point_dup_comp _ _ _ _ Q)).
Qed.

Theorem ckan_at_path_any A' : ckan_at l (TPath (TEl u) a0 a1) A' rho rho' delta.
Proof.
  apply (ckan_at_head_r _ _ _ _ _ _ G G').
  destruct (ty_head_line A' delta) eqn:Eh;
    try (apply ckan_at_path_off_l; exact I).
  - exact (ckan_at_path_path l j _ _ _ _ _ G UA _ _ _ _ G').
  - apply ckan_at_path_off_l; exact (ty_head_line_off _ _ _ _ _ _ Eh).
  - apply ckan_at_path_el_r.
Qed.

End PathAny.

(** * Examples *)

(** A path type at a decoding is Kan against [bool], to which it is not
    related. *)
Example ckan_at_path_bool_off l u a0 a1 rho rho' delta : ckan_at l (TPath (TEl u) a0 a1) TBool rho rho' delta.
Proof. apply ckan_at_path_off_l; exact I. Qed.
