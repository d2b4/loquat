(** The premises at the layers of a right side related to a decoding of
    a neutral code in C4's completeness model (C4's Norm, part
    (n3d8h1c2b1), docs/plans/c4-norm.md). Where a decoding's code line
    reads a neutral code, a right side related to it at the generic
    point is, through [teq_glue_r], a Glue type whose cofibration holds
    and, through [teq_el_r], a decoding whose code line reads a code
    whose decoding is so related (the decision of 2026-11-05 on the
    design and split of (n3d8h1c2b)). At the first, the premises of
    composition move to the part ([ckan_prem_glue_on_r]); at the second,
    to the abstraction of the code's decoding, at which composition
    composes (Evaluation.v's [vcom_el]), with the left side substituted
    by the stage ([ckan_prem_el_abs_r]), whose code line reads the same
    neutral codes ([ccne_el_dsubst]).

    Source: Written here, after C4's NbeKan.v ([ckan_at_glue_r]) and
    NbeElPrem.v ([ckan_prem_el_abs]), whose premises it states with the
    sides swapped; C3 has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeElPrem, CartesianUniverses.NbeKanSelf,
    CartesianUniverses.NbeKan, CartesianUniverses.NbeKanIcomPrem,
    CartesianUniverses.NbeComEl, CartesianUniverses.NbeSimNe,
    CartesianUniverses.NbeExtReadings, CartesianUniverses.NbeRegular,
    CartesianInterval.Decision, CartesianInterval.StageDecisions,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision StageDecisions Stages.
From Loquat.CartesianUniverses Require Export NbeElPrem NbeKanSelf.
From Loquat.CartesianUniverses Require Import NbeKan NbeKanIcomPrem NbeComEl NbeSimNe NbeExtReadings NbeRegular.
Import ListNotations.

(** * A Glue type whose cofibration holds along the line *)

(** The premises against a Glue type whose cofibration holds along the
    line are those against its part. *)
Lemma ckan_prem_glue_on_r l A c T f B rho rho' delta r r1 r' r1' a a' t t' b b' :
  cereg rho -> cereg rho' -> decide [] (csubst delta (call c)) = true ->
  ckan_prem l A (TGlue c T f B) rho rho' delta r r1 r' r1' a a' t t' b b' ->
  ckan_prem l A T rho rho' delta r r1 r' r1' a a' t t' b b'.
Proof.
  intros G G' Hc (Er & Er' & Ea & HA & Hb & Ht & Htb).
  split; [exact Er | split; [exact Er' | split; [exact Ea | split; [| exact (conj Hb (conj Ht Htb))]]]].
  intros sigma x; exact (cteq_glue_on_r _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (decide_call_at _ _ sigma x Hc) (HA sigma x)).
Qed.

(** * A decoding whose code line reads a code *)

(** The premises against such a decoding give those against the
    abstraction, at the identity stage, with the left side substituted
    by the stage: NbeElPrem.v's [ckan_prem_el_abs] with the sides
    swapped. *)
Lemma ckan_prem_el_abs_r l A c' rho rho' delta r r1 r' r1' a a' t t' b b' A1 delta1 :
  cereg rho -> cereg rho' ->
  ckan_prem l A (TEl c') rho rho' delta r r1 r' r1' a a' t t' b b' ->
  ccode (ceval c' (cenv_shift dshift rho') (dup delta)) dvar A1 delta1 ->
  ckan_prem l (ty_dsubst (dup delta) A) (ty_abs [] 2 (ty_dsubst delta1 A1))
    rho (el_env c' t' b' rho' delta A1 delta1) dvar
    (dsubst delta r) (dsubst delta r1) (dsubst delta r') (dsubst delta r1') (csubst delta a) (csubst delta a')
    (tm_dsubst (dup delta) t) (papp (var 1) (dvar 0)) (tm_dsubst delta b) (var 0).
Proof.
  intros G G' P Hc.
  pose proof (ckan_prem_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) as PS.
  pose proof (ckan_prem_el_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' G PS Hc) as PA.
  exact (ckan_prem_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (el_GEcl _ _ _ _ _ _ _ G') G PA).
Qed.

(** The left side so substituted reads, at its code line, the neutral
    codes of the original's. *)
Lemma ccne_el_dsubst u rho delta e : cereg rho ->
  ccne (ceval (tm_dsubst (dup delta) u) (cenv_shift dshift rho) (dup dvar)) dvar e <->
  ccne (ceval u (cenv_shift dshift rho) (dup delta)) dvar e.
Proof.
  intros G.
  assert (S : seq (dup dvar) dvar) by (intros [| n]; reflexivity).
  assert (Q : comp_eq (ceval (tm_dsubst (dup delta) u) (cenv_shift dshift rho) (dup dvar))
                (ceval (tm_dsubst (dup delta) u) (cenv_shift dshift rho) dvar))
    by (apply comp_eq_eval; [apply ceenv_refl | exact S]).
  rewrite <- (ccne_sim _ _ dvar e (csim_dsubst (dup delta) u (cenv_shift dshift rho))).
  split; [apply ccne_ext, Q | apply ccne_ext, comp_eq_sym, Q].
Qed.
