(** The Kan predicate of C4's completeness model along a line that is a
    decoding (C4's Norm, part (n3d8g7c5b3b1), docs/plans/c4-norm.md):
    a decoding [TEl t] of a term of type [TU j] is Kan along every
    valid line, at every level, against every right side
    ([ckan_line_el]), where the Kan clause glues along the stages at
    [j] ([ukan_stages], NbePer.v). The relation at [TU j] asks the
    clause ([urel]) of the line's generic point, and the clause gives
    the predicate against right sides equal at [j] ([ckan_rel_iff]);
    the line's closures are equal to themselves at [j], by the rule of
    the decoding ([teq_decode_urel]), so lowering moves the right
    side's equality from the line's level to [j] ([ckan_at_lower], by
    NbePerLower.v's [teq_lower]; the decision of 2026-11-05 on the
    levels of the decodings' case). The validity of a decoding asks
    its term of a universe at every substitution of dimensions
    ([ckv], NbeKanValid.v; part (n3d8g7c5b3b2)), so a decoding valid
    with a type is Kan along every valid line ([ckan_line_ckv_el]).
    By the symmetry of the predicate, every line is Kan against a
    decoding of a term of a universe ([ckan_line_el_r]), and so against
    a right side whose head is one, which [ckv] asks of a decoding on
    the right (part (n3d8g7c5b3c1); [ckan_line_head_el]).

    Source: Written here, for C4's relations; C3 (CartesianCircle) has
    no universes. The generic point is moved to the clause's stage as
    in NbeKanCode.v's [cuniv_all_ukan].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanCode,
    CartesianUniverses.NbePerLower, CartesianUniverses.NbeSemEl,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbeGlueCodes,
    CartesianUniverses.NbeKanValid, CartesianUniverses.NbeKanSelf,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianUniverses Require Export NbeKanCode NbePerLower.
From Loquat.CartesianUniverses Require Import NbeSemEl NbeNeApp NbeGlueCodes NbeKanValid NbeKanSelf.
Import ListNotations.

(** * Lowering the level of the predicate *)

(** The Kan predicate at [j] is one at any level where the left lines
    are equal to themselves at [j]: a right side equal at the level is
    equal at [j]. *)
Lemma ckan_at_lower l j A A' rho rho' delta : cereg rho -> cereg rho' ->
  (forall sigma x, tself j A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) ->
  ckan_at j A A' rho rho' delta -> ckan_at l A A' rho rho' delta.
Proof.
  intros G G' S K r r1 r' r1' a a' t t' b b' Er Er' Ea HA.
  apply (K r r1 r' r1' a a' t t' b b' Er Er' Ea).
  intros sigma x; destruct (HA sigma x) as (R & D); exists R.
  exact (teq_lower _ _ _ _ _ _ _ _ _ D (cereg_shift _ _ G) (cereg_shift _ _ G') (or_introl (S sigma x))).
Qed.

(** * The decodings *)

(** The generic point of a line, at the stage of its direction. *)
Lemma seq_dup_dshift delta : seq (dscons (dvar 0) (dcomp dshift delta)) (dup delta).
Proof. intros [| n]; reflexivity. Qed.

(** A decoding whose code is related at [TU j] at every point of the
    line is Kan at every level, where the clause glues along the stages
    at [j]. *)
Lemma ckan_at_el l j u A' rho rho' delta : cereg rho -> cereg rho' -> ukan_stages (teq j) ->
  (forall sigma x, exists c', cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) c') ->
  ckan_at l (TEl u) A' rho rho' delta.
Proof.
  intros G G' S HU.
  assert (Hu : forall sigma x, urel j (teq j) (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
     (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))).
  { intros sigma x; destruct (HU sigma x) as (c' & H).
    exact (proj1 (cper_univ_iff _ _ _ _ _) (cper_refl _ _ _ _ _ (cereg_shift _ _ G) H)). }
  apply ckan_at_lower with j; [exact G | exact G' | |].
  - intros sigma x; destruct (teq_decode_urel _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G) (Hu sigma x)) as (R & D).
    exact (tself_of _ _ _ _ _ _ _ _ D (cereg_shift _ _ G) (cereg_shift _ _ G)).
  - apply (ckan_rel_iff _ _ _ _ _ _ G G').
    refine (proj1 (proj2 (proj2 (proj2 (proj2 (Hu dshift (dvar 0))))) S) (fun n => n) dvar u rho delta G _ A' rho' G').
    refine (csame_trans _ _ _ (csame_eq _ _ (comp_eq_eval u _ _ _ _ (ceenv_refl _) (seq_sym _ _ (seq_dup_dshift delta)))) _).
    apply csame_eq, comp_eq_sym.
    refine (comp_eq_trans _ _ _ (comp_eq_ren_id _) _).
    apply comp_eq_shift_dvar, creg_eval, cereg_shift, G.
Qed.

(** A decoding of a term of type [TU j] is Kan along every valid line,
    at every level and against every right side. *)
Theorem ckan_line_el phi Gamma l j t A' : ukan_stages (teq j) -> csem_has_ty phi Gamma t (TU j) ->
  ckan_line phi Gamma l (TEl t) A'.
Proof.
  intros S (_ & H) delta tau rho tau' rho' G G' Hp Hs.
  apply (ckan_at_el _ j _ _ _ _ _ G G' S); intros sigma x.
  exists (ceval (tm_subst tau' t) (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).
  exact (H _ _ _ _ _ (Hp sigma x) (cereg_shift _ _ G) (cereg_shift _ _ G') (Hs sigma x)).
Qed.

(** A decoding valid with a type is Kan along every valid line, where
    the clause glues along the stages at every level: the validity of
    a decoding asks its term of a universe ([ckv], NbeKanValid.v). *)
Corollary ckan_line_ckv_el phi Gamma l t A' : (forall j, ukan_stages (teq j)) ->
  ckv phi Gamma (TEl t) A' -> ckan_line phi Gamma l (TEl t) A'.
Proof.
  intros S (_ & j & Ht); apply (ckan_line_el _ _ _ j); [apply S |].
  pose proof (Ht dvar) as H; rewrite map_csubst_id, ContextLaws.dctx_id, SyntaxLaws.tm_dsubst_id in H.
  exact H.
Qed.

(** * A decoding on the right *)

(** Every line is Kan against a decoding of a term of type [TU j], by
    the symmetry of the predicate ([ckan_at_sym], NbeKanSelf.v). *)
Theorem ckan_line_el_r phi Gamma l j A t' : ukan_stages (teq j) -> csem_has_ty phi Gamma t' (TU j) ->
  ckan_line phi Gamma l A (TEl t').
Proof.
  intros S Ht delta tau rho tau' rho' G G' Hp Hs.
  pose proof (proj1 (proj1 Ht)) as HG.
  apply (ckan_at_sym _ _ _ _ _ _ G' G), (ckan_line_el _ _ _ _ _ _ S Ht _ _ _ _ _ G' G Hp).
  intros sigma x; apply (csub_per_sym _ _ (csem_ctx_csctx _ _ _ HG (Hp sigma x)));
    [apply cereg_shift, G | apply cereg_shift, G' | apply Hs].
Qed.

(** A line is Kan against a right side whose head under the hypotheses
    is a decoding of a term of a universe at every substitution of
    dimensions, where the clause glues along the stages at every
    level. *)
Corollary ckan_line_head_el phi Gamma l A A' t' : (forall j, ukan_stages (teq j)) ->
  ty_head_at phi A' = TEl t' -> cuniv_tm phi Gamma t' -> ckan_line phi Gamma l A A'.
Proof.
  intros S Eh (j & Ht); apply ckan_line_head_r; rewrite Eh; apply (ckan_line_el_r _ _ _ j); [apply S |].
  pose proof (Ht dvar) as H; rewrite map_csubst_id, ContextLaws.dctx_id, SyntaxLaws.tm_dsubst_id in H.
  exact H.
Qed.
