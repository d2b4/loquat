(** The Kan predicate at identity types in C5's completeness model.
    Given the predicate at the path types of the compositions at a path
    type that [vcom_id] reads, at every later stage, an identity type is
    Kan against an identity type ([ckan_at_id]): the two compositions
    are related there by NbeKanIdNe.v's [id_kan_com], and the
    composition is related to the right side's tube on the cofibration
    and to its base along a trivial direction by NbeKanIdEnds.v's
    [id_kan_tube] and [id_kan_base]. An identity type is Kan along every
    line where its path types are, and its path type with itself, at
    every substitution of dimensions ([ckan_line_id]): the path type at a
    composition's stage is the path type of the line at the substitution
    of dimensions of that stage, renamed past the two paths
    (NbeIdPart.v's [id_line_part]), so NbeKanSum.v's [ckan_line_two]
    gives it. Part (I3e) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanSum.v, the Kan predicate
    at sums, with the path type in place of a sum's parts.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeComId NbeKanIdNe NbeKanIdEnds NbeIdPart SubstLaws.
From Loquat.CartesianTarget Require Import NbeKanSum.

(** * The predicate at an identity type *)

(** An identity type is Kan against an identity type where its path
    types are, against the right side's and themselves, at the
    environments of the compositions at a path type at every later
    stage. *)
Theorem ckan_at_id l A a0 a1 A' a0' a1' rho rho' delta : cereg rho -> cereg rho' ->
  (forall sigma s b t b' t', ckan_at l (id_line (dcomp s (dcomp sigma delta)) A a0 a1)
     (id_line (dcomp s (dcomp sigma delta)) A' a0' a1')
     (id_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta)))
     (id_env b' t' (cenv_shift s (cenv_shift sigma rho')) (dcomp s (dcomp sigma delta))) dvar) ->
  (forall sigma s b t, ckan_at l (id_line (dcomp s (dcomp sigma delta)) A a0 a1)
     (id_line (dcomp s (dcomp sigma delta)) A a0 a1)
     (id_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta)))
     (id_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))) dvar) ->
  ckan_at l (TId A a0 a1) (TId A' a0' a1') rho rho' delta.
Proof.
  intros G G' KX K0 r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (P : ckan_prem l (TId A a0 a1) (TId A' a0' a1') rho rho' delta r r1 r' r1' a a' t t' b b')
    by exact (Logic.conj Er (Logic.conj Er' (Logic.conj Ea (Logic.conj HA (Logic.conj Hb (Logic.conj Ht Htb)))))).
  split; [exact (id_kan_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P KX K0) | split].
  - exact (id_kan_tube _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P).
  - exact (id_kan_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P).
Qed.

(** * The predicate along a line *)

(** The path type of an identity type commutes with a substitution. *)
Lemma id_path_subst tau A a0 a1 :
  TPath (ty_dshift (ty_subst tau A)) (tm_subst tau a0) (tm_subst tau a1) =
  ty_subst tau (TPath (ty_dshift A) a0 a1).
Proof. cbn [ty_subst]; rewrite ty_subst_dshift; reflexivity. Qed.

(** An identity type is Kan along a line in a valid context where its
    path types are, and its path type with itself, at every substitution
    of dimensions. *)
Theorem ckan_line_id phi Gamma l A A' a0 a1 a0' a1' : csem_ctx phi Gamma ->
  (forall zeta, ckan_line (map (csubst zeta) phi) (map (ty_dsubst zeta) Gamma) l
     (ty_dsubst zeta (TPath (ty_dshift A) a0 a1)) (ty_dsubst zeta (TPath (ty_dshift A') a0' a1'))) ->
  (forall zeta, ckan_line (map (csubst zeta) phi) (map (ty_dsubst zeta) Gamma) l
     (ty_dsubst zeta (TPath (ty_dshift A) a0 a1)) (ty_dsubst zeta (TPath (ty_dshift A) a0 a1))) ->
  ckan_line phi Gamma l (TId A a0 a1) (TId A' a0' a1').
Proof.
  intros HC KX K0 delta tau rho tau' rho' G G' Hs Ht; cbn [ty_subst].
  assert (HG : forall s x, csctx Gamma (dscons x (dcomp s delta)))
    by (intros s x; exact (csem_ctx_csctx _ _ _ HC (Hs s x))).
  (* the left side's substitution related to itself *)
  assert (Ht0 : forall s x, csub_per Gamma (dscons x (dcomp s delta)) tau (cenv_shift s rho)
                  tau (cenv_shift s rho)).
  { intros s x; assert (Gs : cereg (cenv_shift s rho)) by apply cereg_shift, G.
    assert (Gs' : cereg (cenv_shift s rho')) by apply cereg_shift, G'.
    exact (csub_per_trans _ _ (HG s x) _ _ _ _ _ _ Gs Gs' Gs
      (Ht s x) (csub_per_sym _ _ (HG s x) _ _ _ _ Gs Gs' (Ht s x))). }
  apply ckan_at_id; [exact G | exact G' | |].
  - intros sigma s b t b' t'.
    destruct (line_later _ _ _ _ _ _ _ sigma G G' Hs Ht) as (Hs1 & Ht1).
    destruct (line_later _ _ _ _ _ _ _ s (cereg_shift _ _ G) (cereg_shift _ _ G') Hs1 Ht1) as (Hs2 & Ht2).
    assert (G2 : cereg (cenv_shift s (cenv_shift sigma rho))) by apply cereg_shift, cereg_shift, G.
    assert (G2' : cereg (cenv_shift s (cenv_shift sigma rho'))) by apply cereg_shift, cereg_shift, G'.
    unfold id_env; rewrite !id_line_part, !id_path_subst.
    exact (ckan_line_two _ _ _ _ _ KX _ _ _ _ _ _ _ _ _ G2 G2' (creg_id_b _ _ _ G2) (creg_id_t _ _ _ G2)
      (creg_id_b _ _ _ G2') (creg_id_t _ _ _ G2') Hs2 Ht2).
  - intros sigma s b t.
    destruct (line_later _ _ _ _ _ _ _ sigma G G Hs Ht0) as (Hs1 & Ht1).
    destruct (line_later _ _ _ _ _ _ _ s (cereg_shift _ _ G) (cereg_shift _ _ G) Hs1 Ht1) as (Hs2 & Ht2).
    assert (G2 : cereg (cenv_shift s (cenv_shift sigma rho))) by apply cereg_shift, cereg_shift, G.
    unfold id_env; rewrite !id_line_part, !id_path_subst.
    exact (ckan_line_two _ _ _ _ _ K0 _ _ _ _ _ _ _ _ _ G2 G2 (creg_id_b _ _ _ G2) (creg_id_t _ _ _ G2)
      (creg_id_b _ _ _ G2) (creg_id_t _ _ _ G2) Hs2 Ht2).
Qed.
