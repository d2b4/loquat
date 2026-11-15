(** Lines at guarded substitutions in C5's completeness model
    (NbeSemGuard.v): a line of the guarded context [P :: Γ] under a
    dimension binder whose sides are equal at a level ([cgline_lvl]),
    and Kan ([cgkan_line], NbeKanLine.v's [ckan_line]), at every pair
    of guarded substitutions; the lines judged over every related
    substitution at [P :: Γ] are such lines, and so is a family's
    instance under the binder at a guarded term ([cgkan_line_subst1]);
    and a line's instance at a direction. They are the premises of composition in the guarded
    judgments (NbeSemGuardCom.v). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanLine.v ([ckan_line])
    and NbeSemJudg.v ([csem_ty_lvl]), and, for a family's instance,
    NbeSemGuardSigma.v's [cgsem_family_at], restated over guarded
    substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeKanLine SubstLaws.
From Loquat.CartesianTarget Require Export NbeSemGuardPath.

(** * Lines at guarded substitutions *)

(** A line of [P :: Γ] whose sides are equal at level [l] at every
    pair of guarded substitutions under a dimension binder. *)
Definition cgline_lvl phi Gamma PT cg kg l (A A' : ty) : Prop :=
  forall delta tau rho tau' rho', csat delta (cshift_ctx phi) -> cereg rho -> cereg rho' ->
    cgsub (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg) delta tau rho tau' rho' ->
    cteq l (ty_subst tau A) rho delta (ty_subst tau' A') rho' delta.

(** NbeKanLine.v's Kan predicate of a line, at guarded substitutions. *)
Definition cgkan_line phi Gamma PT cg kg l (A A' : ty) : Prop :=
  forall delta tau rho tau' rho', cereg rho -> cereg rho' ->
    (forall sigma x, csat (dscons x (dcomp sigma delta)) (cshift_ctx phi)) ->
    (forall sigma x, cgsub (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg)
       (dscons x (dcomp sigma delta)) tau (cenv_shift sigma rho) tau' (cenv_shift sigma rho')) ->
    ckan_at l (ty_subst tau A) (ty_subst tau' A') rho rho' delta.

(** A line judged over every related substitution at [P :: Γ]. *)
Lemma cgline_lvl_of phi Gamma PT cg kg l A A' :
  csem_ty_lvl (cshift_ctx phi) (dshift_ctx (PT :: Gamma)) l A A' -> cgline_lvl phi Gamma PT cg kg l A A'.
Proof. intros H delta tau rho tau' rho' Hs G G' E; exact (H _ _ _ _ _ Hs G G' (proj1 E)). Qed.

Lemma cgkan_line_of phi Gamma PT cg kg l A A' :
  ckan_line (cshift_ctx phi) (dshift_ctx (PT :: Gamma)) l A A' -> cgkan_line phi Gamma PT cg kg l A A'.
Proof. intros K delta tau rho tau' rho' G G' Hl El; exact (K _ _ _ _ _ G G' Hl (fun sigma x => proj1 (El sigma x))). Qed.

(** The line's instances at a direction. *)
Lemma cgline_dsubst1 phi Gamma PT cg kg l A A' r : csem_ctx phi (PT :: Gamma) ->
  cgline_lvl phi Gamma PT cg kg l A A' ->
  cgsem_ty_eq phi Gamma PT cg kg (ty_dsubst1 r A) (ty_dsubst1 r A').
Proof.
  intros HG HA; split; [exact HG |]; exists l; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (HA _ _ _ _ _ (csat_shift _ (dsubst delta r) _ Hs) G G'
    (cgsub_dlift _ _ _ _ _ _ _ _ _ (dsubst delta r) G G' E)) as T.
  rewrite !ty_subst_dsubst1; unfold ty_dsubst1; apply (proj2 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G G')).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G' G G' (ceenv_refl _) _ (ceenv_refl _) _ T);
    apply seq_dsubst1.
Qed.

(** * Instances of a family at a guarded term *)

(** A family judged under a dimension binder over every related
    substitution, at a guarded term: a line Kan at guarded
    substitutions, and its sides equal there. *)
Lemma cgkan_line_subst1 phi Gamma PT cg kg l S D D' w w' :
  ckan_line (cshift_ctx phi) (S :: dshift_ctx (PT :: Gamma)) l D D' ->
  cgsem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg) w w' S ->
  cgkan_line phi Gamma PT cg kg l (ty_subst1 w D) (ty_subst1 w' D').
Proof.
  intros K Hw delta tau rho tau' rho' G G' Hl El.
  rewrite !ty_subst_subst1, !ty_subst1_up.
  apply (K _ _ _ _ _ G G' Hl); intros sigma x; split; [exact (proj1 (El sigma x)) |].
  exact (proj2 Hw _ _ _ _ _ (Hl sigma x) (cereg_shift _ _ G) (cereg_shift _ _ G') (El sigma x)).
Qed.

Lemma cgline_lvl_subst1 phi Gamma PT cg kg l S D D' w w' :
  csem_ty_lvl (cshift_ctx phi) (S :: dshift_ctx (PT :: Gamma)) l D D' ->
  cgsem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg) w w' S ->
  cgline_lvl phi Gamma PT cg kg l (ty_subst1 w D) (ty_subst1 w' D').
Proof.
  intros HD Hw delta tau rho tau' rho' Hs G G' E.
  rewrite !ty_subst_subst1, !ty_subst1_up.
  apply (HD _ _ _ _ _ Hs G G'); split; [exact (proj1 E) |].
  exact (proj2 Hw _ _ _ _ _ Hs G G' E).
Qed.
