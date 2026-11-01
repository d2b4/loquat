(** The Kan predicate of C4's completeness model at a line valid at
    judgment level (C4's Norm, part (n3d8g3d), docs/plans/c4-norm.md):
    compositions in [A[τ]] under [ρ] and [A'[τ']] under [ρ'] satisfy
    [ckan_at] at a level [l] when [τ] and [τ'] are related at the
    line's context at every point of the line. The predicate will be
    proved by induction on the size of the line, from its case at each
    type former (NbeKanBool.v, NbeKanPath.v, NbeKanSigma.v,
    NbeKanPi.v), which ask it at lines whose dimensions are substituted
    (the line's dimensions exchanged, at path types; a dimension
    inserted, at the domain of Π and the first component of Σ). This
    file states the predicate, the hypotheses of the predicate moved
    along a step of the line, a renaming and a weakening, its case at a
    line with a dimension inserted, and the cases at [bool], at path
    types and at Σ; NbeKanLinePi.v proves the case at Π.

    Source: Written here, following C3's NbeKanLine.v
    (CartesianCircle), unchanged but for its imports and C4's
    relations. Departures: the predicate has a level, as [ckan_at]
    has (NbeKan.v); the case at [bool] has [bool] on the right, as
    NbeKanBool.v's [ckan_at_bool] has (the decision of 2026-11-01 on
    the Kan predicate's level and right sides); C4's [csub_per_kripke]
    asks the context valid at the later stage, so
    [csub_per_line_kripke] asks it at every point of the line, and
    [csctx_seq], new, moves that validity between equal stages; and
    the case at Σ takes the context's validity and the family's at the
    level [l] on each side ([csem_ty_lvl]), where C3's takes the
    family's validity ([csem_wf_ty]), since C4's [csem_wf_ty] chooses
    its own level. The family's instance under renamings that C4's
    [ckan_at_sigma] asks, and C3's does not, comes from the family's
    validity and [csub_per_kripke] ([cmot_inst], new). C3's file
    follows C2's and C1c's NbeKanLine.v, and through them C1c's
    OpenKan.v, whose Kan property of every type ([kan_comp]) is proved
    by induction on the type, after Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), read in the
    completeness model at judgment level (NbeSemJudg.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanPath,
    CartesianUniverses.NbeSemPath, CartesianUniverses.NbeKanSigma,
    CartesianUniverses.SubstLaws, CartesianUniverses.NbeNeApp,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeSemMotive,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances InstanceLaws.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianUniverses Require Export NbeKanPath.
From Loquat.CartesianUniverses Require Import NbeSemPath NbeKanSigma SubstLaws NbeNeApp NbeSemDsubst
  NbeShiftLaws NbeSubstWk NbeSemMotive.
Import ListNotations.

(** * The predicate *)

(** [ckan_line φ Γ A A']: [A[τ]] under [ρ] and [A'[τ']] under [ρ'] are
    Kan at [δ] when [φ] holds and [τ] and [τ'] are related at [Γ] at
    every point of the line, at every stage after [δ]. *)
Definition ckan_line (phi : list cof) (Gamma : list ty) (l : nat) (A A' : ty) : Prop :=
  forall delta tau rho tau' rho', cereg rho -> cereg rho' ->
  (forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) phi) ->
  (forall sigma x, csub_per Gamma (dscons x (dcomp sigma delta)) tau (cenv_shift sigma rho)
     tau' (cenv_shift sigma rho')) ->
  ckan_at l (ty_subst tau A) (ty_subst tau' A') rho rho' delta.

(** * The case at [bool] *)

Lemma ckan_line_bool phi Gamma l : ckan_line phi Gamma l TBool TBool.
Proof. intros delta tau rho tau' rho' G G' _ _; exact (ckan_at_bool _ _ _ _ G G'). Qed.

(** * The hypotheses moved along the line *)

(** Substitutions related at every point of a line under shifted
    environments stay related under environments shifted twice. *)
Lemma csub_per_line_shift Gamma delta tau rho tau' rho' sigma s x : cereg rho -> cereg rho' ->
  (forall sigma x, csub_per Gamma (dscons x (dcomp sigma delta)) tau (cenv_shift sigma rho)
     tau' (cenv_shift sigma rho')) ->
  csub_per Gamma (dscons x (dcomp (dcomp s sigma) delta)) tau (cenv_shift s (cenv_shift sigma rho))
    tau' (cenv_shift s (cenv_shift sigma rho')).
Proof.
  intros G G' Ht.
  exact (csub_per_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ (cereg_shift _ _ G))
    (cereg_shift _ _ G') (cereg_shift _ _ (cereg_shift _ _ G'))
    (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G'))
    (seq_refl _) (Ht (dcomp s sigma) x)).
Qed.

(** A context valid at a stage is valid at a stage equal to it. *)
Lemma csctx_seq Gamma delta delta2 : seq delta delta2 -> csctx Gamma delta -> csctx Gamma delta2.
Proof.
  intros Q; induction Gamma as [| A Gamma IH]; [trivial |].
  intros (HG & l & H); split; [exact (IH HG) |]; exists l.
  intros tau rho tau' rho' G G' E.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G' G G' (ceenv_refl _) Q (ceenv_refl _) Q (H _ _ _ _ G G' _)).
  exact (csub_per_ext _ _ _ _ _ _ _ _ _ G G G' G' (ceenv_refl _) (ceenv_refl _) (seq_sym _ _ Q) E).
Qed.

Lemma csub_per_line_kripke Gamma delta tau rho tau' rho' xi sigma : cereg rho -> cereg rho' ->
  (forall s x, csctx Gamma (dscons x (dcomp s delta))) ->
  (forall s x, csub_per Gamma (dscons x (dcomp s delta)) tau (cenv_shift s rho) tau' (cenv_shift s rho')) ->
  forall s x, csub_per Gamma (dscons x (dcomp s (dcomp sigma delta))) tau
    (cenv_shift s (cenv_ren xi (cenv_shift sigma rho))) tau' (cenv_shift s (cenv_ren xi (cenv_shift sigma rho'))).
Proof.
  intros G G' HG Ht s x.
  assert (G1 : cereg (cenv_shift (dcomp s sigma) rho)) by apply cereg_shift, G.
  assert (G1' : cereg (cenv_shift (dcomp s sigma) rho')) by apply cereg_shift, G'.
  refine (csub_per_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dcomp_id_dscons_seq x s sigma delta)
    (csub_per_kripke _ _ _ _ _ _ xi dvar G1 G1'
      (csctx_seq _ _ _ (seq_sym _ _ (dcomp_id_l _)) (HG (dcomp s sigma) x)) (Ht (dcomp s sigma) x))).
  all: try (apply cereg_ren, cereg_shift; assumption).
  all: try (apply cereg_shift, cereg_ren, cereg_shift; assumption).
  - exact (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_shift_dvar _ G1)) (ceenv_ren_shift xi s sigma rho G)).
  - exact (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_shift_dvar _ G1')) (ceenv_ren_shift xi s sigma rho' G')).
Qed.

(** And under environments extended by any computations, the
    substitutions renamed past them. *)
Lemma csub_per_line_wk Gamma delta tau rho tau' rho' e e' : cereg rho -> cereg rho' -> creg e -> creg e' ->
  (forall s x, csub_per Gamma (dscons x (dcomp s delta)) tau (cenv_shift s rho) tau' (cenv_shift s rho')) ->
  forall s x, csub_per Gamma (dscons x (dcomp s delta)) (fun k => tm_ren S (tau k)) (cenv_shift s (ccons e rho))
    (fun k => tm_ren S (tau' k)) (cenv_shift s (ccons e' rho')).
Proof.
  intros G G' R R' Ht s x.
  assert (G1 : cereg (cenv_shift s rho)) by apply cereg_shift, G.
  assert (G1' : cereg (cenv_shift s rho')) by apply cereg_shift, G'.
  refine (csub_per_ext _ _ _ _ _ _ _ _ _ _ _ _ _ (ceenv_sym _ _ (ceenv_shift_ccons s e rho))
    (ceenv_sym _ _ (ceenv_shift_ccons s e' rho'))
    (seq_refl _) (csub_per_wk _ _ _ _ _ _ _ _ G1 G1' (creg_shift _ _ R) (creg_shift _ _ R') (Ht s x))).
  all: apply cereg_ccons || apply cereg_shift, cereg_ccons; auto using creg_shift.
Qed.

(** * The case at a line with a dimension inserted *)

(** The line [A] with a dimension inserted at index 1 is Kan, at every
    step of a line and point of the new dimension, where [A] with the
    dimension inserted is Kan as a line. *)
Lemma ckan_line_dup phi Gamma l A A' :
  ckan_line (map (csubst (dup dshift)) phi) (map (ty_dsubst (dup dshift)) Gamma)
    l (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A') ->
  forall delta tau rho tau' rho', cereg rho -> cereg rho' ->
  (forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) phi) ->
  (forall sigma x, csub_per Gamma (dscons x (dcomp sigma delta)) tau (cenv_shift sigma rho)
     tau' (cenv_shift sigma rho')) ->
  forall sigma y, ckan_at l (ty_dsubst (dup dshift) (ty_subst tau A)) (ty_dsubst (dup dshift) (ty_subst tau' A'))
    (cenv_shift sigma rho) (cenv_shift sigma rho') (dscons y (dcomp sigma delta)).
Proof.
  intros KA1 delta tau rho tau' rho' G G' Hs Ht sigma y; rewrite !ty_dsubst_subst.
  apply KA1; [apply cereg_shift, G | apply cereg_shift, G' | |]; intros s x.
  - apply InstanceLaws.sat_map_csubst.
    exact (InstanceLaws.sat_seq _ _ _ (seq_dcomp_dup_dshift_assoc x y s sigma delta)
      (Hs (dcomp s sigma) x)).
  - apply (csub_per_dsubst _ _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_shift _ _ G))
      (cereg_shift _ _ (cereg_shift _ _ G')) (seq_dcomp_dup_dshift_assoc x y s sigma delta)).
    exact (csub_per_line_shift _ _ _ _ _ _ _ _ _ G G' Ht).
Qed.


(** * The cases at path types and Σ *)

(** A path type is Kan where its line, with the dimensions of the line
    and of the path exchanged, is. *)
Lemma ckan_line_path phi Gamma l A A' a0 a1 a0' a1' :
  ckan_line (map (csubst dswap) (cshift_ctx phi)) (map (ty_dsubst dswap) (dshift_ctx Gamma))
    l (ty_dsubst dswap A) (ty_dsubst dswap A') ->
  ckan_line phi Gamma l (TPath A a0 a1) (TPath A' a0' a1').
Proof.
  intros IH delta tau rho tau' rho' G G' Hs Ht; cbn [ty_subst].
  apply ckan_at_path; [exact G | exact G' |]; intros sigma y.
  rewrite !ty_dsubst_subst.
  apply IH; [apply cereg_shift, G | apply cereg_shift, G' | |]; intros s x.
  - apply InstanceLaws.sat_map_csubst.
    exact (InstanceLaws.sat_seq _ _ _ (seq_dcomp_dswap x y s sigma delta)
      (Instances.sat_shift _ (dsubst s y) _ (Hs (dcomp s sigma) x))).
  - assert (G1 : cereg (cenv_shift s (cenv_shift sigma rho))) by (apply cereg_shift, cereg_shift, G).
    assert (G1' : cereg (cenv_shift s (cenv_shift sigma rho'))) by (apply cereg_shift, cereg_shift, G').
    apply (csub_per_dsubst _ _ _ _ _ _ _ _ G1 G1' (seq_dcomp_dswap x y s sigma delta)).
    exact (csub_per_dlift _ _ _ _ _ _ _ G1 G1' (csub_per_line_shift _ _ _ _ _ _ _ _ _ G G' Ht)).
Qed.


(** The family of a Σ or Π type valid at the level [l], under a
    substitution related to itself, at a term related to itself at the
    domain, is the family under its value. *)
Lemma cmot_inst phi Gamma l A B D tau E u : csem_ty_lvl phi (A :: Gamma) l B B ->
  Instances.sat D phi -> cereg E -> csub_per Gamma D tau E tau E ->
  cper (ty_subst tau A) E D (ceval u E D) (ceval u E D) ->
  cteq l (ty_subst1 u (ty_subst (up tau) B)) E D (ty_subst (up tau) B) (ccons (ceval u E D) E) D.
Proof.
  intros HB Hs GE Et Hu; rewrite ty_subst1_up.
  destruct (cper_reg _ _ _ _ _ Hu) as (Ru & _).
  apply (cteq_sym _ _ _ _ _ _ _ (cereg_ccons _ _ Ru GE) GE).
  exact (cmot _ _ _ _ _ _ HB _ _ _ _ _ _ _ Hs GE GE Et Hu).
Qed.

(** A Σ type is Kan where its first component is, also with a
    dimension inserted, and its family is, the family valid at the
    level on each side. *)
Lemma ckan_line_sigma phi Gamma l A B A' B' : csem_ctx phi Gamma ->
  ckan_line phi Gamma l A A' ->
  ckan_line (map (csubst (dup dshift)) phi) (map (ty_dsubst (dup dshift)) Gamma)
    l (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A') ->
  ckan_line phi (A :: Gamma) l B B' ->
  csem_ty_lvl phi (A :: Gamma) l B B -> csem_ty_lvl phi (A' :: Gamma) l B' B' ->
  ckan_line phi Gamma l (TSigma A B) (TSigma A' B').
Proof.
  intros HG KA KA1 KB HB HB' delta tau rho tau' rho' G G' Hs Ht; cbn [ty_subst].
  assert (HGs : forall sigma x, csctx Gamma (dscons x (dcomp sigma delta)))
    by (intros sigma x; exact (csem_ctx_csctx _ _ _ HG (Hs sigma x))).
  apply ckan_at_sigma; [exact G | exact G' | exact (KA _ _ _ _ _ G G' Hs Ht) | | | | |].
  - exact (ckan_line_dup _ _ _ _ _ KA1 _ _ _ _ _ G G' Hs Ht).
  - intros u u' Hu; rewrite !ty_subst1_up.
    apply KB; [exact G | exact G' | exact Hs |]; intros sigma x; split; [apply Ht | apply Hu].
  - intros u sigma x E D Hu.
    assert (GE : cereg E) by apply cereg_shift, G.
    refine (cmot_inst _ _ _ _ _ _ _ _ _ HB (Hs sigma x) GE _ Hu).
    exact (csub_per_refl_l _ _ _ _ _ _ (HGs sigma x) GE (cereg_shift _ _ G') (Ht sigma x)).
  - intros u sigma x E D Hu.
    assert (GE : cereg E) by apply cereg_shift, G'.
    refine (cmot_inst _ _ _ _ _ _ _ _ _ HB' (Hs sigma x) GE _ Hu).
    exact (csub_per_refl_r _ _ _ _ _ _ (HGs sigma x) (cereg_shift _ _ G) GE (Ht sigma x)).
  - intros u xi sigma x E D Hu.
    assert (GE : cereg E) by apply cereg_ren, cereg_shift, G.
    assert (Q : seq (dscons x (dcomp dvar delta)) (dscons x delta))
      by (intros [| n]; [reflexivity | apply (dcomp_id_l delta n)]).
    assert (HsD : Instances.sat D phi)
      by exact (Instances.sat_comp _ sigma _ (InstanceLaws.sat_seq _ _ _ Q (Hs dvar x))).
    refine (cmot_inst _ _ _ _ _ _ _ _ _ HB HsD GE _ Hu).
    pose proof (csub_per_refl_l _ _ _ _ _ _ (HGs dvar x) (cereg_shift _ _ G) (cereg_shift _ _ G')
      (Ht dvar x)) as T.
    apply (csub_per_ext _ _ (dscons x delta) _ _ rho _ _ rho) in T;
      [| apply cereg_shift, G | exact G | apply cereg_shift, G | exact G
       | apply ceenv_shift_dvar, G | apply ceenv_shift_dvar, G | exact Q].
    exact (csub_per_kripke _ _ _ _ _ _ xi sigma G G (csem_ctx_csctx _ _ _ HG HsD) T).
Qed.
