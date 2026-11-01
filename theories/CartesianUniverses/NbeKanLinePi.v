(** The Kan predicate of C4's completeness model at a line valid at
    judgment level ([ckan_line], NbeKanLine.v), its case at Π (C4's
    Norm, part (n3d8g3d), docs/plans/c4-norm.md): a Π type is Kan
    where its domain, with a dimension inserted, and its family are,
    the family valid at the level on each side. The domain's case
    comes from [ckan_line_dup], the family's from [ckan_line] at the
    substitution extended by the argument, and the family's instance at
    an argument from its validity ([cmot], NbeSemMotive.v);
    [ckan_at_pi] (NbeKanPi.v) assembles them.

    Source: Written here, following C3's NbeKanLinePi.v
    (CartesianCircle), unchanged but for its imports and C4's
    relations. Departures: the predicate has a level; the case takes
    the context's validity and the family's at that level on each side
    ([csem_ty_lvl]), as NbeKanLine.v's case at Σ does, where C3's takes
    the family's validity ([csem_wf_ty]); and C4's
    [ceenv_shift_ccons] states its equation the other way round. C3's
    file follows C2's and C1c's NbeKanLinePi.v, and through them C1c's
    OpenKan.v, whose Kan property of every type ([kan_comp]) is proved
    by induction on the type, after Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), read in the
    completeness model at judgment level (NbeSemJudg.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanLine,
    CartesianUniverses.NbeKanPi, CartesianUniverses.NbeSemMotive,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeNeApp,
    CartesianUniverses.NbeSemPath, CartesianUniverses.SubstLaws, CartesianInterval.Stages,
    CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianInterval Require InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanLine.
From Loquat.CartesianUniverses Require Import NbeKanPi NbeSemMotive NbeSemDsubst NbeShiftLaws NbeSubstWk
  NbeNeApp NbeSemPath SubstLaws.
Import ListNotations.

(** * The family at an argument *)

(** The family of [Π A B] under [τ], at an argument [u] in the
    environment extended by [e] after a renaming [ξ] and a step [σ] of
    the line, is its instance at [u]'s value, when [B] is valid and [τ]
    is related to itself at every point of the line. *)
Lemma ckan_line_pi_fam phi Gamma l A B delta tau rho : csem_ctx phi Gamma ->
  csem_ty_lvl phi (A :: Gamma) l B B -> cereg rho ->
  (forall s x, Instances.sat (dscons x (dcomp s delta)) phi) ->
  (forall s x, csub_per Gamma (dscons x (dcomp s delta)) tau (cenv_shift s rho) tau (cenv_shift s rho)) ->
  forall xi sigma e u s x, creg e ->
  let X := cenv_ren xi (cenv_shift sigma rho) in
  let E := cenv_shift s (ccons e X) in
  let D := dscons x (dcomp s (dcomp sigma delta)) in
  cper (ty_ren S (ty_subst tau A)) E D (ceval u E D) (ceval u E D) ->
  cteq l (ty_subst (scons u (fun n => var (S n))) (ty_subst (up tau) B)) E D (ty_subst (up tau) B)
    (ccons (ceval u E D) (cenv_shift s X)) D.
Proof.
  intros HC HB G Hs Ht xi sigma e u s x R X E D Hu.
  assert (GX : cereg X) by (apply cereg_ren, cereg_shift, G).
  assert (GS : cereg (cenv_shift s X)) by (apply cereg_shift, GX).
  assert (GE : cereg E) by (apply cereg_shift, cereg_ccons; assumption).
  rewrite ty_subst_scons_up_shift.
  apply (cteq_sym _ _ _ _ _ _ _ (cereg_ccons _ _ (creg_eval _ _ _ GE) GS) GE).
  pose proof (InstanceLaws.sat_line_comp _ _ sigma Hs s x) as HsD.
  assert (HG : csctx Gamma D) by exact (csem_ctx_csctx _ _ _ HC HsD).
  assert (HGs : forall s x, csctx Gamma (dscons x (dcomp s delta)))
    by (intros s1 x1; exact (csem_ctx_csctx _ _ _ HC (Hs s1 x1))).
  assert (Qw : csub_per Gamma D (fun k => tm_ren S (tau k)) E tau (cenv_shift s X)).
  { refine (csub_per_ext _ _ _ _ _ _ _ _ _ _ GE GS GS (ceenv_sym _ _ (ceenv_shift_ccons s e _)) (ceenv_refl _)
      (seq_refl _)
      (csub_per_wk_l _ _ _ _ _ _ _ GS GS (creg_shift _ _ R)
        (csub_per_line_kripke _ _ _ _ _ _ xi sigma G G HGs Ht s x))).
    apply cereg_ccons; [apply creg_shift, R | exact GS]. }
  refine (cmot _ _ _ _ _ _ HB _ _ _ _ _ _ _ HsD GS GE (csub_per_sym _ _ HG _ _ _ _ GE GS Qw) _).
  exact (proj1 (cper_ty_ren _ _ _ _ _ _ GE) Hu).
Qed.

(** * The case at Π *)

(** A Π type is Kan where its domain is, with a dimension inserted, and
    its family is, the family valid on each side. *)
Lemma ckan_line_pi phi Gamma l A B A' B' : csem_ctx phi Gamma ->
  ckan_line (map (csubst (dup dshift)) phi) (map (ty_dsubst (dup dshift)) Gamma)
    l (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A') ->
  ckan_line phi (A :: Gamma) l B B' ->
  csem_ty_lvl phi (A :: Gamma) l B B -> csem_ty_lvl phi (A' :: Gamma) l B' B' ->
  ckan_line phi Gamma l (TPi A B) (TPi A' B').
Proof.
  intros HC KA1 KB HB HB' delta tau rho tau' rho' G G' Hs Ht; cbn [ty_subst].
  assert (HGs : forall s x, csctx Gamma (dscons x (dcomp s delta)))
    by (intros s x; exact (csem_ctx_csctx _ _ _ HC (Hs s x))).
  assert (Htl : forall s x, csub_per Gamma (dscons x (dcomp s delta)) tau (cenv_shift s rho)
    tau (cenv_shift s rho)).
  { intros s x; exact (csub_per_refl_l _ _ _ _ _ _ (HGs s x)
      (cereg_shift _ _ G) (cereg_shift _ _ G') (Ht s x)). }
  assert (Htr : forall s x, csub_per Gamma (dscons x (dcomp s delta)) tau' (cenv_shift s rho')
    tau' (cenv_shift s rho')).
  { intros s x; exact (csub_per_refl_r _ _ _ _ _ _ (HGs s x)
      (cereg_shift _ _ G) (cereg_shift _ _ G') (Ht s x)). }
  apply (ckan_at_pi l); [exact G | exact G' | | | |];
    intros xi sigma z e e' He; destruct (cper_reg _ _ _ _ _ He) as (R & R');
    assert (GX : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G);
    assert (GX' : cereg (cenv_ren xi (cenv_shift sigma rho'))) by (apply cereg_ren, cereg_shift, G').
  - intros s x; rewrite !ty_ren_subst.
    exact (ckan_line_dup _ _ _ _ _ KA1 _ _ _ _ _ (cereg_ccons _ _ R GX) (cereg_ccons _ _ R' GX')
      (InstanceLaws.sat_line_comp _ _ _ Hs)
      (csub_per_line_wk _ _ _ _ _ _ _ _ GX GX' R R' (csub_per_line_kripke _ _ _ _ _ _ xi sigma G G' HGs Ht)) s x).
  - intros u s x; exact (ckan_line_pi_fam _ _ _ _ _ _ _ _ HC HB G Hs Htl xi sigma e u s x R).
  - intros u s x; exact (ckan_line_pi_fam _ _ _ _ _ _ _ _ HC HB' G' Hs Htr xi sigma e' u s x R').
  - intros u u' Hu; rewrite !ty_subst_scons_up_shift.
    apply KB; [apply cereg_ccons; assumption | apply cereg_ccons; assumption |
      exact (InstanceLaws.sat_line_comp _ _ _ Hs) |].
    intros s x; split.
    + exact (csub_per_line_wk _ _ _ _ _ _ _ _ GX GX' R R' (csub_per_line_kripke _ _ _ _ _ _ xi sigma G G' HGs Ht) s x).
    + pose proof (Hu s x) as H; cbn zeta in H; rewrite ty_ren_subst in H; exact H.
Qed.
