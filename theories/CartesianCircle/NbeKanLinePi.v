(** The Kan predicate of C3's completeness model at a line valid at
    judgment level ([ckan_line], NbeKanLine.v), its case at Π: a Π type
    is Kan where its domain, with a dimension inserted, and its family
    are, the family valid on each side. The domain's case comes from
    [ckan_line_dup], the family's from [ckan_line] at the substitution
    extended by the argument, and the family's instance at an argument
    from its validity ([csem_motive]); [ckan_at_pi] (NbeKanPi.v)
    assembles them.

    Source: Written here, following C2's NbeKanLinePi.v (CartesianGlue),
    unchanged; C2's file follows C1c's NbeKanLinePi.v
    (CartesianPiSigma), unchanged but for its imports. C1c's file
    follows C1c's OpenKan.v, whose Kan property of every type
    ([kan_comp]) is proved by induction on the type, after Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.19
    (p. 23), here its case Pi-C (p. 25), read in the completeness model
    of NbePer.v at judgment level (NbeSemJudg.v). The predicate
    (NbeKan.v) relates two compositions at the target, and a composition
    to its tube's end where its cofibration holds: the theorem's (2) and
    (3), and the first conclusion of its (1), read in the completeness
    model, from any [r] to any [r'] where the theorem's go from [i0] to
    [i1]. It also relates a composition along a trivial direction to its
    base, which the theorem does not state, and it does not state the
    second conclusion of (1), the composition forced equal to its
    reduct.

    System: CartesianCircle. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianInterval Require InstanceLaws.
From Loquat.CartesianCircle Require Export NbeKanLine.
From Loquat.CartesianCircle Require Import NbeKanPi NbeSemMotive NbeSemPath SubstLaws.
Import ListNotations.

(** * The family at an argument *)

(** The family of [Π A B] under [τ], at an argument [u] in the
    environment extended by [e] after a renaming [ξ] and a step [σ] of
    the line, is its instance at [u]'s value, when [B] is valid and [τ]
    is related to itself at every point of the line. *)
Lemma ckan_line_pi_fam phi Gamma A B delta tau rho : csem_wf_ty phi (A :: Gamma) B -> cereg rho ->
  (forall s x, Instances.sat (dscons x (dcomp s delta)) phi) ->
  (forall s x, csub_per Gamma (dscons x (dcomp s delta)) tau (cenv_shift s rho) tau (cenv_shift s rho)) ->
  forall xi sigma e u s x, creg e ->
  let X := cenv_ren xi (cenv_shift sigma rho) in
  let E := cenv_shift s (ccons e X) in
  let D := dscons x (dcomp s (dcomp sigma delta)) in
  cper (ty_ren S (ty_subst tau A)) E D (ceval u E D) (ceval u E D) ->
  cteq (ty_subst (scons u (fun n => var (S n))) (ty_subst (up tau) B)) E D (ty_subst (up tau) B)
    (ccons (ceval u E D) (cenv_shift s X)) D.
Proof.
  intros HB G Hs Ht xi sigma e u s x R X E D Hu.
  rewrite ty_subst_scons_up_shift; apply cteq_sym.
  assert (GX : cereg X) by (apply cereg_ren, cereg_shift, G).
  assert (GS : cereg (cenv_shift s X)) by (apply cereg_shift, GX).
  assert (GE : cereg E) by (apply cereg_shift, cereg_ccons; assumption).
  pose proof (InstanceLaws.sat_line_comp _ _ sigma Hs s x) as HsD.
  assert (HG : csctx Gamma D) by exact (proj1 (proj1 HB D HsD)).
  assert (Qw : csub_per Gamma D (fun k => tm_ren S (tau k)) E tau (cenv_shift s X)).
  { refine (csub_per_ext _ _ _ _ _ _ _ _ _ _ GE GS GS (ceenv_shift_ccons s e _) (ceenv_refl _) (seq_refl _)
      (csub_per_wk_l _ _ _ _ _ _ _ GS GS (creg_shift _ _ R)
        (csub_per_line_kripke _ _ _ _ _ _ xi sigma G G Ht s x))).
    apply cereg_ccons; [apply creg_shift, R | exact GS]. }
  refine (csem_motive _ _ _ _ _ _ _ _ _ _ _ _ HB HsD GS GE (csub_per_sym _ _ HG _ _ _ _ GE GS Qw) _).
  exact (proj1 (cper_ty_ren _ _ _ _ _ _ GE) Hu).
Qed.

(** * The case at Π *)

(** A Π type is Kan where its domain is, with a dimension inserted, and
    its family is, the family valid on each side. *)
Lemma ckan_line_pi phi Gamma A B A' B' :
  ckan_line (map (csubst (dup dshift)) phi) (map (ty_dsubst (dup dshift)) Gamma)
    (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A') ->
  ckan_line phi (A :: Gamma) B B' ->
  csem_wf_ty phi (A :: Gamma) B -> csem_wf_ty phi (A' :: Gamma) B' ->
  ckan_line phi Gamma (TPi A B) (TPi A' B').
Proof.
  intros KA1 KB HB HB' delta tau rho tau' rho' G G' Hs Ht; cbn [ty_subst].
  assert (Htl : forall s x, csub_per Gamma (dscons x (dcomp s delta)) tau (cenv_shift s rho)
    tau (cenv_shift s rho)).
  { intros s x; exact (csub_per_refl_l _ _ _ _ _ _ (proj1 (proj1 HB _ (Hs s x)))
      (cereg_shift _ _ G) (cereg_shift _ _ G') (Ht s x)). }
  assert (Htr : forall s x, csub_per Gamma (dscons x (dcomp s delta)) tau' (cenv_shift s rho')
    tau' (cenv_shift s rho')).
  { intros s x; exact (csub_per_refl_r _ _ _ _ _ _ (proj1 (proj1 HB' _ (Hs s x)))
      (cereg_shift _ _ G) (cereg_shift _ _ G') (Ht s x)). }
  apply ckan_at_pi; [exact G | exact G' | | | |];
    intros xi sigma z e e' He; destruct (cper_reg _ _ _ _ _ He) as (R & R');
    assert (GX : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G);
    assert (GX' : cereg (cenv_ren xi (cenv_shift sigma rho'))) by (apply cereg_ren, cereg_shift, G').
  - intros s x; rewrite !ty_ren_subst.
    exact (ckan_line_dup _ _ _ _ KA1 _ _ _ _ _ (cereg_ccons _ _ R GX) (cereg_ccons _ _ R' GX')
      (InstanceLaws.sat_line_comp _ _ _ Hs)
      (csub_per_line_wk _ _ _ _ _ _ _ _ GX GX' R R' (csub_per_line_kripke _ _ _ _ _ _ xi sigma G G' Ht)) s x).
  - intros u s x; exact (ckan_line_pi_fam _ _ _ _ _ _ _ HB G Hs Htl xi sigma e u s x R).
  - intros u s x; exact (ckan_line_pi_fam _ _ _ _ _ _ _ HB' G' Hs Htr xi sigma e' u s x R').
  - intros u u' Hu; rewrite !ty_subst_scons_up_shift.
    apply KB; [apply cereg_ccons; assumption | apply cereg_ccons; assumption |
      exact (InstanceLaws.sat_line_comp _ _ _ Hs) |].
    intros s x; split.
    + exact (csub_per_line_wk _ _ _ _ _ _ _ _ GX GX' R R' (csub_per_line_kripke _ _ _ _ _ _ xi sigma G G' Ht) s x).
    + pose proof (Hu s x) as H; cbn zeta in H; rewrite ty_ren_subst in H; exact H.
Qed.
