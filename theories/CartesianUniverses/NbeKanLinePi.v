(** The Kan predicate of C4's completeness model at a line valid at
    judgment level ([ckan_line], NbeKanLine.v), its case at Π (C4's
    Norm, part (n3d8g3d), docs/plans/c4-norm.md): a Π type is Kan
    where its domain, with a dimension inserted, and its family are.
    The domain's case comes from [ckan_line_dup], and the family's from
    [ckan_line] at the substitution extended by the argument;
    [ckan_at_pi] (NbeKanPi.v) assembles them.

    Source: Written here, following C3's NbeKanLinePi.v
    (CartesianCircle), unchanged but for its imports and C4's relations.
    Departures: the predicate has a level; the case takes the context's
    validity, where C3's takes the family's validity ([csem_wf_ty]),
    which [ckan_at_pi] no longer asks; and C4's [ceenv_shift_ccons]
    states its equation the other way round. C3's file follows C2's and
    C1c's NbeKanLinePi.v, and through them C1c's OpenKan.v, whose Kan
    property of every type ([kan_comp]) is proved by induction on the
    type, after Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, Theorem 4.19 (p. 23), here its case Pi-C (p. 25), read
    in the completeness model at judgment level (NbeSemJudg.v). The
    predicate (NbeKan.v) relates two compositions at the target, and a
    composition to its tube's end where its cofibration holds: the
    theorem's (2) and (3), and the first conclusion of its (1), read in
    the completeness model, from any [r] to any [r'] where the theorem's
    go from [i0] to [i1]. It also relates a composition along a trivial
    direction to its base, which the theorem does not state, and it does
    not state the second conclusion of (1), the composition forced equal
    to its reduct.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianInterval Require InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanLine.
From Loquat.CartesianUniverses Require Import NbeKanPi NbeSemMotive NbeSemDsubst NbeShiftLaws NbeSubstWk
  NbeNeApp NbeSemPath SubstLaws.
Import ListNotations.

(** * The case at Π *)

(** A Π type is Kan where its domain is, with a dimension inserted, and
    its family is. *)
Lemma ckan_line_pi phi Gamma l A B A' B' : csem_ctx phi Gamma ->
  ckan_line (map (csubst (dup dshift)) phi) (map (ty_dsubst (dup dshift)) Gamma)
    l (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A') ->
  ckan_line phi (A :: Gamma) l B B' ->
  ckan_line phi Gamma l (TPi A B) (TPi A' B').
Proof.
  intros HC KA1 KB delta tau rho tau' rho' G G' Hs Ht; cbn [ty_subst].
  assert (HGs : forall s x, csctx Gamma (dscons x (dcomp s delta)))
    by (intros s x; exact (csem_ctx_csctx _ _ _ HC (Hs s x))).
  apply (ckan_at_pi l); [exact G | exact G' | |];
    intros xi sigma z e e' He; destruct (cper_reg _ _ _ _ _ He) as (R & R');
    assert (GX : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G);
    assert (GX' : cereg (cenv_ren xi (cenv_shift sigma rho'))) by (apply cereg_ren, cereg_shift, G').
  - intros s x; rewrite !ty_ren_subst.
    exact (ckan_line_dup _ _ _ _ _ KA1 _ _ _ _ _ (cereg_ccons _ _ R GX) (cereg_ccons _ _ R' GX')
      (InstanceLaws.sat_line_comp _ _ _ Hs)
      (csub_per_line_wk _ _ _ _ _ _ _ _ GX GX' R R' (csub_per_line_kripke _ _ _ _ _ _ xi sigma G G' HGs Ht)) s x).
  - intros u u' Hu; rewrite !ty_subst_scons_up_shift.
    apply KB; [apply cereg_ccons; assumption | apply cereg_ccons; assumption |
      exact (InstanceLaws.sat_line_comp _ _ _ Hs) |].
    intros s x; split.
    + exact (csub_per_line_wk _ _ _ _ _ _ _ _ GX GX' R R' (csub_per_line_kripke _ _ _ _ _ _ xi sigma G G' HGs Ht) s x).
    + pose proof (Hu s x) as H; cbn zeta in H; rewrite ty_ren_subst in H; exact H.
Qed.
