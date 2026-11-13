(** The Kan predicate of C5's completeness model at a line valid at
    judgment level ([ckan_line], NbeKanLine.v), its case at Π: a Π type
    is Kan where its domain, with a dimension inserted, and its family
    are. The domain's case comes from [ckan_line_dup], and the family's
    from [ckan_line] at the substitution extended by the argument;
    [ckan_at_pi] (NbeKanPi.v) assembles them. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanLinePi.v
    (CartesianUniverses), whose header gives the sources. Departure:
    NbeKanLine.v's [csat_line_comp] for C1a's [sat_line_comp].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeKanLine.
From Loquat.CartesianTarget Require Import NbeKanPi SubstLaws.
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
      (csat_line_comp _ _ _ Hs)
      (csub_per_line_wk _ _ _ _ _ _ _ _ GX GX' R R' (csub_per_line_kripke _ _ _ _ _ _ xi sigma G G' HGs Ht)) s x).
  - intros u u' Hu; rewrite !ty_subst_scons_up_shift.
    apply KB; [apply cereg_ccons; assumption | apply cereg_ccons; assumption |
      exact (csat_line_comp _ _ _ Hs) |].
    intros s x; split.
    + exact (csub_per_line_wk _ _ _ _ _ _ _ _ GX GX' R R' (csub_per_line_kripke _ _ _ _ _ _ xi sigma G G' HGs Ht) s x).
    + pose proof (Hu s x) as H; cbn zeta in H; rewrite ty_ren_subst in H; exact H.
Qed.
