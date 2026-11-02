(** The glued [s1ind] under a glued environment at every scrutinee
    glued at the circle (part (d6d4b3d2b) of C3's Dec,
    docs/plans/c3-dec.md), by induction on [gs1] at the scrutinee's
    reading: GluingS1indHcomCase.v's [s1ind_ih] holds at every term
    glued to a reading. At a normal form or out of fuel it is
    GluingS1indEnv.v's [rglued_s1ind_nf_env]; at a stuck composition
    the induction hypotheses at its tube and base give
    GluingS1indHcomCase.v's [rglued_s1ind_comt], and the scrutinee
    equals the composition.

    Source: Written here, following C3's GluingS1indNf.v, whose
    [rglued_s1ind_nf] this extends to a stuck composition, for the
    elimination of the circle on a composition of Sterling and
    Angiuli, Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 11 (p. 21).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingS1indHcomCase,
    CartesianCircle.GluingS1indNf, CartesianCircle.GluingS1indEnv,
    CartesianCircle.Functionality, CartesianCircle.S1indReadings,
    CartesianCircle.Plain, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingS1indHcomCase.
From Loquat.CartesianCircle Require Import GluingS1indNf GluingS1indEnv Functionality S1indReadings
  Plain.
Import ListNotations.

(** * The induction *)

(** The glued [s1ind] at every term glued at the circle, by induction
    on [gs1]: at a normal form or out of fuel by
    [rglued_s1ind_nf_env], at a stuck composition by
    [rglued_s1ind_comt] and [E_s1ind_com]. *)
Theorem s1ind_ih_gs1 phi Gamma C :
  glued_wf_ty phi (TS1 :: Gamma) C -> gfree C ->
  forall Delta u a, gs1 Delta u a -> s1ind_ih phi Gamma C Delta u a.
Proof.
  intros GC Hfree Delta x0 a H.
  induction H as [Delta u Hu | Delta u t Hh Hn | Delta u r r' c tv bv t' b Hc Hu Ht IHt Hb IHb];
    intros tau rho delta b0 l0 wb wl n x Hg HB Ex Gx Rx.
  1,2: apply (rglued_s1ind_nf_env phi Gamma); try assumption;
    intros ? ? ? ? ? E; rewrite E in Ex; discriminate.
  pose proof (Rx dvar dvar (seq_refl _)) as R0; rewrite Ex in R0; cbn in R0.
  destruct R0 as (_ & _ & _ & Rt & Rb); change (vrel tv tv) in Rt; change (vrel bv bv) in Rb.
  pose proof (proj2 (tm_eq_has_ty _ _ _ _ _ Hu)) as Hcom.
  pose proof (fun m => rglued_s1ind_comt phi Gamma C Delta tau rho delta b0 l0 wb wl r r' c t' b tv bv
    GC Hfree Hg HB Hcom Rt Rb Ht Hb m
    (fun m' tau' => rglued_s1ind_comt_tube_ih phi Gamma C Delta tau rho delta b0 l0 wb wl r r' c t' b tv bv
       GC Hg HB Hcom Rt Rb Ht m' tau' IHt)
    (fun m' => glued_s1ind_comt_base_ih phi Gamma C Delta tau rho delta b0 l0 wb wl r r' c t' b tv bv
       GC Hg HB Hcom Rt Rb Hb m' IHb)) as G.
  clear IHt IHb Ht Hb Gx Rx Hc.
  set (C' := ty_subst (up tau) (ty_dsubst delta C)) in *.
  pose proof HB as (Hb0 & Hl & Hl0 & Hl1 & _).
  pose proof (proj1 (proj2 Hg)) as HD.
  pose proof (glued_ty_line_wf _ _ _ _ _ _ (GC _ _ _ _ (glued_env_motive_s1 _ _ _ _ _ _ Hg))) as HC.
  pose proof (T_s1ind _ _ _ _ _ _ HC Hb0 Hl Hl0 Hl1 (proj1 (tm_eq_has_ty _ _ _ _ _ Hu))) as Hty.
  assert (Hs : forall w, shape_skel (shape_of C) = shape_skel (shape_of (ty_subst1 w C')))
    by (intros w; unfold C'; rewrite shape_of_subst1, shape_of_subst, shape_skel_of_dsubst; reflexivity).
  destruct n as [| m]; [apply rglued_bot; [symmetry; apply Hs | exact Hty] |].
  rewrite (vs1ind_hcom _ _ _ _ _ _ _ _ _ _ _ _ Ex).
  (* From the composition to the scrutinee it equals. *)
  pose proof (ty_eq_subst1_arg _ _ _ _ _ _ HD HC Hcom (E_sym _ _ _ _ _ Hu)) as Hty'.
  refine (rglued_tm_eq _ _ _ _ _ _ (Hs _) (rglued_conv _ _ _ _ _ _ _ (Hs _) (Hs _) (G m) Hty') _ Hty).
  apply E_sym, E_s1ind;
    [exact Hty | exact (TE_refl _ _ _ HC) | exact (E_refl _ _ _ _ Hb0) | exact (E_refl _ _ _ _ Hl) | exact Hu].
Qed.

(** The glued [s1ind] under a glued environment at a scrutinee glued at
    the circle, with GluingS1indNf.v's glued branches. *)
Corollary rglued_s1ind_env phi Gamma C Delta tau rho delta b0 l0 wb wl n x0 x :
  glued_wf_ty phi (TS1 :: Gamma) C -> gfree C -> glued_env phi Gamma Delta tau rho delta ->
  s1ind_branches (shape_of C) Delta (ty_subst (up tau) (ty_dsubst delta C)) b0 l0 wb wl ->
  glued SS1 Delta TS1 x0 x -> vrel x x ->
  rglued (shape_of C) Delta (ty_subst1 x0 (ty_subst (up tau) (ty_dsubst delta C)))
    (s1ind (ty_subst (up tau) (ty_dsubst delta C)) b0 l0 x0) (vs1ind n C rho delta wb wl x).
Proof.
  intros GC Hfree Hg HB Gx Rx.
  pose proof (Gx dvar) as G0; rewrite dctx_id, tm_dsubst_id in G0; destruct G0 as [_ Gs].
  exact (s1ind_ih_gs1 _ _ _ GC Hfree _ _ _ Gs _ _ _ _ _ _ _ n x Hg HB eq_refl Gx Rx).
Qed.
