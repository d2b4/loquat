(** Computability of the dependent eliminator of booleans for open
    terms of C3: at each stage, [if] is computable where its scrutinee
    is [true] or [false], and equal to a neutral form where its
    scrutinee is neutral, with its motive and branches normalized.

    Source: Written here, following C2's OpenIf.v (CartesianGlue), whose
    statement and proof hold unchanged over C3's judgments but for the
    pattern of an inversion; through it, following C1c's OpenIf.v
    (CartesianPiSigma), whose proof this restates for C2, keeping its
    departures (the result type and the motive's instances at [true] and
    [false] are computable by hypothesis), and through it Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, Lemma 4.10
    (p. 19), for [natrec]. Departure from C1c's: the branches' normal
    forms move to the shape of the motive's normal form, which is below
    the motive's own (ReflectionTypes.v's [nf_shape_le]).

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenSubst, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenSubst.
Import ListNotations.

Lemma ocomp_if Delta C u v1 v2 :
  wf_ctx [] Delta -> wf_ty [] (TBool :: Delta) C ->
  (forall delta, ocompty (TBool :: dctx delta Delta) (ty_dsubst delta C)) ->
  ocompty Delta (ty_subst1 u C) -> ocompty Delta (ty_subst1 ttrue C) ->
  ocompty Delta (ty_subst1 tfalse C) -> ocomp Delta TBool u ->
  ocomp Delta (ty_subst1 ttrue C) v1 -> ocomp Delta (ty_subst1 tfalse C) v2 ->
  ocomp Delta (ty_subst1 u C) (tif C u v1 v2).
Proof.
  intros HD HCw HC HCu HCt HCf Hu H1 H2.
  pose proof (ocomp_typed _ _ _ Hu) as Hu'.
  pose proof (ocomp_typed _ _ _ H1) as H1'.
  pose proof (ocomp_typed _ _ _ H2) as H2'.
  apply reflect; [exact HCu | now apply T_if |]; intros delta.
  cbn [tm_dsubst]; rewrite ty_dsubst_subst1.
  pose proof (wf_ctx_dsubst delta _ HD) as HDd.
  pose proof (wf_ty_dsubst delta _ _ HCw) as HCd; cbn [map] in HCd.
  pose proof (has_ty_dsubst delta _ _ _ Hu') as Hud.
  pose proof (ocompty_dsubst delta _ _ HCu) as HCud; rewrite ty_dsubst_subst1 in HCud.
  pose proof (ocomp_dsubst delta _ _ _ H1) as H1d; rewrite ty_dsubst_subst1 in H1d.
  pose proof (ocomp_dsubst delta _ _ _ H2) as H2d; rewrite ty_dsubst_subst1 in H2d.
  cbn [tm_dsubst] in H1d, H2d.
  pose proof (ocompty_dsubst delta _ _ HCt) as HCtd; rewrite ty_dsubst_subst1 in HCtd.
  pose proof (ocompty_dsubst delta _ _ HCf) as HCfd; rewrite ty_dsubst_subst1 in HCfd.
  assert (Hif : has_ty [] (dctx delta Delta)
                  (tif (ty_dsubst delta C) (tm_dsubst delta u)
                     (tm_dsubst delta v1) (tm_dsubst delta v2))
                  (ty_subst1 (tm_dsubst delta u) (ty_dsubst delta C)))
    by (apply T_if; [exact HCd | exact Hud | exact (ocomp_typed _ _ _ H1d)
                    | exact (ocomp_typed _ _ _ H2d)]).
  destruct Hu as [_ Hu]; destruct (Hu delta) as (w & Hw & Huw).
  (* A branch, where the scrutinee is a constant [c]. *)
  assert (Hbranch : forall c v,
    tm_eq [] (dctx delta Delta) (tm_dsubst delta u) c TBool ->
    ocomp (dctx delta Delta) (ty_subst1 c (ty_dsubst delta C)) (tm_dsubst delta v) ->
    tm_eq [] (dctx delta Delta)
      (tif (ty_dsubst delta C) c (tm_dsubst delta v1) (tm_dsubst delta v2))
      (tm_dsubst delta v) (ty_subst1 c (ty_dsubst delta C)) ->
    ocomp (dctx delta Delta) (ty_subst1 (tm_dsubst delta u) (ty_dsubst delta C))
      (tif (ty_dsubst delta C) (tm_dsubst delta u) (tm_dsubst delta v1)
         (tm_dsubst delta v2))).
  { intros c v Huc Hv Hred.
    assert (Hty : ty_eq [] (dctx delta Delta) (ty_subst1 (tm_dsubst delta u) (ty_dsubst delta C))
                    (ty_subst1 c (ty_dsubst delta C)))
      by exact (ty_eq_subst1_arg _ _ _ _ _ _ HDd HCd Hud Huc).
    apply ocomp_tm_eq with (tm_dsubst delta v); [exact HCud | | | exact Hif].
    - apply (ocomp_conv _ _ _ _ HDd (TE_sym _ _ _ _ Hty) Hv).
    - apply E_sym, E_trans with (tif (ty_dsubst delta C) c (tm_dsubst delta v1)
                                   (tm_dsubst delta v2)).
      + apply E_if; [now apply TE_refl | exact Huc
          | apply E_refl, (ocomp_typed _ _ _ H1d) | apply E_refl, (ocomp_typed _ _ _ H2d)].
      + apply E_conv with (ty_subst1 c (ty_dsubst delta C)); [exact Hred | apply TE_sym, Hty]. }
  inversion Hw as [| | n Hn | | | | | | | | |]; subst.
  - left; apply (Hbranch ttrue v1 Huw H1d), E_if_true, T_if;
      [exact HCd | apply T_true, HDd | exact (ocomp_typed _ _ _ H1d) | exact (ocomp_typed _ _ _ H2d)].
  - left; apply (Hbranch tfalse v2 Huw H2d), E_if_false, T_if;
      [exact HCd | apply T_false, HDd | exact (ocomp_typed _ _ _ H1d) | exact (ocomp_typed _ _ _ H2d)].
  - right.
    destruct (reify_ty _ _ (HC delta)) as (N & HN & HsN & HCN).
    destruct (reify _ _ _ HCtd H1d) as (n1 & Hn1 & Hv1).
    destruct (reify _ _ _ HCfd H2d) as (n2 & Hn2 & Hv2).
    exists (tif N w n1 n2); split.
    + unfold ty_subst1 in Hn1, Hn2; rewrite shape_of_subst in Hn1, Hn2.
      constructor; [exact HN | exact Hn | exact (nf_shape_le _ _ _ HsN Hn1)
        | exact (nf_shape_le _ _ _ HsN Hn2)].
    + now apply E_if.
Qed.
