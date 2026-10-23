(** The semantic equation of Kan composition at Glue types in C3's
    completeness model: [E_com_glue]. Composition at a Glue line is
    evaluated stage by stage, as composition in [T] where the
    cofibration holds along the line and as the aligned composition
    [com_glue] elsewhere (decision of 2026-10-22, backlog), so at every
    stage it is glued to the aligned composition (NbeKanGlue.v's
    [gk_left]). The hypotheses of [gk_left] are those that
    [ckan_line_glue] (NbeKanLineGlueAll.v) builds from the Glue line's
    parts, which the equation takes as premises: its [T] valid under the
    cofibration, its [B] valid, and its [f] an equivalence at every
    substitution of dimensions. A Glue line valid at every substitution
    of dimensions ([ckv]) does not keep them where its cofibration
    holds under [φ].

    Source: Written here, following C2's NbeSemComGlue.v (CartesianGlue),
    unchanged; C2's file is written here, following C2's NbeSemCom.v and
    NbeKanLineGlueAll.v, for the equation of [com] at Glue types of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.11 (p. 449), read
    in the completeness model (NbeSemJudg.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeSemCom, CartesianCircle.NbeKanGlue,
    CartesianCircle.NbeKanLineGlueAll, CartesianCircle.NbeKanLineGlueOff,
    CartesianCircle.NbeKanValidDsubst, CartesianCircle.NbeSemPath,
    CartesianCircle.NbeSemEquiv,
    CartesianCircle.ContextLaws, CartesianCircle.ComGlueLaws,
    CartesianCircle.SyntaxLaws, CartesianInterval.Decision,
    CartesianInterval.Instances, CartesianInterval.Entailment, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianInterval Require Instances Entailment.
From Loquat.CartesianCircle Require Export NbeSemCom.
From Loquat.CartesianCircle Require Import NbeKanGlue NbeKanLineGlueAll NbeKanLineGlueOff
  NbeKanValidDsubst NbeSemPath NbeSemEquiv ContextLaws ComGlueLaws.
From Loquat.CartesianCircle Require SyntaxLaws.
Import ListNotations.

(** * The equation *)

Theorem csem_com_glue phi Gamma a T f B r r' c t b :
  csv (cshift_ctx phi) (dshift_ctx Gamma) (TGlue a T f B) (TGlue a T f B) ->
  ckv (a :: cshift_ctx phi) (dshift_ctx Gamma) T T ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) B B ->
  (forall zeta, csem_tm_eq (map (csubst zeta) (a :: cshift_ctx phi)) (dctx zeta (dshift_ctx Gamma))
     (tm_dsubst zeta f) (tm_dsubst zeta f) (ty_dsubst zeta (equiv T B))) ->
  csem_has_ty (cshift c :: cshift_ctx phi) (dshift_ctx Gamma) t (TGlue a T f B) ->
  csem_has_ty phi Gamma b (ty_dsubst1 r (TGlue a T f B)) ->
  csem_tm_eq (c :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r (TGlue a T f B)) ->
  csem_tm_eq phi Gamma (com (TGlue a T f B) r r' c t b) (com_glue a T f B r r' c t b)
    (ty_dsubst1 r' (TGlue a T f B)).
Proof.
  intros HG HT HB Hf Ht Hb Htb; split; [exact (csv_wf_dsubst1 _ _ _ _ r' HG) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (com_line_sat _ _ Hs) as Hl; pose proof (com_line_sub _ _ _ _ _ _ G G' E) as El.
  assert (Hc : entails (c :: phi) c) by (apply E_hyp; left; reflexivity).
  pose proof (csem_com_prem _ _ _ _ r r r' r' c c _ _ _ _ _ _ _ _ _ (csv_id _ _ _ _ HG)
    (Entailment.E_refl _ _) (Entailment.E_refl _ _) Hc Hc Ht Hb Htb Hs G G' E) as P; cbn [ty_subst] in P.
  pose proof (fun zeta => ckan_line_ckv _ _ _ _ (ckv_dsubst _ zeta _ _ _ HT)) as KT.
  pose proof (fun zeta => ckan_line_ckv _ _ _ _ (ckv_dsubst _ zeta _ _ _ HB)) as KB.
  specialize (Hf dvar); rewrite map_csubst_id, dctx_id, !SyntaxLaws.tm_dsubst_id,
    SyntaxLaws.ty_dsubst_id in Hf.
  assert (H : ic_hyps a (ty_subst (dlift tau) T) (tm_subst (dlift tau) f) (ty_subst (dlift tau) B)
    a (ty_subst (dlift tau') T) (tm_subst (dlift tau') f) (ty_subst (dlift tau') B) rho rho' delta
    r r r' r' c c (tm_subst (dlift tau) t) (tm_subst (dlift tau') t) (tm_subst tau b) (tm_subst tau' b)).
  { split; [exact P | split; [| split; [reflexivity |]]].
    - intros sigma x; exact (proj2 (ckv_eq _ _ _ _ HB) _ _ _ _ _ (Hl sigma x) (cereg_shift _ _ G)
        (cereg_shift _ _ G') (El sigma x)).
    - intros sigma x Ha; rewrite <- ty_subst_equiv.
      exact (proj2 Hf _ _ _ _ _ (Instances.sat_cons _ _ _ (Hl sigma x) (decide_sound _ _ Ha))
        (cereg_shift _ _ G) (cereg_shift _ _ G') (El sigma x)). }
  pose proof (gk_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H
    (ckan_line_later_dup _ _ _ _ _ _ _ G G' Hl El _ _ _ (KT (dup dshift)))
    (ckan_line_later _ _ _ _ _ _ _ G G' Hl El _ _ _ (ckan_line_dvar _ _ _ _ KT))
    (ic_kan_line _ _ _ _ _ _ _ G G' Hl El _ _ _ _ _ _ _ _ (ckv_eq _ _ _ _ HT) (ckv_eq _ _ _ _ HB)
       KT KB _ _ _ _ _ _ _ _ _ _ H)
    (fun s _ => let (Hs1, Ht1) := line_shift _ _ _ _ _ _ _ G G' Hl El s in
       ic_kan_line _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') Hs1 Ht1
         _ _ _ _ _ _ _ _ (ckv_eq _ _ _ _ HT) (ckv_eq _ _ _ _ HB) KT KB _ _ _ _ _ _ _ _ _ _
         (ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' H))) as C.
  rewrite tm_subst_com_glue; cbn [tm_subst].
  apply (proj1 (cper_line_dsubst1 r' _ delta tau rho _ _ G)), (proj1 (cper_ty1 _ _ _ _ _ _ G)).
  exact C.
Qed.
