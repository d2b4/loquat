(** The Kan clause at codes of Glue types in C4's completeness model
    (C4's Norm, part (n3d8h3e), docs/plans/c4-norm.md). A Glue code reads
    its part where its cofibration holds, so it has the clause of its
    part, which the relation at [TU l] holds ([urel], NbePer.v); off its
    cofibration it is NbeKanUGlueOff.v's [ucl_glue_off], from the base's
    judgment at every later stage and the part's where the cofibration
    holds. The equivalence asks nothing.

    Source: Written here, after NbeKanCodePi.v's [csem_kan_cpi] and
    NbeSemCodesGlue.v's [csem_cglue_face]; C3 (CartesianCircle) has no
    universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanCodeLift,
    CartesianUniverses.NbeKanUGlueOff, CartesianUniverses.NbeSemCodesGlue,
    CartesianUniverses.NbeKanLineEl, CartesianUniverses.NbeGlueReadings,
    CartesianUniverses.NbeReach, CartesianUniverses.NbeNeApp,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanCodeLift.
From Loquat.CartesianUniverses Require Import NbeKanUGlueOff NbeSemCodesGlue NbeKanLineEl NbeGlueReadings NbeReach NbeNeApp.
Import ListNotations.

Lemma ucl_cglue phi Gamma l c t f b tau R D :
  csem_has_ty phi Gamma b (TU l) -> csem_has_ty (c :: phi) Gamma t (TU l) ->
  Instances.sat D phi -> cereg R -> csub_per Gamma D tau R tau R ->
  ucl (teq l) (ceval (tm_subst tau (cglue c t f b)) R D).
Proof.
  intros Hb Ht Hs G E; cbn [tm_subst].
  pose proof (proj1 (proj1 Hb)) as HG.
  assert (K : forall s, Instances.sat (dcomp s D) phi /\ cereg (cenv_shift s R) /\
                csub_per Gamma (dcomp s D) tau (cenv_shift s R) tau (cenv_shift s R)).
  { intros s; destruct (reach_csub _ _ HG _ _ _ _ _ _ Hs G E (kreach_shift _ _ _ s _ _ _ (kreach_refl _ _ _))) as (S1 & G1 & _ & E1).
    exact (conj S1 (conj G1 E1)). }
  destruct (decide [] (csubst D c)) eqn:Ed.
  - pose proof (creg_eval (tm_subst tau t) _ D G) as CT.
    pose proof (creg_eval (cglue c (tm_subst tau t) (tm_subst tau f) (tm_subst tau b)) R D G) as CX.
    assert (Ed1 : decide [] (csubst (dcomp dvar D) c) = true)
      by (rewrite <- Ed; f_equal; apply csubst_seq, dcomp_id_l).
    assert (F : ccof (ceval (tm_subst tau t) R D) (ceval (cglue c (tm_subst tau t) (tm_subst tau f) (tm_subst tau b)) R D)).
    { refine (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ CT))) _).
      refine (ccof_trans _ _ _ (ccof_sym _ _ (ccof_cglue_on c _ _ _ R D G dvar Ed1)) _).
      exact (ccof_comp_eq _ _ (comp_eq_shift_dvar _ CX)). }
    pose proof (proj2 Ht _ _ _ _ _ (Instances.sat_cons _ _ _ Hs (decide_sound _ _ Ed)) G G E) as P.
    destruct (proj1 (cper_univ_iff _ _ _ _ _) P) as (_ & _ & _ & _ & U & _).
    exact (ucl_cof _ _ _ CT CX F (ucl_of_ukel _ _ _ CT CT (comp_eq_refl _) U)).
  - apply (ucl_glue_off l c _ _ _ R D G Ed).
    + intros s; destruct (K s) as (S1 & G1 & E1).
      pose proof (proj2 Hb _ _ _ _ _ S1 G1 G1 E1) as H; cbn [ty_subst] in H.
      eexists; exact (cper_univ_move _ _ _ R D _ _ H).
    + intros s Ed'; destruct (K s) as (S1 & G1 & E1).
      pose proof (proj2 Ht _ _ _ _ _ (Instances.sat_cons _ _ _ S1 (decide_sound _ _ Ed')) G1 G1 E1) as H; cbn [ty_subst] in H.
      eexists; exact (cper_univ_move _ _ _ R D _ _ H).
Qed.

(** The clause at a Glue code, from the judgments of its base and of its
    part where its cofibration holds. *)
Theorem csem_kan_cglue phi Gamma l c t f b :
  csem_has_ty phi Gamma b (TU l) -> csem_has_ty (c :: phi) Gamma t (TU l) ->
  csem_kan phi Gamma l (cglue c t f b).
Proof.
  intros Hb Ht delta tau rho tau' rho' Hs G G' E xi s.
  pose proof (proj1 (proj1 Hb)) as HG.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs) G G' E) as E0.
  destruct (csem_kripke _ _ _ _ _ _ _ xi s HG Hs G G E0) as (S1 & G1 & _ & E1).
  refine (ucl_ext _ _ _ (creg_eval _ _ _ G1) (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G)))
    (comp_eq_sym _ _ (comp_eq_eval_kripke _ _ _ _ _ G)) _).
  exact (ucl_cglue _ _ _ _ _ _ _ _ _ _ Hb Ht S1 G1 E1).
Qed.

(** * Examples *)

(** The clause at a Glue code over the code of [bool], whatever its
    equivalence. *)
Example csem_kan_cglue_bool phi Gamma l c f :
  csem_has_ty phi Gamma (cbool l) (TU l) -> csem_has_ty (c :: phi) Gamma (cbool l) (TU l) ->
  csem_kan phi Gamma l (cglue c (cbool l) f (cbool l)).
Proof. apply csem_kan_cglue. Qed.
