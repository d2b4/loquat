(** The semantic rules of [if] in C2's completeness model: congruence
    and the two computation rules (NbeSemJudg.v states the judgments).

    Source: Written here, following C1c's NbeSemIf.v (CartesianPiSigma),
    unchanged but for its imports, since C2's completeness model keeps
    C1c's laws, with Glue cases, under the names its proofs use. C1c's
    file follows Abel, Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU München, §3.7 (p. 32),
    whose recursor on the natural numbers computes by its rules on a
    canonical argument and is a reflected neutral on a neutral one, and
    §4.5 (p. 47), whose candidate spaces relate reflected neutrals.
    Congruence decides stage by stage, by reflection (NbeGlue.v),
    between the cases of NbeSemIfStage.v. In the computation rules the
    scrutinee is a constant, so [if] reads its branch at a fuel uniform
    in the stage and is cofinal with it (NbeNeIf.v).

    System: CartesianGlue. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export NbeSemIfStage.
From Loquat.CartesianGlue Require Import SubstLaws.
Import ListNotations.

(** Congruence: related motives, scrutinees and branches give related
    [if]s, at the motive's instance at the left scrutinee. *)
Theorem csem_if phi Gamma C C' u u' v1 v1' v2 v2' :
  csem_ty_eq phi (TBool :: Gamma) C C' -> csem_tm_eq phi Gamma u u' TBool ->
  csem_tm_eq phi Gamma v1 v1' (ty_subst1 ttrue C) ->
  csem_tm_eq phi Gamma v2 v2' (ty_subst1 tfalse C) ->
  csem_tm_eq phi Gamma (tif C u v1 v2) (tif C' u' v1' v2') (ty_subst1 u C).
Proof.
  intros HC Hu Hv1 Hv2.
  pose proof (csem_tm_trans _ _ _ _ _ _ Hu (csem_tm_sym _ _ _ _ _ Hu)) as Huu.
  pose proof (csem_ty_wf_l _ _ _ _ HC) as HCl.
  split.
  - split; [exact (proj1 (proj1 Hu)) |]; intros delta tau rho tau' rho' Hs G G' E.
    rewrite !ty_subst_subst1, !ty_subst1_up.
    exact (csem_motive_scons _ _ _ _ _ _ _ _ _ _ _ _ HCl Hs G G' E
             (if_scrut _ _ _ _ Huu _ _ _ _ _ Hs G G' E)).
  - intros delta tau rho tau' rho' Hs G G' E.
    rewrite ty_subst_subst1, ty_subst1_up; cbn [tm_subst].
    pose proof (csub_per_refl_l _ _ _ _ _ _ (proj1 (proj1 Hu) _ Hs) G G' E) as El.
    apply crefl; [exact G | | apply creg_eval, G | apply creg_eval, G' |].
    { exact (csem_motive_scons _ _ _ _ _ _ _ _ _ _ _ _ HCl Hs G G El
               (if_scrut _ _ _ _ Huu _ _ _ _ _ Hs G G El)). }
    intros sigma.
    destruct (if_scrut _ _ _ _ Hu _ _ _ _ _ Hs G G' E) as (_ & _ & _ & _ & Hsame).
    destruct (Hsame sigma) as (t & Hc & Hc').
    assert (D : t = ttrue \/ t = tfalse \/ ~ (t = ttrue \/ t = tfalse))
      by (destruct t; first [left; reflexivity | right; left; reflexivity
                             | right; right; intros [H | H]; discriminate]).
    destruct D as [-> | [-> | D]].
    + right; exact (if_stage_const _ _ _ _ _ _ _ _ _ _ HC Hu Hv1 Hv2 _ _ _ _ _ Hs G G' E sigma
                      ttrue v1 v1' (or_introl (conj eq_refl (conj eq_refl eq_refl))) Hc Hc').
    + right; exact (if_stage_const _ _ _ _ _ _ _ _ _ _ HC Hu Hv1 Hv2 _ _ _ _ _ Hs G G' E sigma
                      tfalse v2 v2' (or_intror (conj eq_refl (conj eq_refl eq_refl))) Hc Hc').
    + left; exact (if_stage_ne _ _ _ _ _ _ _ _ _ _ HC Hu Hv1 Hv2 _ _ _ _ _ Hs G G' E sigma
                     t D Hc Hc').
Qed.

(** * The computation rules *)

Lemma csem_if_const phi Gamma C v1 v2 t v A :
  t = ttrue /\ v = v1 \/ t = tfalse /\ v = v2 ->
  csem_has_ty phi Gamma (tif C t v1 v2) A -> csem_tm_eq phi Gamma (tif C t v1 v2) v A.
Proof.
  intros Hv (HA & H); split; [exact HA |]; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (H _ _ _ _ _ Hs G G' E) as H1; revert H1; cbn [tm_subst].
  replace (tm_subst tau' t) with t by (destruct Hv as [(-> & _) | (-> & _)]; reflexivity).
  replace (tm_subst tau t) with t by (destruct Hv as [(-> & _) | (-> & _)]; reflexivity).
  intros H1; refine (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') _ H1).
  apply ccof_if_const; [exact G' |].
  destruct Hv as [(-> & ->) | (-> & ->)]; [left | right]; split; reflexivity.
Qed.

Theorem csem_if_true phi Gamma C v1 v2 :
  csem_has_ty phi Gamma (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
  csem_tm_eq phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C).
Proof. apply csem_if_const; left; split; reflexivity. Qed.

Theorem csem_if_false phi Gamma C v1 v2 :
  csem_has_ty phi Gamma (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
  csem_tm_eq phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C).
Proof. apply csem_if_const; right; split; reflexivity. Qed.
