(** The semantic rules of [if] in C4's completeness model (C4's Norm,
    part (n3d8d5a), docs/plans/c4-norm.md): congruence and the two
    computation rules (NbeSemJudg.v states the judgments).

    Source: Written here, following C3's NbeSemIf.v (CartesianCircle),
    its rules named above. C3's file follows C2's and C1c's, after
    Abel, Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU München, §3.7 (p. 32),
    whose recursor on the natural numbers computes by its rules on a
    canonical argument and is a reflected neutral on a neutral one, and
    §4.5 (p. 47), whose candidate spaces relate reflected neutrals.
    Congruence decides stage by stage, by reflection (NbeCperStat.v's
    [cper_reflect]), between the cases of NbeSemIfStage.v. In the
    computation rules the scrutinee is a constant, so [if] reads its
    branch at a fuel uniform in the stage and is cofinal with it
    (NbeNeIf.v). Departure: the motive is taken at one level for both
    its judgment and its left reflexive instance, the larger of the two
    that [csem_ty_eq] chooses, at which the neutral [if]s are read.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianUniverses Require Export NbeSemIfStage.
From Loquat.CartesianUniverses Require Import SubstLaws.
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
  destruct (proj2 HC) as (l1 & H1); destruct (proj2 (csem_ty_wf_l _ _ _ _ HC)) as (l2 & H2).
  pose proof (csem_ty_lvl_cumu _ _ _ (Nat.max l1 l2) _ _ (Nat.le_max_l _ _) H1) as HCm.
  pose proof (csem_ty_lvl_cumu _ _ _ (Nat.max l1 l2) _ _ (Nat.le_max_r _ _) H2) as HCl.
  pose proof (csem_tm_trans _ _ _ _ _ _ Hu (csem_tm_sym _ _ _ _ _ Hu)) as Huu.
  split.
  - split; [exact (proj1 (proj1 Hu)) |]; exists (Nat.max l1 l2);
      intros delta tau rho tau' rho' Hs G G' E.
    rewrite !ty_subst_subst1, !ty_subst1_up.
    exact (cmot_scons _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs G G' E
             (if_scrut _ _ _ _ Huu _ _ _ _ _ Hs G G' E)).
  - intros delta tau rho tau' rho' Hs G G' E.
    rewrite ty_subst_subst1, ty_subst1_up; cbn [tm_subst].
    pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hu)) Hs) G G' E) as El.
    apply (cper_reflect (Nat.max l1 l2)); [exact G | | apply creg_eval, G | apply creg_eval, G' |].
    { exact (cmot_scons _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs G G El
               (if_scrut _ _ _ _ Huu _ _ _ _ _ Hs G G El)). }
    intros sigma.
    destruct (proj1 (cper_bool_iff _ _ _ _ G) (if_scrut _ _ _ _ Hu _ _ _ _ _ Hs G G' E))
      as (_ & _ & _ & _ & Hsame).
    destruct (Hsame sigma) as (t & Hc & Hc').
    assert (D : t = ttrue \/ t = tfalse \/ ~ (t = ttrue \/ t = tfalse))
      by (destruct t; first [left; reflexivity | right; left; reflexivity
                             | right; right; intros [H | H]; discriminate]).
    destruct D as [-> | [-> | D]].
    + right; exact (if_stage_const _ _ _ _ _ _ _ _ _ _ _ HCl Hu Hv1 Hv2 _ _ _ _ _ Hs G G' E sigma
                      ttrue v1 v1' (or_introl (conj eq_refl (conj eq_refl eq_refl))) Hc Hc').
    + right; exact (if_stage_const _ _ _ _ _ _ _ _ _ _ _ HCl Hu Hv1 Hv2 _ _ _ _ _ Hs G G' E sigma
                      tfalse v2 v2' (or_intror (conj eq_refl (conj eq_refl eq_refl))) Hc Hc').
    + left; exact (if_stage_ne _ _ _ _ _ _ _ _ _ _ _ HCm HCl Hu Hv1 Hv2 _ _ _ _ _ Hs G G' E sigma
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

(** * Examples *)

(** At the empty context, [if] over the constant family [bool] at
    [true] with branches [false] and [true] equals [false]. *)
Example csem_if_true_bool :
  csem_tm_eq [] [] (tif TBool ttrue tfalse ttrue) tfalse (ty_subst1 ttrue TBool).
Proof.
  apply csem_if_true.
  assert (HB : csem_wf_ty [] [TBool] TBool)
    by (apply csem_bool, csem_ctx_cons; [apply csem_ctx_nil | apply csem_bool, csem_ctx_nil]).
  apply csem_if; [exact HB | apply csem_true, csem_ctx_nil | apply csem_false, csem_ctx_nil
                  | apply csem_true, csem_ctx_nil].
Qed.
