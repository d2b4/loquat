(** The semantic rules of [unglue] in C4's completeness model (C4's
    Norm, part (n3d8f3), docs/plans/c4-norm.md): its congruence
    ([E_unglue], with [T_unglue] as its instance), its reading where
    the cofibration holds ([E_unglue_face]) and its β rule
    ([E_unglue_beta]) (NbeSemJudg.v states the judgments). Where the
    cofibration holds, an [unglue] is the equivalence's function
    applied; off it, the [unglue]s along the two equivalences
    interchange (NbeUnglueCross.v); and the [unglue] of a [glue] is
    related to its base by gluing (NbeGlueEval.v).

    Source: Written here, following C3's NbeSemUnglue.v
    (CartesianCircle), whose rules it restates; C3's file follows C2's
    and C1c's NbeSemSigma.v (CartesianPiSigma), whose rules of the
    projections and their β rules move the evaluated terms along the
    cofinal order to the computations of their parts; C1c's file
    follows Abel, Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU München, end of §4.4
    (p. 47). Departures: the relation at the Glue type is read from the
    derivation that relates the term ([cper_glue_off_iff]), and the
    premises of formation are taken at the levels their judgments
    chose (NbeSemGlueTy.v's [csem_glue_stage]); as in C3, the premises
    that Typing.v's rules leave to the components of the Glue type, the
    validity of [T] under the cofibration and of the base, are premises
    here.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Decision,
    CartesianInterval.Instances, CartesianInterval.Entailment,
    CartesianUniverses.NbeGlueEval, CartesianUniverses.ComGlueLaws,
    CartesianUniverses.NbeBeta, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeCofReadings, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeNeUnglue, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianInterval Require Import Decision Instances Entailment InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export NbeGlueEval.
From Loquat.CartesianUniverses Require Import ComGlueLaws NbeBeta NbeShiftLaws NbeCofReadings
  NbeSubstWk NbeNeUnglue.
Import ListNotations.

(** * Evaluated applications of an equivalence's function *)

(** An evaluated application of an equivalence's function is cofinal
    with the function applied. *)
Lemma ccof_eval_fun_app f t rho delta : cereg rho ->
  ccof (ceval (app (equiv_fun f) t) rho delta) (capp (cfst (ceval f rho delta)) (ceval t rho delta)).
Proof.
  intros G; eapply ccof_trans; [apply ccof_eval_app, G |].
  apply ccof_app; [apply creg_eval, G | apply creg_fst, creg_eval, G | apply creg_eval, G
                  | apply creg_eval, G | apply ccof_eval_fst, G | apply ccof_refl].
Qed.

(** * [unglue] and its congruence *)

Theorem csem_unglue phi Gamma a a' T f f' B g g' :
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  csem_wf_ty (a :: phi) Gamma T -> csem_wf_ty phi Gamma B ->
  csem_tm_eq (a :: phi) Gamma f f' (equiv T B) -> csem_tm_eq phi Gamma g g' (TGlue a T f B) ->
  csem_tm_eq phi Gamma (unglue a f g) (unglue a' f' g') B.
Proof.
  intros Ha Ha' HT HB Hf Hg; split; [exact HB |].
  destruct HT as (_ & lT & HT); destruct HB as (HG & lB & HB).
  intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst].
  pose proof (proj2 Hg _ _ _ _ _ Hs G G' E) as Pg; cbn [ty_subst] in Pg.
  destruct (cper_reg _ _ _ _ _ Pg) as (Rg & Rg').
  refine (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
            (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ G))
            (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ G')) _).
  destruct (decide [] (csubst delta a)) eqn:Ed.
  - assert (Ed' : decide [] (csubst delta a') = true)
      by (rewrite <- (decide_entails_iff phi a a' delta Hs Ha Ha'); exact Ed).
    assert (Hsa : Instances.sat delta (a :: phi))
      by (apply sat_cons; [exact Hs | apply decide_sound, Ed]).
    pose proof (proj2 Hf _ _ _ _ _ Hsa G G' E) as Pf; rewrite ty_subst_equiv in Pf.
    pose proof (cper_equiv_app _ _ _ _ _ _ _ _ G Pf (proj1 (cper_glue_on _ _ _ _ _ _ _ _ G Ed) Pg)) as P.
    refine (cper_ccof _ _ _ _ _ _ _ G _ _ _ _ P);
      first [apply ccof_sym, ccof_unglue_on; first [assumption | apply creg_eval; assumption]
            | apply creg_unglue; first [assumption | apply creg_eval; assumption]].
  - pose proof Pg as (l & R & D & _).
    destruct (proj1 (cper_glue_off_iff _ _ _ _ _ _ _ _ _ _ G Ed D) Pg) as (_ & _ & PB & PT).
    destruct (csem_glue_stage phi Gamma a a' T T f f' B lT Ha Ha' HG HT Hf _ _ _ _ _ Hs G G' E)
      as (Dd & _ & FF).
    pose proof (cteq_refl _ _ _ _ _ _ _ G G' (HB _ _ _ _ _ Hs G G' E)) as BB0.
    exact (cper_cung_cross_l _ _ _ _ _ _ _ _ _ _ _ G G' BB0 Dd FF _ _ Rg Rg' PB PT).
Qed.

(** * [unglue] where the cofibration holds *)

Theorem csem_unglue_face phi Gamma a T f B g :
  csem_wf_ty phi Gamma B -> csem_has_ty (a :: phi) Gamma f (equiv T B) ->
  csem_has_ty phi Gamma g (TGlue a T f B) -> entails phi a ->
  csem_tm_eq phi Gamma (unglue a f g) (app (equiv_fun f) g) B.
Proof.
  intros HB Hf Hg Ha; split; [exact HB |].
  intros delta tau rho tau' rho' Hs G G' E.
  assert (Ed : decide [] (csubst delta a) = true)
    by apply decide_complete, (sat_entails _ _ _ Hs Ha).
  assert (Hsa : Instances.sat delta (a :: phi))
    by (apply sat_cons; [exact Hs | apply decide_sound, Ed]).
  pose proof (proj2 Hg _ _ _ _ _ Hs G G' E) as Pg; cbn [ty_subst] in Pg.
  destruct (cper_reg _ _ _ _ _ Pg) as (Rg & Rg').
  pose proof (proj2 Hf _ _ _ _ _ Hsa G G' E) as Pf; rewrite ty_subst_equiv in Pf.
  pose proof (cper_equiv_app _ _ _ _ _ _ _ _ G Pf (proj1 (cper_glue_on _ _ _ _ _ _ _ _ G Ed) Pg)) as P.
  cbn [tm_subst]; unfold equiv_fun.
  refine (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G') _
            (ccof_sym _ _ (ccof_eval_fun_app _ _ _ _ G')) P).
  eapply ccof_trans; [apply ccof_sym, ccof_unglue_on; [exact Ed | apply creg_eval, G | exact Rg] |].
  apply ccof_sym, ccof_eval_unglue, G.
Qed.

(** * [unglue] of [glue] *)

(** The premise of the β rule, read at a later stage where the
    cofibration holds. *)
Lemma cper_fun_app_shift phi Gamma a f t u B delta tau rho tau' rho' sigma :
  csem_tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B -> csem_ctx phi Gamma ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  decide [] (csubst (dcomp sigma delta) a) = true ->
  cper (ty_subst tau B) (cenv_shift sigma rho) (dcomp sigma delta)
    (capp (cfst (ceval (tm_subst tau f) (cenv_shift sigma rho) (dcomp sigma delta)))
       (comp_shift sigma (ceval (tm_subst tau t) rho delta)))
    (comp_shift sigma (ceval (tm_subst tau' u) rho' delta)).
Proof.
  intros Hfu HG Hs G G' E Es.
  assert (Hsa : Instances.sat (dcomp sigma delta) (a :: phi))
    by (apply sat_cons; [apply (sat_comp _ sigma _ Hs) | apply decide_sound, Es]).
  pose proof (proj2 Hfu _ _ _ _ _ Hsa (cereg_shift sigma _ G) (cereg_shift sigma _ G')
                (csem_shift _ _ _ _ _ _ _ sigma HG Hs G G' E)) as P.
  cbn [tm_subst] in P.
  refine (cper_r_eq _ _ _ _ _ _ (cereg_shift sigma _ G) (creg_shift _ _ (creg_eval _ _ _ G'))
            (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G')) _).
  refine (cper_l_ccof _ _ _ _ _ _ (cereg_shift sigma _ G) _ _ P).
  - apply creg_app; [apply creg_fst, creg_eval, cereg_shift, G | apply creg_shift, creg_eval, G].
  - eapply ccof_trans; [apply (ccof_eval_fun_app (tm_subst tau f)), cereg_shift, G |].
    apply ccof_app;
      [apply creg_fst, creg_eval, cereg_shift, G | apply creg_fst, creg_eval, cereg_shift, G
      | apply creg_eval, cereg_shift, G | apply creg_shift, creg_eval, G | apply ccof_refl
      | apply ccof_comp_eq, comp_eq_sym, comp_eq_shift_eval, G].
Qed.

Theorem csem_unglue_beta phi Gamma a f B t u :
  csem_wf_ty phi Gamma B -> csem_has_ty phi Gamma u B ->
  csem_tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
  csem_tm_eq phi Gamma (unglue a f (glue a t u)) u B.
Proof.
  intros HB Hu Hfu; split; [exact HB |].
  destruct HB as (HG & lB & HB).
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (HB _ _ _ _ _ Hs G G' E) as BB0.
  pose proof (cteq_refl _ _ _ _ _ _ _ G G' BB0) as BB.
  pose proof (proj2 Hu _ _ _ _ _ Hs G G' E) as Pu.
  cbn [tm_subst].
  apply (cper_l_ccof _ _ _
           (cunglue a rho delta (ceval (tm_subst tau f) rho delta)
              (ceval (glue a (tm_subst tau t) (tm_subst tau u)) rho delta)));
    [exact G | apply creg_eval, G | apply ccof_sym, ccof_eval_unglue, G |].
  apply (cper_unglue_glue lB); [exact G | exact G | exact G | exact BB
                               | exact (cper_refl_r _ _ _ _ _ G Pu) | reflexivity | |].
  - intros sigma Es; exact (cper_fun_app_shift _ _ _ _ _ _ _ _ _ _ _ _ _ Hfu HG Hs G G' E Es).
  - intros sigma _; exact (cper_shift _ _ _ _ _ sigma G Pu).
Qed.

(** * Examples *)

(** The [unglue] of a [glue] along [0 = 1], which never holds, is its
    base. *)
Example csem_unglue_glue_never f t :
  csem_tm_eq [] [] (unglue (ceq d0 d1) f (glue (ceq d0 d1) t ttrue)) ttrue TBool.
Proof.
  assert (Hb : entails [ceq d0 d1] cbot)
    by (apply (entails_bot01 _ d0); [apply Entailment.E_refl | apply entails_head]).
  apply csem_unglue_beta;
    [apply csem_bool, csem_ctx_nil | apply csem_true, csem_ctx_nil
    | apply csem_tm_absurd; [apply csem_ctx_nil | exact Hb]].
Qed.
