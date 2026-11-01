(** The semantic rules of [glue] in C2-Plain's completeness model: its
    congruence ([E_glue], with [T_glue] as its instance), its reading
    where the cofibration holds ([E_glue_face]) and η for Glue types
    ([E_glue_eta]) (NbeSemJudg.v states the judgments). Where the
    cofibration holds, a [glue] is its part; off it, the [unglue]s of
    two related [glue]s relate to the base of either, by gluing
    (NbeGlueEval.v), and the parts relate at the later stages where the
    cofibration holds.

    Source: Written here, following C2's NbeSemGlue.v (CartesianGlue)
    for the fragment. C2's file follows C1c's NbeSemSigma.v
    (CartesianPiSigma), whose rules of pairs and η relate a pair
    through its projections, as these relate a [glue] through its
    [unglue] and its part, after Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, end of §4.4 (p. 47). Departures from C2:
    - The premise of [glue] that relates the part to the base reads
      [f[t/x]], which NbeSemUnglue.v's [cper_fsubst] relates to [f]
      evaluated with [t]'s value, from the judgment of [f] in the
      context extended by its argument; that judgment is a premise,
      which Typing.v's rules leave to the Glue type, as C2's leave its
      validity of [T] and of the base.
    - η reads the interchange of [unglue]s from the validity of the
      Glue type, where C2 rebuilds it from the equivalence.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbeSemUnglue,
    CartesianGlue_Plain.Typing, CartesianInterval.Decision,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Instances InstanceLaws StageDecisions.
From Loquat.CartesianGlue_Plain Require Import Typing.
From Loquat.CartesianGlue_Plain Require Export NbeSemUnglue.
Import ListNotations.

Lemma csem_tm_l phi Gamma t u A : csem_tm_eq phi Gamma t u A -> csem_has_ty phi Gamma t A.
Proof. intros H; exact (csem_tm_trans _ _ _ _ _ _ H (csem_tm_sym _ _ _ _ _ H)). Qed.

(** An equivalence's function at a later stage where the cofibration
    holds sends related computations to related ones. *)
Lemma cper_fun_shift phi Gamma a T f B delta tau rho sigma x x' :
  csem_has_ty (a :: phi) (T :: Gamma) f (ty_ren S B) ->
  Instances.sat delta phi -> cereg rho -> csub_per Gamma delta tau rho tau rho ->
  decide [] (csubst (dcomp sigma delta) a) = true ->
  cper (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta) x x' ->
  cper (ty_subst tau B) (cenv_shift sigma rho) (dcomp sigma delta)
    (capply (tm_subst (up tau) f) (cenv_shift sigma rho) (dcomp sigma delta) x)
    (capply (tm_subst (up tau) f) (cenv_shift sigma rho) (dcomp sigma delta) x').
Proof.
  intros Hf Hs G E Es Px.
  exact (csem_open_rel _ _ _ _ _ _ _ _ _ _ _ _ _ Hf (sat_on _ _ _ _ Hs Es)
           (cereg_shift _ _ G) (cereg_shift _ _ G) (csub_per_shift _ _ _ _ _ _ sigma G G E) Px).
Qed.

(** * [glue] and its congruence *)

Theorem csem_glue phi Gamma a a' T f g B t t' u u' :
  csem_wf_ty phi Gamma (TGlue a T (qeqv f g) B) -> csem_wf_ty (a :: phi) Gamma T ->
  csem_wf_ty phi Gamma B -> csem_has_ty (a :: phi) (T :: Gamma) f (ty_ren S B) ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  csem_tm_eq (a :: phi) Gamma t t' T -> csem_tm_eq phi Gamma u u' B ->
  csem_tm_eq (a :: phi) Gamma (tm_subst1 t f) u B ->
  csem_tm_eq phi Gamma (glue a t u) (glue a' t' u') (TGlue a T (qeqv f g) B).
Proof.
  intros HW HT HB Hf Ha Ha' Ht Hu Hfu; split; [exact HW |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [ty_subst tm_subst].
  pose proof (proj2 Hu _ _ _ _ _ Hs G G' E) as Pu.
  pose proof (proj2 HB _ _ _ _ _ Hs G G' E) as BB.
  pose proof (cteq_refl _ _ _ _ _ _ BB) as BB0.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (proj1 HB _ Hs) G G' E) as E0.
  assert (D : forall sigma, decide [] (csubst (dcomp sigma delta) a)
                            = decide [] (csubst (dcomp sigma delta) a'))
    by (intros sigma; apply (decide_entails_iff phi);
        [apply (sat_comp _ sigma _ Hs) | exact Ha | exact Ha']).
  assert (Pts : forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
    cper (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta)
      (comp_shift sigma (ceval (tm_subst tau t) rho delta))
      (comp_shift sigma (ceval (tm_subst tau' t') rho' delta))).
  { intros sigma Es.
    pose proof (proj2 Ht _ _ _ _ _ (sat_on _ _ _ _ Hs Es) (cereg_shift sigma _ G)
                  (cereg_shift sigma _ G') (csub_per_shift _ _ _ _ _ _ sigma G G' E)) as P.
    exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift sigma _ G) (cereg_shift sigma _ G)
             (ceenv_refl _) (seq_refl _)
             (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G))
             (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G'))
             (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G')) P). }
  assert (HTs0 : forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
    cteq (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta)
      (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta))
    by (intros sigma Es; apply (proj2 HT); [apply sat_on; assumption | cregs | cregs |];
        apply csub_per_shift; assumption).
  pose proof (fun sigma => cper_fsubst_shift _ _ _ _ _ _ _ _ _ _ _ _ _ sigma Hf (csem_tm_l _ _ _ _ _ Ht)
                             Hfu Hs G G E0) as Hfus.
  destruct (decide [] (csubst delta a)) eqn:Ed.
  - assert (Ed' : decide [] (csubst delta a') = true)
      by (rewrite <- (decide_entails_iff phi a a' delta Hs Ha Ha'); exact Ed).
    apply (cper_glue_on _ _ _ _ _ _ _ _ Ed).
    refine (cper_cle _ _ _ _ _ _ _ _ G G (cenv_cof_refl _)
              (ccof_sym _ _ (ccof_glue_on _ _ _ _ _ G Ed))
              (ccof_sym _ _ (ccof_glue_on _ _ _ _ _ G' Ed'))
              (creg_eval _ _ _ G) (creg_eval _ _ _ G') _).
    apply (proj2 Ht);
      [apply sat_cons; [exact Hs | apply decide_sound, Ed] | exact G | exact G' | exact E].
  - apply (proj2 (cper_glue_off _ _ _ _ _ _ _ _ Ed)).
    split; [apply creg_eval, G | split; [apply creg_eval, G' | split]].
    2: { intros s Es.
         assert (Es' : decide [] (csubst (dcomp s delta) a') = true) by (rewrite <- D; exact Es).
         exact (cper_cle _ _ _ _ _ _ _ _ (cereg_shift s _ G) (cereg_shift s _ G) (cenv_cof_refl _)
                  (ccof_sym _ _ (ccof_glue_shift_on _ _ _ _ _ _ G Es))
                  (ccof_sym _ _ (ccof_glue_shift_on _ _ _ _ _ _ G' Es'))
                  (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G'))
                  (Pts s Es)). }
    (* Both [unglue]s relate to the base of the left [glue]. *)
    assert (L : cper (ty_subst tau B) rho delta
                  (cung a (tm_subst tau (qeqv f g)) rho delta
                     (ceval (glue a (tm_subst tau t) (tm_subst tau u)) rho delta))
                  (ceval (tm_subst tau u) rho delta)).
    { apply cper_unglue_glue; [exact G | exact G | exact G | exact BB0
                              | exact (cper_refl _ _ _ _ _ _ _ _ BB Pu) | reflexivity | |].
      - intros sigma Es; rewrite qfun_subst; exact (Hfus sigma Es).
      - intros sigma _; exact (cper_shift _ _ _ _ _ sigma G (cper_refl _ _ _ _ _ _ _ _ BB Pu)). }
    assert (R : cper (ty_subst tau B) rho delta
                  (cung a (tm_subst tau (qeqv f g)) rho delta
                     (ceval (glue a' (tm_subst tau' t') (tm_subst tau' u')) rho' delta))
                  (ceval (tm_subst tau u) rho delta)).
    { apply cper_unglue_glue; [exact G | exact G | exact G' | exact BB0
                              | exact (cper_refl _ _ _ _ _ _ _ _ BB Pu) | exact D | |].
      - intros sigma Es; rewrite qfun_subst.
        refine (cper_trans _ _ _ _ _ _ _ _ _ (cteq_shift _ _ _ _ _ _ sigma G G BB0) _
                  (Hfus sigma Es)).
        exact (cper_fun_shift _ _ _ _ _ _ _ _ _ _ _ _ Hf Hs G E0 Es
                 (cper_sym _ _ _ _ _ _ _ _ (HTs0 sigma Es) (Pts sigma Es))).
      - intros sigma _; exact (cper_shift _ _ _ _ _ sigma G (cper_sym _ _ _ _ _ _ _ _ BB Pu)). }
    exact (cper_trans _ _ _ _ _ _ _ _ _ BB L (cper_sym _ _ _ _ _ _ _ _ BB R)).
Qed.

(** * [glue] where the cofibration holds *)

Theorem csem_glue_face phi Gamma a T e B t u :
  csem_has_ty phi Gamma (glue a t u) (TGlue a T e B) -> entails phi a ->
  csem_tm_eq phi Gamma (glue a t u) t (TGlue a T e B).
Proof.
  intros (HW & Hg) Ha; split; [exact HW |].
  intros delta tau rho tau' rho' Hs G G' E.
  assert (Ed : decide [] (csubst delta a) = true)
    by apply decide_complete, (sat_entails _ _ _ Hs Ha).
  exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_glue_on _ _ _ _ _ G' Ed)
           (Hg _ _ _ _ _ Hs G G' E)).
Qed.

(** * η for Glue types *)

Theorem csem_glue_eta phi Gamma a T f g B h :
  csem_wf_ty (a :: phi) Gamma T -> csem_wf_ty phi Gamma B ->
  csem_has_ty (a :: phi) (T :: Gamma) f (ty_ren S B) ->
  csem_has_ty phi Gamma h (TGlue a T (qeqv f g) B) ->
  csem_tm_eq phi Gamma h (glue a h (unglue a (qeqv f g) h)) (TGlue a T (qeqv f g) B).
Proof.
  intros HT HB Hf (HW & Hg); split; [exact HW |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (Hg _ _ _ _ _ Hs G G' E) as Pg; cbn [ty_subst] in Pg |- *.
  change (tm_subst tau' (glue a h (unglue a (qeqv f g) h)))
    with (glue a (tm_subst tau' h) (unglue a (tm_subst tau' (qeqv f g)) (tm_subst tau' h))).
  destruct (cper_reg _ _ _ _ _ Pg) as (Rg & Rg').
  destruct (decide [] (csubst delta a)) eqn:Ed.
  - apply (cper_glue_on _ _ _ _ _ _ _ _ Ed).
    exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_sym _ _ (ccof_glue_on _ _ _ _ _ G' Ed))
             (proj1 (cper_glue_on _ _ _ _ _ _ _ _ Ed) Pg)).
  - destruct (proj1 (cper_glue_off _ _ _ _ _ _ _ _ Ed) Pg) as (_ & _ & PB & PT).
    apply (proj2 (cper_glue_off _ _ _ _ _ _ _ _ Ed)).
    split; [exact Rg | split; [apply creg_eval, G' | split]].
    2: { intros s Es.
         exact (cper_r_ccof _ _ _ _ _ _ (cereg_shift s _ G) (creg_shift _ _ (creg_eval _ _ _ G'))
                  (ccof_sym _ _ (ccof_glue_shift_on _ _ _ _ _ _ G' Es)) (PT s Es)). }
    pose proof (proj2 HB _ _ _ _ _ Hs G G' E) as BB.
    pose proof (csub_per_refl_l _ _ _ _ _ _ (proj1 HB _ Hs) G G' E) as E0.
    assert (HTs0 : forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
      cteq (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta)
        (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta))
      by (intros sigma Es; apply (proj2 HT); [apply sat_on; assumption | cregs | cregs |];
          apply csub_per_shift; assumption).
    pose proof (proj2 HW _ _ _ _ _ Hs G G' E) as W; cbn [ty_subst] in W.
    pose proof (proj1 (cteq_glue_ich _ _ _ _ _ _ _ _ _ _ _ _ Ed Ed W) _ _ Rg Rg' PB PT) as I1.
    apply (cper_sym _ _ _ _ _ _ _ _ BB).
    apply cper_unglue_glue; [exact G | exact G | exact G' | exact (cteq_refl _ _ _ _ _ _ BB)
                            | exact (cper_refl _ _ _ _ _ _ _ _ BB PB) | reflexivity | |].
    + intros sigma Es.
      refine (cper_r_ccof _ _ _ _ _ _ (cereg_shift sigma _ G)
                (creg_shift _ _ (creg_unglue _ _ _ _ _ G Rg))
                (ccof_sym _ _ (ccof_cung_shift_on _ _ _ _ _ _ G Rg Es)) _).
      rewrite qfun_subst.
      exact (cper_fun_shift _ _ _ _ _ _ _ _ _ _ _ _ Hf Hs G E0 Es
               (cper_sym _ _ _ _ _ _ _ _ (HTs0 sigma Es) (PT sigma Es))).
    + intros sigma _.
      refine (cper_l_ccof _ _ _
                (comp_shift sigma
                   (cung a (tm_subst tau' (qeqv f g)) rho' delta (ceval (tm_subst tau' h) rho' delta)))
                _ _ (cereg_shift sigma _ G) (creg_shift _ _ (creg_eval _ _ _ G'))
                (ccof_shift _ _ _ (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ G'))) _).
      exact (cper_shift _ _ _ _ _ sigma G (cper_sym _ _ _ _ _ _ _ _ BB I1)).
Qed.
