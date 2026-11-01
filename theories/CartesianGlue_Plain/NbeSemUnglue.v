(** The semantic rules of [unglue] in C2-Plain's completeness model:
    its congruence ([E_unglue], with [T_unglue] as its instance), its
    reading where the cofibration holds ([E_unglue_face]) and its β
    rule ([E_unglue_beta]) (NbeSemJudg.v states the judgments). Where
    the cofibration holds, an [unglue] is the equivalence's open term
    [f] evaluated with its argument for [f]'s variable, which the
    judgment of [f] under the lifted substitution relates to [f] with
    the argument substituted; off it, the [unglue]s along the two
    equivalences interchange, as the equality of the Glue types says;
    and the [unglue] of a [glue] is related to its base by gluing
    (NbeGlueEval.v).

    Source: Written here, following C2's NbeSemUnglue.v (CartesianGlue)
    for the fragment. C2's file follows C1c's NbeSemSigma.v
    (CartesianPiSigma), whose rules of the projections and their β
    rules move the evaluated terms along the cofinal order to the
    computations of their parts, after Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München, end of §4.4 (p. 47). Departures from C2:
    - The function of an equivalence is applied by substitution, so
      [E_unglue_face] and the premise of [E_unglue_beta] read [f[h/x]];
      the judgment of [f] in the context extended by its argument, at
      the substitution lifted on the left and extended by [h] on the
      right (NbeSubst.v's [csub_per_up_l]), relates [f] evaluated with
      [h]'s value to [f[h/x]]. That judgment is a premise, which
      Typing.v's rules leave to the Glue type, as C2's leave its
      validity of [T] and of the base.
    - Off the cofibration the congruence reads the interchange of
      [unglue]s from the equality of the two Glue types, a premise.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbeGlueEval,
    CartesianGlue_Plain.Typing, CartesianInterval.Decision,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, CartesianGlue.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Instances InstanceLaws StageDecisions.
From Loquat.CartesianGlue Require Import SubstLaws.
From Loquat.CartesianGlue_Plain Require Import Typing.
From Loquat.CartesianGlue_Plain Require Export NbeGlueEval.
Import ListNotations.

(** * Glue closures where the cofibration holds *)

Lemma cper_glue_on a T f B rho delta c c' : decide [] (csubst delta a) = true ->
  cper (TGlue a T f B) rho delta c c' <-> cper T rho delta c c'.
Proof.
  intros E; split; [intros (_ & _ & P); simpl in P; rewrite E in P; exact P |].
  intros P; destruct (cper_reg _ _ _ _ _ P) as (R & R'); split; [exact R | split; [exact R' |]].
  simpl; rewrite E; exact P.
Qed.

(** The interchange of [unglue]s of two equal Glue closures off their
    cofibrations. *)
Lemma cteq_glue_ich a T e B rho delta a' T' e' B' rho' delta' :
  decide [] (csubst delta a) = false -> decide [] (csubst delta' a') = false ->
  cteq (TGlue a T e B) rho delta (TGlue a' T' e' B') rho' delta' ->
  ich (cper B rho delta) (ctper a T rho delta) (cung a e rho delta) (cung a' e' rho' delta').
Proof.
  intros E E' H; apply (proj1 (cteq_glue_off _ _ _ _ _ _ _ _ _ _ _ _ E E')) in H.
  exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))))).
Qed.

(** * [f] applied by evaluation and by substitution *)

(** [f] evaluated with a computation equal to [t]'s value is related to
    [f[t/x]], which is related to what [f[t/x]] is equal to. *)
Lemma cper_fsubst phi Gamma T B f t u delta tau rho tau' rho' x :
  csem_has_ty phi (T :: Gamma) f (ty_ren S B) -> csem_has_ty phi Gamma t T ->
  csem_tm_eq phi Gamma (tm_subst1 t f) u B ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  creg x -> comp_eq (ceval (tm_subst tau t) rho delta) x ->
  cper (ty_subst tau B) rho delta (capply (tm_subst (up tau) f) rho delta x)
    (ceval (tm_subst tau' u) rho' delta).
Proof.
  intros Hf Ht Hfu Hs G G' E Rx Ex.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (proj1 (proj1 Ht) _ Hs) G G' E) as E0.
  pose proof (cper_l_eq _ _ _ _ _ _ G Rx Ex (proj2 Ht _ _ _ _ _ Hs G G E0)) as Px.
  pose proof (csub_per_up_l _ _ _ _ _ _ _ _ (tm_subst tau t) G E0 Px) as E1.
  assert (Gx : cereg (ccons x rho)) by cregs.
  pose proof (proj2 Hf _ _ _ _ _ Hs Gx G E1) as P1.
  rewrite ty_subst_up_shift in P1; apply (proj1 (cper_ty_ren _ _ _ _ _ _ Gx)) in P1.
  pose proof (proj2 Hfu _ _ _ _ _ Hs G G' E) as P2.
  rewrite tm_subst_subst1, tm_subst1_up in P2.
  pose proof (proj2 (proj1 Hfu) _ _ _ _ _ Hs G G E0) as BB.
  exact (cper_trans _ _ _ _ _ _ _ _ _ BB P1 P2).
Qed.

(** The same at a later stage where the cofibration holds. *)
Lemma cper_fsubst_shift phi Gamma a T B f t u delta tau rho tau' rho' sigma :
  csem_has_ty (a :: phi) (T :: Gamma) f (ty_ren S B) -> csem_has_ty (a :: phi) Gamma t T ->
  csem_tm_eq (a :: phi) Gamma (tm_subst1 t f) u B ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  decide [] (csubst (dcomp sigma delta) a) = true ->
  cper (ty_subst tau B) (cenv_shift sigma rho) (dcomp sigma delta)
    (capply (tm_subst (up tau) f) (cenv_shift sigma rho) (dcomp sigma delta)
       (comp_shift sigma (ceval (tm_subst tau t) rho delta)))
    (comp_shift sigma (ceval (tm_subst tau' u) rho' delta)).
Proof.
  intros Hf Ht Hfu Hs G G' E Es.
  assert (Gs : cereg (cenv_shift sigma rho)) by cregs.
  assert (Gs' : cereg (cenv_shift sigma rho')) by cregs.
  refine (cper_r_eq _ _ _ _ _ _ Gs (creg_shift _ _ (creg_eval _ _ _ G'))
            (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G')) _).
  apply (cper_fsubst _ _ _ _ _ _ _ _ _ _ _ _ _ Hf Ht Hfu (sat_on _ _ _ _ Hs Es) Gs Gs'
           (csub_per_shift _ _ _ _ _ _ sigma G G' E)); [cregs |].
  apply comp_eq_sym, comp_eq_eval_shift, G.
Qed.

(** * [unglue] and its congruence *)

Theorem csem_unglue phi Gamma a a' T f f' g g' B h h' :
  entails (a :: phi) a' -> entails (a' :: phi) a -> csem_wf_ty phi Gamma B ->
  csem_tm_eq (a :: phi) (T :: Gamma) f f' (ty_ren S B) ->
  csem_ty_eq phi Gamma (TGlue a T (qeqv f g) B) (TGlue a' T (qeqv f' g') B) ->
  csem_tm_eq phi Gamma h h' (TGlue a T (qeqv f g) B) ->
  csem_tm_eq phi Gamma (unglue a (qeqv f g) h) (unglue a' (qeqv f' g') h') B.
Proof.
  intros Ha Ha' HB Hf HW Hh; split; [exact HB |].
  intros delta tau rho tau' rho' Hs G G' E.
  change (tm_subst tau (unglue a (qeqv f g) h))
    with (unglue a (tm_subst tau (qeqv f g)) (tm_subst tau h)).
  change (tm_subst tau' (unglue a' (qeqv f' g') h'))
    with (unglue a' (tm_subst tau' (qeqv f' g')) (tm_subst tau' h')).
  pose proof (proj2 Hh _ _ _ _ _ Hs G G' E) as Pg; cbn [ty_subst] in Pg.
  destruct (cper_reg _ _ _ _ _ Pg) as (Rg & Rg').
  refine (cper_cle _ _ _ _ _ _ _ _ G G (cenv_cof_refl _)
            (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ G))
            (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ G'))
            (creg_eval _ _ _ G) (creg_eval _ _ _ G') _).
  destruct (decide [] (csubst delta a)) eqn:Ed.
  - assert (Ed' : decide [] (csubst delta a') = true)
      by (rewrite <- (decide_entails_iff phi a a' delta Hs Ha Ha'); exact Ed).
    assert (Hsa : Instances.sat delta (a :: phi))
      by (apply sat_cons; [exact Hs | apply decide_sound, Ed]).
    pose proof (csem_open_rel _ _ _ _ _ _ _ _ _ _ _ _ _ Hf Hsa G G' E
                  (proj1 (cper_glue_on _ _ _ _ _ _ _ _ Ed) Pg)) as P.
    refine (cper_cle _ _ _ _ _ _ _ _ G G (cenv_cof_refl _) _ _ _ _ P);
      first [apply ccof_sym, ccof_unglue_on; assumption | apply creg_unglue; assumption].
  - destruct (proj1 (cper_glue_off _ _ _ _ _ _ _ _ Ed) Pg) as (_ & _ & PB & PT).
    pose proof (proj2 HW _ _ _ _ _ Hs G G' E) as W; cbn [ty_subst] in W.
    assert (Ed' : decide [] (csubst delta a') = false)
      by (rewrite <- (decide_entails_iff phi a a' delta Hs Ha Ha'); exact Ed).
    exact (proj1 (cteq_glue_ich _ _ _ _ _ _ _ _ _ _ _ _ Ed Ed' W) _ _ Rg Rg' PB PT).
Qed.

(** * [unglue] where the cofibration holds *)

Theorem csem_unglue_face phi Gamma a T f g B h :
  csem_wf_ty phi Gamma B -> csem_has_ty (a :: phi) (T :: Gamma) f (ty_ren S B) ->
  csem_has_ty phi Gamma h (TGlue a T (qeqv f g) B) -> entails phi a ->
  csem_tm_eq phi Gamma (unglue a (qeqv f g) h) (tm_subst1 h f) B.
Proof.
  intros HB Hf Hh Ha; split; [exact HB |].
  intros delta tau rho tau' rho' Hs G G' E.
  assert (Ed : decide [] (csubst delta a) = true)
    by apply decide_complete, (sat_entails _ _ _ Hs Ha).
  assert (Hsa : Instances.sat delta (a :: phi))
    by (apply sat_cons; [exact Hs | apply decide_sound, Ed]).
  pose proof (proj2 Hh _ _ _ _ _ Hs G G' E) as Pg; cbn [ty_subst] in Pg.
  destruct (cper_reg _ _ _ _ _ Pg) as (Rg & Rg').
  pose proof (proj1 (cper_glue_on _ _ _ _ _ _ _ _ Ed) Pg) as Pt.
  pose proof (csub_per_up_l _ _ _ _ _ _ _ _ (tm_subst tau' h) G E Pt) as E1.
  assert (Gx : cereg (ccons (ceval (tm_subst tau h) rho delta) rho)) by cregs.
  pose proof (proj2 Hf _ _ _ _ _ Hsa Gx G' E1) as P.
  rewrite ty_subst_up_shift in P; apply (proj1 (cper_ty_ren _ _ _ _ _ _ Gx)) in P.
  rewrite tm_subst_subst1, tm_subst1_up.
  change (tm_subst tau (unglue a (qeqv f g) h))
    with (unglue a (tm_subst tau (qeqv f g)) (tm_subst tau h)).
  refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) _ P).
  apply ccof_trans with (cunglue a (tm_subst tau (qeqv f g)) rho delta (ceval (tm_subst tau h) rho delta));
    [exact (ccof_sym _ _ (ccof_unglue_on _ _ _ _ _ Ed G Rg)) |].
  apply ccof_sym, ccof_eval_unglue, G.
Qed.

(** * [unglue] of [glue] *)

Theorem csem_unglue_beta phi Gamma a T f g B t u :
  csem_wf_ty phi Gamma B -> csem_has_ty (a :: phi) (T :: Gamma) f (ty_ren S B) ->
  csem_has_ty (a :: phi) Gamma t T -> csem_has_ty phi Gamma u B ->
  csem_tm_eq (a :: phi) Gamma (tm_subst1 t f) u B ->
  csem_tm_eq phi Gamma (unglue a (qeqv f g) (glue a t u)) u B.
Proof.
  intros HB Hf Ht Hu Hfu; split; [exact HB |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (proj2 HB _ _ _ _ _ Hs G G' E) as BB0.
  pose proof (cteq_refl _ _ _ _ _ _ BB0) as BB.
  pose proof (proj2 Hu _ _ _ _ _ Hs G G' E) as Pu.
  change (tm_subst tau (unglue a (qeqv f g) (glue a t u)))
    with (unglue a (tm_subst tau (qeqv f g)) (glue a (tm_subst tau t) (tm_subst tau u))).
  apply (cper_l_ccof _ _ _
           (cung a (tm_subst tau (qeqv f g)) rho delta
              (ceval (glue a (tm_subst tau t) (tm_subst tau u)) rho delta)));
    [exact G | apply creg_eval, G | apply ccof_sym, ccof_eval_unglue, G |].
  apply cper_unglue_glue; [exact G | exact G | exact G | exact BB
                          | exact (cper_refl_r _ _ _ _ _ _ _ _ BB0 Pu) | reflexivity | |].
  - intros sigma Es; rewrite qfun_subst.
    exact (cper_fsubst_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf Ht Hfu Hs G G' E Es).
  - intros sigma _; exact (cper_shift _ _ _ _ _ sigma G Pu).
Qed.
