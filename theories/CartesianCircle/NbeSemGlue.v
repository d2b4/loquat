(** The semantic rules of [glue] in C3's completeness model: its
    congruence ([E_glue], with [T_glue] as its instance), its reading
    where the cofibration holds ([E_glue_face]) and η for Glue types
    ([E_glue_eta]) (NbeSemJudg.v states the judgments). Where the
    cofibration holds, a [glue] is its part; off it, the [unglue]s of
    two related [glue]s relate to the base of either, by gluing
    (NbeGlueEval.v), and the parts relate at the later stages where the
    cofibration holds.

    Source: Written here, following C2's NbeSemGlue.v (CartesianGlue),
    unchanged; C2's file was written for C2 following C1c's NbeSemSigma.v
    (CartesianPiSigma), whose rules of pairs and η relate a pair
    through its projections, as these relate a [glue] through its
    [unglue] and its part; C1c's file follows Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München, end of §4.4 (p. 47). Departure: the premises
    that Typing.v's rules leave to the components of the Glue type,
    the validity of [T] under the cofibration and of the base and the
    typing of the equivalence, are premises here.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianInterval.Decision,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, CartesianCircle.NbeSemUnglue,
    CartesianCircle.ComGlueLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Instances InstanceLaws StageDecisions.
From Loquat.CartesianCircle Require Export NbeSemUnglue.
From Loquat.CartesianCircle Require Import ComGlueLaws.
Import ListNotations.

(** * [glue] and its congruence *)

Theorem csem_glue phi Gamma a a' T f B t t' u u' :
  csem_wf_ty phi Gamma (TGlue a T f B) -> csem_wf_ty (a :: phi) Gamma T ->
  csem_wf_ty phi Gamma B -> csem_has_ty (a :: phi) Gamma f (equiv T B) ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  csem_tm_eq (a :: phi) Gamma t t' T -> csem_tm_eq phi Gamma u u' B ->
  csem_tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
  csem_tm_eq phi Gamma (glue a t u) (glue a' t' u') (TGlue a T f B).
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
    assert (Hsa : Instances.sat (dcomp sigma delta) (a :: phi))
      by (apply sat_cons; [apply (sat_comp _ sigma _ Hs) | apply decide_sound, Es]).
    pose proof (proj2 Ht _ _ _ _ _ Hsa (cereg_shift sigma _ G) (cereg_shift sigma _ G')
                  (csub_per_shift _ _ _ _ _ _ sigma G G' E)) as P.
    exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift sigma _ G) (cereg_shift sigma _ G)
             (ceenv_refl _) (seq_refl _)
             (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G))
             (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G'))
             (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G')) P). }
  pose proof (fun sigma => cper_fun_app_shift _ _ _ _ _ _ _ _ _ _ _ _ sigma Hfu Hs G G E0) as Hfus.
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
    destruct (csem_glue_stage phi Gamma a a T T f f B B (entails_head _ _) (entails_head _ _)
                HT Hf HB _ _ _ _ _ Hs G G E0) as (_ & HTs0 & FF0 & _).
    (* Both [unglue]s relate to the base of the left [glue]. *)
    assert (L : cper (ty_subst tau B) rho delta
                  (cung a (tm_subst tau f) rho delta
                     (ceval (glue a (tm_subst tau t) (tm_subst tau u)) rho delta))
                  (ceval (tm_subst tau u) rho delta)).
    { apply cper_unglue_glue; [exact G | exact G | exact G | exact BB0
                              | exact (cper_refl _ _ _ _ _ _ _ _ BB Pu) | reflexivity | exact Hfus |].
      intros sigma _; exact (cper_shift _ _ _ _ _ sigma G (cper_refl _ _ _ _ _ _ _ _ BB Pu)). }
    assert (R : cper (ty_subst tau B) rho delta
                  (cung a (tm_subst tau f) rho delta
                     (ceval (glue a' (tm_subst tau' t') (tm_subst tau' u')) rho' delta))
                  (ceval (tm_subst tau u) rho delta)).
    { apply cper_unglue_glue; [exact G | exact G | exact G' | exact BB0
                              | exact (cper_refl _ _ _ _ _ _ _ _ BB Pu) | exact D | |].
      - intros sigma Es.
        refine (cper_trans _ _ _ _ _ _ _ _ _ (cteq_shift _ _ _ _ _ _ sigma G G BB0) _
                  (Hfus sigma Es)).
        exact (FF0 sigma Es _ _ (cper_sym _ _ _ _ _ _ _ _ (HTs0 sigma Es) (Pts sigma Es))).
      - intros sigma _; exact (cper_shift _ _ _ _ _ sigma G (cper_sym _ _ _ _ _ _ _ _ BB Pu)). }
    exact (cper_trans _ _ _ _ _ _ _ _ _ BB L (cper_sym _ _ _ _ _ _ _ _ BB R)).
Qed.

(** * [glue] where the cofibration holds *)

Theorem csem_glue_face phi Gamma a T f B t u :
  csem_has_ty phi Gamma (glue a t u) (TGlue a T f B) -> entails phi a ->
  csem_tm_eq phi Gamma (glue a t u) t (TGlue a T f B).
Proof.
  intros (HW & Hg) Ha; split; [exact HW |].
  intros delta tau rho tau' rho' Hs G G' E.
  assert (Ed : decide [] (csubst delta a) = true)
    by apply decide_complete, (sat_entails _ _ _ Hs Ha).
  exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_glue_on _ _ _ _ _ G' Ed)
           (Hg _ _ _ _ _ Hs G G' E)).
Qed.

(** * η for Glue types *)

Theorem csem_glue_eta phi Gamma a T f B g :
  csem_wf_ty (a :: phi) Gamma T -> csem_wf_ty phi Gamma B ->
  csem_has_ty (a :: phi) Gamma f (equiv T B) -> csem_has_ty phi Gamma g (TGlue a T f B) ->
  csem_tm_eq phi Gamma g (glue a g (unglue a f g)) (TGlue a T f B).
Proof.
  intros HT HB Hf (HW & Hg); split; [exact HW |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (Hg _ _ _ _ _ Hs G G' E) as Pg; cbn [ty_subst tm_subst] in Pg |- *.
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
    destruct (csem_glue_stage phi Gamma a a T T f f B B (entails_head _ _) (entails_head _ _)
                HT Hf HB _ _ _ _ _ Hs G G E0) as (_ & HTs0 & FF0 & _).
    destruct (csem_glue_stage phi Gamma a a T T f f B B (entails_head _ _) (entails_head _ _)
                HT Hf HB _ _ _ _ _ Hs G G' E) as (_ & _ & _ & I).
    pose proof (proj1 I _ _ Rg Rg' PB PT) as I1.
    apply (cper_sym _ _ _ _ _ _ _ _ BB).
    apply cper_unglue_glue; [exact G | exact G | exact G' | exact (cteq_refl _ _ _ _ _ _ BB)
                            | exact (cper_refl _ _ _ _ _ _ _ _ BB PB) | reflexivity | |].
    + intros sigma Es.
      refine (cper_r_ccof _ _ _ _ _ _ (cereg_shift sigma _ G)
                (creg_shift _ _ (creg_unglue _ _ _ _ _ (creg_eval _ _ _ G) Rg))
                (ccof_sym _ _ (ccof_cung_shift_on _ _ _ _ _ _ G Rg Es)) _).
      exact (FF0 sigma Es _ _ (cper_sym _ _ _ _ _ _ _ _ (HTs0 sigma Es) (PT sigma Es))).
    + intros sigma _.
      refine (cper_l_ccof _ _ _
                (comp_shift sigma
                   (cung a (tm_subst tau' f) rho' delta (ceval (tm_subst tau' g) rho' delta)))
                _ _ (cereg_shift sigma _ G) (creg_shift _ _ (creg_eval _ _ _ G'))
                (ccof_shift _ _ _ (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ G'))) _).
      exact (cper_shift _ _ _ _ _ sigma G (cper_sym _ _ _ _ _ _ _ _ BB I1)).
Qed.

(** * Examples *)

(** A [glue] along [0 = 1], which never holds, has the Glue type along
    it, whatever its part: the premises under the cofibration are
    absurd. *)
Example csem_glue_never t :
  csem_has_ty [] [] (glue (ceq d0 d1) t ttrue) (TGlue (ceq d0 d1) TBool abort TBool).
Proof.
  assert (Hb : entails [ceq d0 d1] cbot)
    by (apply (entails_bot01 _ d0); [apply Entailment.E_refl | apply entails_head]).
  assert (HG : forall psi, csem_ctx psi []) by (intros psi delta _; exact I).
  apply csem_glue;
    first [exact csem_wf_glue_never | apply csem_bool, HG | apply csem_true, HG
          | apply entails_head | apply csem_ty_absurd; [apply HG | exact Hb]
          | apply csem_tm_absurd; [apply HG | exact Hb]].
Qed.
