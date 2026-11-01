(** The parts of weak glue in C3's completeness model: a [glue] is
    related to another at a Glue closure, at one pair of environments,
    when its parts are related where the cofibration holds, its bases
    are related, and the equivalence's function sends the left part to
    the left base, and to any computation whose part and [unglue] it
    matches; and an element of the fiber of [F] over [v] related
    to another is a related first component and a path in [B] related
    at each dimension, from [F] at the first component to [v].

    Source: Written here, following C2's NbeKanWglue.v (CartesianGlue),
    unchanged; C2's file follows C2's NbeSemGlue.v ([csem_glue]),
    read at one pair of environments rather than at related
    substitutions, and C2's OpenWeakGlue.v ([ocomp_wglue]), which reads
    the fiber's first component and path where the cofibration holds,
    for the definitions of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.11 ([wglue], p. 448).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanFiber,
    CartesianCircle.NbeSemGlue, CartesianCircle.NbeSemUnglue,
    CartesianCircle.NbePerGlue, CartesianCircle.NbeSplit,
    CartesianCircle.NbeSemSigma, CartesianCircle.NbeSemPath,
    CartesianCircle.NbeSubst, CartesianCircle.NbeGlueEval,
    CartesianCircle.NbeGlue, CartesianCircle.NbeCtx,
    CartesianCircle.ComGlue, CartesianCircle.SyntaxLaws,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianCircle Require Export NbeKanFiber.
From Loquat.CartesianCircle Require Import NbeSemGlue NbeSemUnglue NbePerGlue NbeSplit NbeSemSigma
  NbeSemPath NbeSubst NbeGlueEval NbeGlue NbeCtx ComGlue SyntaxLaws.
Import ListNotations.

(** * [glue] at one pair of environments *)

(** C2's [csem_glue] at one pair of environments: a [glue] is related
    to another whose cofibration holds at the same later stages, when
    the parts relate where the cofibration holds, the bases relate, and
    the equivalence's function sends the left part to the left base. *)
Lemma cper_glue_at a T f B a' t u t' u' rho rho' delta : cereg rho -> cereg rho' ->
  cteq B rho delta B rho delta ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta) a')) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cteq T (cenv_shift sigma rho) (dcomp sigma delta) T (cenv_shift sigma rho) (dcomp sigma delta)) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cper T (cenv_shift sigma rho) (dcomp sigma delta)
       (comp_shift sigma (ceval t rho delta)) (comp_shift sigma (ceval t' rho' delta))) ->
  cper B rho delta (ceval u rho delta) (ceval u' rho' delta) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
     cper T (cenv_shift sigma rho) (dcomp sigma delta) x x' ->
     cper B (cenv_shift sigma rho) (dcomp sigma delta)
       (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) x)
       (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) x')) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cper B (cenv_shift sigma rho) (dcomp sigma delta)
       (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta)))
          (comp_shift sigma (ceval t rho delta)))
       (comp_shift sigma (ceval u rho delta))) ->
  cper (TGlue a T f B) rho delta (ceval (glue a t u) rho delta) (ceval (glue a' t' u') rho' delta).
Proof.
  intros G G' BB0 D HT0 Pts Pu FF0 Hfus.
  destruct (decide [] (csubst delta a)) eqn:Ed.
  - (* on the cofibration, both are their parts *)
    assert (Ed' : decide [] (csubst delta a') = true).
    { pose proof (D dvar) as Dv; rewrite (decide_dcomp _ dvar _ Ed) in Dv.
      rewrite (csubst_ext (dcomp dvar delta) delta a' (dcomp_id_l delta)) in Dv; exact (eq_sym Dv). }
    apply (cper_glue_on _ _ _ _ _ _ _ _ Ed).
    refine (cper_cle _ _ _ _ _ _ _ _ G G (cenv_cof_refl _)
      (ccof_sym _ _ (ccof_glue_on _ _ _ _ _ G Ed)) (ccof_sym _ _ (ccof_glue_on _ _ _ _ _ G' Ed'))
      (creg_eval _ _ _ G) (creg_eval _ _ _ G') _).
    exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_id _ G) (dcomp_id_l delta)
      (comp_eq_shift_id _ (creg_eval _ _ _ G)) (comp_eq_shift_id _ (creg_eval _ _ _ G'))
      (creg_eval _ _ _ G) (creg_eval _ _ _ G') (Pts dvar (decide_dcomp _ dvar _ Ed))).
  - (* off it, as in [csem_glue] *)
    apply (proj2 (cper_glue_off _ _ _ _ _ _ _ _ Ed)).
    split; [apply creg_eval, G | split; [apply creg_eval, G' | split]].
    2: { intros s Es.
         assert (Es' : decide [] (csubst (dcomp s delta) a') = true) by (rewrite <- D; exact Es).
         exact (cper_cle _ _ _ _ _ _ _ _ (cereg_shift s _ G) (cereg_shift s _ G) (cenv_cof_refl _)
                  (ccof_sym _ _ (ccof_glue_shift_on _ _ _ _ _ _ G Es))
                  (ccof_sym _ _ (ccof_glue_shift_on _ _ _ _ _ _ G' Es'))
                  (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G'))
                  (Pts s Es)). }
    pose proof (cper_refl _ _ _ _ _ _ _ _ BB0 Pu) as Puu.
    assert (L : cper B rho delta (cung a f rho delta (ceval (glue a t u) rho delta))
                  (ceval u rho delta)).
    { apply cper_unglue_glue;
        [exact G | exact G | exact G | exact BB0 | exact Puu | reflexivity | exact Hfus |].
      intros sigma _; exact (cper_shift _ _ _ _ _ sigma G Puu). }
    assert (R : cper B rho delta (cung a f rho delta (ceval (glue a' t' u') rho' delta))
                  (ceval u rho delta)).
    { apply cper_unglue_glue; [exact G | exact G | exact G' | exact BB0 | exact Puu | exact D | |].
      - intros sigma Es.
        refine (cper_trans _ _ _ _ _ _ _ _ _ (cteq_shift _ _ _ _ _ _ sigma G G BB0) _
                  (Hfus sigma Es)).
        exact (FF0 sigma Es _ _ (cper_sym _ _ _ _ _ _ _ _ (HT0 sigma Es) (Pts sigma Es))).
      - intros sigma _; exact (cper_shift _ _ _ _ _ sigma G (cper_sym _ _ _ _ _ _ _ _ BB0 Pu)). }
    exact (cper_trans _ _ _ _ _ _ _ _ _ BB0 L (cper_sym _ _ _ _ _ _ _ _ BB0 R)).
Qed.

(** A [glue] is related to any computation whose part it relates to
    where the cofibration holds, and whose [unglue] its base relates
    to. *)
Lemma cper_glue_l_at a T f B t u X rho delta : cereg rho -> creg X ->
  cteq B rho delta B rho delta ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cteq T (cenv_shift sigma rho) (dcomp sigma delta) T (cenv_shift sigma rho) (dcomp sigma delta)) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cper T (cenv_shift sigma rho) (dcomp sigma delta)
       (comp_shift sigma (ceval t rho delta)) (comp_shift sigma X)) ->
  cper B rho delta (ceval u rho delta) (cung a f rho delta X) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
     cper T (cenv_shift sigma rho) (dcomp sigma delta) x x' ->
     cper B (cenv_shift sigma rho) (dcomp sigma delta)
       (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) x)
       (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) x')) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cper B (cenv_shift sigma rho) (dcomp sigma delta)
       (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta)))
          (comp_shift sigma (ceval t rho delta)))
       (comp_shift sigma (ceval u rho delta))) ->
  cper (TGlue a T f B) rho delta (ceval (glue a t u) rho delta) X.
Proof.
  intros G RX BB0 HT0 Pts Pu FF0 Hfus.
  destruct (decide [] (csubst delta a)) eqn:Ed.
  - (* on the cofibration, the [glue] is its part *)
    apply (cper_glue_on _ _ _ _ _ _ _ _ Ed).
    apply (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_glue_on _ _ _ _ _ G Ed))).
    exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_id _ G) (dcomp_id_l delta)
      (comp_eq_shift_id _ (creg_eval _ _ _ G)) (comp_eq_shift_id _ RX) (creg_eval _ _ _ G) RX
      (Pts dvar (decide_dcomp _ dvar _ Ed))).
  - (* off it, by its [unglue] and its part *)
    apply (proj2 (cper_glue_off _ _ _ _ _ _ _ _ Ed)).
    split; [apply creg_eval, G | split; [exact RX | split]].
    2: { intros s Es.
         apply (cper_l_ccof _ _ _ _ _ _ (cereg_shift s _ G) (creg_shift _ _ (creg_eval _ _ _ G))
           (ccof_sym _ _ (ccof_glue_shift_on _ _ _ _ _ _ G Es))).
         exact (Pts s Es). }
    pose proof (cper_refl _ _ _ _ _ _ _ _ BB0 Pu) as Puu.
    assert (L : cper B rho delta (cung a f rho delta (ceval (glue a t u) rho delta))
                  (ceval u rho delta)).
    { apply cper_unglue_glue;
        [exact G | exact G | exact G | exact BB0 | exact Puu | reflexivity | exact Hfus |].
      intros sigma _; exact (cper_shift _ _ _ _ _ sigma G Puu). }
    exact (cper_trans _ _ _ _ _ _ _ _ _ BB0 L Pu).
Qed.

(** * The parts of a fiber *)

Lemma cper_dshift_ren1 B E2 E D r c c' : cereg E2 -> cereg E ->
  (forall m, env_sim S (cat E2 m) (cat E m)) -> creg c -> creg c' ->
  cper (ty_dshift (ty_ren S B)) E2 (dscons r D) c c' <-> cper B E D c c'.
Proof.
  intros G2 G H R R'; exact (proj1 (cper_cteq_sim B) _ _ _ _ _ _ _ _ _ G2 G
    (cclo_sim_dshift_ren B E2 E D r H) R R' R R' (csim_refl _) (csim_refl _)).
Qed.

(** An element of the fiber of [F] over [v] related to another is a
    first component related at [T] and a path in [B] related at each
    dimension, from [F] at the first component to [v]. *)
Lemma cper_hfiber_parts T B F v E D H H' : cereg E ->
  cper (hfiber T B F v) E D H H' ->
  cper T E D (cfst H) (cfst H') /\
  (forall r, cper B E D (cpapp (csnd H) r) (cpapp (csnd H') r)) /\
  cper B E D (cpapp (csnd H) d0) (capp (ceval F E D) (cfst H)) /\
  cper B E D (cpapp (csnd H') d0) (capp (ceval F E D) (cfst H)) /\
  cper B E D (cpapp (csnd H) d1) (ceval v E D) /\
  cper B E D (cpapp (csnd H') d1) (ceval v E D).
Proof.
  intros G (RH & RH' & H1 & H2 & _); set (Y := cfst H) in *.
  assert (RY : creg Y) by (apply creg_fst, RH).
  assert (GY : cereg (ccons Y E)) by (apply cereg_ccons; [exact RY | exact G]).
  destruct H2 as (RP & RP' & L & L0 & L0' & L1 & L1').
  assert (Hs : forall m, env_sim S (cat (ccons Y E) m) (cat E m)) by (intros m k; apply vsim_refl).
  assert (Rv : forall t, creg (ceval t (ccons Y E) D)) by (intros t; apply creg_eval, GY).
  assert (Sren : forall w, csim (ceval (tm_ren S w) (ccons Y E) D) (ceval w E D)).
  { intros w; apply csim_eval; intros m; exists S, dvar; rewrite tm_dsubst_id.
    split; [reflexivity | split; [intros i; reflexivity | intros k; apply vsim_refl]]. }
  assert (RF : creg (ceval F E D)) by (apply creg_eval, G).
  (* [F] renamed, applied to the variable, is [F] applied to [Y] *)
  assert (EF : forall c, creg c -> cper B E D c (ceval (app (tm_ren S F) (var 0)) (ccons Y E) D) ->
                 cper B E D c (capp (ceval F E D) Y)).
  { intros c Rc P.
    refine (proj1 (cper_csim_iff B E D c (capp (ceval (tm_ren S F) (ccons Y E) D) Y) c _ G Rc
      (creg_app _ _ (Rv _) RY) Rc (creg_app _ _ RF RY) (csim_refl c)
      (csim_capp _ _ _ _ (Sren F) (csim_refl _))) _).
    refine (cper_r_ccof _ _ _ _ _ _ G (creg_app _ _ (Rv _) RY) _
      (cper_r_ccof _ _ _ _ _ _ G (creg_app _ _ (Rv _) (Rv _)) (ccof_eval_app _ _ _ _ GY) P)).
    apply ccof_app; [apply Rv | apply Rv | apply Rv | exact RY | apply ccof_refl | apply (ccof_var 0 _ _ GY)]. }
  assert (Sp : forall c c' r, creg c -> creg c' ->
    cper (ty_dshift (ty_ren S B)) (ccons Y E) (dscons r D) c c' -> cper B E D c c')
    by (intros c c' r Rc Rc' P; exact (proj1 (cper_dshift_ren1 _ _ _ _ _ _ _ GY G Hs Rc Rc') P)).
  assert (Sv : forall c, creg c -> cper B E D c (ceval (tm_ren S v) (ccons Y E) D) ->
                 cper B E D c (ceval v E D))
    by (intros c Rc; exact (proj1 (cper_csim_iff _ _ _ _ _ _ _ G Rc (Rv _) Rc
          (creg_eval _ _ _ G) (csim_refl _) (Sren v)))).
  split; [exact H1 | split; [| split; [| split; [| split]]]].
  - intros r; specialize (L dvar r).
    assert (L2 : cper (ty_dshift (ty_ren S B)) (ccons Y E) (dscons r D)
                   (cpapp (csnd H) r) (cpapp (csnd H') r)).
    { refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GY) GY (ceenv_shift_id _ GY) _
        (comp_eq_papp _ _ _ (comp_eq_shift_id _ RP)) (comp_eq_papp _ _ _ (comp_eq_shift_id _ RP'))
        (creg_papp _ _ RP) (creg_papp _ _ RP') L).
      intros [|n]; [reflexivity | apply (dcomp_id_l D n)]. }
    exact (Sp _ _ _ (creg_papp _ _ RP) (creg_papp _ _ RP') L2).
  - exact (EF _ (creg_papp _ _ RP) (Sp _ _ _ (creg_papp _ _ RP) (Rv _) L0)).
  - exact (EF _ (creg_papp _ _ RP') (Sp _ _ _ (creg_papp _ _ RP') (Rv _) L0')).
  - exact (Sv _ (creg_papp _ _ RP) (Sp _ _ _ (creg_papp _ _ RP) (Rv _) L1)).
  - exact (Sv _ (creg_papp _ _ RP') (Sp _ _ _ (creg_papp _ _ RP') (Rv _) L1')).
Qed.
