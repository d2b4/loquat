(** The parts of weak glue in C4's completeness model (C4's Norm, part
    (n3d8g5b1), docs/plans/c4-norm.md): a [glue] is related to another
    at a Glue closure, at one pair of environments, when its parts are
    related where the cofibration holds, its bases are related, and the
    equivalence's function sends the left part to the left base, and to
    any computation whose part and [unglue] it matches; and an element
    of the fiber of [F] over [v] related to another is a related first
    component and a path in [B] related at each dimension, from [F] at
    the first component to [v].

    Source: Written here, following C3's NbeKanWglue.v
    (CartesianCircle), with C4's relations: the relation at a Glue type
    off its cofibration is read from a derivation of the type to itself
    (NbeUnglueCross.v's [cper_glue_off_iff]), so [cper_glue_at] and
    [cper_glue_l_at] ask the Glue closure equal to itself at a level
    where C3's ask its [T] equal to itself, which C4's symmetry of
    [cper] does not need; C3's [cung] is C4's [cunglue] at the
    equivalence's value; and the fiber's parts are read by
    NbeSemSigmaRel.v's [cper_sigma_iff] and NbeSemPath.v's
    [cper_path_iff] from the derivation that relates them, with the
    renamed [B] read by [cper_dshift] and [cper_ty_ren]. C3's file
    follows C2's NbeKanWglue.v (CartesianGlue), C2's NbeSemGlue.v
    ([csem_glue], as C4's NbeSemGlue.v does), read at one pair of
    environments rather than at related substitutions, and C2's
    OpenWeakGlue.v ([ocomp_wglue]), for the definitions of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.11 ([wglue],
    p. 448).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanFiber,
    CartesianUniverses.NbeUnglueCross, CartesianUniverses.NbeGlueEval,
    CartesianUniverses.NbeSemSigmaRel, CartesianUniverses.NbeSemPath,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeSemS1indNe,
    CartesianUniverses.NbeKanBool, CartesianUniverses.NbeNeApp,
    CartesianUniverses.NbeKanFill, CartesianUniverses.NbeBeta,
    CartesianUniverses.FiberTyping, CartesianUniverses.NbeSimClo,
    CartesianInterval.Decision,
    CartesianInterval.InstanceLaws, CartesianInterval.StageDecisions,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export NbeKanFiber.
From Loquat.CartesianUniverses Require Import NbeUnglueCross NbeGlueEval NbeSemSigmaRel NbeSemPath
  NbeSemDsubst NbeSemS1indNe NbeKanBool NbeNeApp NbeKanFill NbeBeta FiberTyping NbeSimClo.
Import ListNotations.

(** * [glue] at one pair of environments *)

(** A part related at the stage [dvar] after [δ] is related at [δ]. *)
Lemma cper_shift_dvar A rho delta c c' : cereg rho -> creg c -> creg c' ->
  cper A (cenv_shift dvar rho) (dcomp dvar delta) (comp_shift dvar c) (comp_shift dvar c') ->
  cper A rho delta c c'.
Proof.
  intros G Rc Rc' P.
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_id _ G) (dcomp_id_l delta)) in P.
  exact (cper_ext _ _ _ _ _ _ _ G (comp_eq_shift_dvar _ Rc) (comp_eq_shift_dvar _ Rc') Rc Rc' P).
Qed.

(** C3's [cper_glue_at], C2's [csem_glue] at one pair of environments:
    a [glue] is related to another whose cofibration holds at the same
    later stages, when the parts relate where the cofibration holds,
    the bases relate, and the equivalence's function sends the left
    part to the left base. *)
Lemma cper_glue_at l a T f B a' t u t' u' rho rho' delta : cereg rho -> cereg rho' ->
  cteq l (TGlue a T f B) rho delta (TGlue a T f B) rho delta -> cteq l B rho delta B rho delta ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta) a')) ->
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
  intros G G' (RW & DW) BB0 D Pts Pu FF0 Hfus.
  destruct (decide [] (csubst delta a)) eqn:Ed.
  - (* on the cofibration, both are their parts *)
    assert (Ed' : decide [] (csubst delta a') = true).
    { pose proof (D dvar) as Dv; rewrite (decide_dcomp _ dvar _ Ed) in Dv.
      rewrite (csubst_ext (dcomp dvar delta) delta a' (dcomp_id_l delta)) in Dv; exact (eq_sym Dv). }
    apply (cper_glue_on _ _ _ _ _ _ _ _ G Ed).
    refine (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
              (ccof_sym _ _ (ccof_glue_on _ _ _ _ _ G Ed))
              (ccof_sym _ _ (ccof_glue_on _ _ _ _ _ G' Ed')) _).
    exact (cper_shift_dvar _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
             (Pts dvar (decide_dcomp _ dvar _ Ed))).
  - (* off it, as in [csem_glue] *)
    apply (proj2 (cper_glue_off_iff _ _ _ _ _ _ _ _ _ _ G Ed DW)).
    split; [apply creg_eval, G | split; [apply creg_eval, G' | split]].
    2: { intros s Es.
         assert (Es' : decide [] (csubst (dcomp s delta) a') = true) by (rewrite <- D; exact Es).
         exact (cper_ccof _ _ _ _ _ _ _ (cereg_shift s _ G)
                  (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G'))
                  (ccof_sym _ _ (ccof_glue_shift_on _ _ _ _ _ _ G Es))
                  (ccof_sym _ _ (ccof_glue_shift_on _ _ _ _ _ _ G' Es'))
                  (Pts s Es)). }
    pose proof (cper_refl _ _ _ _ _ G Pu) as Puu.
    assert (L : cper B rho delta (cunglue a rho delta (ceval f rho delta) (ceval (glue a t u) rho delta))
                  (ceval u rho delta)).
    { apply (cper_unglue_glue l);
        [exact G | exact G | exact G | exact BB0 | exact Puu | reflexivity | exact Hfus |].
      intros sigma _; exact (cper_shift _ _ _ _ _ sigma G Puu). }
    assert (R : cper B rho delta
                  (cunglue a rho delta (ceval f rho delta) (ceval (glue a' t' u') rho' delta))
                  (ceval u rho delta)).
    { apply (cper_unglue_glue l); [exact G | exact G | exact G' | exact BB0 | exact Puu | exact D | |].
      - intros sigma Es.
        refine (cper_trans _ _ _ _ _ _ (cereg_shift sigma _ G) _ (Hfus sigma Es)).
        exact (FF0 sigma Es _ _ (cper_sym _ _ _ _ _ (cereg_shift sigma _ G) (Pts sigma Es))).
      - intros sigma _; exact (cper_shift _ _ _ _ _ sigma G (cper_sym _ _ _ _ _ G Pu)). }
    exact (cper_trans _ _ _ _ _ _ G L (cper_sym _ _ _ _ _ G R)).
Qed.

(** A [glue] is related to any computation whose part it relates to
    where the cofibration holds, and whose [unglue] its base relates
    to. *)
Lemma cper_glue_l_at l a T f B t u X rho delta : cereg rho -> creg X ->
  cteq l (TGlue a T f B) rho delta (TGlue a T f B) rho delta -> cteq l B rho delta B rho delta ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cper T (cenv_shift sigma rho) (dcomp sigma delta)
       (comp_shift sigma (ceval t rho delta)) (comp_shift sigma X)) ->
  cper B rho delta (ceval u rho delta) (cunglue a rho delta (ceval f rho delta) X) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cper B (cenv_shift sigma rho) (dcomp sigma delta)
       (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta)))
          (comp_shift sigma (ceval t rho delta)))
       (comp_shift sigma (ceval u rho delta))) ->
  cper (TGlue a T f B) rho delta (ceval (glue a t u) rho delta) X.
Proof.
  intros G RX (RW & DW) BB0 Pts Pu Hfus.
  destruct (decide [] (csubst delta a)) eqn:Ed.
  - (* on the cofibration, the [glue] is its part *)
    apply (cper_glue_on _ _ _ _ _ _ _ _ G Ed).
    apply (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_glue_on _ _ _ _ _ G Ed))).
    exact (cper_shift_dvar _ _ _ _ _ G (creg_eval _ _ _ G) RX (Pts dvar (decide_dcomp _ dvar _ Ed))).
  - (* off it, by its [unglue] and its part *)
    apply (proj2 (cper_glue_off_iff _ _ _ _ _ _ _ _ _ _ G Ed DW)).
    split; [apply creg_eval, G | split; [exact RX | split]].
    2: { intros s Es.
         apply (cper_l_ccof _ _ _ _ _ _ (cereg_shift s _ G) (creg_shift _ _ (creg_eval _ _ _ G))
           (ccof_sym _ _ (ccof_glue_shift_on _ _ _ _ _ _ G Es))).
         exact (Pts s Es). }
    pose proof (cper_refl _ _ _ _ _ G Pu) as Puu.
    assert (L : cper B rho delta (cunglue a rho delta (ceval f rho delta) (ceval (glue a t u) rho delta))
                  (ceval u rho delta)).
    { apply (cper_unglue_glue l);
        [exact G | exact G | exact G | exact BB0 | exact Puu | reflexivity | exact Hfus |].
      intros sigma _; exact (cper_shift _ _ _ _ _ sigma G Puu). }
    exact (cper_trans _ _ _ _ _ _ G L Pu).
Qed.

(** * The parts of a fiber *)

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
  intros G P; pose proof P as (l & R & DS & _); unfold hfiber in *.
  apply (cper_sigma_iff _ _ _ _ _ _ _ _ G DS) in P as (RH & RH' & H1 & H2 & _).
  set (Y := cfst H) in *.
  assert (RY : creg Y) by (apply creg_fst, RH).
  assert (GY : cereg (ccons Y E)) by (apply cereg_ccons; [exact RY | exact G]).
  pose proof H2 as (l2 & R2 & DP & _).
  apply (cper_path_iff _ _ _ _ _ _ _ _ _ GY DP) in H2 as (RP & RP' & L & L0 & L0' & L1 & L1').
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
  assert (Sp : forall c c' r, cper (ty_dshift (ty_ren S B)) (ccons Y E) (dscons r D) c c' ->
                 cper B E D c c').
  { intros c c' r Q; apply (proj1 (cper_dshift (ty_ren S B) _ D r c c' GY)) in Q.
    exact (proj1 (cper_ty_ren B S _ _ _ _ GY) Q). }
  assert (Sv : forall c, creg c -> cper B E D c (ceval (tm_ren S v) (ccons Y E) D) ->
                 cper B E D c (ceval v E D))
    by (intros c Rc; exact (proj1 (cper_csim_iff _ _ _ _ _ _ _ G Rc (Rv _) Rc
          (creg_eval _ _ _ G) (csim_refl _) (Sren v)))).
  split; [exact H1 | split; [| split; [| split; [| split]]]].
  - intros r; specialize (L dvar r).
    assert (Q : seq (dscons r (dcomp dvar D)) (dscons r D))
      by (intros [|n]; [reflexivity | apply (dcomp_id_l D n)]).
    apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ GY) GY (ceenv_shift_id _ GY) Q) in L.
    apply (cper_ext _ _ _ _ _ _ _ GY (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ RP))
             (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ RP')) (creg_papp _ _ RP) (creg_papp _ _ RP')) in L.
    exact (Sp _ _ _ L).
  - exact (EF _ (creg_papp _ _ RP) (Sp _ _ _ L0)).
  - exact (EF _ (creg_papp _ _ RP') (Sp _ _ _ L0')).
  - exact (Sv _ (creg_papp _ _ RP) (Sp _ _ _ L1)).
  - exact (Sv _ (creg_papp _ _ RP') (Sp _ _ _ L1')).
Qed.
