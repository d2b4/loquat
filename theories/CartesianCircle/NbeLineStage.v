(** Moving C2's completeness-model relations along a line's later
    stages: a cofibration shifted past a line at a later stage, a
    relation at a constant line at a later stage, the evaluations of a
    path's application to the line's direction, read at the line's
    stage and at the later stage, and of a term shifted past the line,
    read at the later stage, and an evaluation at the stage [s ∘ σ]
    read at [σ], then [s].

    Source: Written here, following C2's NbeLineStage.v (CartesianGlue),
    unchanged; C2's file follows C2's NbeKanContr.v
    ([contr_tube_moves], [cper_eval_dvar]) and NbeNeUnglue.v
    ([cper_shift_comp]), for the tube of weak glue (NbeKanWtube.v)
    and weak glue (NbeKanWeak.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanContr, CartesianCircle.NbeSemPath,
    CartesianCircle.NbeSemSigma, CartesianCircle.NbeSubst,
    CartesianCircle.NbePerShiftGlue, CartesianInterval.InstanceLaws,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianCircle Require Export NbeKanContr.
From Loquat.CartesianCircle Require Import NbeSemPath NbeSemSigma NbeSubst NbePerShiftGlue.
Import ListNotations.

(** * Cofibrations at a later stage *)

(** A cofibration shifted past the line holds at a later stage of the
    line's stage where it holds at the later stage of the stage. *)
Lemma sat_shift_stage s x D c :
  Semantics.sat (dcomp s (dscons x D)) (cshift c) <-> Semantics.sat (dcomp s D) c.
Proof. rewrite Semantics.sat_cshift; apply Semantics.sat_ext; intros n; reflexivity. Qed.

Lemma sat_later s D c : Semantics.sat D c -> Semantics.sat (dcomp s D) c.
Proof. intros H; exact (Semantics.sat_mono _ s _ H). Qed.

Lemma entails_shift_stage s x D c :
  entails [] (csubst (dcomp s (dscons x D)) (cshift c)) <-> Semantics.sat (dcomp s D) c.
Proof.
  rewrite <- sat_shift_stage; split; [| apply sat_entails_nil].
  intros H; apply InstanceLaws.decide_csubst, decide_complete, H.
Qed.

(** * Relations at a later stage *)

(** The relation at the line's later stage is the relation at [B]. *)
Lemma cper_dshift_later B E D x s c c' : cereg E ->
  cper B (cenv_shift s E) (dcomp s D) c c' ->
  cper (ty_dshift B) (cenv_shift s E) (dcomp s (dscons x D)) c c'.
Proof.
  intros G P; destruct (cper_reg _ _ _ _ _ P) as (R & R').
  apply (proj2 (cper_dshift B _ _ (dsubst s x) c c' (cereg_shift s _ G))) in P.
  refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift s _ G) (cereg_shift s _ G) (ceenv_refl _) _
    (comp_eq_refl _) (comp_eq_refl _) R R' P).
  intros [| n]; reflexivity.
Qed.

(** A relation of computations shifted by the identity holds of the
    computations at the environment and stage themselves. *)
Lemma cper_unshift X E D c c' : cereg E -> creg c -> creg c' ->
  cper X (cenv_shift dvar E) (dcomp dvar D) (comp_shift dvar c) (comp_shift dvar c') ->
  cper X E D c c'.
Proof.
  intros G R R'; apply (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_id _ G)
    (dcomp_id_l D) (comp_eq_shift_id _ R) (comp_eq_shift_id _ R') R R').
Qed.

(** The evaluation of a path's application to the line's direction,
    read at the line's stage, and at a later stage. *)
Lemma cper_l_wpath0 Y E0 D0 d h E D y : cereg E0 -> cereg E ->
  cper Y E0 D0 (cpapp (csnd (ceval h E D)) y) d ->
  cper Y E0 D0 (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons y D)) d.
Proof.
  intros G0 G P.
  apply (cper_l_ccof _ _ _ (cpapp (ceval (tm_dshift (snd h)) E (dscons y D)) y));
    [exact G0 | apply creg_eval, G | apply ccof_sym, ccof_eval_papp, G |].
  apply (cper_l_sim _ _ _ (cpapp (ceval (snd h) E D) y));
    [exact G0 | apply creg_papp, creg_eval, G |
     apply csim_papp; intros m; apply eval_dsubst_sim |].
  apply (cper_l_ccof _ _ _ (cpapp (csnd (ceval h E D)) y));
    [exact G0 | apply creg_papp, creg_eval, G | | exact P].
  apply ccof_papp;
    [apply creg_snd, creg_eval, G | apply creg_eval, G | apply ccof_sym, ccof_eval_snd, G].
Qed.

Lemma cper_r_wpath0 Y E0 D0 c h E D y : cereg E0 -> cereg E ->
  cper Y E0 D0 c (cpapp (csnd (ceval h E D)) y) ->
  cper Y E0 D0 c (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons y D)).
Proof.
  intros G0 G P.
  apply (cper_r_ccof _ _ _ _ (cpapp (ceval (tm_dshift (snd h)) E (dscons y D)) y));
    [exact G0 | apply creg_eval, G | apply ccof_sym, ccof_eval_papp, G |].
  apply (cper_r_sim _ _ _ _ (cpapp (ceval (snd h) E D) y));
    [exact G0 | apply creg_papp, creg_eval, G |
     apply csim_papp; intros m; apply eval_dsubst_sim |].
  apply (cper_r_ccof _ _ _ _ (cpapp (csnd (ceval h E D)) y));
    [exact G0 | apply creg_papp, creg_eval, G | | exact P].
  apply ccof_papp;
    [apply creg_snd, creg_eval, G | apply creg_eval, G | apply ccof_sym, ccof_eval_snd, G].
Qed.

(** An evaluation at the line's stage, shifted to a later stage, is
    the evaluation at the later stage. *)
Lemma comp_eq_eval_line t E D x s : cereg E ->
  comp_eq (ceval t (cenv_shift s E) (dscons (dsubst s x) (dcomp s D)))
    (comp_shift s (ceval t E (dscons x D))).
Proof.
  intros G.
  assert (Q : seq (dscons (dsubst s x) (dcomp s D)) (dcomp s (dscons x D)))
    by (intros [| n]; reflexivity).
  exact (comp_eq_trans _ _ _ (comp_eq_eval _ _ _ _ _ (ceenv_refl _) Q)
    (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G))).
Qed.

Lemma cper_l_wpath Y E0 D0 d h E D x s : cereg E0 -> cereg E ->
  cper Y E0 D0 (cpapp (csnd (ceval h (cenv_shift s E) (dcomp s D))) (dsubst s x)) d ->
  cper Y E0 D0 (comp_shift s (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D))) d.
Proof.
  intros G0 G P; apply (cper_l_eq _ _ _ _ _ _ G0 (creg_shift _ _ (creg_eval _ _ _ G))
    (comp_eq_eval_line _ _ _ _ _ G)).
  exact (cper_l_wpath0 _ _ _ _ _ _ _ _ G0 (cereg_shift _ _ G) P).
Qed.

Lemma cper_r_wpath Y E0 D0 c h E D x s : cereg E0 -> cereg E ->
  cper Y E0 D0 c (cpapp (csnd (ceval h (cenv_shift s E) (dcomp s D))) (dsubst s x)) ->
  cper Y E0 D0 c (comp_shift s (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D))).
Proof.
  intros G0 G P; apply (cper_r_eq _ _ _ _ _ _ G0 (creg_shift _ _ (creg_eval _ _ _ G))
    (comp_eq_eval_line _ _ _ _ _ G)).
  exact (cper_r_wpath0 _ _ _ _ _ _ _ _ G0 (cereg_shift _ _ G) P).
Qed.

(** The evaluation of a term shifted past the line, read at a later
    stage. *)
Lemma cper_l_wung Y E0 D0 d u E D x s : cereg E0 -> cereg E ->
  cper Y E0 D0 (ceval u (cenv_shift s E) (dcomp s D)) d ->
  cper Y E0 D0 (comp_shift s (ceval (tm_dshift u) E (dscons x D))) d.
Proof.
  intros G0 G P; apply (cper_l_eq _ _ _ _ _ _ G0 (creg_shift _ _ (creg_eval _ _ _ G))
    (comp_eq_eval_line _ _ _ _ _ G)).
  apply (cper_l_sim _ _ _ (ceval u (cenv_shift s E) (dcomp s D)));
    [exact G0 | apply creg_eval, cereg_shift, G | intros m; apply eval_dsubst_sim | exact P].
Qed.

Lemma cper_r_wung Y E0 D0 c u E D x s : cereg E0 -> cereg E ->
  cper Y E0 D0 c (ceval u (cenv_shift s E) (dcomp s D)) ->
  cper Y E0 D0 c (comp_shift s (ceval (tm_dshift u) E (dscons x D))).
Proof.
  intros G0 G P; apply (cper_r_eq _ _ _ _ _ _ G0 (creg_shift _ _ (creg_eval _ _ _ G))
    (comp_eq_eval_line _ _ _ _ _ G)).
  apply (cper_r_sim _ _ _ _ (ceval u (cenv_shift s E) (dcomp s D)));
    [exact G0 | apply creg_eval, cereg_shift, G | intros m; apply eval_dsubst_sim | exact P].
Qed.

(** A split shifted to a later stage where its first cofibration
    holds is its first branch. *)

(** * Two shifts *)

(** The moves of an evaluation from the stage [s ∘ σ] to [σ], then
    [s]. *)
Lemma comp_eq_eval2 t rho delta sigma s : cereg rho ->
  comp_eq (ceval t (cenv_shift (dcomp s sigma) rho) (dcomp (dcomp s sigma) delta))
    (ceval t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))).
Proof.
  intros G; apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_comp, G | apply dcomp_assoc].
Qed.
