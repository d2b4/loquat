(** Moving C2's completeness-model relations along a line's later
    stages: a cofibration shifted past a line at a later stage, a
    relation at a constant line at a later stage, the evaluations of a
    path's application to the line's direction and of a term shifted
    past the line, read at the later stage, and an evaluation at the
    stage [s ∘ σ] read at [σ], then [s].

    Source: Written here, following C2's NbeKanFiber.v
    ([contr_tube_moves], [cper_eval_dvar]) and NbeNeUnglue.v
    ([cper_shift_comp]), for the tube of weak glue (NbeKanWtube.v).

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.NbeKanFiber, CartesianGlue.NbeSemPath,
    CartesianGlue.NbeSemSigma, CartesianGlue.NbeSubst,
    CartesianGlue.NbePerShiftGlue, CartesianInterval.InstanceLaws,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianGlue Require Export NbeKanFiber.
From Loquat.CartesianGlue Require Import NbeSemPath NbeSemSigma NbeSubst NbePerShiftGlue.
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

(** The evaluations of a path's application to the line's direction
    and of a term shifted past the line, read at the later stage. *)
Lemma cper_l_wpath Y E0 D0 d h E D x s : cereg E0 -> cereg E ->
  cper Y E0 D0 (cpapp (csnd (ceval h (cenv_shift s E) (dcomp s D))) (dsubst s x)) d ->
  cper Y E0 D0 (comp_shift s (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D))) d.
Proof.
  intros G0 G P; set (E1 := cenv_shift s E); set (D1 := dcomp s D); set (y := dsubst s x).
  assert (G1 : cereg E1) by apply cereg_shift, G.
  assert (Q : seq (dcomp s (dscons x D)) (dscons y D1)) by (intros [| n]; reflexivity).
  apply (cper_l_eq _ _ _ (ceval (papp (tm_dshift (snd h)) (dvar 0)) E1 (dscons y D1)));
    [exact G0 | apply creg_shift, creg_eval, G |
     exact (comp_eq_trans _ _ _ (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ Q))
              (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G))) |].
  apply (cper_l_ccof _ _ _ (cpapp (ceval (tm_dshift (snd h)) E1 (dscons y D1)) y));
    [exact G0 | apply creg_eval, G1 | apply ccof_sym, ccof_eval_papp, G1 |].
  apply (cper_l_sim _ _ _ (cpapp (ceval (snd h) E1 D1) y));
    [exact G0 | apply creg_papp, creg_eval, G1 |
     apply csim_papp; intros m; apply eval_dsubst_sim |].
  apply (cper_l_ccof _ _ _ (cpapp (csnd (ceval h E1 D1)) y));
    [exact G0 | apply creg_papp, creg_eval, G1 | | exact P].
  apply ccof_papp;
    [apply creg_snd, creg_eval, G1 | apply creg_eval, G1 | apply ccof_sym, ccof_eval_snd, G1].
Qed.

Lemma cper_r_wpath Y E0 D0 c h E D x s : cereg E0 -> cereg E ->
  cper Y E0 D0 c (cpapp (csnd (ceval h (cenv_shift s E) (dcomp s D))) (dsubst s x)) ->
  cper Y E0 D0 c (comp_shift s (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D))).
Proof.
  intros G0 G P; set (E1 := cenv_shift s E); set (D1 := dcomp s D); set (y := dsubst s x).
  assert (G1 : cereg E1) by apply cereg_shift, G.
  assert (Q : seq (dcomp s (dscons x D)) (dscons y D1)) by (intros [| n]; reflexivity).
  apply (cper_r_eq _ _ _ _ (ceval (papp (tm_dshift (snd h)) (dvar 0)) E1 (dscons y D1)));
    [exact G0 | apply creg_shift, creg_eval, G |
     exact (comp_eq_trans _ _ _ (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ Q))
              (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G))) |].
  apply (cper_r_ccof _ _ _ _ (cpapp (ceval (tm_dshift (snd h)) E1 (dscons y D1)) y));
    [exact G0 | apply creg_eval, G1 | apply ccof_sym, ccof_eval_papp, G1 |].
  apply (cper_r_sim _ _ _ _ (cpapp (ceval (snd h) E1 D1) y));
    [exact G0 | apply creg_papp, creg_eval, G1 |
     apply csim_papp; intros m; apply eval_dsubst_sim |].
  apply (cper_r_ccof _ _ _ _ (cpapp (csnd (ceval h E1 D1)) y));
    [exact G0 | apply creg_papp, creg_eval, G1 | | exact P].
  apply ccof_papp;
    [apply creg_snd, creg_eval, G1 | apply creg_eval, G1 | apply ccof_sym, ccof_eval_snd, G1].
Qed.

Lemma cper_l_wung Y E0 D0 d u E D x s : cereg E0 -> cereg E ->
  cper Y E0 D0 (ceval u (cenv_shift s E) (dcomp s D)) d ->
  cper Y E0 D0 (comp_shift s (ceval (tm_dshift u) E (dscons x D))) d.
Proof.
  intros G0 G P; assert (G1 : cereg (cenv_shift s E)) by apply cereg_shift, G.
  assert (Q : seq (dcomp s (dscons x D)) (dscons (dsubst s x) (dcomp s D)))
    by (intros [| n]; reflexivity).
  apply (cper_l_eq _ _ _ (ceval (tm_dshift u) (cenv_shift s E) (dscons (dsubst s x) (dcomp s D))));
    [exact G0 | apply creg_shift, creg_eval, G |
     exact (comp_eq_trans _ _ _ (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ Q))
              (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G))) |].
  apply (cper_l_sim _ _ _ (ceval u (cenv_shift s E) (dcomp s D)));
    [exact G0 | apply creg_eval, G1 | intros m; apply eval_dsubst_sim | exact P].
Qed.

Lemma cper_r_wung Y E0 D0 c u E D x s : cereg E0 -> cereg E ->
  cper Y E0 D0 c (ceval u (cenv_shift s E) (dcomp s D)) ->
  cper Y E0 D0 c (comp_shift s (ceval (tm_dshift u) E (dscons x D))).
Proof.
  intros G0 G P; assert (G1 : cereg (cenv_shift s E)) by apply cereg_shift, G.
  assert (Q : seq (dcomp s (dscons x D)) (dscons (dsubst s x) (dcomp s D)))
    by (intros [| n]; reflexivity).
  apply (cper_r_eq _ _ _ _ (ceval (tm_dshift u) (cenv_shift s E) (dscons (dsubst s x) (dcomp s D))));
    [exact G0 | apply creg_shift, creg_eval, G |
     exact (comp_eq_trans _ _ _ (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ Q))
              (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G))) |].
  apply (cper_r_sim _ _ _ _ (ceval u (cenv_shift s E) (dcomp s D)));
    [exact G0 | apply creg_eval, G1 | intros m; apply eval_dsubst_sim | exact P].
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
