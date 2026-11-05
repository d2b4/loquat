(** Derivations moved to another left closure under every renaming
    and shift of the environments in C4's completeness model (C4's
    Norm, part (n3d8h2c1a2), docs/plans/c4-norm.md): NbeAbsCong.v's
    moves along environments equal slot by slot, along similar
    closures (NbeSimLevels.v's [teq_sim_lvl]), and so along a renaming
    of both types and a type weakened by a dimension; the move under
    every renaming and shift ([kmov]), and at Π, Σ and path types from
    their parts'. NbeAbsEquiv.v takes the types of equivalences by
    them.

    Source: Written here, following the clauses of [teq_] (NbePer.v),
    which read the parts of Π and Σ under every renaming and shift,
    with NbeAbsCong.v's moves at the formers, [teq_ext_lvl]
    (NbePerLaws.v) and [cclo_sim_ren_r] (NbeSubstWk.v). C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeAbsCong, CartesianUniverses.NbePerLaws,
    CartesianUniverses.NbeSimLevels, CartesianUniverses.NbeSimDir,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeSigmaRen,
    CartesianUniverses.NbeRenLaws, CartesianUniverses.NbeGlueCodes,
    CartesianUniverses.NbeBeta, CartesianUniverses.ContextLaws.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export NbeAbsCong.
From Loquat.CartesianUniverses Require Import NbePerLaws NbeSimLevels NbeSimDir NbeSubstWk NbeSigmaRen
  NbeRenLaws NbeGlueCodes NbeBeta ContextLaws.

(** * The move along environments and similar closures *)

(** An environment read along a renaming of its slots. *)
Lemma cereg_drop F (xi : nat -> nat) : cereg F -> cereg (fun k => F (xi k)).
Proof. intros G k; apply G. Qed.

Ltac regd := solve [reg] || (apply cereg_drop; regd).


Lemma amov_trans l X E dX Y EY dY B rho delta :
  amov l X E dX Y EY dY -> amov l Y EY dY B rho delta -> amov l X E dX B rho delta.
Proof. intros H1 H2 Z rZ dZ R GZ D; exact (H1 _ _ _ _ GZ (H2 _ _ _ _ GZ D)). Qed.

(** Along environments equal slot by slot, and equal stages. *)
Lemma amov_ext l X E dX B rho delta E1 dX1 rho1 delta1 :
  cereg E -> cereg E1 -> cereg rho -> cereg rho1 ->
  ceenv E E1 -> seq dX dX1 -> ceenv rho1 rho -> seq delta1 delta ->
  amov l X E dX B rho delta -> amov l X E1 dX1 B rho1 delta1.
Proof.
  intros GE GE1 Gr Gr1 CE SE Cr Sr H Y rY dY R GY D.
  apply (proj1 (teq_ext_lvl l _ _ _ _ _ _ _ (H _ _ _ _ GY
           (proj1 (teq_ext_lvl l _ _ _ _ _ _ _ D Gr1 GY) _ _ _ _ Gr GY Cr Sr (ceenv_refl _) (seq_refl _)))
           GE GY) _ _ _ _ GE1 GY CE SE (ceenv_refl _) (seq_refl _)).
Qed.

(** Along similar closures, either way. *)
Lemma amov_sim l b X E dX B rho delta : cereg E -> cereg rho ->
  dclo b X E dX B rho delta -> amov l X E dX B rho delta.
Proof.
  intros GE Gr S Y rY dY R GY D.
  exact (proj1 (teq_sim_lvl l _ _ _ _ _ _ _ D Gr GY) b X E dX Y rY dY GE GY S (dclo_refl b Y rY dY)).
Qed.

(** Along a renaming of both types, read off the environments. *)
Lemma amov_ren l X B F G d xi : cereg F -> cereg G ->
  amov l X (fun k => F (xi k)) d B (fun k => G (xi k)) d -> amov l (ty_ren xi X) F d (ty_ren xi B) G d.
Proof.
  intros GF GG H.
  assert (GF' : cereg (fun k => F (xi k))) by (intros k; apply GF).
  assert (GG' : cereg (fun k => G (xi k))) by (intros k; apply GG).
  apply (amov_trans _ _ _ _ X (fun k => F (xi k)) d); [apply (amov_sim l true); [exact GF | exact GF' |] |].
  { exact (cclo_sim_ren_r X xi F d). }
  apply (amov_trans _ _ _ _ B (fun k => G (xi k)) d); [exact H |].
  apply (amov_sim l false); [exact GG' | exact GG | exact (cclo_sim_ren_r B xi G d)].
Qed.

(** A type weakened by a dimension, at a stage extended by one. *)
Lemma cclo_sim_dshift A F d r : cclo_sim (ty_dshift A) F (dscons r d) A F d.
Proof.
  intros m; exists (fun k => k), dshift; split; [unfold ty_dshift; rewrite ty_ren_id; reflexivity |].
  split; [intros i; reflexivity | intros k; apply vsim_refl].
Qed.

Lemma amov_dshift l X B F G d r : cereg F -> cereg G ->
  amov l X F d B G d -> amov l (ty_dshift X) F (dscons r d) (ty_dshift B) G (dscons r d).
Proof.
  intros GF GG H.
  apply (amov_trans _ _ _ _ X F d); [apply (amov_sim l true); [exact GF | exact GF | apply cclo_sim_dshift] |].
  apply (amov_trans _ _ _ _ B G d); [exact H |].
  apply (amov_sim l false); [exact GG | exact GG | apply cclo_sim_dshift].
Qed.

(** * Under every renaming and shift *)

(** Two renamings and shifts, one after the other, are one. *)
Lemma ceenv_kripke2 xi sigma xi' sigma' F : cereg F ->
  ceenv (cenv_ren xi' (cenv_shift sigma' (cenv_ren xi (cenv_shift sigma F))))
        (cenv_ren (fun n => xi' (xi n)) (cenv_shift (dcomp sigma' sigma) F)).
Proof.
  intros GF k; unfold cenv_ren, cenv_shift; rewrite cren_shift_comm.
  eapply comp_eq_trans; [apply comp_eq_ren_comp |].
  apply comp_eq_ren, comp_eq_shift_comp, GF.
Qed.

Lemma ceenv_kripke xi sigma F F' : ceenv F F' ->
  ceenv (cenv_ren xi (cenv_shift sigma F)) (cenv_ren xi (cenv_shift sigma F')).
Proof. intros H k; apply comp_eq_ren, comp_eq_shift, H. Qed.

(** [kmov l X B F G d]: [X] under [F] takes the derivations of [B]
    under [G], and so under every renaming and shift of both. *)
Definition kmov (l : nat) (X B : ty) (F G : cenv) (d : stage) : Prop :=
  amov l X F d B G d /\
  forall xi sigma, amov l X (cenv_ren xi (cenv_shift sigma F)) (dcomp sigma d)
                     B (cenv_ren xi (cenv_shift sigma G)) (dcomp sigma d).

(** A family: at every regular value for its variable, under every
    renaming and shift. *)
Definition kfam (l : nat) (X B : ty) (F G : cenv) (d : stage) : Prop :=
  (forall a, creg a -> kmov l X B (ccons a F) (ccons a G) d) /\
  forall xi sigma a, creg a -> kmov l X B (ccons a (cenv_ren xi (cenv_shift sigma F)))
                                 (ccons a (cenv_ren xi (cenv_shift sigma G))) (dcomp sigma d).

Lemma kmov_ext l X B F G d F1 G1 d1 : cereg F -> cereg G -> cereg F1 -> cereg G1 ->
  ceenv F F1 -> ceenv G1 G -> seq d d1 -> kmov l X B F G d -> kmov l X B F1 G1 d1.
Proof.
  intros GF GG GF1 GG1 CF CG S [H0 H]; split.
  - apply (amov_ext l _ _ _ _ _ _ _ _ _ _ GF GF1 GG GG1 CF S CG (seq_sym _ _ S) H0).
  - intros xi sigma; refine (amov_ext l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H xi sigma)); try reg.
    + apply ceenv_kripke, CF.
    + apply dcomp_seq; [apply seq_refl | exact S].
    + apply ceenv_kripke, CG.
    + apply dcomp_seq; [apply seq_refl | apply seq_sym, S].
Qed.

Lemma kmov_kripke l X B F G d xi sigma : cereg F -> cereg G -> kmov l X B F G d ->
  kmov l X B (cenv_ren xi (cenv_shift sigma F)) (cenv_ren xi (cenv_shift sigma G)) (dcomp sigma d).
Proof.
  intros GF GG [H0 H]; split; [exact (H xi sigma) |]; intros xi' sigma'.
  refine (amov_ext l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H (fun n => xi' (xi n)) (dcomp sigma' sigma)));
    try reg.
  - exact (ceenv_sym _ _ (ceenv_kripke2 xi sigma xi' sigma' F GF)).
  - exact (dcomp_assoc_seq _ _ _ _ (seq_refl _)).
  - exact (ceenv_kripke2 xi sigma xi' sigma' G GG).
  - exact (seq_dcomp_assoc _ _ _ _ _ (seq_refl _) (seq_refl _)).
Qed.

Lemma kfam_kripke l X B F G d xi sigma : cereg F -> cereg G -> kfam l X B F G d ->
  kfam l X B (cenv_ren xi (cenv_shift sigma F)) (cenv_ren xi (cenv_shift sigma G)) (dcomp sigma d).
Proof.
  intros GF GG [_ H]; split; [exact (H xi sigma) |]; intros xi' sigma' a Ha.
  refine (kmov_ext l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H (fun n => xi' (xi n)) (dcomp sigma' sigma) a Ha));
    try reg.
  - exact (ceenv_ccons a a _ _ (comp_eq_refl _) (ceenv_sym _ _ (ceenv_kripke2 xi sigma xi' sigma' F GF))).
  - exact (ceenv_ccons a a _ _ (comp_eq_refl _) (ceenv_kripke2 xi sigma xi' sigma' G GG)).
  - exact (dcomp_assoc_seq _ _ _ _ (seq_refl _)).
Qed.

Lemma kmov_shift l X B F G d sigma : cereg F -> cereg G -> kmov l X B F G d ->
  amov l X (cenv_shift sigma F) (dcomp sigma d) B (cenv_shift sigma G) (dcomp sigma d).
Proof.
  intros GF GG [_ H].
  refine (amov_ext l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H (fun n => n) sigma)); try reg.
  - exact (fun k => comp_eq_ren_id _).
  - apply seq_refl.
  - exact (fun k => comp_eq_sym _ _ (comp_eq_ren_id _)).
  - apply seq_refl.
Qed.

Lemma kmov_ren l X B F G d xi : cereg F -> cereg G ->
  kmov l X B (fun k => F (xi k)) (fun k => G (xi k)) d -> kmov l (ty_ren xi X) (ty_ren xi B) F G d.
Proof.
  intros GF GG [H0 H]; split; [apply amov_ren; assumption |].
  intros xi' sigma; apply amov_ren; [reg | reg | exact (H xi' sigma)].
Qed.

(** * The formers *)

Lemma kmov_pi l X1 X2 B1 B2 F G d : cereg F -> cereg G ->
  kmov l X1 B1 F G d -> kfam l X2 B2 F G d -> kmov l (TPi X1 X2) (TPi B1 B2) F G d.
Proof.
  assert (P : forall F G d, cereg F -> cereg G -> kmov l X1 B1 F G d -> kfam l X2 B2 F G d ->
            amov l (TPi X1 X2) F d (TPi B1 B2) G d).
  { intros F0 G0 d0 GF GG H1 H2; apply amov_pi; [exact GF | exact GG | apply H1 |].
    intros xi sigma a Ha; apply (proj2 H2 xi sigma a Ha). }
  intros GF GG H1 H2; split; [apply P; assumption |].
  intros xi sigma; apply P; [regd | regd | apply kmov_kripke; assumption | apply kfam_kripke; assumption].
Qed.

Lemma kmov_sigma l X1 X2 B1 B2 F G d : cereg F -> cereg G ->
  kmov l X1 B1 F G d -> kfam l X2 B2 F G d -> kmov l (TSigma X1 X2) (TSigma B1 B2) F G d.
Proof.
  assert (P : forall F G d, cereg F -> cereg G -> kmov l X1 B1 F G d -> kfam l X2 B2 F G d ->
            amov l (TSigma X1 X2) F d (TSigma B1 B2) G d).
  { intros F0 G0 d0 GF GG H1 H2; apply amov_sigma; [exact GF | exact GG | apply H1 | | apply H1 |].
    - intros a Ha; apply (proj1 H2 a Ha).
    - intros xi sigma a Ha; apply (proj2 H2 xi sigma a Ha). }
  intros GF GG H1 H2; split; [apply P; assumption |].
  intros xi sigma; apply P; [regd | regd | apply kmov_kripke; assumption | apply kfam_kripke; assumption].
Qed.

(** Endpoints computing cofinally under every renaming and shift. *)
Definition kcof (e : tm) (F G : cenv) (d : stage) : Prop :=
  ccof (ceval e F d) (ceval e G d) /\
  forall xi sigma, ccof (ceval e (cenv_ren xi (cenv_shift sigma F)) (dcomp sigma d))
                     (ceval e (cenv_ren xi (cenv_shift sigma G)) (dcomp sigma d)).

(** Path types whose line is a type weakened by a dimension. *)
Lemma kmov_path l Y1 Y2 e0 e1 F G d : cereg F -> cereg G -> kmov l Y1 Y2 F G d ->
  kcof e0 F G d -> kcof e1 F G d ->
  kmov l (TPath (ty_dshift Y1) e0 e1) (TPath (ty_dshift Y2) e0 e1) F G d.
Proof.
  assert (P : forall F G d, cereg F -> cereg G -> kmov l Y1 Y2 F G d ->
            ccof (ceval e0 F d) (ceval e0 G d) -> ccof (ceval e1 F d) (ceval e1 G d) ->
            amov l (TPath (ty_dshift Y1) e0 e1) F d (TPath (ty_dshift Y2) e0 e1) G d).
  { intros F0 G0 d0 GF GG H C0 C1; apply amov_path; [exact GF | exact GG | | | | exact C0 | exact C1].
    - intros sigma r; apply amov_dshift; [regd | regd | apply kmov_shift; assumption].
    - apply amov_dshift; [exact GF | exact GG | apply H].
    - apply amov_dshift; [exact GF | exact GG | apply H]. }
  intros GF GG H [C0 K0] [C1 K1]; split; [apply P; assumption |].
  intros xi sigma; apply P; [regd | regd | apply kmov_kripke; assumption | apply K0 | apply K1].
Qed.

(** A variable, and a variable applied to one, where both
    environments hold the same computations there. *)
Lemma ccof_var_same n F G d : cereg F -> cereg G -> F n = G n ->
  ccof (ceval (var n) F d) (ceval (var n) G d).
Proof.
  intros GF GG E; apply (ccof_trans _ _ _ (ccof_var n F d GF)); rewrite E.
  apply ccof_sym, ccof_var, GG.
Qed.

Lemma kcof_var n F G d : cereg F -> cereg G -> F n = G n -> kcof (var n) F G d.
Proof.
  intros GF GG E; split; [apply ccof_var_same; assumption |].
  intros xi sigma; apply ccof_var_same; [regd | regd |]; cbv [cenv_ren cenv_shift]; rewrite E; reflexivity.
Qed.

Lemma ccof_app_same i j F G d : cereg F -> cereg G -> F i = G i -> F j = G j ->
  ccof (ceval (app (var i) (var j)) F d) (ceval (app (var i) (var j)) G d).
Proof.
  intros GF GG Ei Ej.
  apply (ccof_trans _ _ _ (ccof_eval_app _ _ F d GF)).
  refine (ccof_trans _ _ _ _ (ccof_sym _ _ (ccof_eval_app _ _ G d GG))).
  apply ccof_app; [apply creg_eval, GF | apply creg_eval, GG | apply creg_eval, GF | apply creg_eval, GG
                  | apply ccof_var_same; assumption | apply ccof_var_same; assumption].
Qed.

Lemma kcof_app i j F G d : cereg F -> cereg G -> F i = G i -> F j = G j -> kcof (app (var i) (var j)) F G d.
Proof.
  intros GF GG Ei Ej; split; [apply ccof_app_same; assumption |].
  intros xi sigma; apply ccof_app_same; [regd | regd | |]; cbv [cenv_ren cenv_shift];
    [rewrite Ei | rewrite Ej]; reflexivity.
Qed.
