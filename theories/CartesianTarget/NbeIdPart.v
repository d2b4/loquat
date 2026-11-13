(** The path type of an identity type in C5's completeness model, for
    the composition at the path type (NbeIdPrem.v). Related computations
    at an identity type, one a pair, are both pairs with equal
    cofibrations and paths related at the path type ([cper_id_path]),
    and equal identity types have equal path types ([cteq_id_path]).
    The line [id_line] that [vcom_id] composes at a stage [d] is the
    path type renamed past the paths of the base and of the tube and
    substituted by [d] ([id_line_part]), so it relates at a point what
    the path type relates at the point of [d] ([id_cper_iff],
    [id_cteq_iff]). Under those paths before the environment
    ([id_env]), the tube at the path type reads the path of the tube
    ([id_tube_cof]), and the base the path of the base ([id_base_cof]).
    A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSumPart.v, the parts of a
    sum, with a pair's path in place of an injection's payload and the
    path type in place of the part.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import EvalSimilar NbeComId NbeIdGluePath NbeSumPart.
From Loquat.CartesianTarget Require Import NbeSemPath NbeSlotCof NbeKanPiLaws NbeRbSum.
From Loquat.CartesianTarget Require Export NbeKanIdLaws.

(** * The paths of related computations at an identity type *)

(** Related computations at an identity type, the right one a pair,
    are both pairs, with equal cofibrations, and their paths are related
    at the path type. *)
Lemma cper_id_path_r A a0 a1 E D u v cf : cereg E -> cper (TId A a0 a1) E D u v -> cidp v cf ->
  (exists cf0, cidp u cf0 /\ cof_iff cf0 cf) /\
  cper (TPath (ty_dshift A) a0 a1) E D (cidpath u) (cidpath v).
Proof.
  intros G P Hv.
  destruct (cper_reg _ _ _ _ _ P) as (Ru & Rv).
  destruct (cper_id_elim _ _ _ _ _ _ _ G P) as (S & _).
  pose proof (comp_eq_ren_id_dvar u Ru) as Eu; pose proof (comp_eq_ren_id_dvar v Rv) as Ev.
  assert (Mu : cmono (cren (fun n => n) (comp_shift dvar u))) by apply creg_ren, creg_shift, Ru.
  assert (Mv : cmono (cren (fun n => n) (comp_shift dvar v))) by apply creg_ren, creg_shift, Rv.
  destruct (id_at_path _ _ _ _ (S (fun n => n) dvar) Mu Mv (cidp_ext _ _ _ (comp_eq_sym _ _ Ev) Hv))
    as ((cf0 & Hu & Ecf) & H).
  split; [exists cf0; split; [exact (cidp_ext _ _ _ Eu Hu) | exact Ecf] |].
  assert (GE : ceenv (cenv_ren (fun n => n) (cenv_shift dvar E)) E)
    by exact (ceenv_trans _ _ _ (ceenv_ren_id _) (ceenv_shift_dvar _ G)).
  assert (Gx : cereg (cenv_ren (fun n => n) (cenv_shift dvar E))) by apply cereg_ren, cereg_shift, G.
  apply (cper_eenv _ _ _ _ _ _ _ Gx G GE (dcomp_id_l D)) in H.
  exact (cper_ext _ _ _ _ _ _ _ G (comp_eq_idpath _ _ Eu) (comp_eq_idpath _ _ Ev)
    (creg_idpath _ Ru) (creg_idpath _ Rv) H).
Qed.

(** Likewise with the left one a pair. *)
Corollary cper_id_path A a0 a1 E D u v cf : cereg E -> cper (TId A a0 a1) E D u v -> cidp u cf ->
  (exists cf1, cidp v cf1 /\ cof_iff cf1 cf) /\
  cper (TPath (ty_dshift A) a0 a1) E D (cidpath u) (cidpath v).
Proof.
  intros G P Hu.
  destruct (cper_id_path_r _ _ _ _ _ _ _ _ G (cper_sym _ _ _ _ _ G P) Hu) as (Hv & H).
  split; [exact Hv | exact (cper_sym _ _ _ _ _ G H)].
Qed.

(** Equal identity types have equal path types. *)
Lemma cteq_id_path l A a0 a1 A' b0 b1 E D E' D' : cereg E -> cereg E' ->
  cteq l (TId A a0 a1) E D (TId A' b0 b1) E' D' ->
  cteq l (TPath (ty_dshift A) a0 a1) E D (TPath (ty_dshift A') b0 b1) E' D'.
Proof.
  intros G G' (R & Dr).
  destruct (teq_id_inv l (uels l) _ _ _ _ _ _ _ _ _ _ _ Dr) as (RA & RP & _ & DP & _).
  pose proof (DP (fun n => n) dvar) as D0.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ _ _ G G' _ (dcomp_id_l D) _ (dcomp_id_l D') (ex_intro _ _ D0)).
  - apply cereg_ren, cereg_shift, G.
  - apply cereg_ren, cereg_shift, G'.
  - exact (ceenv_trans _ _ _ (ceenv_ren_id _) (ceenv_shift_dvar _ G)).
  - exact (ceenv_trans _ _ _ (ceenv_ren_id _) (ceenv_shift_dvar _ G')).
Qed.

(** * The line of the composition at the path type *)

(** [id_line] is the path type renamed past the two paths and
    substituted by the stage. *)
Lemma id_line_part d A a0 a1 : id_line d A a0 a1 = part_ty d (TPath (ty_dshift A) a0 a1).
Proof. unfold id_line, part_ty, part_tm; cbn [ty_dsubst ty_ren]; rewrite ty_dshift_sim; reflexivity. Qed.

(** At a point of the line, [id_line] relates what the path type
    relates at the point of [d]. *)
Lemma id_cper_iff A a0 a1 u v E d sigma x c c' : creg u -> creg v -> cereg E ->
  cper (id_line d A a0 a1) (cenv_shift sigma (ccons u (ccons v E))) (dscons x (dcomp sigma dvar)) c c' <->
  cper (TPath (ty_dshift A) a0 a1) (cenv_shift sigma E) (dscons x (dcomp sigma d)) c c'.
Proof. rewrite id_line_part; exact (part_cper_iff _ _ _ _ _ _ _ _ _). Qed.

(** Likewise, two such lines are equal at a point where the path types
    are equal at the point of [d]. *)
Lemma id_cteq_iff l A a0 a1 A' b0 b1 u v E u' v' E' d sigma x : creg u -> creg v -> cereg E ->
  creg u' -> creg v' -> cereg E' ->
  cteq l (id_line d A a0 a1) (cenv_shift sigma (ccons u (ccons v E))) (dscons x (dcomp sigma dvar))
    (id_line d A' b0 b1) (cenv_shift sigma (ccons u' (ccons v' E'))) (dscons x (dcomp sigma dvar)) <->
  cteq l (TPath (ty_dshift A) a0 a1) (cenv_shift sigma E) (dscons x (dcomp sigma d))
    (TPath (ty_dshift A') b0 b1) (cenv_shift sigma E') (dscons x (dcomp sigma d)).
Proof. rewrite !id_line_part; exact (part_cteq_iff _ _ _ _ _ _ _ _ _ _ _ _). Qed.

(** * The environment of the composition at the path type *)

(** The paths of the base and of the tube as a path, before the
    environment, at a stage [d]. *)
Definition id_env (b t : tm) (E0 : cenv) (d : stage) : cenv :=
  ccons (cidpath (ceval b E0 d)) (ccons (cvtube (cidpath (ceval t (cenv_shift dshift E0) (dup d)))) E0).

Lemma creg_id_b b E0 d : cereg E0 -> creg (cidpath (ceval b E0 d)).
Proof. intros G; apply creg_idpath, creg_eval, G. Qed.

Lemma creg_id_t t E0 d : cereg E0 -> creg (cvtube (cidpath (ceval t (cenv_shift dshift E0) (dup d)))).
Proof. intros G; apply creg_cvtube, creg_idpath, creg_eval, cereg_shift, G. Qed.

Lemma cereg_id_env b t E0 d : cereg E0 -> cereg (id_env b t E0 d).
Proof. intros G; exact (cereg_ccons _ _ (creg_id_b b E0 d G) (cereg_ccons _ _ (creg_id_t t E0 d G) G)). Qed.

(** The tube at the path type, the line of the tube's paths, reads at a
    point as the tube's path there. *)
Lemma id_tube_cof b t E0 d sigma x : cereg E0 ->
  ccof (cidpath (ctube t E0 d sigma x)) (ctube (papp (var 1) (dvar 0)) (id_env b t E0 d) dvar sigma x).
Proof.
  intros G; assert (GS : cereg (cenv_shift sigma (id_env b t E0 d))) by apply cereg_shift, cereg_id_env, G.
  apply ccof_sym; unfold ctube.
  apply (ccof_trans _ _ _ (ccof_eval_papp _ _ _ _ GS)); cbn [dsubst dscons].
  apply (ccof_trans _ (cpapp (comp_shift sigma (cvtube (cidpath (ceval t (cenv_shift dshift E0) (dup d))))) x)).
  { apply ccof_papp; [apply creg_eval, GS | apply creg_shift, creg_id_t, G | apply (ccof_var 1 _ _ GS)]. }
  apply (ccof_trans _ _ _ (ccof_papp_vtube _ _ _ (creg_idpath _ (creg_eval _ _ _ (cereg_shift _ _ G))))).
  apply ccof_comp_eq.
  apply (comp_eq_trans _ (cidpath (comp_shift (dscons x sigma) (ceval t (cenv_shift dshift E0) (dup d)))));
    [intros m s; apply req_refl |].
  apply comp_eq_idpath.
  apply (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ (cereg_shift _ _ G))), comp_eq_eval.
  - exact (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) (ceenv_shift_seq _ _ _ G (dshift_seq x sigma))).
  - exact (seq_sim_cons _ _ _ _ (seq_refl _)).
Qed.

(** The base at the path type reads, at a stage, the path of the base
    there. *)
Lemma id_base_cof b t E0 d sigma : cereg E0 ->
  ccof (comp_shift sigma (ceval (var 0) (id_env b t E0 d) dvar)) (comp_shift sigma (cidpath (ceval b E0 d))).
Proof.
  intros G; pose proof (cereg_id_env b t E0 d G) as GE.
  apply (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_shift_eval _ _ _ _ GE))).
  exact (ccof_var 0 _ _ (cereg_shift _ _ GE)).
Qed.
