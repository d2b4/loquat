(** Lines at a stage and Glue lines, for the cases of the Kan predicate's induction
    (GluingKanMotive.v) at Glue lines. A line's instance at a stage is the line read under the
    stage, so a line equal to a closure is, at each stage and renaming of the line, equal to the
    closure there ([cteq_line_at]). A Glue line off its cofibration, equal to a Glue closure off
    its own, has its cofibration agree with the closure's at every stage, its base equal to the
    closure's and, where the cofibration holds, its [T] equal to the closure's
    ([cteq_glue_parts]), which GluingKanMotiveValidGlue.v reads for GluingKanGlueOff.v's
    [gglue_parts_kan]. A Glue line on its cofibration is equal to its [T] ([cteq_glue_on_l]), at
    which GluingKanGlueOn.v's [gkan_glue_on] reads the predicate. Part (n4e7e4) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here. C3 (CartesianCircle) goes by the size of the line.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingKanMotive GluingKanGlueOff.
From Loquat.CartesianUniverses Require Import NbeKanGlueClauses.
Import List.ListNotations.

(** Equal stages written as substitutions of dimensions, pointwise. *)
Ltac dims_eq := cbn; rewrite ?dsubst_comp; first [reflexivity | apply dsubst_ext; intros ?; dims_eq].
Ltac seq_dims := let n := fresh "n" in intros n; destruct n as [| n]; unfold dcomp, dup, dshift, dscons; dims_eq.

(** Environments shifted by stages with equal composites, the environment [G] regular. *)
Ltac shift_norm G := repeat (eapply comp_eq_trans; [apply comp_eq_shift_comp; repeat apply creg_shift; apply G |]).
Ltac ceenv_shifts G := let k := fresh "k" in intros k; unfold cenv_shift; shift_norm G; apply comp_eq_sym;
  shift_norm G; apply comp_eq_sym, comp_eq_shift_seq; [apply G |]; seq_dims.

(** * A line at a stage *)

(** A line equal to a closure, read under [zeta] at an environment and stage that are the
    line's under [sigma], is equal to the closure under [sigma]. *)
Lemma cteq_line_at l A1 X1 rho1 delta1 E D zeta sigma rho' delta' : cereg rho1 -> cereg E -> cereg rho' ->
  cteq l A1 rho1 delta1 X1 E D ->
  ceenv (cenv_shift sigma rho1) rho' -> seq (dcomp sigma delta1) (dcomp delta' zeta) ->
  cteq l (ty_dsubst zeta A1) rho' delta' X1 (cenv_shift sigma E) (dcomp sigma D).
Proof.
  intros G1 GE G' C QE QD.
  assert (GsE : cereg (cenv_shift sigma E)) by reg.
  assert (Gs1 : cereg (cenv_shift sigma rho1)) by reg.
  rewrite <- (ty_dsubst_id X1).
  apply (proj2 (cteq_ty_dsubst l A1 X1 zeta dvar _ _ _ _ G' GsE)).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs1 GsE G' GsE QE QD (ceenv_refl _) (seq_sym _ _ (dcomp_id_r _))
    (cteq_shift _ _ _ _ _ _ _ sigma G1 GE C)).
Qed.

(** * Glue lines *)

(** A Glue type on its cofibration equal to a closure has its [T] equal to it. *)
Lemma cteq_glue_on_l l c0 T0 f0 B0 rho delta X E D : cereg rho -> cereg E ->
  decide [] (csubst delta c0) = true ->
  cteq l (TGlue c0 T0 f0 B0) rho delta X E D -> cteq l T0 rho delta X E D.
Proof.
  intros G GE Hc C.
  exact (cteq_sym _ _ _ _ _ _ _ GE G (cteq_glue_on_r _ _ _ _ _ _ _ _ _ _ GE G Hc (cteq_sym _ _ _ _ _ _ _ G GE C))).
Qed.

(** Equal Glue types off their cofibrations have cofibrations that agree at every stage, equal
    bases, and equal [T]s where the cofibrations hold. *)
Lemma cteq_glue_parts l c0 T0 f0 B0 a T f B E0 D0 E D : cereg E0 -> cereg E ->
  decide [] (csubst D0 c0) = false -> decide [] (csubst D a) = false ->
  cteq l (TGlue c0 T0 f0 B0) E0 D0 (TGlue a T f B) E D ->
  (forall s, decide [] (csubst (dcomp s D0) c0) = decide [] (csubst (dcomp s D) a)) /\
  (forall s, cteq l B0 (cenv_shift s E0) (dcomp s D0) B (cenv_shift s E) (dcomp s D)) /\
  (forall s, decide [] (csubst (dcomp s D) a) = true ->
     cteq l T0 (cenv_shift s E0) (dcomp s D0) T (cenv_shift s E) (dcomp s D)).
Proof.
  intros G0 GE H0 H1 (R & DC).
  destruct (teq_glue_glue_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 H1 DC) as (Hd & HB & HF).
  split; [exact Hd | split; [exact HB |]].
  intros s Hs; rewrite <- Hd in Hs; destruct (HF s Hs) as (RE & DE & Rf).
  destruct (proj1 (teq_equiv_parts_ _ _ _ _ _ _ _ _ _ _ _ _ _ DE Rf) (fun n => n) dvar) as (R1 & D1).
  assert (Gs0 : cereg (cenv_shift s E0)) by reg.
  assert (GsE : cereg (cenv_shift s E)) by reg.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ _ _ Gs0 GsE (ceenv_ren_id_shift _ Gs0) _ (ceenv_ren_id_shift _ GsE) _
    (ex_intro _ R1 D1)); [reg | reg | apply dcomp_id_l | apply dcomp_id_l].
Qed.
