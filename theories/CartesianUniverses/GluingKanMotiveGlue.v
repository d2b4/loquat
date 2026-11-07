(** The cases of the Kan predicate's induction (GluingKanMotive.v) at Glue lines. A line's
    instance at a stage is the line read under the stage, so a line equal to a closure is, at
    each stage and renaming of the line, equal to the closure there ([cteq_line_at]), and the
    motive there gives the predicate at it ([gkan_mot_line]). A Glue line off its cofibration,
    equal to a Glue closure off its own, has its cofibration agree with the closure's at every
    stage, its base equal to the closure's and, where the cofibration holds, its [T] equal to the
    closure's ([cteq_glue_parts]), so the motive at the closure's [B] and [T] gives
    GluingKanGlueOff.v's [gglue_parts_kan] ([gkan_mot_glue_parts]). A Glue line on its
    cofibration is equal to its [T] ([cteq_glue_on_l]), at which GluingKanGlueOn.v's
    [gkan_glue_on] reads the predicate. Part (n4e7e4) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here. C3 (CartesianCircle) goes by the size of the line.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export GluingKanMotive GluingKanGlueOff.
From Loquat.CartesianUniverses Require Import NbeKanGlueClauses.
Import List.ListNotations.

(** Equal stages written as substitutions of dimensions, pointwise. *)
Local Ltac dims_eq := cbn; rewrite ?dsubst_comp; first [reflexivity | apply dsubst_ext; intros ?; dims_eq].
Local Ltac seq_dims := let n := fresh "n" in intros n; destruct n as [| n]; unfold dcomp, dup, dshift, dscons; dims_eq.

(** Environments shifted by stages with equal composites, the environment [G] regular. *)
Local Ltac shift_norm G := repeat (eapply comp_eq_trans; [apply comp_eq_shift_comp; repeat apply creg_shift; apply G |]).
Local Ltac ceenv_shifts G := let k := fresh "k" in intros k; unfold cenv_shift; shift_norm G; apply comp_eq_sym;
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

(** So the motive at the closure under [sigma] gives the predicate at the line read so. *)
Lemma gkan_mot_line l A1 X1 rho1 delta1 E D zeta sigma rho' delta' : cereg rho1 -> cereg E -> cereg rho' ->
  gkan_mot l X1 (cenv_shift sigma E) (dcomp sigma D) -> cteq l A1 rho1 delta1 X1 E D ->
  ceenv (cenv_shift sigma rho1) (cenv_shift dshift rho') -> seq (dcomp sigma delta1) (dcomp (dup delta') zeta) ->
  gkan l (ty_dsubst zeta A1) rho' delta'.
Proof.
  intros G1 GE G' M C QE QD.
  apply M; [exact G' |].
  apply (cteq_line_at _ _ _ _ _ _ _ _ _ _ _ G1 GE (cereg_shift _ _ G') C QE QD).
Qed.

(** The motive at every stage satisfying [P], where [P] holds at every stage after [s0], at
    every stage after [s0]. *)
Lemma gkan_mot_after l X E D s0 (P : stage -> Prop) : cereg E -> (forall t, P (dcomp t s0)) ->
  (forall sigma, P sigma -> gkan_mot l X (cenv_shift sigma E) (dcomp sigma D)) ->
  forall t, gkan_mot l X (cenv_shift t (cenv_shift s0 E)) (dcomp t (dcomp s0 D)).
Proof.
  intros GE HP IH t.
  refine (gkan_mot_eenv _ _ _ _ _ _ _ _ _ _ (IH _ (HP t))); [reg | reg | |].
  - intros k; apply comp_eq_sym, comp_eq_shift_comp, GE.
  - intros n; apply dcomp_assoc.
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

(** The motive at a Glue closure's [B] at every stage, and at its [T] where its cofibration
    holds, gives what the case off the cofibration reads of a Glue line equal to it. *)
Theorem gkan_mot_glue_parts l c0 T0 f0 B0 a T f B rho delta E D : cereg rho -> cereg E ->
  decide [] (csubst (dup delta) c0) = false -> decide [] (csubst D a) = false ->
  (forall sigma, gkan_mot l B (cenv_shift sigma E) (dcomp sigma D)) ->
  (forall sigma, decide [] (csubst (dcomp sigma D) a) = true -> gkan_mot l T (cenv_shift sigma E) (dcomp sigma D)) ->
  cteq l (TGlue c0 T0 f0 B0) (cenv_shift dshift rho) (dup delta) (TGlue a T f B) E D ->
  gglue_parts_kan l c0 T0 f0 B0 rho delta.
Proof.
  intros G GE H0 H1 IB IT C.
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  destruct (cteq_glue_parts _ _ _ _ _ _ _ _ _ _ _ _ _ G1 GE H0 H1 C) as (Hd & CB & CT).
  pose proof (gkan_mot_after l B E D dvar (fun _ => True) GE (fun _ => I) (fun sigma _ => IB sigma)) as IB0.
  constructor.
  - (* The filler's line of [T], where [∀z.α] holds. *)
    intros s Hs s'.
    assert (Ha : decide [] (csubst (dcomp (dup s) D) a) = true).
    { rewrite <- Hd; apply decide_csubst; cbn in Hs.
      refine (proj1 (Semantics.sat_ext _ _ _ _) Hs).
      seq_dims. }
    pose proof (gkan_mot_after l T E D (dup s) (fun sg => decide [] (csubst (dcomp sg D) a) = true) GE
      (fun t => eq_trans (eq_sym (decide_assoc _ _ _ _)) (decide_dcomp _ t _ Ha)) IT) as IT0.
    refine (gkan_mot_line _ _ _ _ _ _ _ _ (dup (dcomp s' dshift)) _ _ _ _ _ (IT0 _) (CT _ Ha) _ _);
      [reg | reg | reg | ceenv_shifts G | seq_dims].
  - (* The base. *)
    intros s; rewrite <- (ty_dsubst_id B0).
    refine (gkan_mot_line _ _ _ _ _ _ _ _ (dup s) _ _ _ _ _ (IB0 _) (CB dvar) _ _);
      [reg | reg | reg | ceenv_shifts G | seq_dims].
  - (* The fiber's parts, at a point where the cofibration holds. *)
    intros r' s Hd'.
    set (s0 := dscons (dsubst s (dsubst delta r')) s).
    assert (Ha : decide [] (csubst (dcomp s0 D) a) = true).
    { rewrite <- Hd; unfold csubst1 in Hd'; rewrite csubst_comp in Hd'; erewrite csubst_ext; [exact Hd' |].
      unfold s0; seq_dims. }
    pose proof (gkan_mot_after l T E D s0 (fun sg => decide [] (csubst (dcomp sg D) a) = true) GE
      (fun t => eq_trans (eq_sym (decide_assoc _ _ _ _)) (decide_dcomp _ t _ Ha)) IT) as IT0.
    unfold GluingKanFiber.gfiber_parts_kan, gpath_parts_kan, ty_dshift, ty_dsubst1; cbv zeta; split; [| split].
    + rewrite ty_dsubst_comp.
      refine (gkan_mot_line _ _ _ _ _ _ _ _ dshift _ _ _ _ _ (IT0 _) (CT _ Ha) _ _);
        [reg | reg | reg | ceenv_shifts G | seq_dims].
    + intros s''; rewrite !ty_dsubst_comp.
      refine (gkan_mot_line _ _ _ _ _ _ _ _ (dcomp dshift (dcomp s'' dshift)) _ _ _ _ _ (IT0 _) (CT _ Ha) _ _);
        [reg | reg | reg | ceenv_shifts G | seq_dims].
    + intros s''; rewrite !ty_dsubst_comp.
      refine (gkan_mot_line _ _ _ _ _ _ _ _
        (dscons (dsubst (dcomp dshift (dcomp s'' (dcomp dshift s))) (dsubst delta r')) (dcomp dshift (dcomp s'' (dcomp dshift s))))
        _ _ _ _ _ (IB0 _) (CB dvar) _ _); [reg | reg | reg | ceenv_shifts G | seq_dims].
  - (* The base at each target. *)
    intros r'; unfold ty_dshift, ty_dsubst1; rewrite ty_dsubst_comp.
    refine (gkan_mot_line _ _ _ _ _ _ _ _ (dscons (dsubst dshift (dsubst delta r')) dshift) _ _ _ _ G (IB0 _) (CB dvar) _ _);
      [reg | reg | ceenv_shifts G | seq_dims].
Qed.
