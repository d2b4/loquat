(** The case at Glue lines off their cofibrations of the Kan predicate's
    induction over valid lines (GluingKanMotiveValid.v):
    GluingKanGlueOff.v's [gglue_parts_kan] from the motive over valid
    lines at the closure's parts ([gkan_motv_glue_parts]), each part's
    line valid. A valid Glue line off its cofibration has a valid base
    at every later stage, and a valid [T] at every later stage where its
    cofibration holds ([kvalid_glue_parts]), by GluingKanMotiveGlue.v's
    [cteq_glue_parts] at each renaming of the line's environment; the
    parts' lines read under a stage and a dimension substitution are
    then valid by GluingKanMotiveValidSigma.v's [kvalid_shift] and
    [kvalid_ty_dsubst] ([gkan_motv_line]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingKanMotiveValidGlue.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export GluingKanMotiveValidSigma GluingKanMotiveGlue.
From Loquat.CartesianTarget Require Import NbeUnatOfTeq NbeShiftSumId.
Import List.ListNotations.

(** * The parts' validity *)

(** A valid Glue line off its cofibration has a valid base at every stage, and a valid [T] at
    every stage where its cofibration holds. *)
Lemma kvalid_glue_parts l c0 T0 f0 B0 E0 D0 : cereg E0 -> decide [] (csubst D0 c0) = false ->
  kvalid l (TGlue c0 T0 f0 B0) E0 D0 ->
  (forall s, kvalid l B0 (cenv_shift s E0) (dcomp s D0)) /\
  (forall s, decide [] (csubst (dcomp s D0) c0) = true -> kvalid l T0 (cenv_shift s E0) (dcomp s D0)).
Proof.
  intros G H0 W.
  (* At each renaming of the environment, the parts are equal to themselves at every stage. *)
  assert (P : forall xi,
    (forall s, cteq l B0 (cenv_shift s (cenv_ren xi E0)) (dcomp s D0) B0 (cenv_shift s (cenv_ren xi E0)) (dcomp s D0)) /\
    (forall s, decide [] (csubst (dcomp s D0) c0) = true ->
       cteq l T0 (cenv_shift s (cenv_ren xi E0)) (dcomp s D0) T0 (cenv_shift s (cenv_ren xi E0)) (dcomp s D0))).
  { intros xi.
    assert (G1 : cereg (cenv_ren xi E0)) by reg.
    assert (G2 : cereg (cenv_ren xi (cenv_shift dvar E0))) by reg.
    assert (Q : ceenv (cenv_ren xi (cenv_shift dvar E0)) (cenv_ren xi E0)).
    { intros k; apply comp_eq_ren, comp_eq_shift_dvar, G. }
    pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G2 G2 G1 G1 Q (dcomp_id_l _) Q (dcomp_id_l _) (W xi dvar)) as C.
    destruct (cteq_glue_parts _ _ _ _ _ _ _ _ _ _ _ _ _ G1 G1 H0 H0 C) as (_ & CB & CT).
    exact (Logic.conj CB CT). }
  assert (Q : forall xi sigma s,
    ceenv (cenv_shift (dcomp sigma s) (cenv_ren xi E0)) (cenv_ren xi (cenv_shift sigma (cenv_shift s E0)))).
  { intros xi sigma s k; eapply comp_eq_trans; [apply ceenv_shift_ren |].
    apply comp_eq_ren, comp_eq_sym, (ceenv_shift_comp _ _ _ G). }
  split.
  - intros s xi sigma.
    assert (G1 : cereg (cenv_shift (dcomp sigma s) (cenv_ren xi E0))) by reg.
    assert (G2 : cereg (cenv_ren xi (cenv_shift sigma (cenv_shift s E0)))) by reg.
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G1 G2 G2 (Q xi sigma s) (dcomp_assoc _ _ _) (Q xi sigma s)
      (dcomp_assoc _ _ _) (proj1 (P xi) (dcomp sigma s))).
  - intros s Hs xi sigma.
    assert (G1 : cereg (cenv_shift (dcomp sigma s) (cenv_ren xi E0))) by reg.
    assert (G2 : cereg (cenv_ren xi (cenv_shift sigma (cenv_shift s E0)))) by reg.
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G1 G2 G2 (Q xi sigma s) (dcomp_assoc _ _ _) (Q xi sigma s)
      (dcomp_assoc _ _ _) (proj2 (P xi) (dcomp sigma s) (eq_trans (eq_sym (decide_assoc _ _ _ _)) (decide_dcomp _ sigma _ Hs)))).
Qed.

(** * A line at a stage *)

(** The motive over valid lines at the closure under [sigma] gives the predicate at a valid line
    read under [sigma] and [zeta]. *)
Lemma gkan_motv_line l A1 X1 rho1 delta1 E D zeta sigma rho' delta' : cereg rho1 -> cereg E -> cereg rho' ->
  gkan_motv l X1 (cenv_shift sigma E) (dcomp sigma D) -> kvalid l A1 rho1 delta1 -> cteq l A1 rho1 delta1 X1 E D ->
  ceenv (cenv_shift sigma rho1) (cenv_shift dshift rho') -> seq (dcomp sigma delta1) (dcomp (dup delta') zeta) ->
  gkan l (ty_dsubst zeta A1) rho' delta'.
Proof.
  intros G1 GE G' M W C QE QD.
  assert (G'' : cereg (cenv_shift dshift rho')) by reg.
  apply M; [exact G' | | exact (cteq_line_at _ _ _ _ _ _ _ _ _ _ _ G1 GE G'' C QE QD)].
  apply kvalid_ty_dsubst; [exact G'' |].
  refine (kvalid_eenv _ _ _ _ _ _ _ G'' QE QD (kvalid_shift _ _ _ _ sigma G1 W)); reg.
Qed.

(** The motive over valid lines at every stage satisfying [P], where [P] holds at every stage
    after [s0], at every stage after [s0]. *)
Lemma gkan_motv_after l X E D s0 (P : stage -> Prop) : cereg E -> (forall t, P (dcomp t s0)) ->
  (forall sigma, P sigma -> gkan_motv l X (cenv_shift sigma E) (dcomp sigma D)) ->
  forall t, gkan_motv l X (cenv_shift t (cenv_shift s0 E)) (dcomp t (dcomp s0 D)).
Proof.
  intros GE HP IH t.
  refine (gkan_motv_eenv _ _ _ _ _ _ _ _ _ _ (IH _ (HP t))); [reg | reg | |].
  - intros k; apply comp_eq_sym, comp_eq_shift_comp, GE.
  - intros n; apply dcomp_assoc.
Qed.

(** * Glue lines *)

(** The motive over valid lines at a Glue closure's [B] at every stage, and at its [T] where its
    cofibration holds, gives what the case off the cofibration reads of a valid Glue line equal
    to it. *)
Theorem gkan_motv_glue_parts l c0 T0 f0 B0 a T f B rho delta E D : cereg rho -> cereg E ->
  decide [] (csubst (dup delta) c0) = false -> decide [] (csubst D a) = false ->
  (forall sigma, gkan_motv l B (cenv_shift sigma E) (dcomp sigma D)) ->
  (forall sigma, decide [] (csubst (dcomp sigma D) a) = true -> gkan_motv l T (cenv_shift sigma E) (dcomp sigma D)) ->
  kvalid l (TGlue c0 T0 f0 B0) (cenv_shift dshift rho) (dup delta) ->
  cteq l (TGlue c0 T0 f0 B0) (cenv_shift dshift rho) (dup delta) (TGlue a T f B) E D ->
  gglue_parts_kan l c0 T0 f0 B0 rho delta.
Proof.
  intros G GE H0 H1 IB IT W C.
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  destruct (cteq_glue_parts _ _ _ _ _ _ _ _ _ _ _ _ _ G1 GE H0 H1 C) as (Hd & CB & CT).
  destruct (kvalid_glue_parts _ _ _ _ _ _ _ G1 H0 W) as (WB & WT).
  pose proof (gkan_motv_after l B E D dvar (fun _ => True) GE (fun _ => I) (fun sigma _ => IB sigma)) as IB0.
  constructor.
  - (* The filler's line of [T], where [∀z.α] holds. *)
    intros s Hs s'.
    assert (Ha : decide [] (csubst (dcomp (dup s) D) a) = true).
    { rewrite <- Hd; apply NbeStageCases.decide_csat; cbn in Hs.
      refine (proj1 (CartesianInterval_Conj.Semantics.sat_ext _ _ _ _) Hs).
      seq_dims. }
    pose proof (gkan_motv_after l T E D (dup s) (fun sg => decide [] (csubst (dcomp sg D) a) = true) GE
      (fun t => eq_trans (eq_sym (decide_assoc _ _ _ _)) (decide_dcomp _ t _ Ha)) IT) as IT0.
    refine (gkan_motv_line _ _ _ _ _ _ _ _ (dup (dcomp s' dshift)) _ _ _ _ _ (IT0 _) (WT _ (eq_trans (Hd _) Ha)) (CT _ Ha) _ _);
      [reg | reg | reg | ceenv_shifts G | seq_dims].
  - (* The base. *)
    intros s; rewrite <- (ty_dsubst_id B0).
    refine (gkan_motv_line _ _ _ _ _ _ _ _ (dup s) _ _ _ _ _ (IB0 _) (WB dvar) (CB dvar) _ _);
      [reg | reg | reg | ceenv_shifts G | seq_dims].
  - (* The fiber's parts, at a point where the cofibration holds. *)
    intros r' s Hd'.
    set (s0 := dscons (dsubst s (dsubst delta r')) s).
    assert (Ha : decide [] (csubst (dcomp s0 D) a) = true).
    { rewrite <- Hd; unfold csubst1 in Hd'; rewrite csubst_comp in Hd'; erewrite csubst_ext; [exact Hd' |].
      unfold s0; seq_dims. }
    pose proof (gkan_motv_after l T E D s0 (fun sg => decide [] (csubst (dcomp sg D) a) = true) GE
      (fun t => eq_trans (eq_sym (decide_assoc _ _ _ _)) (decide_dcomp _ t _ Ha)) IT) as IT0.
    unfold GluingKanFiber.gfiber_parts_kan, gpath_parts_kan, ty_dshift, ty_dsubst1; cbv zeta; split; [| split].
    + rewrite ty_dsubst_comp.
      refine (gkan_motv_line _ _ _ _ _ _ _ _ dshift _ _ _ _ _ (IT0 _) (WT _ (eq_trans (Hd _) Ha)) (CT _ Ha) _ _);
        [reg | reg | reg | ceenv_shifts G | seq_dims].
    + intros s''; rewrite !ty_dsubst_comp.
      refine (gkan_motv_line _ _ _ _ _ _ _ _ (dcomp dshift (dcomp s'' dshift)) _ _ _ _ _ (IT0 _) (WT _ (eq_trans (Hd _) Ha)) (CT _ Ha) _ _);
        [reg | reg | reg | ceenv_shifts G | seq_dims].
    + intros s''; rewrite !ty_dsubst_comp.
      refine (gkan_motv_line _ _ _ _ _ _ _ _
        (dscons (dsubst (dcomp dshift (dcomp s'' (dcomp dshift s))) (dsubst delta r')) (dcomp dshift (dcomp s'' (dcomp dshift s))))
        _ _ _ _ _ (IB0 _) (WB dvar) (CB dvar) _ _); [reg | reg | reg | ceenv_shifts G | seq_dims].
  - (* The base at each target. *)
    intros r'; unfold ty_dshift, ty_dsubst1; rewrite ty_dsubst_comp.
    refine (gkan_motv_line _ _ _ _ _ _ _ _ (dscons (dsubst dshift (dsubst delta r')) dshift) _ _ _ _ G (IB0 _) (WB dvar) (CB dvar) _ _);
      [reg | reg | ceenv_shifts G | seq_dims].
Qed.
