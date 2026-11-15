(** The motive of the induction that gives C5's gluing its Kan
    predicate at every line, and the lines of a Π line's parts. The
    induction goes on the line's derivation in [glu_], and its motive
    at a closure ([gkan_mot]) asks [gkan] at every syntactic line
    equal to the closure in the model, since [com_pi] composes in
    [B[F]] under the line's environment, not in [B] under [F] consed
    to it; GluingKanMotiveValid.v restricts it to valid lines
    ([gkan_motv]), over which the cases at the type formers are
    stated. At a Π line equal to a Π closure, the filler's line of
    each argument is equal to the closure's domain at a later stage
    and renaming ([cteq_pi_fill_line]), and the family at the filler
    is equal to the closure's family at the filler's value, which is
    related at the domain ([cteq_pi_fam_line]), the two halves of
    GluingKanPi.v's [gpi_parts_kan]. A line's environment at the stage
    of a filler's line is the line's at a composite stage
    ([ceenv_fill_shift]), as the cases at Σ and path lines read it. A
    part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingKanMotive.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export GluingKanPi GluingKanSigma GluingKanPath.
From Loquat.CartesianTarget Require Import NbeKanPiLaws NbeKanInst.

(** * The motive *)

(** Every syntactic line equal in the model to the closure [X] at [E] and [D] is Kan. *)
Definition gkan_mot (l : nat) (X : ty) (E : cenv) (D : stage) : Prop :=
  forall A rho delta, cereg rho -> cteq l A (cenv_shift dshift rho) (dup delta) X E D -> gkan l A rho delta.

(** A line's environment at the stage [s] of a filler's line, as the stage [dup (s ∘ dshift)]
    of the line's. *)
Lemma ceenv_fill_shift rho s : cereg rho ->
  ceenv (cenv_shift (dup (dcomp s dshift)) (cenv_shift dshift rho))
    (cenv_shift dshift (cenv_shift s (cenv_shift dshift rho))).
Proof.
  intros G k; unfold cenv_shift.
  eapply comp_eq_trans; [apply comp_eq_shift_comp, G |].
  apply comp_eq_sym.
  eapply comp_eq_trans; [apply comp_eq_shift, comp_eq_shift_comp, G |].
  eapply comp_eq_trans; [apply comp_eq_shift_comp, G |].
  apply comp_eq_shift_seq; [exact (G k) |].
  intros n; unfold dcomp, dup, dshift; cbn; rewrite ?dsubst_comp; reflexivity.
Qed.

(** * At a Π line's argument *)

(** The line of an argument's filler, as [gpi_parts_kan] reads it, is the domain of a Π closure
    equal to the line, at the stage [dup (s ∘ dshift)]. *)
Lemma cteq_pi_fill_line l A1 B1 X1 Y1 rho delta E D xi e s : cereg rho -> cereg E -> creg e ->
  cteq l (TPi A1 B1) (cenv_shift dshift rho) (dup delta) (TPi X1 Y1) E D ->
  let E0 := cenv_shift dshift (ccons e (cenv_ren xi (cenv_shift dvar rho))) in
  cteq l (ty_dsubst (dup dshift) (ty_ren S A1)) (cenv_shift dshift (cenv_shift s E0))
    (dup (dcomp s (dup (dcomp dvar delta))))
    X1 (cenv_ren xi (cenv_shift (dup (dcomp s dshift)) E)) (dcomp (dup (dcomp s dshift)) D).
Proof.
  intros G GE Re C E0.
  set (sg := dup (dcomp s dshift)).
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  pose proof (proj1 (cteq_pi_fam _ _ _ _ _ _ _ _ _ xi sg G1 GE C)) as T.
  assert (GE0 : cereg E0) by (unfold E0; reg).
  assert (Gx : cereg (cenv_shift dshift (cenv_shift s E0))) by reg.
  assert (G2 : cereg (cenv_ren xi (cenv_shift sg E))) by reg.
  rewrite <- (ty_dsubst_id X1).
  apply (proj2 (cteq_ty_dsubst l (ty_ren S A1) X1 (dup dshift) dvar _ _ _ _ Gx G2)).
  apply (proj2 (cteq_ty_ren_l l A1 S _ _ X1 _ _ Gx G2)).
  assert (G3 : cereg (cenv_ren xi (cenv_shift sg (cenv_shift dshift rho)))) by reg.
  assert (G4 : cereg (fun k => cenv_shift dshift (cenv_shift s E0) (S k))) by (intros k; apply Gx).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G3 G2 G4 G2 _ _ (ceenv_refl _) _ T).
  - intros k; unfold E0, cenv_ren, cenv_shift, ccons; cbn.
    rewrite !NbeSigmaRen.cren_shift_comm; apply comp_eq_ren.
    eapply comp_eq_trans; [apply comp_eq_shift_comp, G |].
    apply comp_eq_sym.
    eapply comp_eq_trans; [apply comp_eq_shift, comp_eq_shift, comp_eq_shift, comp_eq_shift_dvar, G |].
    eapply comp_eq_trans; [apply comp_eq_shift, comp_eq_shift_comp, G |].
    eapply comp_eq_trans; [apply comp_eq_shift_comp, G |].
    apply comp_eq_shift_seq; [exact (G k) |].
    intros n; reflexivity.
  - intros [| n]; [reflexivity |]; unfold sg, dcomp, dup, dshift; cbn; rewrite ?dsubst_comp; reflexivity.
  - exact (seq_sym _ _ (dcomp_id_r _)).
Qed.

(** * At a Π line's family *)

(** The family at an argument's filler, the filler's value related at the domain, is equal to the
    closure's family at that value, which is related at the closure's domain. *)
Lemma cteq_pi_fam_line l A1 B1 X1 Y1 rho delta E D : cereg rho -> cereg E ->
  cteq l (TPi A1 B1) (cenv_shift dshift rho) (dup delta) (TPi X1 Y1) E D ->
  forall r' xi e, cper A1 (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar (dscons (dsubst delta r') delta)) e e ->
  let Ee := ccons e (cenv_ren xi (cenv_shift dvar rho)) in
  let D0 := dcomp dvar delta in
  let AS := ty_ren S A1 in
  let E0 := cenv_shift dshift Ee in
  let Fv := fill AS r' cbot abort (var 0) in
  let v := ceval Fv E0 (dup D0) in
  cper AS E0 (dup D0) v v ->
  cper X1 (cenv_ren xi (cenv_shift dvar E)) (dcomp dvar D) v v /\
  cteq l (ty_subst (scons Fv (fun n => var (S n))) B1) E0 (dup D0)
    Y1 (ccons v (cenv_ren xi (cenv_shift dvar E))) (dcomp dvar D).
Proof.
  intros G GE C r' xi e He Ee D0 AS E0 Fv v Hv.
  destruct (cper_reg _ _ _ _ _ He) as (Re & _).
  assert (GEe : cereg Ee) by (unfold Ee; reg).
  assert (GE0 : cereg E0) by (unfold E0; reg).
  assert (Rv : creg v) by (apply creg_eval, GE0).
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  destruct (cteq_pi_fam _ _ _ _ _ _ _ _ _ xi dvar G1 GE C) as (TA & TB); cbv zeta in TA, TB.
  (* The filler's value at the domain. *)
  assert (EE : ceenv (fun k => E0 (S k)) (cenv_ren xi (cenv_shift dvar (cenv_shift dshift rho)))).
  { intros k; unfold E0, Ee, cenv_ren, cenv_shift, ccons; cbn.
    rewrite !NbeSigmaRen.cren_shift_comm; apply comp_eq_ren.
    eapply comp_eq_trans; [apply comp_eq_shift, comp_eq_shift_dvar, G |].
    apply comp_eq_sym, comp_eq_shift_dvar; apply G1. }
  assert (QD : seq (dup D0) (dcomp dvar (dup delta))).
  { intros [| n]; unfold D0, dcomp, dup, dshift; cbn; rewrite ?dsubst_comp; reflexivity. }
  set (E' := cenv_ren xi (cenv_shift dvar (cenv_shift dshift rho))) in *.
  assert (GS : cereg (fun k => E0 (S k))) by (intros k; apply GE0).
  assert (GE' : cereg E') by (unfold E'; reg).
  assert (GE1 : cereg (cenv_ren xi (cenv_shift dvar E))) by reg.
  pose proof (cper_eenv _ _ _ _ _ _ _ GS GE' EE QD (proj1 (cper_ty_ren _ _ _ _ _ _ GE0) Hv)) as Hv'.
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ v v GE' GE1 TA) Hv') as HX.
  split; [exact HX |].
  (* The family at the filler's value. *)
  assert (GZ : cereg (ccons v (fun k => E0 (S k)))) by (apply cereg_ccons; [exact Rv | exact GS]).
  assert (GZ' : cereg (ccons v E')) by (apply cereg_ccons; [exact Rv | exact GE']).
  assert (GY : cereg (ccons v (cenv_ren xi (cenv_shift dvar E)))) by (apply cereg_ccons; [exact Rv | exact GE1]).
  pose proof (cteq_sym _ _ _ _ _ _ _ GZ' GY (TB v v Hv')) as K.
  assert (K1 : cteq l Y1 (ccons v (cenv_ren xi (cenv_shift dvar E))) (dcomp dvar D) B1 (ccons v (fun k => E0 (S k))) (dup D0)).
  { refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GY GZ' GY GZ (ceenv_refl _) (seq_refl _) _ (seq_sym _ _ QD) K).
    apply ceenv_ccons; [apply comp_eq_refl | exact (ceenv_sym _ _ EE)]. }
  apply (cteq_sym _ _ _ _ _ _ _ GY GZ) in K1.
  exact (cteq_trans _ _ _ _ _ _ _ _ _ _ GE0 GZ GY (cteq_inst l S Fv B1 E0 (dup D0) GE0 (cteq_refl _ _ _ _ _ _ _ GZ GY K1)) K1).
Qed.
