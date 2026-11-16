(** The case at Π lines of the Kan predicate's induction over valid
    lines (GluingKanMotiveValid.v): the predicate at the filler's line
    and at the family at the filler from the motive over valid lines at
    the closure's parts ([gkan_motv_pi_fill], [gkan_motv_pi_fam]), so
    GluingKanPi.v's [gpi_parts_kan] ([gkan_motv_pi_parts]), each part's
    line valid. A line equal to some closure at every renaming of its
    environment is valid ([kvalid_of]), since the model's equality is a
    PER preserved by stages. A Π line's clauses quantify over renamings
    and arguments, and a part's line renamed is the part's line at the
    composite renaming and the renamed argument ([ceenv_fill_ren],
    [ceenv_arg_ren]), so each part is valid by the equality the line
    already has, with no hypothesis on the Π line's own validity. The
    renamed argument is related by NbeSubst.v's [cper_kripke] at the
    renamed domain ([cper_ren_at]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingKanMotiveValidPi.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export GluingKanMotiveValid.
From Loquat.CartesianTarget Require Import NbeUnatOfTeq NbeRenLaws NbeKanPiLaws.

(** * Valid lines *)

(** A line equal in the model to some closure at every renaming of its environment is valid. *)
Lemma kvalid_of l A rho delta : cereg rho ->
  (forall xi, exists X E D, cereg E /\ cteq l A (cenv_ren xi rho) delta X E D) -> kvalid l A rho delta.
Proof.
  intros G H xi sigma.
  destruct (H xi) as (X & E & D & GE & C).
  assert (G1 : cereg (cenv_ren xi rho)) by reg.
  assert (G2 : cereg (cenv_shift sigma (cenv_ren xi rho))) by reg.
  assert (G3 : cereg (cenv_ren xi (cenv_shift sigma rho))) by reg.
  assert (GE' : cereg (cenv_shift sigma E)) by reg.
  pose proof (cteq_shift _ _ _ _ _ _ _ sigma G1 GE C) as C1.
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ G2 GE' G2 C1 (cteq_sym _ _ _ _ _ _ _ G2 GE' C1)) as C2.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G2 G2 G3 G3 (ceenv_shift_ren _ _ _) (seq_refl _)
    (ceenv_shift_ren _ _ _) (seq_refl _) C2).
Qed.

(** Related computations, renamed, are related at the renamed closure, given a derivation from it. *)
Lemma cper_ren_at l A rho delta z Y rY dY c c' : cereg rho -> cereg rY -> creg c -> creg c' ->
  cteq l A (cenv_ren z rho) delta Y rY dY -> cper A rho delta c c' ->
  cper A (cenv_ren z rho) delta (cren z c) (cren z c').
Proof.
  intros G GY Rc Rc' C H.
  assert (Q : ceenv (cenv_ren z (cenv_shift dvar rho)) (cenv_ren z rho)).
  { apply ceenv_ren; intros k; apply comp_eq_shift_dvar, G. }
  assert (G1 : cereg (cenv_ren z rho)) by reg.
  assert (G2 : cereg (cenv_ren z (cenv_shift dvar rho))) by reg.
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 GY G2 GY (ceenv_sym _ _ Q) (seq_sym _ _ (dcomp_id_l _))
    (ceenv_refl _) (seq_refl _) C) as C1.
  pose proof (cper_kripke _ _ _ _ z dvar _ _ _ _ _ G GY C1 H) as H1.
  apply (cper_eenv _ _ _ _ _ _ _ G2 G1 Q (dcomp_id_l _)) in H1.
  refine (cper_ext _ _ _ _ _ _ _ G1 _ _ _ _ H1); [| | reg | reg].
  - apply comp_eq_ren, comp_eq_shift_dvar, Rc.
  - apply comp_eq_ren, comp_eq_shift_dvar, Rc'.
Qed.

(** * At a Π line's argument *)

(** A renamed filler's environment, as the filler's at the composite renaming and the renamed argument. *)
Lemma ceenv_fill_ren z xi e rho s :
  ceenv (cenv_ren z (cenv_shift dshift (cenv_shift s (cenv_shift dshift (ccons e (cenv_ren xi (cenv_shift dvar rho)))))))
    (cenv_shift dshift (cenv_shift s (cenv_shift dshift
       (ccons (cren z e) (cenv_ren (fun n => z (xi n)) (cenv_shift dvar rho)))))).
Proof.
  intros k; unfold cenv_ren, cenv_shift, ccons; rewrite <- !NbeSigmaRen.cren_shift_comm.
  destruct k as [| k]; [apply comp_eq_refl |].
  apply comp_eq_shift, comp_eq_shift, comp_eq_shift, comp_eq_ren_comp.
Qed.

(** The motive over valid lines at the domain's derivations, at every renaming and stage, gives
    the predicate at the line of each argument's filler: renamed, the line is the filler's line at
    the composite renaming and the renamed argument, so equal to the domain there. *)
Theorem gkan_motv_pi_fill l A1 B1 X1 Y1 rho delta E D : cereg rho -> cereg E ->
  (forall xi sigma, gkan_motv l X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D)) ->
  cteq l (TPi A1 B1) (cenv_shift dshift rho) (dup delta) (TPi X1 Y1) E D ->
  forall r' xi e, cper A1 (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar (dscons (dsubst delta r') delta)) e e ->
  forall s, gkan l (ty_dsubst (dup dshift) (ty_ren S A1))
    (cenv_shift s (cenv_shift dshift (ccons e (cenv_ren xi (cenv_shift dvar rho))))) (dcomp s (dup (dcomp dvar delta))).
Proof.
  intros G GE IH C r' xi e He s.
  destruct (cper_reg _ _ _ _ _ He) as (Re & _).
  apply (IH xi (dup (dcomp s dshift))); [reg | | exact (cteq_pi_fill_line _ _ _ _ _ _ _ _ _ _ _ s G GE Re C)].
  apply kvalid_of; [reg |]; intros z.
  assert (Rz : creg (cren z e)) by reg.
  pose proof (cteq_pi_fill_line _ _ _ _ _ _ _ _ _ (fun n => z (xi n)) _ s G GE Rz C) as T; cbv zeta in T.
  eexists _, _, _; split; [| refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (ceenv_sym _ _ (ceenv_fill_ren z xi e rho s)) (seq_refl _) (ceenv_refl _) (seq_refl _) T)]; reg.
Qed.

(** * At a Π line's family *)

(** A renamed argument's environment, as the one at the composite renaming and the renamed argument. *)
Lemma ceenv_arg_ren z xi e rho :
  ceenv (cenv_ren z (cenv_shift dshift (ccons e (cenv_ren xi (cenv_shift dvar rho)))))
    (cenv_shift dshift (ccons (cren z e) (cenv_ren (fun n => z (xi n)) (cenv_shift dvar rho)))).
Proof.
  intros k; unfold cenv_ren, cenv_shift, ccons; rewrite <- !NbeSigmaRen.cren_shift_comm.
  destruct k as [| k]; [apply comp_eq_refl |].
  apply comp_eq_shift, comp_eq_ren_comp.
Qed.

(** The motive over valid lines at the family's derivations gives the predicate at the family at
    each argument's filler: renamed, the family is the one at the composite renaming and the
    renamed argument, whose filler's value is related at the domain by [cper_ren_at]. *)
Theorem gkan_motv_pi_fam l A1 B1 X1 Y1 rho delta E D : cereg rho -> cereg E ->
  (forall xi sigma c, cper X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D) c c ->
     gkan_motv l Y1 (ccons c (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma D)) ->
  cteq l (TPi A1 B1) (cenv_shift dshift rho) (dup delta) (TPi X1 Y1) E D ->
  forall r' xi e, cper A1 (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar (dscons (dsubst delta r') delta)) e e ->
  let Ee := ccons e (cenv_ren xi (cenv_shift dvar rho)) in
  let D0 := dcomp dvar delta in
  let AS := ty_ren S A1 in
  let E0 := cenv_shift dshift Ee in
  let Fv := fill AS r' cbot abort (var 0) in
  cper AS E0 (dup D0) (ceval Fv E0 (dup D0)) (ceval Fv E0 (dup D0)) ->
  gkan l (ty_subst (scons Fv (fun n => var (S n))) B1) Ee D0.
Proof.
  intros G GE IH C r' xi e He Ee D0 AS E0 Fv Hv.
  destruct (cteq_pi_fam_line _ _ _ _ _ _ _ _ _ G GE C r' xi e He Hv) as (HX & T).
  destruct (cper_reg _ _ _ _ _ He) as (Re & _).
  apply (IH xi dvar _ HX); [unfold Ee; reg | | exact T].
  apply kvalid_of; [unfold E0, Ee; reg |]; intros z.
  set (xz := fun n => z (xi n)).
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
(* The argument, renamed. *)
  set (sg := dscons (dsubst delta r') dvar).
  destruct (cteq_pi_fam _ _ _ _ _ _ _ _ _ xz sg G1 GE C) as (TA1 & _); cbv zeta in TA1.
  assert (Q1 : ceenv (cenv_ren xz (cenv_shift sg (cenv_shift dshift rho))) (cenv_ren z (cenv_ren xi (cenv_shift dvar rho)))).
  { intros k; unfold cenv_ren, cenv_shift.
    eapply comp_eq_trans; [| apply comp_eq_sym, comp_eq_ren_comp].
    apply comp_eq_ren.
    eapply comp_eq_trans; [apply comp_eq_shift_comp, G |].
    apply comp_eq_shift_seq; [exact (G k) | intros n; reflexivity]. }
  assert (S1 : seq (dcomp sg (dup delta)) (dcomp dvar (dscons (dsubst delta r') delta))).
  { intros [| n]; unfold sg, dcomp, dup, dshift; cbn; rewrite ?dsubst_comp;
      [rewrite <- dsubst_comp, dsubst_id |]; reflexivity. }
  assert (GA : cereg (cenv_ren xi (cenv_shift dvar rho))) by reg.
  assert (GA1 : cereg (cenv_ren xz (cenv_shift sg (cenv_shift dshift rho)))) by reg.
  assert (GA2 : cereg (cenv_ren z (cenv_ren xi (cenv_shift dvar rho)))) by reg.
  assert (GX : cereg (cenv_ren xz (cenv_shift sg E))) by reg.
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GA1 GX GA2 GX Q1 S1 (ceenv_refl _) (seq_refl _) TA1) as TA2.
  pose proof (cper_ren_at _ _ _ _ z _ _ _ e e GA GX Re Re TA2 He) as He1.
  assert (Hez : cper A1 (cenv_ren xz (cenv_shift dvar rho)) (dcomp dvar (dscons (dsubst delta r') delta))
    (cren z e) (cren z e)) by (refine (cper_eenv _ _ _ _ _ _ _ GA2 _ (ceenv_ren_comp _ _ _) (seq_refl _) He1); reg).
  (* The filler's value, renamed. *)
  assert (GE0 : cereg E0) by (unfold E0, Ee; reg).
  set (v := ceval Fv E0 (dup D0)) in *.
  assert (Rv : creg v) by (apply creg_eval, GE0).
  destruct (cteq_pi_fam _ _ _ _ _ _ _ _ _ xz dvar G1 GE C) as (TA3 & _); cbv zeta in TA3.
  assert (Q2 : ceenv (cenv_ren xz (cenv_shift dvar (cenv_shift dshift rho))) (fun k => cenv_ren z E0 (S k))).
  { intros k; unfold E0, Ee, cenv_ren, cenv_shift, ccons; rewrite <- !NbeSigmaRen.cren_shift_comm.
    eapply comp_eq_trans; [| apply comp_eq_sym, comp_eq_ren_comp].
    apply comp_eq_ren.
    eapply comp_eq_trans; [apply comp_eq_shift_dvar, G1 |].
    apply comp_eq_sym, comp_eq_shift, comp_eq_shift_dvar, G. }
  assert (S2 : seq (dcomp dvar (dup delta)) (dup D0)).
  { intros [| n]; unfold D0, dcomp, dup, dshift; cbn; rewrite ?dsubst_comp; reflexivity. }
  assert (GB1 : cereg (cenv_ren xz (cenv_shift dvar (cenv_shift dshift rho)))) by reg.
  assert (GB2 : cereg (cenv_ren z E0)) by reg.
  assert (GB3 : cereg (fun k => cenv_ren z E0 (S k))) by (intros k; apply GB2).
  assert (GY : cereg (cenv_ren xz (cenv_shift dvar E))) by reg.
  assert (CAS : cteq l AS (cenv_ren z E0) (dup D0) X1 (cenv_ren xz (cenv_shift dvar E)) (dcomp dvar D)).
  { apply (proj2 (cteq_ty_ren_l l A1 S _ _ X1 _ _ GB2 GY)).
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GB1 GY GB3 GY Q2 S2 (ceenv_refl _) (seq_refl _) TA3). }
  pose proof (cper_ren_at _ _ _ _ z _ _ _ v v GE0 GY Rv Rv CAS Hv) as Hv1.
  set (E0z := cenv_shift dshift (ccons (cren z e) (cenv_ren xz (cenv_shift dvar rho)))).
  assert (QA : ceenv (cenv_ren z E0) E0z) by exact (ceenv_arg_ren z xi e rho).
  assert (GEz : cereg E0z) by (unfold E0z; reg).
  apply (cper_eenv _ _ _ _ _ _ _ GB2 GEz QA (seq_refl _)) in Hv1.
  assert (Qv : comp_eq (cren z v) (ceval Fv E0z (dup D0)))
    by exact (comp_eq_trans _ _ _ (comp_eq_ren_eval z Fv E0 (dup D0)) (comp_eq_eval Fv _ _ _ _ QA (seq_refl _))).
  assert (Rvz : creg (ceval Fv E0z (dup D0))) by (apply creg_eval, GEz).
  pose proof (cper_ext _ _ _ _ _ _ _ GEz Qv Qv Rvz Rvz Hv1) as Hvz.
  destruct (cteq_pi_fam_line _ _ _ _ _ _ _ _ _ G GE C r' xz (cren z e) Hez Hvz) as (_ & Tz).
  assert (GYz : cereg (ccons (ceval Fv E0z (dup D0)) (cenv_ren xz (cenv_shift dvar E))))
    by (apply cereg_ccons; [exact Rvz | exact GY]).
  exists Y1, (ccons (ceval Fv E0z (dup D0)) (cenv_ren xz (cenv_shift dvar E))), (dcomp dvar D); split; [exact GYz |].
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GEz GYz GB2 GYz (ceenv_sym _ _ QA) (seq_refl _) (ceenv_refl _) (seq_refl _) Tz).
Qed.

(** * The parts *)

(** The motive over valid lines at a Π closure's domain and family gives what the case at Π reads
    of a line equal to it. *)
Corollary gkan_motv_pi_parts l A1 B1 X1 Y1 rho delta E D : cereg rho -> cereg E ->
  (forall xi sigma, gkan_motv l X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D)) ->
  (forall xi sigma c, cper X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D) c c ->
     gkan_motv l Y1 (ccons c (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma D)) ->
  cteq l (TPi A1 B1) (cenv_shift dshift rho) (dup delta) (TPi X1 Y1) E D ->
  gpi_parts_kan l A1 B1 rho delta.
Proof.
  intros G GE IA IB C r' xi e He; split.
  - exact (gkan_motv_pi_fill _ _ _ _ _ _ _ _ _ G GE IA C r' xi e He).
  - exact (gkan_motv_pi_fam _ _ _ _ _ _ _ _ _ G GE IB C r' xi e He).
Qed.
