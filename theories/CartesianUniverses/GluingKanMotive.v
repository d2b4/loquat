(** The motive of the induction that gives C4's gluing its Kan predicate at every line, and its
    case at a Π line's argument. The induction goes on the line's derivation in [glu_], and its
    motive at a closure ([gkan_mot]) asks [gkan] at every syntactic line equal to the closure in the
    model, since [com_pi] composes in [B[F]] under the line's environment, not in [B] under [F]
    consed to it. At a Π line equal to a Π closure, the filler's line of each argument is equal to
    the closure's domain at a later stage and renaming ([cteq_pi_fill_line]), so the motive at the
    domain's derivations gives the predicate there ([gkan_mot_pi_fill]), the first half of
    GluingKanPi.v's [gpi_parts_kan]. The family at the filler is equal to the closure's family at
    the filler's value, which is related at the domain ([cteq_pi_fam_line]), so the motive at the
    family's derivations gives the second half ([gkan_mot_pi_fam]), and both give [gpi_parts_kan]
    ([gkan_mot_pi_parts]). At a Σ line equal to a Σ closure, the first components' line and
    the filler's are equal to the closure's domain, at the same stage and at a later one, and
    the second components' line over a term related along the line to the family at the term's
    value, so the motive at the parts gives GluingKanSigma.v's [gsig_parts_kan]
    ([gkan_mot_sigma_parts]). At a path line, the line with its dimensions exchanged is equal to
    the closure's line at a later stage and dimension, so the motive there gives
    GluingKanPath.v's [gpath_parts_kan] ([gkan_mot_path_parts]). Parts (n4e7e1) to (n4e7e3) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here. C3 (CartesianCircle) goes by the size of the line.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export GluingKanPi GluingKanSigma GluingKanPath.
From Loquat.CartesianUniverses Require Import NbeKanPiLaws NbeKanInst NbeSemPath.

(** * The motive *)

(** Every syntactic line equal in the model to the closure [X] at [E] and [D] is Kan. *)
Definition gkan_mot (l : nat) (X : ty) (E : cenv) (D : stage) : Prop :=
  forall A rho delta, cereg rho -> cteq l A (cenv_shift dshift rho) (dup delta) X E D -> gkan l A rho delta.

(** The motive holds at equal environments and stages. *)
Lemma gkan_mot_eenv l X E D E' D' : cereg E -> cereg E' -> ceenv E E' -> seq D D' ->
  gkan_mot l X E D -> gkan_mot l X E' D'.
Proof.
  intros GE GE' QE QD M A rho delta G C.
  apply M; [exact G |].
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 GE' G1 GE (ceenv_refl _) (seq_refl _) (ceenv_sym _ _ QE) (seq_sym _ _ QD) C).
Qed.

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

(** The motive at the domain's derivations, at every renaming and stage, gives the predicate at
    the line of each argument's filler. *)
Theorem gkan_mot_pi_fill l A1 B1 X1 Y1 rho delta E D : cereg rho -> cereg E ->
  (forall xi sigma, gkan_mot l X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D)) ->
  cteq l (TPi A1 B1) (cenv_shift dshift rho) (dup delta) (TPi X1 Y1) E D ->
  forall r' xi e, cper A1 (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar (dscons (dsubst delta r') delta)) e e ->
  forall s, gkan l (ty_dsubst (dup dshift) (ty_ren S A1))
    (cenv_shift s (cenv_shift dshift (ccons e (cenv_ren xi (cenv_shift dvar rho))))) (dcomp s (dup (dcomp dvar delta))).
Proof.
  intros G GE IH C r' xi e He s.
  destruct (cper_reg _ _ _ _ _ He) as (Re & _).
  apply (IH xi (dup (dcomp s dshift))); [reg |].
  exact (cteq_pi_fill_line _ _ _ _ _ _ _ _ _ _ _ s G GE Re C).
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

(** The motive at the family's derivations, at every renaming, stage and argument, gives the
    predicate at the family at each argument's filler, the filler related to itself. *)
Theorem gkan_mot_pi_fam l A1 B1 X1 Y1 rho delta E D : cereg rho -> cereg E ->
  (forall xi sigma c, cper X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D) c c ->
     gkan_mot l Y1 (ccons c (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma D)) ->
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
  apply (IH xi dvar _ HX); [unfold Ee; reg | exact T].
Qed.

(** The motive at a Π closure's domain and family gives what the case at Π reads of a line equal
    to it. *)
Corollary gkan_mot_pi_parts l A1 B1 X1 Y1 rho delta E D : cereg rho -> cereg E ->
  (forall xi sigma, gkan_mot l X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D)) ->
  (forall xi sigma c, cper X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D) c c ->
     gkan_mot l Y1 (ccons c (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma D)) ->
  cteq l (TPi A1 B1) (cenv_shift dshift rho) (dup delta) (TPi X1 Y1) E D ->
  gpi_parts_kan l A1 B1 rho delta.
Proof.
  intros G GE IA IB C r' xi e He; split.
  - exact (gkan_mot_pi_fill _ _ _ _ _ _ _ _ _ G GE IA C r' xi e He).
  - exact (gkan_mot_pi_fam _ _ _ _ _ _ _ _ _ G GE IB C r' xi e He).
Qed.

(** * At a Σ line *)

(** The motive at a Σ closure's domain and family gives what the case at Σ reads of a line
    equal to it. *)
Theorem gkan_mot_sigma_parts l A1 B1 X1 Y1 rho delta E D : cereg rho -> cereg E ->
  (forall xi sigma, gkan_mot l X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D)) ->
  (forall xi sigma c, cper X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D) c c ->
     gkan_mot l Y1 (ccons c (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma D)) ->
  cteq l (TSigma A1 B1) (cenv_shift dshift rho) (dup delta) (TSigma X1 Y1) E D ->
  gsig_parts_kan l A1 B1 rho delta.
Proof.
  intros G GE IA IB C.
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  destruct (cteq_sigma_parts _ _ _ _ _ _ _ _ _ G1 GE C) as (TA & TB).
  assert (IA0 : gkan_mot l X1 E D).
  { refine (gkan_mot_eenv _ _ _ _ _ _ _ GE (ceenv_ren_id_shift _ GE) _ (IA (fun n => n) dvar)); [reg | apply dcomp_id_l]. }
  cbv zeta; split; [exact (IA0 A1 rho delta G TA) | split].
  - (* The filler's line. *)
    intros s.
    set (sg := dup (dcomp s dshift)).
    assert (GsE : cereg (cenv_shift sg E)) by reg.
    assert (M : gkan_mot l X1 (cenv_shift sg E) (dcomp sg D)).
    { refine (gkan_mot_eenv _ _ _ _ _ _ _ GsE (ceenv_ren_id _) (seq_refl _) (IA (fun n => n) sg)); reg. }
    apply M; [reg |].
    assert (Gx : cereg (cenv_shift dshift (cenv_shift s (cenv_shift dshift rho)))) by reg.
    rewrite <- (ty_dsubst_id X1).
    apply (proj2 (cteq_ty_dsubst l A1 X1 (dup dshift) dvar _ _ _ _ Gx GsE)).
    assert (Gs1 : cereg (cenv_shift sg (cenv_shift dshift rho))) by reg.
    refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs1 GsE Gx GsE (ceenv_fill_shift _ _ G) _ (ceenv_refl _) _
      (cteq_shift _ _ _ _ _ _ _ sg G1 GE TA)).
    + intros [| n]; unfold sg, dcomp, dup, dshift; cbn; rewrite ?dsubst_comp; reflexivity.
    + exact (seq_sym _ _ (dcomp_id_r _)).
  - (* The second components' line, over a term related along the line. *)
    intros u Hu.
    set (Eg := cenv_shift dshift rho) in *.
    set (c := ceval u Eg (dup delta)).
    assert (Hc : cper A1 Eg (dup delta) c c) by exact (Hu dshift (dvar 0)).
    assert (Rc : creg c) by (apply creg_eval, G1).
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ c c G1 GE TA) Hc) as HX.
    assert (GE1 : cereg (cenv_ren (fun n => n) (cenv_shift dvar E))) by reg.
    assert (GcE : cereg (ccons c E)) by (apply cereg_ccons; [exact Rc | exact GE]).
    assert (GcE1 : cereg (ccons c (cenv_ren (fun n => n) (cenv_shift dvar E)))) by (apply cereg_ccons; [exact Rc | exact GE1]).
    pose proof (cper_eenv _ _ _ _ _ _ _ GE GE1 (ceenv_sym _ _ (ceenv_ren_id_shift _ GE)) (seq_sym _ _ (dcomp_id_l _)) HX) as HX'.
    refine (gkan_mot_eenv _ _ _ _ _ _ GcE1 GcE _ (dcomp_id_l _) (IB (fun n => n) dvar c HX') _ _ _ G _).
    { apply ceenv_ccons; [apply comp_eq_refl | exact (ceenv_ren_id_shift _ GE)]. }
    assert (GcEg : cereg (ccons c Eg)) by (apply cereg_ccons; [exact Rc | exact G1]).
    pose proof (TB c c Hc) as K.
    exact (cteq_trans _ _ _ _ _ _ _ _ _ _ G1 GcEg GcE
      (cteq_subst1_inst l u B1 Eg (dup delta) G1 (cteq_refl _ _ _ _ _ _ _ GcEg GcE K)) K).
Qed.

(** * At a path line *)

(** The motive at a path closure's line, at every stage and dimension, gives what the case at
    path types reads of a line equal to it: the line with its dimensions exchanged, at the stage
    [s], is the closure's line at the stage [dup (s ∘ dshift)] and the dimension [s 0]. *)
Theorem gkan_mot_path_parts l A1 a0 a1 X1 b0 b1 rho delta E D : cereg rho -> cereg E ->
  (forall sigma r, gkan_mot l X1 (cenv_shift sigma E) (dscons r (dcomp sigma D))) ->
  cteq l (TPath A1 a0 a1) (cenv_shift dshift rho) (dup delta) (TPath X1 b0 b1) E D ->
  gpath_parts_kan l A1 rho delta.
Proof.
  intros G GE IA C s.
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  set (sg := dup (dcomp s dshift)).
  assert (GsE : cereg (cenv_shift sg E)) by reg.
  apply (IA sg (dsubst dshift (s 0))); [reg |].
  assert (Gx : cereg (cenv_shift dshift (cenv_shift s (cenv_shift dshift rho)))) by reg.
  rewrite <- (ty_dsubst_id X1).
  apply (proj2 (cteq_ty_dsubst l A1 X1 dswap dvar _ _ _ _ Gx GsE)).
  assert (Gs1 : cereg (cenv_shift sg (cenv_shift dshift rho))) by reg.
  pose proof (cteq_path_line _ _ _ _ _ _ _ _ _ _ _ (dsubst dshift (s 0)) Gs1 GsE
    (cteq_shift _ _ _ _ _ _ _ sg G1 GE C)) as T.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs1 GsE Gx GsE (ceenv_fill_shift _ _ G) _ (ceenv_refl _) _ T).
  - intros [| [| n]]; unfold sg, dcomp, dup, dshift, dswap; cbn; rewrite ?dsubst_comp; reflexivity.
  - exact (seq_sym _ _ (dcomp_id_r _)).
Qed.
