(** The motive of the induction that gives C4's gluing its Kan predicate at every line, and its
    case at a Π line's argument. The induction goes on the line's derivation in [glu_], and its
    motive at a closure ([gkan_mot]) asks [gkan] at every syntactic line equal to the closure in the
    model, since [com_pi] composes in [B[F]] under the line's environment, not in [B] under [F]
    consed to it. At a Π line equal to a Π closure, the filler's line of each argument is equal to
    the closure's domain at a later stage and renaming ([cteq_pi_fill_line]), so the motive at the
    domain's derivations gives the predicate there ([gkan_mot_pi_fill]), the first half of
    GluingKanPi.v's [gpi_parts_kan]. Part (n4e7e1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here. C3 (CartesianCircle) goes by the size of the line.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export GluingKanPi.
From Loquat.CartesianUniverses Require Import NbeKanPiLaws.

(** * The motive *)

(** Every syntactic line equal in the model to the closure [X] at [E] and [D] is Kan. *)
Definition gkan_mot (l : nat) (X : ty) (E : cenv) (D : stage) : Prop :=
  forall A rho delta, cereg rho -> cteq l A (cenv_shift dshift rho) (dup delta) X E D -> gkan l A rho delta.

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
