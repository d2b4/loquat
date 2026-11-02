(** The Kan predicate of C4's completeness model at the constant lines
    of a line's instance at a dimension [r], read on the right at a
    dimension [r1] equal to [r] at the stage. [ckan_line] reads both
    sides of a pair under one substitution of dimensions, but the
    premises of the incoherent composition ([ic_kan_widened],
    NbeKanIcomKan.v) ask the right side at [r1]; since a right side
    enters [ckan_at] only through its composition and its equality with
    the left one, both read at the stage, the composition is moved to a
    term substituted in its dimensions ([cper_r_dsubst], NbeKanFill.v),
    where [r] and [r1] agree. C4's Norm, part (n3d8g7c2),
    docs/plans/c4-norm.md.

    Source: Written here, following C3's NbeKanLineConst.v
    (CartesianCircle), with C4's levels; C4 has no [cteq_ext_iff], so
    the right side is moved by [cteq_eenv] (NbeSemDsubst.v). C3's file
    follows C2's NbeKanLineConst.v (CartesianGlue), unchanged; C2's file is written here, for the
    incoherent composition at Glue types of Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.11 (pp. 448–449), whose fiber at [r'] lies
    over the constant lines at [T⟨r'/z⟩] and [B⟨r'/z⟩], read in the
    completeness model of NbePer.v; the lines' instances follow C1c's
    NbeKanLine.v (CartesianPiSigma, [ckan_line_dup]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanLineGlueOff, CartesianUniverses.NbeKanFill,
    CartesianUniverses.NbeSemPath, CartesianUniverses.NbeRegular,
    CartesianUniverses.ContextLaws, CartesianInterval.Decision,
    CartesianInterval.InstanceLaws, CartesianInterval.Instances,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stages.
From Loquat.CartesianInterval Require Instances InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanLineGlueOff.
From Loquat.CartesianUniverses Require Import NbeKanFill NbeSemPath NbeRegular ContextLaws.
Import ListNotations.

(** * The right side at an equal dimension *)

(** Two dimensions equal at a stage give its lines equal instances. *)
Lemma seq_dup_dscons_at D s s1 x : dsubst D s = dsubst D s1 ->
  seq (dcomp (dscons x D) (dup (dscons s dvar))) (dcomp (dscons x D) (dup (dscons s1 dvar))).
Proof.
  intros E [| [| n]]; unfold dcomp, dup; cbn [dscons]; [reflexivity | | reflexivity].
  rewrite !dsubst_comp; exact E.
Qed.

(** A composition at a line instantiated at [s] is a composition with
    a fresh dimension, substituted by [s]. *)
Lemma com_dsubst_dscons Y s r1 r1' a t b :
  com (ty_dsubst (dup (dscons s dvar)) Y) r1 r1' a t b =
  tm_dsubst (dscons s dvar) (com Y (dshift_dim r1) (dshift_dim r1') (cshift a)
    (tm_dsubst (dup dshift) t) (tm_dshift b)).
Proof.
  cbn [tm_dsubst]; unfold dshift_dim, cshift, tm_dshift.
  rewrite !dsubst_comp, csubst_comp, !SyntaxLaws.tm_dsubst_comp; f_equal; symmetry;
    first [ erewrite dsubst_ext; [apply dsubst_id |] | erewrite csubst_ext; [apply csubst_id |]
          | erewrite SyntaxLaws.tm_dsubst_ext; [apply SyntaxLaws.tm_dsubst_id |] ];
    intros [| [| n]]; reflexivity.
Qed.

(** The right side of a type equality, under substitutions that agree
    after the stage. *)
Lemma cteq_r_dsubst_seq l A Y zeta zeta1 E E' D : cereg E -> cereg E' ->
  seq (dcomp D zeta) (dcomp D zeta1) ->
  cteq l A E D (ty_dsubst zeta Y) E' D -> cteq l A E D (ty_dsubst zeta1 Y) E' D.
Proof.
  intros G G' Q; rewrite <- (SyntaxLaws.ty_dsubst_id A), !(cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G G').
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G' G G' (ceenv_refl _) (seq_refl _) (ceenv_refl _) Q).
Qed.

(** A right side instantiated at [s] is Kan as one at [s1], where [s]
    and [s1] are equal at the stage. *)
Lemma ckan_at_r_dim l A Y s s1 rho rho' delta : cereg rho -> cereg rho' -> dsubst delta s = dsubst delta s1 ->
  ckan_at l A (ty_dsubst (dup (dscons s dvar)) Y) rho rho' delta ->
  ckan_at l A (ty_dsubst (dup (dscons s1 dvar)) Y) rho rho' delta.
Proof.
  intros G G' E K r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (E' : forall sigma, dsubst (dcomp sigma delta) s1 = dsubst (dcomp sigma delta) s).
  { intros sigma; unfold dcomp; rewrite <- !dsubst_comp, E; reflexivity. }
  assert (HA0 : forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ty_dsubst (dup (dscons s dvar)) Y) (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).
  { intros sigma x; apply (cteq_r_dsubst_seq _ _ _ (dup (dscons s1 dvar)));
      [apply cereg_shift, G | apply cereg_shift, G' | apply seq_dup_dscons_at, E' | apply HA]. }
  destruct (K r r1 r' r1' a a' t t' b b' Er Er' Ea HA0 Hb Ht Htb) as (P & Q); split; [| exact Q].
  rewrite com_dsubst_dscons in P |- *.
  apply (cper_r_dsubst _ _ _ _ _ _ _ _ (dcomp delta (dscons s dvar)) G G' (creg_eval _ _ _ G)).
  - intros [| n]; [exact (eq_sym E) | reflexivity].
  - exact (proj1 (cper_r_dsubst _ _ _ _ _ _ _ _ _ G G' (creg_eval _ _ _ G) (seq_refl _)) P).
Qed.

(** * Constant lines *)

(** [dconst r]: the constant line at the instance at [r]. *)
Definition dconst (r : dim) : nat -> dim := dscons (dshift_dim r) dshift.

Lemma ty_dsubst_dconst r X : ty_dsubst (dconst r) X = ty_dshift (ty_dsubst1 r X).
Proof.
  unfold ty_dshift, ty_dsubst1; rewrite SyntaxLaws.ty_dsubst_comp.
  apply SyntaxLaws.ty_dsubst_ext; intros [| n]; reflexivity.
Qed.

Lemma ty_dshift_dsubst1 r Z : ty_dshift (ty_dsubst1 r Z) = ty_dsubst (dup (dscons r dvar)) (ty_dshift Z).
Proof.
  unfold ty_dshift, ty_dsubst1; rewrite !SyntaxLaws.ty_dsubst_comp.
  apply SyntaxLaws.ty_dsubst_ext; intros [| n]; reflexivity.
Qed.

Lemma ty_dshift2_dsubst1 r Z : ty_dshift (ty_dshift (ty_dsubst1 r Z)) =
  ty_dsubst (dup (dscons (dshift_dim r) dvar)) (ty_dshift (ty_dsubst (dup dshift) Z)).
Proof.
  unfold ty_dshift, ty_dsubst1; rewrite !SyntaxLaws.ty_dsubst_comp.
  apply SyntaxLaws.ty_dsubst_ext; intros [| n]; unfold dshift_dim; cbn; rewrite ?dsubst_comp; reflexivity.
Qed.

Lemma ty_dsubst_dup_dshift_dshift W : ty_dsubst (dup dshift) (ty_dshift W) = ty_dshift (ty_dshift W).
Proof.
  unfold ty_dshift; rewrite !SyntaxLaws.ty_dsubst_comp; apply SyntaxLaws.ty_dsubst_ext; intros n; reflexivity.
Qed.

Lemma seq_dconst x D r : seq (dcomp (dscons x D) (dconst r)) (dscons (dsubst D r) D).
Proof.
  intros [| n]; unfold dcomp, dconst, dshift_dim; cbn [dscons]; [| reflexivity].
  rewrite dsubst_comp; reflexivity.
Qed.

(** A line valid at its points [r] gives its constant lines at [r]
    valid lines. *)
Section Const.

Variables (psi : list cof) (Gamma : list ty) (r : dim) (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (Hs : forall sigma, Instances.sat (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta)) psi)
  (Ht : forall sigma, csub_per Gamma (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
     tau (cenv_shift sigma rho) tau' (cenv_shift sigma rho')).

Lemma sat_const sigma x : Instances.sat (dscons x (dcomp sigma delta)) (map (csubst (dconst r)) psi).
Proof.
  apply InstanceLaws.sat_map_csubst.
  exact (InstanceLaws.sat_seq _ _ _ (seq_sym _ _ (seq_dconst _ _ _)) (Hs sigma)).
Qed.

Lemma csub_per_const sigma x :
  csub_per (dctx (dconst r) Gamma) (dscons x (dcomp sigma delta)) (fun n => tm_dsubst (dconst r) (tau n))
    (cenv_shift sigma rho) (fun n => tm_dsubst (dconst r) (tau' n)) (cenv_shift sigma rho').
Proof.
  exact (csub_per_dsubst _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (seq_sym _ _ (seq_dconst _ _ _)) (Ht sigma)).
Qed.

(** The constant line at [X⟨r/z⟩] is Kan against the one at
    [X'⟨r1/z⟩]. *)
Theorem ckan_const l X X' r1 : dsubst delta r = dsubst delta r1 ->
  ckan_line (map (csubst (dconst r)) psi) (dctx (dconst r) Gamma) l (ty_dsubst (dconst r) X)
    (ty_dsubst (dconst r) X') ->
  ckan_at l (ty_dshift (ty_dsubst1 r (ty_subst tau X))) (ty_dshift (ty_dsubst1 r1 (ty_subst tau' X')))
    rho rho' delta.
Proof.
  intros E K.
  rewrite (ty_dshift_dsubst1 r1); apply (ckan_at_r_dim _ _ _ r _ _ _ _ G G' E).
  rewrite <- ty_dshift_dsubst1, <- !ty_dsubst_dconst, !SubstLaws.ty_dsubst_subst.
  apply K; [exact G | exact G' | exact sat_const | exact csub_per_const].
Qed.

(** The same with a dimension inserted, at the later stages. *)
Theorem ckan_const_dup l X X' r1 : dsubst delta r = dsubst delta r1 ->
  ckan_line (map (csubst (dup dshift)) (map (csubst (dconst r)) psi))
    (map (ty_dsubst (dup dshift)) (dctx (dconst r) Gamma))
    l (ty_dsubst (dup dshift) (ty_dsubst (dconst r) X)) (ty_dsubst (dup dshift) (ty_dsubst (dconst r) X')) ->
  forall sigma y, ckan_at l (ty_dshift (ty_dshift (ty_dsubst1 r (ty_subst tau X))))
    (ty_dshift (ty_dshift (ty_dsubst1 r1 (ty_subst tau' X'))))
    (cenv_shift sigma rho) (cenv_shift sigma rho') (dscons y (dcomp sigma delta)).
Proof.
  intros E K sigma y.
  pose proof (ckan_line_dup _ _ _ _ _ K _ _ _ _ _ G G' sat_const csub_per_const sigma y) as K1.
  rewrite <- !SubstLaws.ty_dsubst_subst, !ty_dsubst_dconst, !ty_dsubst_dup_dshift_dshift in K1.
  rewrite (ty_dshift2_dsubst1 r1).
  apply (ckan_at_r_dim _ _ _ (dshift_dim r)); [apply cereg_shift, G | apply cereg_shift, G' | |].
  - unfold dshift_dim; rewrite !dsubst_comp; unfold dcomp; cbn.
    rewrite <- !dsubst_comp, E; reflexivity.
  - rewrite <- ty_dshift2_dsubst1; exact K1.
Qed.

End Const.
