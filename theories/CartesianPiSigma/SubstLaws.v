(** Laws of the substitution of terms for term variables of C1c, C1b's
    with the cases of Π and Σ: extensionality, identity and composition,
    how it commutes with renaming and with the substitution of dimension
    terms, and their consequences for the single substitutions that the
    typing rules use.

    Source: Written here, following the composition laws of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.6 (term
    substitution, and its composition with dimension substitution, p.
    441), in the σ-calculus form of Abadi, Cardelli, Curien and Lévy
    (Explicit Substitutions, JFP 1991).

    System: CartesianPiSigma. Layer: syntax.
    Dependencies: CartesianPiSigma.SyntaxLaws, CartesianInterval.Stages.

    License: MIT. *)

From Loquat.CartesianPiSigma Require Export SyntaxLaws.
From Loquat.CartesianInterval Require Import Stages.

(** * Substitution of terms *)

Lemma subst_ext_all :
  (forall A tau rho, (forall n, tau n = rho n) -> ty_subst tau A = ty_subst rho A) /\
  (forall t tau rho, (forall n, tau n = rho n) -> tm_subst tau t = tm_subst rho t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto;
    first [ apply H | apply H0 ];
    match goal with E : forall n : nat, _ = _ |- _ =>
      intros [|n]; unfold up, dlift; simpl; now rewrite ?E end.
Qed.

Definition ty_subst_ext A := proj1 subst_ext_all A.
Definition tm_subst_ext t := proj2 subst_ext_all t.

Lemma subst_ren_all :
  (forall A tau xi, ty_subst tau (ty_ren xi A) = ty_subst (fun n => tau (xi n)) A) /\
  (forall t tau xi, tm_subst tau (tm_ren xi t) = tm_subst (fun n => tau (xi n)) t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto; rw_ih;
    first [ apply ty_subst_ext | apply tm_subst_ext ]; now intros [|n].
Qed.

Definition ty_subst_ren A := proj1 subst_ren_all A.
Definition tm_subst_ren t := proj2 subst_ren_all t.

Lemma ren_subst_all :
  (forall A xi tau,
     ty_ren xi (ty_subst tau A) = ty_subst (fun n => tm_ren xi (tau n)) A) /\
  (forall t xi tau,
     tm_ren xi (tm_subst tau t) = tm_subst (fun n => tm_ren xi (tau n)) t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto; rw_ih;
    first [ apply ty_subst_ext | apply tm_subst_ext ];
    intros [|n]; unfold up, dlift, tm_dshift; simpl;
    rewrite ?tm_ren_comp, ?tm_dsubst_ren; auto.
Qed.

Definition ty_ren_subst A := proj1 ren_subst_all A.
Definition tm_ren_subst t := proj2 ren_subst_all t.

(** The substitution of dimension terms commutes with that of terms. *)
Lemma dsubst_subst_all :
  (forall A sigma tau, ty_dsubst sigma (ty_subst tau A)
     = ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst sigma A)) /\
  (forall t sigma tau, tm_dsubst sigma (tm_subst tau t)
     = tm_subst (fun n => tm_dsubst sigma (tau n)) (tm_dsubst sigma t)).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto; rw_ih;
    first [ apply ty_subst_ext | apply tm_subst_ext ];
    intros [|n]; unfold up, dlift; simpl;
    rewrite ?tm_dsubst_ren, ?tm_dsubst_up_shift; auto.
Qed.

Definition ty_dsubst_subst A := proj1 dsubst_subst_all A.
Definition tm_dsubst_subst t := proj2 dsubst_subst_all t.

Lemma subst_id_all :
  (forall A, ty_subst var A = A) /\ (forall t, tm_subst var t = t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto;
    match goal with IH : _ = ?x |- _ = ?x => rewrite <- IH at 2 end;
    first [ apply ty_subst_ext | apply tm_subst_ext ]; now intros [|n].
Qed.

Definition ty_subst_id A := proj1 subst_id_all A.
Definition tm_subst_id t := proj2 subst_id_all t.

Lemma subst_comp_all :
  (forall A tau rho, ty_subst tau (ty_subst rho A)
     = ty_subst (fun n => tm_subst tau (rho n)) A) /\
  (forall t tau rho, tm_subst tau (tm_subst rho t)
     = tm_subst (fun n => tm_subst tau (rho n)) t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto; rw_ih;
    first [ apply ty_subst_ext | apply tm_subst_ext ];
    intros [|n]; unfold up, dlift, tm_dshift; simpl;
    rewrite ?tm_subst_ren, ?tm_ren_subst, ?tm_dsubst_subst; auto.
Qed.

Definition ty_subst_comp A := proj1 subst_comp_all A.
Definition tm_subst_comp t := proj2 subst_comp_all t.

(** * Single substitutions *)

Lemma ty_ren_subst1 xi u C :
  ty_ren xi (ty_subst1 u C) = ty_subst1 (tm_ren xi u) (ty_ren (up_ren xi) C).
Proof.
  unfold ty_subst1; rewrite ty_ren_subst, ty_subst_ren.
  apply ty_subst_ext; now intros [|n].
Qed.

Lemma ty_dsubst_subst1 sigma u C :
  ty_dsubst sigma (ty_subst1 u C) = ty_subst1 (tm_dsubst sigma u) (ty_dsubst sigma C).
Proof. unfold ty_subst1; rewrite ty_dsubst_subst; apply ty_subst_ext; now intros [|n]. Qed.

Lemma ty_subst_subst1 tau u C :
  ty_subst tau (ty_subst1 u C) = ty_subst1 (tm_subst tau u) (ty_subst (up tau) C).
Proof.
  unfold ty_subst1; rewrite !ty_subst_comp; apply ty_subst_ext.
  intros [|n]; unfold up; simpl; [reflexivity|].
  rewrite tm_subst_ren; symmetry; apply tm_subst_id.
Qed.

Lemma tm_ren_subst1 xi u t :
  tm_ren xi (tm_subst1 u t) = tm_subst1 (tm_ren xi u) (tm_ren (up_ren xi) t).
Proof.
  unfold tm_subst1; rewrite tm_ren_subst, tm_subst_ren.
  apply tm_subst_ext; now intros [|n].
Qed.

Lemma tm_dsubst_subst1 sigma u t :
  tm_dsubst sigma (tm_subst1 u t) = tm_subst1 (tm_dsubst sigma u) (tm_dsubst sigma t).
Proof. unfold tm_subst1; rewrite tm_dsubst_subst; apply tm_subst_ext; now intros [|n]. Qed.

Lemma tm_subst_subst1 tau u t :
  tm_subst tau (tm_subst1 u t) = tm_subst1 (tm_subst tau u) (tm_subst (up tau) t).
Proof.
  unfold tm_subst1; rewrite !tm_subst_comp; apply tm_subst_ext.
  intros [|n]; unfold up; simpl; [reflexivity|].
  rewrite tm_subst_ren; symmetry; apply tm_subst_id.
Qed.

Lemma ty_subst_dshift tau A :
  ty_subst (dlift tau) (ty_dshift A) = ty_dshift (ty_subst tau A).
Proof. unfold ty_dshift; now rewrite ty_dsubst_subst. Qed.

Lemma tm_subst_dshift tau t :
  tm_subst (dlift tau) (tm_dshift t) = tm_dshift (tm_subst tau t).
Proof. unfold tm_dshift; now rewrite tm_dsubst_subst. Qed.

Lemma dlift_dsubst1 r tau n : tm_dsubst (dscons r dvar) (dlift tau n) = tau n.
Proof. apply tm_dsubst1_shift. Qed.

Lemma ty_subst_dsubst1 tau r A :
  ty_subst tau (ty_dsubst1 r A) = ty_dsubst1 r (ty_subst (dlift tau) A).
Proof.
  unfold ty_dsubst1; rewrite ty_dsubst_subst; apply ty_subst_ext.
  intros n; symmetry; apply dlift_dsubst1.
Qed.

Lemma tm_subst_dsubst1 tau r t :
  tm_subst tau (tm_dsubst1 r t) = tm_dsubst1 r (tm_subst (dlift tau) t).
Proof.
  unfold tm_dsubst1; rewrite tm_dsubst_subst; apply tm_subst_ext.
  intros n; symmetry; apply dlift_dsubst1.
Qed.

(** Substitution under a binder of a term commutes with weakening. *)
Lemma ty_subst_up_shift tau A :
  ty_subst (up tau) (ty_ren S A) = ty_ren S (ty_subst tau A).
Proof. now rewrite ty_subst_ren, ty_ren_subst. Qed.

Lemma tm_subst_up_shift tau t :
  tm_subst (up tau) (tm_ren S t) = tm_ren S (tm_subst tau t).
Proof. now rewrite tm_subst_ren, tm_ren_subst. Qed.

(** A substitution under a binder, then of one term for its variable. *)
Lemma ty_subst1_up v sigma X :
  ty_subst1 v (ty_subst (up sigma) X) = ty_subst (scons v sigma) X.
Proof.
  unfold ty_subst1; rewrite ty_subst_comp; apply ty_subst_ext; intros [|n]; [reflexivity |].
  unfold up; cbn; rewrite tm_subst_ren; apply tm_subst_id.
Qed.

(** The same, the other variables shifted past the one substituted, as
    at the family of a Π type under its argument. *)
Lemma ty_subst_scons_up_shift v sigma X :
  ty_subst (scons v (fun n => var (S n))) (ty_subst (up sigma) X) =
  ty_subst (scons v (fun n => tm_ren S (sigma n))) X.
Proof.
  rewrite ty_subst_comp; apply ty_subst_ext; intros [|n]; [reflexivity |].
  unfold up; cbn; rewrite tm_subst_ren.
  rewrite <- (tm_subst_id (tm_ren S (sigma n))), tm_subst_ren; reflexivity.
Qed.

Lemma tm_subst1_up v sigma t :
  tm_subst1 v (tm_subst (up sigma) t) = tm_subst (scons v sigma) t.
Proof.
  unfold tm_subst1; rewrite tm_subst_comp; apply tm_subst_ext; intros [|n]; [reflexivity |].
  unfold up; cbn; rewrite tm_subst_ren; apply tm_subst_id.
Qed.

(** The family of a Π type weakened past its domain, at its variable. *)
Lemma ty_subst1_var0_shift B : ty_subst1 (var 0) (ty_ren (up_ren S) B) = B.
Proof.
  unfold ty_subst1; rewrite ty_subst_ren; transitivity (ty_subst var B);
    [apply ty_subst_ext; now intros [|n] | apply ty_subst_id].
Qed.

(** A renaming under the binder of a substitution's image. *)
Lemma ty_ren_up_subst xi tau A :
  ty_ren (up_ren xi) (ty_subst (up tau) A) = ty_subst (up (fun n => tm_ren xi (tau n))) A.
Proof.
  rewrite ty_ren_subst; apply ty_subst_ext; intros [| n]; [reflexivity |].
  unfold up; cbn; rewrite !tm_ren_comp; now apply tm_ren_ext.
Qed.

Lemma tm_ren_up_subst xi tau t :
  tm_ren (up_ren xi) (tm_subst (up tau) t) = tm_subst (up (fun n => tm_ren xi (tau n))) t.
Proof.
  rewrite tm_ren_subst; apply tm_subst_ext; intros [| n]; [reflexivity |].
  unfold up; cbn; rewrite !tm_ren_comp; now apply tm_ren_ext.
Qed.

(** Pointwise equal substitutions extended by one term. *)
Lemma scons_ext (u : tm) sigma sigma' :
  (forall n, sigma n = sigma' n) -> forall n, scons u sigma n = scons u sigma' n.
Proof. intros H [| n]; [reflexivity | apply H]. Qed.

(** An instance renamed and substituted is an instance. *)
Lemma ty_inst_comp xi zeta' sigma zeta A :
  ty_ren xi (ty_dsubst zeta' (ty_subst sigma (ty_dsubst zeta A)))
  = ty_subst (fun n => tm_ren xi (tm_dsubst zeta' (sigma n))) (ty_dsubst (dcomp zeta' zeta) A).
Proof. rewrite ty_dsubst_subst, ty_ren_subst, ty_dsubst_comp; reflexivity. Qed.

Lemma tm_inst_comp xi zeta' sigma zeta t :
  tm_ren xi (tm_dsubst zeta' (tm_subst sigma (tm_dsubst zeta t)))
  = tm_subst (fun n => tm_ren xi (tm_dsubst zeta' (sigma n))) (tm_dsubst (dcomp zeta' zeta) t).
Proof.
  rewrite (proj2 dsubst_subst_all), (proj2 ren_subst_all), tm_dsubst_comp; reflexivity.
Qed.
