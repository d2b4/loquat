(** Laws of the substitution of terms for term variables of C1b:
    extensionality, identity and composition, how it commutes with
    renaming and with the substitution of dimension terms, and their
    consequences for the single substitutions that the typing rules
    use.

    Source: Written here, following the composition laws of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.6 (term
    substitution, and its composition with dimension substitution,
    p. 441), in the σ-calculus form of Abadi, Cardelli, Curien and Lévy
    (Explicit Substitutions, JFP 1991, the authors' version of 31 May
    1991). In that form the laws are of the substitutions defined by
    recursion on the syntax, which that calculus states as rules of its
    explicit substitutions: composition is its rule Clos,
    [a[s][t] = a[s ∘ t]] (§3.1, p. 11), with a renaming read as a
    substitution, and the identity law its rule Id, [a[id] = a], one of
    the rules its §3.2 adds (p. 17); the laws at a lifted or a single
    substitution are equations derived with the rules its §3.2 adds
    (pp. 17–18). That calculus has one sort of variables, and its
    substitutions are terms, not functions, so the laws relating the
    substitution of dimensions to that of terms, and those by which a
    substitution acts only through its values, have no counterpart
    there.

    System: CartesianPaths. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianPaths Require Export SyntaxLaws.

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

(** The image of an instance of [if]'s motive under substitutions of
    terms and dimensions. *)
Lemma ty_if_inst tau delta c C :
  ty_subst tau (ty_dsubst delta (ty_subst1 c C))
  = ty_subst1 (tm_subst tau (tm_dsubst delta c)) (ty_subst (up tau) (ty_dsubst delta C)).
Proof. now rewrite ty_dsubst_subst1, ty_subst_subst1. Qed.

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

Lemma ty_subst1_up u tau C : ty_subst1 u (ty_subst (up tau) C) = ty_subst (scons u tau) C.
Proof.
  unfold ty_subst1; rewrite ty_subst_comp; apply ty_subst_ext; intros [|n]; cbn; [reflexivity |].
  rewrite tm_subst_ren; apply tm_subst_id.
Qed.

Lemma ty_ren_as_subst xi A : ty_ren xi A = ty_subst (fun n => var (xi n)) A.
Proof. rewrite <- (ty_subst_id A) at 1; now rewrite ty_ren_subst. Qed.
