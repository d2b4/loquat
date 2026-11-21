(** Laws of the substitution of terms for term variables of C5, C4's
    with the cases of its new types, their elements, eliminators and
    codes: extensionality, identity and composition, how it commutes
    with renaming and with the substitution of dimension terms, and
    their consequences for the single substitutions that the typing
    rules use. The consequences are LibCubical.TermSubst's, taken at
    this row's operations and laws.

    Source: Written here, following the composition laws of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.6 (term
    substitution, and its composition with dimension substitution,
    p. 441), in the σ-calculus form of Abadi, Cardelli, Curien and Lévy
    (Explicit Substitutions, JFP 1991, the authors' version of 31 May
    1991); C4's [SubstLaws.v] (CartesianUniverses), whose proofs cover
    the new cases, a substitution lifted under the two binders of the
    step of [natrec] taken apart two variables deep. In that form the
    laws are of the substitutions defined by recursion on the syntax,
    which that calculus states as rules of its explicit substitutions:
    composition is its rule Clos, [a[s][t] = a[s ∘ t]] (§3.1, p. 11),
    with a renaming read as a substitution, and the identity law its
    rule Id, [a[id] = a], one of the rules its §3.2 adds (p. 17); the
    laws at a lifted or a single substitution are equations derived with
    the rules its §3.2 adds (pp. 17–18). That calculus has one sort of
    variables, and its substitutions are terms, not functions, so the
    laws relating the substitution of dimensions to that of terms, and
    those by which a substitution acts only through its values, have no
    counterpart there.

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianTarget Require Export SyntaxLaws.
From Loquat.LibCubical Require TermSubst.

(** * Substitution of terms *)

(** Lifting a substitution under a term binder respects pointwise
    equality, as under the two binders of the step of [natrec]. *)
Lemma up_ext tau rho :
  (forall n, tau n = rho n) -> forall n, up tau n = up rho n.
Proof. intros E [|n]; unfold up; simpl; now rewrite ?E. Qed.

Lemma subst_ext_all :
  (forall A tau rho, (forall n, tau n = rho n) -> ty_subst tau A = ty_subst rho A) /\
  (forall t tau rho, (forall n, tau n = rho n) -> tm_subst tau t = tm_subst rho t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto;
    first [ apply H | apply H0 | apply H1 ];
    match goal with E : forall n : nat, _ = _ |- _ =>
      repeat apply up_ext; intros [|n]; unfold up, dlift; simpl; now rewrite ?E end.
Qed.

Definition ty_subst_ext A := proj1 subst_ext_all A.
Definition tm_subst_ext t := proj2 subst_ext_all t.

Lemma subst_ren_all :
  (forall A tau xi, ty_subst tau (ty_ren xi A) = ty_subst (fun n => tau (xi n)) A) /\
  (forall t tau xi, tm_subst tau (tm_ren xi t) = tm_subst (fun n => tau (xi n)) t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto; rw_ih;
    first [ apply ty_subst_ext | apply tm_subst_ext ]; now intros [|[|n]].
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
    intros [|[|n]]; unfold up, dlift, tm_dshift; simpl;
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
    intros [|[|n]]; unfold up, dlift; simpl;
    rewrite ?tm_dsubst_ren, ?tm_dsubst_up_shift; auto.
Qed.

Definition ty_dsubst_subst A := proj1 dsubst_subst_all A.
Definition tm_dsubst_subst t := proj2 dsubst_subst_all t.

Lemma subst_id_all :
  (forall A, ty_subst var A = A) /\ (forall t, tm_subst var t = t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto;
    match goal with IH : _ = ?x |- _ = ?x => rewrite <- IH at 2 end;
    first [ apply ty_subst_ext | apply tm_subst_ext ]; now intros [|[|n]].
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
    intros [|[|n]]; unfold up, dlift, tm_dshift; simpl;
    rewrite ?tm_subst_ren, ?tm_ren_subst, ?tm_dsubst_subst; auto.
Qed.

Definition ty_subst_comp A := proj1 subst_comp_all A.
Definition tm_subst_comp t := proj2 subst_comp_all t.

(** * Laws derived from those above

    They are LibCubical.TermSubst's, taken at this row's operations and
    laws: [gen x] applies the library's [x] to them, so that each law
    below has this row's statement. *)

Local Notation gen x := (x ty tm dim var dvar dscons dshift ty_ren tm_ren
  ty_subst tm_subst ty_dsubst tm_dsubst scons up dlift ty_subst1 tm_subst1
  ty_dshift tm_dshift ty_dsubst1 tm_dsubst1
  (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ => eq_refl)
  (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ => eq_refl)
  ty_subst_ext tm_subst_ext ty_subst_ren tm_subst_ren ty_ren_subst
  tm_ren_subst ty_dsubst_subst tm_dsubst_subst ty_subst_id tm_subst_id
  ty_subst_comp tm_subst_comp tm_ren_ext tm_ren_comp tm_dsubst1_shift)
  (only parsing).

Definition ty_subst_var_ren := gen TermSubst.ty_subst_var_ren.
Definition tm_subst_var_ren := gen TermSubst.tm_subst_var_ren.
Definition ty_ren_subst1 := gen TermSubst.ty_ren_subst1.
Definition ty_dsubst_subst1 := gen TermSubst.ty_dsubst_subst1.
Definition ty_subst_subst1 := gen TermSubst.ty_subst_subst1.
Definition tm_ren_subst1 := gen TermSubst.tm_ren_subst1.
Definition tm_dsubst_subst1 := gen TermSubst.tm_dsubst_subst1.
Definition tm_subst_subst1 := gen TermSubst.tm_subst_subst1.
Definition ty_subst_dshift := gen TermSubst.ty_subst_dshift.
Definition tm_subst_dshift := gen TermSubst.tm_subst_dshift.
Definition dlift_dsubst1 := gen TermSubst.dlift_dsubst1.
Definition ty_subst_dsubst1 := gen TermSubst.ty_subst_dsubst1.
Definition tm_subst_dsubst1 := gen TermSubst.tm_subst_dsubst1.
Definition ty_subst_up_shift := gen TermSubst.ty_subst_up_shift.
Definition tm_subst_up_shift := gen TermSubst.tm_subst_up_shift.
Definition ty_subst1_up := gen TermSubst.ty_subst1_up.
Definition ty_subst_scons_up_shift := gen TermSubst.ty_subst_scons_up_shift.
Definition tm_subst1_up := gen TermSubst.tm_subst1_up.
Definition ty_subst1_var0_shift := gen TermSubst.ty_subst1_var0_shift.
Definition ty_subst1_shift := gen TermSubst.ty_subst1_shift.
Definition tm_subst1_shift := gen TermSubst.tm_subst1_shift.
Definition ty_ren_up_subst := gen TermSubst.ty_ren_up_subst.
Definition tm_ren_up_subst := gen TermSubst.tm_ren_up_subst.
