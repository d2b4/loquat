(** Laws of the substitution of dimension terms and of the renaming of
    term variables that the cubical rows derive from the laws their
    inductions prove, generic over the terms: substitution under a
    dimension binder, the single substitution of a dimension term and
    its cancellation of weakening, and how renaming commutes with both.
    As in [TermSubst.v], each lemma takes the row's operations and laws,
    and those of C1a's dimension terms, as arguments, every one of them in
    the order of the section below, so that a row takes a lemma as
    [Definition x := gen x] with a notation [gen] that supplies them;
    the lemma then has the row's own statement, which rewrites the
    row's goals.

    Source: Written here, for the shared cubical library; the laws and
    their proofs are those of C1c's to C4's [SyntaxLaws.v]
    (CartesianPiSigma, CartesianGlue, CartesianCircle,
    CartesianUniverses), which follow the composition laws of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.3 (p. 436), in the
    σ-calculus form of Abadi, Cardelli, Curien and Lévy (Explicit
    Substitutions, JFP 1991, the authors' version of 31 May 1991), with
    the row's definitions unfolded by equations given as arguments. In
    that form the laws are of the substitutions defined by recursion on
    the syntax, which that calculus states as rules of its explicit
    substitutions: composition is its rule Clos, [a[s][t] = a[s ∘ t]]
    (§3.1, p. 11), with a renaming read as a substitution; the laws at a
    lifted or a single substitution are equations derived with the rules
    its §3.2 adds (pp. 17–18). That calculus has one sort of variables,
    so the laws relating the substitution of dimensions to that of terms
    have no counterpart there.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section DimSubst.

  (** C1a's dimension terms and their operations, and the row's syntax
      and operations. *)
  Variables (dim : Type) (dvar : nat -> dim)
    (dsubst : (nat -> dim) -> dim -> dim)
    (dscons : dim -> (nat -> dim) -> nat -> dim) (dshift : nat -> dim)
    (dup : (nat -> dim) -> nat -> dim)
    (dcomp : (nat -> dim) -> (nat -> dim) -> nat -> dim)
    (ty tm : Type)
    (ty_ren : (nat -> nat) -> ty -> ty) (tm_ren : (nat -> nat) -> tm -> tm)
    (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
    (ty_dshift : ty -> ty) (tm_dshift : tm -> tm)
    (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm).

  (** C1a's computations, which the row proves by [eq_refl], and its law
      of [dscons] under a substitution. *)
  Hypotheses
    (dup_dshift : forall sigma n,
      dsubst (dup sigma) (dshift n) = dsubst dshift (sigma n))
    (dscons_dshift : forall r n, dsubst (dscons r dvar) (dshift n) = dvar n)
    (dcomp_def : forall sigma tau n, dcomp sigma tau n = dsubst sigma (tau n))
    (dscons_comp : forall sigma r n, dsubst sigma (dscons r dvar n)
      = dsubst (dscons (dsubst sigma r) dvar) (dup sigma n)).

  (** The row's definitions, which it proves by [eq_refl]. *)
  Hypotheses
    (ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A)
    (tm_dshift_def : forall t, tm_dshift t = tm_dsubst dshift t)
    (ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A)
    (tm_dsubst1_def : forall r t, tm_dsubst1 r t = tm_dsubst (dscons r dvar) t).

  (** The laws the row's inductions prove. *)
  Hypotheses
    (ty_dsubst_ext : forall A sigma tau,
      (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A)
    (tm_dsubst_ext : forall t sigma tau,
      (forall n, sigma n = tau n) -> tm_dsubst sigma t = tm_dsubst tau t)
    (ty_dsubst_id : forall A, ty_dsubst dvar A = A)
    (tm_dsubst_id : forall t, tm_dsubst dvar t = t)
    (ty_dsubst_comp : forall A sigma tau, ty_dsubst sigma (ty_dsubst tau A)
      = ty_dsubst (fun n => dsubst sigma (tau n)) A)
    (tm_dsubst_comp : forall t sigma tau, tm_dsubst sigma (tm_dsubst tau t)
      = tm_dsubst (fun n => dsubst sigma (tau n)) t)
    (tm_ren_comp : forall t xi zeta,
      tm_ren xi (tm_ren zeta t) = tm_ren (fun n => xi (zeta n)) t)
    (ty_dsubst_ren : forall A sigma xi,
      ty_dsubst sigma (ty_ren xi A) = ty_ren xi (ty_dsubst sigma A))
    (tm_dsubst_ren : forall t sigma xi,
      tm_dsubst sigma (tm_ren xi t) = tm_ren xi (tm_dsubst sigma t)).

  (** Substitution under a binder commutes with weakening. *)
  Lemma ty_dsubst_up_shift sigma A :
    ty_dsubst (dup sigma) (ty_dshift A) = ty_dshift (ty_dsubst sigma A).
  Proof.
    rewrite !ty_dshift_def, !ty_dsubst_comp; apply ty_dsubst_ext; apply dup_dshift.
  Qed.

  Lemma tm_dsubst_up_shift sigma t :
    tm_dsubst (dup sigma) (tm_dshift t) = tm_dshift (tm_dsubst sigma t).
  Proof.
    rewrite !tm_dshift_def, !tm_dsubst_comp; apply tm_dsubst_ext; apply dup_dshift.
  Qed.

  Lemma ty_dsubst_dsubst1 sigma r A :
    ty_dsubst sigma (ty_dsubst1 r A)
    = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A).
  Proof.
    rewrite !ty_dsubst1_def, !ty_dsubst_comp; apply ty_dsubst_ext.
    apply dscons_comp.
  Qed.

  Lemma tm_dsubst_dsubst1 sigma r t :
    tm_dsubst sigma (tm_dsubst1 r t)
    = tm_dsubst1 (dsubst sigma r) (tm_dsubst (dup sigma) t).
  Proof.
    rewrite !tm_dsubst1_def, !tm_dsubst_comp; apply tm_dsubst_ext.
    apply dscons_comp.
  Qed.

  (** Single substitution cancels weakening. *)
  Lemma ty_dsubst1_shift r A : ty_dsubst1 r (ty_dshift A) = A.
  Proof.
    rewrite ty_dsubst1_def, ty_dshift_def, ty_dsubst_comp.
    rewrite (ty_dsubst_ext _ _ dvar); [apply ty_dsubst_id | apply dscons_dshift].
  Qed.

  Lemma tm_dsubst1_shift r t : tm_dsubst1 r (tm_dshift t) = t.
  Proof.
    rewrite tm_dsubst1_def, tm_dshift_def, tm_dsubst_comp.
    rewrite (tm_dsubst_ext _ _ dvar); [apply tm_dsubst_id | apply dscons_dshift].
  Qed.

  (** Renaming commutes with weakening by a dimension and with single
      substitution of one. *)
  Lemma ty_ren_dsubst1 xi r A :
    ty_ren xi (ty_dsubst1 r A) = ty_dsubst1 r (ty_ren xi A).
  Proof. rewrite !ty_dsubst1_def; symmetry; apply ty_dsubst_ren. Qed.

  Lemma tm_ren_dsubst1 xi r t :
    tm_ren xi (tm_dsubst1 r t) = tm_dsubst1 r (tm_ren xi t).
  Proof. rewrite !tm_dsubst1_def; symmetry; apply tm_dsubst_ren. Qed.

  Lemma ty_ren_dshift xi A : ty_ren xi (ty_dshift A) = ty_dshift (ty_ren xi A).
  Proof. rewrite !ty_dshift_def; symmetry; apply ty_dsubst_ren. Qed.

  Lemma tm_ren_dshift xi t : tm_ren xi (tm_dshift t) = tm_dshift (tm_ren xi t).
  Proof. rewrite !tm_dshift_def; symmetry; apply tm_dsubst_ren. Qed.

  (** Two renamings and substitutions of dimensions, one after the other. *)
  Lemma inst_inst xi' zeta'' xi zeta' (t : tm) :
    tm_ren xi' (tm_dsubst zeta'' (tm_ren xi (tm_dsubst zeta' t)))
    = tm_ren (fun n => xi' (xi n)) (tm_dsubst (dcomp zeta'' zeta') t).
  Proof.
    rewrite tm_dsubst_ren, tm_ren_comp, tm_dsubst_comp; f_equal.
    apply tm_dsubst_ext; intros n; symmetry; apply dcomp_def.
  Qed.

End DimSubst.
