(** Laws of the substitution of dimension terms and of the renaming of
    term variables of C5, C4's with the cases of its new types, their
    elements, eliminators and codes: extensionality, identity and
    composition of each, how they commute, and their consequences for
    the single substitution of a dimension term that the typing rules
    use. The consequences are LibCubical.DimSubst's, taken at this
    row's operations and laws. The laws of the substitution of terms
    are in [SubstLaws.v].

    Source: Written here, following the composition laws of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.3 (dimension
    substitution and its composition law, p. 436), in the σ-calculus
    form of Abadi, Cardelli, Curien and Lévy (Explicit Substitutions,
    JFP 1991, the authors' version of 31 May 1991); C4's [SyntaxLaws.v]
    (CartesianUniverses), whose proofs cover the new cases, the
    composition of renamings lifted under the two binders of the step of
    [natrec] by [up_ren_ren]. In that form the laws are of the
    substitutions defined by recursion on the syntax, which that
    calculus states as rules of its explicit substitutions: composition
    is its rule Clos, [a[s][t] = a[s ∘ t]] (§3.1, p. 11), with a
    renaming read as a substitution, and the identity law its rule Id,
    [a[id] = a], one of the rules its §3.2 adds (p. 17); the laws at a
    lifted or a single substitution are equations derived with the rules
    its §3.2 adds (pp. 17–18). That calculus has one sort of variables,
    and its substitutions are terms, not functions, so the laws relating
    the substitution of dimensions to that of terms, and those by which
    a substitution acts only through its values, have no counterpart
    there.

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianTarget Require Export Syntax.
From Loquat.CartesianInterval Require Stages.
From Loquat.LibCubical Require DimSubst.

Scheme ty_mut := Induction for ty Sort Prop
  with tm_mut := Induction for tm Sort Prop.
Combined Scheme ty_tm_mut from ty_mut, tm_mut.

(** Rewrite with the induction hypothesis that applies. *)
Ltac rw_ih := match goal with IH : forall _ _, _ = _ |- _ => rewrite IH end.

(** * Substitution of dimension terms *)

Lemma dsubst_ext_all :
  (forall A sigma tau, (forall n, sigma n = tau n) ->
     ty_dsubst sigma A = ty_dsubst tau A) /\
  (forall t sigma tau, (forall n, sigma n = tau n) ->
     tm_dsubst sigma t = tm_dsubst tau t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal;
    eauto using dsubst_ext, csubst_ext, dup_ext.
Qed.

Definition ty_dsubst_ext A := proj1 dsubst_ext_all A.
Definition tm_dsubst_ext t := proj2 dsubst_ext_all t.

Lemma dsubst_id_all :
  (forall A, ty_dsubst dvar A = A) /\ (forall t, tm_dsubst dvar t = t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto using dsubst_id, csubst_id;
    first [ rewrite (ty_dsubst_ext _ _ dvar dup_id)
          | rewrite (tm_dsubst_ext _ _ dvar dup_id) ]; auto.
Qed.

Definition ty_dsubst_id A := proj1 dsubst_id_all A.
Definition tm_dsubst_id t := proj2 dsubst_id_all t.

Lemma dsubst_comp_all :
  (forall A sigma tau, ty_dsubst sigma (ty_dsubst tau A)
     = ty_dsubst (fun n => dsubst sigma (tau n)) A) /\
  (forall t sigma tau, tm_dsubst sigma (tm_dsubst tau t)
     = tm_dsubst (fun n => dsubst sigma (tau n)) t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto using dsubst_comp, csubst_comp;
    first [ rewrite H; apply ty_dsubst_ext | rewrite H; apply tm_dsubst_ext
          | rewrite H0; apply tm_dsubst_ext | rewrite H1; apply tm_dsubst_ext ];
    apply dup_comp.
Qed.

Definition ty_dsubst_comp A := proj1 dsubst_comp_all A.
Definition tm_dsubst_comp t := proj2 dsubst_comp_all t.

(** * Renaming of term variables *)

Lemma ren_ext_all :
  (forall A xi zeta, (forall n, xi n = zeta n) -> ty_ren xi A = ty_ren zeta A) /\
  (forall t xi zeta, (forall n, xi n = zeta n) -> tm_ren xi t = tm_ren zeta t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; eauto using up_ren_ext.
Qed.

Definition ty_ren_ext A := proj1 ren_ext_all A.
Definition tm_ren_ext t := proj2 ren_ext_all t.

Lemma ren_comp_all :
  (forall A xi zeta, ty_ren xi (ty_ren zeta A) = ty_ren (fun n => xi (zeta n)) A) /\
  (forall t xi zeta, tm_ren xi (tm_ren zeta t) = tm_ren (fun n => xi (zeta n)) t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto; rw_ih;
    first [ apply ty_ren_ext | apply tm_ren_ext ]; repeat apply up_ren_ren;
    reflexivity.
Qed.

Definition ty_ren_comp A := proj1 ren_comp_all A.
Definition tm_ren_comp t := proj2 ren_comp_all t.

(** Renaming commutes with the substitution of dimension terms. *)
Lemma dsubst_ren_all :
  (forall A sigma xi, ty_dsubst sigma (ty_ren xi A) = ty_ren xi (ty_dsubst sigma A)) /\
  (forall t sigma xi, tm_dsubst sigma (tm_ren xi t) = tm_ren xi (tm_dsubst sigma t)).
Proof. apply ty_tm_mut; intros; simpl; f_equal; auto. Qed.

Definition ty_dsubst_ren A := proj1 dsubst_ren_all A.
Definition tm_dsubst_ren t := proj2 dsubst_ren_all t.

(** * Laws derived from those above

    They are LibCubical.DimSubst's, taken at C1a's and this row's
    operations and laws: [gen x] applies the library's [x] to them, so that each law
    below has this row's statement. *)

Local Notation gen x := (x dim dvar dsubst dscons dshift dup Stages.dcomp
  ty tm ty_ren tm_ren ty_dsubst tm_dsubst ty_dshift tm_dshift ty_dsubst1
  tm_dsubst1
  (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) dscons_comp
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ => eq_refl)
  ty_dsubst_ext tm_dsubst_ext ty_dsubst_id tm_dsubst_id ty_dsubst_comp
  tm_dsubst_comp tm_ren_comp ty_dsubst_ren tm_dsubst_ren).

Definition ty_dsubst_up_shift := gen DimSubst.ty_dsubst_up_shift.
Definition tm_dsubst_up_shift := gen DimSubst.tm_dsubst_up_shift.
Definition ty_dsubst_dsubst1 := gen DimSubst.ty_dsubst_dsubst1.
Definition tm_dsubst_dsubst1 := gen DimSubst.tm_dsubst_dsubst1.
Definition ty_dsubst1_shift := gen DimSubst.ty_dsubst1_shift.
Definition tm_dsubst1_shift := gen DimSubst.tm_dsubst1_shift.
Definition ty_ren_dsubst1 := gen DimSubst.ty_ren_dsubst1.
Definition tm_ren_dsubst1 := gen DimSubst.tm_ren_dsubst1.
Definition ty_ren_dshift := gen DimSubst.ty_ren_dshift.
Definition tm_ren_dshift := gen DimSubst.tm_ren_dshift.
Definition inst_inst := gen DimSubst.inst_inst.
