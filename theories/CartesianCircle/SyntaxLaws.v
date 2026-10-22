(** Laws of the substitution of dimension terms and of the renaming of
    term variables of C3, C2's with the cases of the circle:
    extensionality, identity and composition of each, how they commute,
    and their consequences for the single substitution of a dimension
    term that the typing rules use. The laws of the substitution of
    terms are in [SubstLaws.v].

    Source: Written here, following the composition laws of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.3 (dimension
    substitution and its composition law, p. 436), in the σ-calculus
    form of Abadi, Cardelli, Curien and Lévy (Explicit Substitutions,
    JFP 1991); C2's [SyntaxLaws.v] (CartesianGlue), whose proofs cover
    the cases of the circle once the composition law also tries the
    induction hypothesis of [l] in [s1ind], the fourth of its case.

    System: CartesianCircle. Layer: syntax.
    Dependencies: CartesianCircle.Syntax, LibRen.Renamings,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Loquat.CartesianCircle Require Export Syntax.
From Loquat.CartesianInterval Require Import Stages.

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

(** Substitution under a binder commutes with weakening. *)
Lemma ty_dsubst_up_shift sigma A :
  ty_dsubst (dup sigma) (ty_dshift A) = ty_dshift (ty_dsubst sigma A).
Proof. unfold ty_dshift; rewrite !ty_dsubst_comp; now apply ty_dsubst_ext. Qed.

Lemma tm_dsubst_up_shift sigma t :
  tm_dsubst (dup sigma) (tm_dshift t) = tm_dshift (tm_dsubst sigma t).
Proof. unfold tm_dshift; rewrite !tm_dsubst_comp; now apply tm_dsubst_ext. Qed.

Lemma ty_dsubst_dsubst1 sigma r A :
  ty_dsubst sigma (ty_dsubst1 r A)
  = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A).
Proof.
  unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext.
  apply dscons_comp.
Qed.

Lemma tm_dsubst_dsubst1 sigma r t :
  tm_dsubst sigma (tm_dsubst1 r t)
  = tm_dsubst1 (dsubst sigma r) (tm_dsubst (dup sigma) t).
Proof.
  unfold tm_dsubst1; rewrite !tm_dsubst_comp; apply tm_dsubst_ext.
  apply dscons_comp.
Qed.

(** Single substitution cancels weakening. *)
Lemma ty_dsubst1_shift r A : ty_dsubst1 r (ty_dshift A) = A.
Proof.
  unfold ty_dsubst1, ty_dshift; rewrite ty_dsubst_comp.
  rewrite (ty_dsubst_ext _ _ dvar); [apply ty_dsubst_id | reflexivity].
Qed.

Lemma tm_dsubst1_shift r t : tm_dsubst1 r (tm_dshift t) = t.
Proof.
  unfold tm_dsubst1, tm_dshift; rewrite tm_dsubst_comp.
  rewrite (tm_dsubst_ext _ _ dvar); [apply tm_dsubst_id | reflexivity].
Qed.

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
    first [ apply ty_ren_ext | apply tm_ren_ext ]; apply up_ren_comp.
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

(** Renaming commutes with weakening by a dimension and with single
    substitution of one. *)
Lemma ty_ren_dsubst1 xi r A :
  ty_ren xi (ty_dsubst1 r A) = ty_dsubst1 r (ty_ren xi A).
Proof. symmetry; apply ty_dsubst_ren. Qed.

Lemma tm_ren_dsubst1 xi r t :
  tm_ren xi (tm_dsubst1 r t) = tm_dsubst1 r (tm_ren xi t).
Proof. symmetry; apply tm_dsubst_ren. Qed.

Lemma ty_ren_dshift xi A : ty_ren xi (ty_dshift A) = ty_dshift (ty_ren xi A).
Proof. symmetry; apply ty_dsubst_ren. Qed.

Lemma tm_ren_dshift xi t : tm_ren xi (tm_dshift t) = tm_dshift (tm_ren xi t).
Proof. symmetry; apply tm_dsubst_ren. Qed.

(** Two renamings and substitutions of dimensions, one after the other. *)
Lemma inst_inst xi' zeta'' xi zeta' (t : tm) :
  tm_ren xi' (tm_dsubst zeta'' (tm_ren xi (tm_dsubst zeta' t)))
  = tm_ren (fun n => xi' (xi n)) (tm_dsubst (dcomp zeta'' zeta') t).
Proof. rewrite tm_dsubst_ren, tm_ren_comp, tm_dsubst_comp; reflexivity. Qed.
