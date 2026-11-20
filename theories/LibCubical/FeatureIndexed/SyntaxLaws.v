(** Laws of the substitution of dimension terms and of the renaming of
    term variables of the feature pilot's indexed syntax, proved once
    for every feature set: extensionality, identity and composition of
    each, and how they commute. A guard is carried unchanged, so no
    case reads a switch, and an absent former's cases hold as present
    ones do.

    Source: Written here, following C5's [SyntaxLaws.v]
    (CartesianTarget), whose laws and proofs these are at this syntax's
    formers, and Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.3 (dimension substitution and its composition law,
    p. 436). Part (p4) of the reuse plan, version (iii): one syntax
    indexed by a feature record.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.FeatureIndexed Require Export Syntax.

Scheme ty_mut := Induction for ty Sort Prop
  with tm_mut := Induction for tm Sort Prop.
Combined Scheme ty_tm_mut from ty_mut, tm_mut.

Section Laws.
Context {F : Features}.
Local Notation ty := (ty F).
Local Notation tm := (tm F).

(** Rewrite with the induction hypothesis that applies. *)
Ltac rw_ih := match goal with IH : forall _ _, _ = _ |- _ => rewrite IH end.

(** * Substitution of dimension terms *)

Lemma dsubst_ext_all :
  (forall A : ty, forall sigma tau, (forall n, sigma n = tau n) ->
     ty_dsubst sigma A = ty_dsubst tau A) /\
  (forall t : tm, forall sigma tau, (forall n, sigma n = tau n) ->
     tm_dsubst sigma t = tm_dsubst tau t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal;
    eauto using dsubst_ext, csubst_ext, dup_ext.
Qed.
Definition ty_dsubst_ext A := proj1 dsubst_ext_all A.
Definition tm_dsubst_ext t := proj2 dsubst_ext_all t.

Lemma dsubst_id_all :
  (forall A : ty, ty_dsubst dvar A = A) /\ (forall t : tm, tm_dsubst dvar t = t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto using dsubst_id, csubst_id;
    first [ rewrite (ty_dsubst_ext _ _ dvar dup_id)
          | rewrite (tm_dsubst_ext _ _ dvar dup_id) ]; auto.
Qed.
Definition ty_dsubst_id A := proj1 dsubst_id_all A.
Definition tm_dsubst_id t := proj2 dsubst_id_all t.

Lemma dsubst_comp_all :
  (forall A : ty, forall sigma tau, ty_dsubst sigma (ty_dsubst tau A)
     = ty_dsubst (fun n => dsubst sigma (tau n)) A) /\
  (forall t : tm, forall sigma tau, tm_dsubst sigma (tm_dsubst tau t)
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
  (forall A : ty, forall xi zeta, (forall n, xi n = zeta n) -> ty_ren xi A = ty_ren zeta A) /\
  (forall t : tm, forall xi zeta, (forall n, xi n = zeta n) -> tm_ren xi t = tm_ren zeta t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; eauto using up_ren_ext.
Qed.
Definition ty_ren_ext A := proj1 ren_ext_all A.
Definition tm_ren_ext t := proj2 ren_ext_all t.

Lemma ren_comp_all :
  (forall A : ty, forall xi zeta, ty_ren xi (ty_ren zeta A) = ty_ren (fun n => xi (zeta n)) A) /\
  (forall t : tm, forall xi zeta, tm_ren xi (tm_ren zeta t) = tm_ren (fun n => xi (zeta n)) t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto; rw_ih;
    first [ apply ty_ren_ext | apply tm_ren_ext ]; repeat apply up_ren_ren;
    reflexivity.
Qed.
Definition ty_ren_comp A := proj1 ren_comp_all A.
Definition tm_ren_comp t := proj2 ren_comp_all t.

(** Renaming commutes with the substitution of dimension terms. *)
Lemma dsubst_ren_all :
  (forall A : ty, forall sigma xi, ty_dsubst sigma (ty_ren xi A) = ty_ren xi (ty_dsubst sigma A)) /\
  (forall t : tm, forall sigma xi, tm_dsubst sigma (tm_ren xi t) = tm_ren xi (tm_dsubst sigma t)).
Proof. apply ty_tm_mut; intros; simpl; f_equal; auto. Qed.
Definition ty_dsubst_ren A := proj1 dsubst_ren_all A.
Definition tm_dsubst_ren t := proj2 dsubst_ren_all t.

End Laws.
