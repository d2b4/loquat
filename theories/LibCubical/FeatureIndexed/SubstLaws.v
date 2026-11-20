(** Laws of the substitution of terms of the feature pilot's indexed
    syntax, proved once for every feature set: extensionality, how it
    commutes with renaming and with the substitution of dimension terms,
    identity and composition. A guard is carried unchanged, so no case
    reads a switch.

    Source: Written here, following C5's [SubstLaws.v]
    (CartesianTarget), whose six laws and proofs these are at this
    syntax's formers; the consequences C5 takes from LibCubical's
    [TermSubst.v] are left out. Part (p4) of the reuse plan, version
    (iii): one syntax indexed by a feature record.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.FeatureIndexed Require Export SyntaxLaws.

Section Laws.
Context {F : Features}.
Local Notation ty := (ty F).
Local Notation tm := (tm F).
Local Notation var := (var F).

(** Rewrite with the induction hypothesis that applies. *)
Ltac rw_ih := match goal with IH : forall _ _, _ = _ |- _ => rewrite IH end.

(** Lifting a substitution under a term binder respects pointwise
    equality, and lifting a substitution of dimension terms commutes
    with the shift. *)
Lemma up_tm_ext (tau rho : nat -> tm) :
  (forall n, tau n = rho n) -> forall n, up_tm tau n = up_tm rho n.
Proof. intros E [|n]; simpl; now rewrite ?E. Qed.

Lemma tm_dsubst_dup_shift sigma (t : tm) :
  tm_dsubst (dup sigma) (tm_dsubst dshift t) = tm_dsubst dshift (tm_dsubst sigma t).
Proof. rewrite !tm_dsubst_comp; apply tm_dsubst_ext; intros n; apply dup_shift. Qed.

Lemma subst_ext_all :
  (forall (A : ty) tau rho, (forall n, tau n = rho n) -> ty_subst tau A = ty_subst rho A) /\
  (forall (t : tm) tau rho, (forall n, tau n = rho n) -> tm_subst tau t = tm_subst rho t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto;
    first [ apply H | apply H0 | apply H1 ];
    match goal with E : forall n : nat, _ = _ |- _ =>
      repeat apply up_tm_ext; intros [|n]; unfold up_tm, dlift_tm; simpl; now rewrite ?E end.
Qed.

Definition ty_subst_ext A := proj1 subst_ext_all A.
Definition tm_subst_ext t := proj2 subst_ext_all t.

Lemma subst_ren_all :
  (forall (A : ty) tau xi, ty_subst tau (ty_ren xi A) = ty_subst (fun n => tau (xi n)) A) /\
  (forall (t : tm) tau xi, tm_subst tau (tm_ren xi t) = tm_subst (fun n => tau (xi n)) t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto; rw_ih;
    first [ apply ty_subst_ext | apply tm_subst_ext ]; now intros [|[|n]].
Qed.

Definition ty_subst_ren A := proj1 subst_ren_all A.
Definition tm_subst_ren t := proj2 subst_ren_all t.

Lemma ren_subst_all :
  (forall (A : ty) xi tau,
     ty_ren xi (ty_subst tau A) = ty_subst (fun n => tm_ren xi (tau n)) A) /\
  (forall (t : tm) xi tau,
     tm_ren xi (tm_subst tau t) = tm_subst (fun n => tm_ren xi (tau n)) t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto; rw_ih;
    first [ apply ty_subst_ext | apply tm_subst_ext ];
    intros [|[|n]]; unfold up_tm, dlift_tm; simpl;
    rewrite ?tm_ren_comp, ?tm_dsubst_ren; auto.
Qed.

Definition ty_ren_subst A := proj1 ren_subst_all A.
Definition tm_ren_subst t := proj2 ren_subst_all t.

(** The substitution of dimension terms commutes with that of terms. *)
Lemma dsubst_subst_all :
  (forall (A : ty) sigma tau, ty_dsubst sigma (ty_subst tau A)
     = ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst sigma A)) /\
  (forall (t : tm) sigma tau, tm_dsubst sigma (tm_subst tau t)
     = tm_subst (fun n => tm_dsubst sigma (tau n)) (tm_dsubst sigma t)).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto; rw_ih;
    first [ apply ty_subst_ext | apply tm_subst_ext ];
    intros [|[|n]]; unfold up_tm, dlift_tm; simpl;
    rewrite ?tm_dsubst_ren, ?tm_dsubst_dup_shift; auto.
Qed.

Definition ty_dsubst_subst A := proj1 dsubst_subst_all A.
Definition tm_dsubst_subst t := proj2 dsubst_subst_all t.

Lemma subst_id_all :
  (forall A : ty, ty_subst var A = A) /\ (forall t : tm, tm_subst var t = t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto;
    match goal with IH : _ = ?x |- _ = ?x => rewrite <- IH at 2 end;
    first [ apply ty_subst_ext | apply tm_subst_ext ]; now intros [|[|n]].
Qed.

Definition ty_subst_id A := proj1 subst_id_all A.
Definition tm_subst_id t := proj2 subst_id_all t.

Lemma subst_comp_all :
  (forall (A : ty) tau rho, ty_subst tau (ty_subst rho A)
     = ty_subst (fun n => tm_subst tau (rho n)) A) /\
  (forall (t : tm) tau rho, tm_subst tau (tm_subst rho t)
     = tm_subst (fun n => tm_subst tau (rho n)) t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto; rw_ih;
    first [ apply ty_subst_ext | apply tm_subst_ext ];
    intros [|[|n]]; unfold up_tm, dlift_tm; simpl;
    rewrite ?tm_subst_ren, ?tm_ren_subst, ?tm_dsubst_subst; auto.
Qed.

Definition ty_subst_comp A := proj1 subst_comp_all A.
Definition tm_subst_comp t := proj2 subst_comp_all t.
End Laws.
