(** How the types in the premises of C5's eliminators commute with the
    substitution of dimension terms, with renaming and with substitution:
    the type of [natrec]'s step, the types of [sumrec]'s branches and the
    singleton type of J's motive, with the right side of [natrec]'s
    equation at a successor.

    Source: Written here, for the rules of [Typing.v], whose sources it
    names; the proofs rewrite with the composition laws of C5's
    [SubstLaws.v] and [SyntaxLaws.v], the rule Clos,
    [a[s][t] = a[s ∘ t]], of the σ-calculus of Abadi, Cardelli, Curien
    and Lévy (Explicit Substitutions, JFP 1991, the authors' version of
    31 May 1991, §3.1, p. 11) for each sort of variables, and with their
    laws between the two sorts and those by which a substitution acts
    only through its values, which that calculus, with one sort of
    variables and substitutions that are terms, has no counterpart of.

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianTarget Require Export Typing IdentityLaws.

(** A substitution of variables taken apart two binders deep. *)
Local Ltac ext_cases := intros [|[|m]]; simpl; try reflexivity.

(** A renaming as a substitution of variables. *)
Local Lemma tm_ren_as_subst xi t : tm_ren xi t = tm_subst (fun n => var (xi n)) t.
Proof. now rewrite <- (tm_subst_id (tm_ren xi t)), tm_subst_ren. Qed.

(** * The step of [natrec] *)

Lemma ty_dsubst_natrec_step sigma C :
  ty_dsubst sigma (natrec_step_ty C) = natrec_step_ty (ty_dsubst sigma C).
Proof.
  unfold natrec_step_ty; rewrite ty_dsubst_subst.
  apply ty_subst_ext; ext_cases.
Qed.

Lemma ty_ren_natrec_step xi C :
  ty_ren (up_ren (up_ren xi)) (natrec_step_ty C)
  = natrec_step_ty (ty_ren (up_ren xi) C).
Proof.
  unfold natrec_step_ty; rewrite ty_ren_subst, ty_subst_ren.
  apply ty_subst_ext; ext_cases.
Qed.

Lemma ty_subst_natrec_step tau C :
  ty_subst (up (up tau)) (natrec_step_ty C)
  = natrec_step_ty (ty_subst (up tau) C).
Proof.
  unfold natrec_step_ty; rewrite !ty_subst_comp.
  apply ty_subst_ext; intros [|m]; [reflexivity |].
  unfold up; simpl; rewrite tm_ren_comp, tm_ren_as_subst, tm_subst_ren.
  now apply tm_subst_ext.
Qed.

(** * The branches of [sumrec] *)

Lemma ty_dsubst_sumrec_inl sigma C :
  ty_dsubst sigma (sumrec_inl_ty C) = sumrec_inl_ty (ty_dsubst sigma C).
Proof.
  unfold sumrec_inl_ty; rewrite ty_dsubst_subst.
  apply ty_subst_ext; intros [|m]; reflexivity.
Qed.

Lemma ty_dsubst_sumrec_inr sigma C :
  ty_dsubst sigma (sumrec_inr_ty C) = sumrec_inr_ty (ty_dsubst sigma C).
Proof.
  unfold sumrec_inr_ty; rewrite ty_dsubst_subst.
  apply ty_subst_ext; intros [|m]; reflexivity.
Qed.

Lemma ty_ren_sumrec_inl xi C :
  ty_ren (up_ren xi) (sumrec_inl_ty C) = sumrec_inl_ty (ty_ren (up_ren xi) C).
Proof.
  unfold sumrec_inl_ty; rewrite ty_ren_subst, ty_subst_ren.
  apply ty_subst_ext; intros [|m]; reflexivity.
Qed.

Lemma ty_ren_sumrec_inr xi C :
  ty_ren (up_ren xi) (sumrec_inr_ty C) = sumrec_inr_ty (ty_ren (up_ren xi) C).
Proof.
  unfold sumrec_inr_ty; rewrite ty_ren_subst, ty_subst_ren.
  apply ty_subst_ext; intros [|m]; reflexivity.
Qed.

Lemma ty_subst_sumrec_inl tau C :
  ty_subst (up tau) (sumrec_inl_ty C) = sumrec_inl_ty (ty_subst (up tau) C).
Proof.
  unfold sumrec_inl_ty; rewrite !ty_subst_comp.
  apply ty_subst_ext; intros [|m]; [reflexivity |].
  unfold up; simpl; rewrite tm_subst_ren, tm_ren_as_subst.
  now apply tm_subst_ext.
Qed.

Lemma ty_subst_sumrec_inr tau C :
  ty_subst (up tau) (sumrec_inr_ty C) = sumrec_inr_ty (ty_subst (up tau) C).
Proof.
  unfold sumrec_inr_ty; rewrite !ty_subst_comp.
  apply ty_subst_ext; intros [|m]; [reflexivity |].
  unfold up; simpl; rewrite tm_subst_ren, tm_ren_as_subst.
  now apply tm_subst_ext.
Qed.

(** * The singleton type *)

Lemma ty_dsubst_singleton sigma A a :
  ty_dsubst sigma (singleton A a) = singleton (ty_dsubst sigma A) (tm_dsubst sigma a).
Proof.
  unfold singleton; simpl; now rewrite ty_dsubst_ren, tm_dsubst_ren.
Qed.

Lemma ty_ren_singleton xi A a :
  ty_ren xi (singleton A a) = singleton (ty_ren xi A) (tm_ren xi a).
Proof.
  unfold singleton; simpl; now rewrite ty_ren_up_shift, tm_ren_up_shift.
Qed.

Lemma ty_subst_singleton tau A a :
  ty_subst tau (singleton A a) = singleton (ty_subst tau A) (tm_subst tau a).
Proof.
  unfold singleton; simpl; now rewrite ty_subst_up_shift, tm_subst_up_shift.
Qed.

(** * The right side of [natrec] at a successor *)

Lemma tm_dsubst_natrec_succ sigma a n s :
  tm_dsubst sigma (tm_subst (scons a (scons n var)) s)
  = tm_subst (scons (tm_dsubst sigma a) (scons (tm_dsubst sigma n) var))
      (tm_dsubst sigma s).
Proof. rewrite tm_dsubst_subst; apply tm_subst_ext; ext_cases. Qed.

Lemma tm_ren_natrec_succ xi a n s :
  tm_ren xi (tm_subst (scons a (scons n var)) s)
  = tm_subst (scons (tm_ren xi a) (scons (tm_ren xi n) var))
      (tm_ren (up_ren (up_ren xi)) s).
Proof.
  rewrite tm_ren_subst, tm_subst_ren.
  apply tm_subst_ext; ext_cases.
Qed.

Lemma tm_subst_natrec_succ tau a n s :
  tm_subst tau (tm_subst (scons a (scons n var)) s)
  = tm_subst (scons (tm_subst tau a) (scons (tm_subst tau n) var))
      (tm_subst (up (up tau)) s).
Proof.
  rewrite !tm_subst_comp.
  apply tm_subst_ext; ext_cases.
  unfold up; simpl; rewrite tm_ren_comp, tm_subst_ren.
  rewrite <- tm_subst_id at 1.
  now apply tm_subst_ext.
Qed.
