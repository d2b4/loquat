(** Typing of scope-indexed terms is stable under renaming and under
    well-typed substitution.

    Source: Written here, following `STLC/Substitution.v`: renaming
    first, then substitution, with single substitution as a corollary,
    the usual order, as in the stability lemmas of MetaRocq's PCUIC
    (Sozeau et al., JACM 2025, doi:10.1145/3706056, accepted version,
    §5.2, pp. 37–38: typing_rename, then typing_inst, with weakening and
    substitution as consequences).

    System: STLC_Scoped. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.STLC_Scoped Require Import Syntax Typing.

(** * Renaming *)

(** [xi] maps every variable of [G] to a variable of [D] with the same
    type. Every variable has a type, so the condition is an equation. *)
Definition ren_ok {m n} (G : ctx m) (D : ctx n) (xi : fin m -> fin n) : Prop :=
  forall x, D (xi x) = G x.

Lemma ren_ok_up {m n} (G : ctx m) (D : ctx n) xi A :
  ren_ok G D xi -> ren_ok (scons A G) (scons A D) (up_ren xi).
Proof. intros H [x |]; simpl; auto. Qed.

Lemma ren_ok_shift {n} (G : ctx n) A : ren_ok G (scons A G) shift.
Proof. intros x. reflexivity. Qed.

Lemma typing_ren {m} (G : ctx m) t A : has_type G t A ->
  forall n (D : ctx n) xi, ren_ok G D xi -> has_type D (ren xi t) A.
Proof.
  induction 1; intros k D xi Hxi; simpl;
    econstructor; eauto using ren_ok_up.
  rewrite Hxi. assumption.
Qed.

Corollary typing_weaken {n} (G : ctx n) t A B :
  has_type G t A -> has_type (scons B G) (ren shift t) A.
Proof. intros H; eapply typing_ren; eauto using ren_ok_shift. Qed.

(** * Substitution *)

(** [sigma] maps every variable of [G] to a term of the same type in
    [D]. *)
Definition subst_ok {m n} (G : ctx m) (D : ctx n) (sigma : fin m -> tm n)
  : Prop := forall x, has_type D (sigma x) (G x).

Lemma subst_ok_up {m n} (G : ctx m) (D : ctx n) sigma A :
  subst_ok G D sigma -> subst_ok (scons A G) (scons A D) (up sigma).
Proof.
  intros H [x |]; simpl.
  - apply typing_weaken, H.
  - now constructor.
Qed.

Lemma typing_subst {m} (G : ctx m) t A : has_type G t A ->
  forall n (D : ctx n) sigma, subst_ok G D sigma ->
  has_type D (subst sigma t) A.
Proof.
  induction 1; intros k D sigma Hs; simpl;
    try (econstructor; eauto using subst_ok_up; fail).
  subst A. apply Hs.
Qed.

Lemma subst_ok_one {n} (G : ctx n) u A :
  has_type G u A -> subst_ok (scons A G) G (scons u var).
Proof. intros Hu [x |]; simpl; [now constructor | exact Hu]. Qed.

Corollary typing_subst1 {n} (G : ctx n) t u A B :
  has_type (scons A G) t B -> has_type G u A -> has_type G (subst1 u t) B.
Proof. intros Ht Hu. eapply typing_subst; eauto using subst_ok_one. Qed.
