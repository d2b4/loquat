(** Typing is stable under renaming and under well-typed substitution.

    Source: Written here. Renaming first, then substitution, with single
    substitution as a corollary: the usual order, as in the stability
    lemmas of MetaRocq's PCUIC (Sozeau et al., JACM 2025,
    doi:10.1145/3706056, accepted version, §5.2, pp. 37–38:
    typing_rename, then typing_inst, with weakening and substitution as
    consequences).

    System: SystemT. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.SystemT Require Import Syntax Typing.
Import ListNotations.

(** * Renaming *)

(** [xi] maps every variable of [G] to a variable of [D] with the same
    type. *)
Definition ren_ok (G D : ctx) (xi : nat -> nat) : Prop :=
  forall x A, nth_error G x = Some A -> nth_error D (xi x) = Some A.

Lemma ren_ok_up G D xi A :
  ren_ok G D xi -> ren_ok (A :: G) (A :: D) (up_ren xi).
Proof. intros H [|x] B; simpl; auto. Qed.

Lemma ren_ok_shift G A : ren_ok G (A :: G) S.
Proof. intros x B H; exact H. Qed.

Lemma typing_ren G t A :
  has_type G t A -> forall D xi, ren_ok G D xi -> has_type D (ren xi t) A.
Proof.
  induction 1; intros D xi Hxi; simpl;
    econstructor; eauto using ren_ok_up.
Qed.

Corollary typing_weaken G t A B :
  has_type G t A -> has_type (B :: G) (ren S t) A.
Proof. intros H; eapply typing_ren; eauto using ren_ok_shift. Qed.

(** * Substitution *)

(** [sigma] maps every variable of [G] to a term of the same type in
    [D]. *)
Definition subst_ok (G D : ctx) (sigma : nat -> tm) : Prop :=
  forall x A, nth_error G x = Some A -> has_type D (sigma x) A.

Lemma subst_ok_up G D sigma A :
  subst_ok G D sigma -> subst_ok (A :: G) (A :: D) (up sigma).
Proof.
  intros H [|x] B Hx; simpl in *.
  - injection Hx as <-. now constructor.
  - apply typing_weaken. auto.
Qed.

Lemma typing_subst G t A :
  has_type G t A -> forall D sigma, subst_ok G D sigma ->
  has_type D (subst sigma t) A.
Proof.
  induction 1; intros D sigma Hs; simpl;
    try (econstructor; eauto using subst_ok_up; fail).
  now apply Hs.
Qed.

Lemma subst_ok_one G u A :
  has_type G u A -> subst_ok (A :: G) G (scons u var).
Proof.
  intros Hu [|x] B Hx; simpl in *.
  - injection Hx as <-. exact Hu.
  - now constructor.
Qed.

Corollary typing_subst1 G t u A B :
  has_type (A :: G) t B -> has_type G u A -> has_type G (subst1 u t) B.
Proof. intros Ht Hu. eapply typing_subst; eauto using subst_ok_one. Qed.

(** * Closed terms *)

(** A substitution that fixes the variables of [G] fixes every term typed
    in [G]; in particular a closed well-typed term is unchanged by any
    substitution. *)
Lemma typed_subst_fix_up (G : ctx) A sigma :
  (forall x, x < length G -> sigma x = var x) ->
  forall x, x < length (A :: G) -> up sigma x = var x.
Proof.
  intros Hs [|x] Hx; simpl; [reflexivity |].
  rewrite Hs; [reflexivity | simpl in Hx; auto with arith].
Qed.

Lemma typed_subst_fix G t A :
  has_type G t A -> forall sigma,
  (forall x, x < length G -> sigma x = var x) -> subst sigma t = t.
Proof.
  induction 1; intros sigma Hs; simpl;
    [apply Hs, nth_error_Some; congruence |
     f_equal; eauto using typed_subst_fix_up ..].
Qed.

Corollary closed_subst t A :
  has_type [] t A -> forall sigma, subst sigma t = t.
Proof.
  intros Ht sigma. eapply typed_subst_fix; eauto.
  intros x Hx. inversion Hx.
Qed.
