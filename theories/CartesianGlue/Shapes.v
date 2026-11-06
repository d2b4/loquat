(** The size of a type of C2, which bounds the fuel of the computability
    predicates, and its shape: the nesting of its type formers, which
    the normal forms of NormalForms.v ask of the types they are normal
    at.

    Source: Written here, following C1c's Model.v, whose size of types
    this file extends with Glue, and C1c's NormalForms.v
    (CartesianPiSigma), whose shapes this file extends: the shape of a
    Glue type records its cofibration, as NormalForms.v says, so a
    substitution of dimensions acts on shapes ([shape_dsubst]); renaming
    and substitution of terms do not.

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.Injectivity, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianGlue Require Export Injectivity.

(** * The size of a type *)

Fixpoint ty_size (A : ty) : nat :=
  match A with
  | TBool => 1
  | TPi A B | TSigma A B => S (ty_size A + ty_size B)
  | TPath A _ _ => S (ty_size A)
  | TGlue _ T _ B => S (ty_size T + ty_size B)
  end.

Lemma ty_size_pos A : 0 < ty_size A.
Proof. destruct A; simpl; lia. Qed.

Lemma ty_size_dsubst sigma A : ty_size (ty_dsubst sigma A) = ty_size A.
Proof. revert sigma; induction A; intros sigma; simpl; auto. Qed.

Lemma ty_size_subst tau A : ty_size (ty_subst tau A) = ty_size A.
Proof. revert tau; induction A; intros tau; simpl; auto. Qed.

Lemma ty_size_ren xi A : ty_size (ty_ren xi A) = ty_size A.
Proof. revert xi; induction A; intros xi; simpl; auto. Qed.

Lemma ty_size_dsubst1 r A : ty_size (ty_dsubst1 r A) = ty_size A.
Proof. apply ty_size_dsubst. Qed.

Lemma ty_size_subst1 u A : ty_size (ty_subst1 u A) = ty_size A.
Proof. apply ty_size_subst. Qed.

Lemma ty_size_ind (P : ty -> Prop) :
  (forall A, (forall B, ty_size B < ty_size A -> P B) -> P A) ->
  forall A, P A.
Proof.
  intros H A; remember (ty_size A) as n eqn:E; revert A E.
  induction n as [n IH] using lt_wf_ind; intros A ->.
  apply H; intros B HB; exact (IH _ HB B eq_refl).
Qed.

(** * Shapes *)

(** The shape of a type: the nesting of its type formers, without the
    terms it mentions, and with the cofibrations of its Glue types. *)
Inductive shape : Type :=
| SBool : shape
| SPi : shape -> shape -> shape
| SSigma : shape -> shape -> shape
| SPath : shape -> shape
| SGlue : cof -> shape -> shape -> shape.

Fixpoint shape_of (A : ty) : shape :=
  match A with
  | TBool => SBool
  | TPi A B => SPi (shape_of A) (shape_of B)
  | TSigma A B => SSigma (shape_of A) (shape_of B)
  | TPath A _ _ => SPath (shape_of A)
  | TGlue a T _ B => SGlue a (shape_of T) (shape_of B)
  end.

(** A substitution of dimensions acting on a shape; the shape of a path
    type's line is under a binder of a dimension. *)
Fixpoint shape_dsubst (sigma : nat -> dim) (s : shape) : shape :=
  match s with
  | SBool => SBool
  | SPi s1 s2 => SPi (shape_dsubst sigma s1) (shape_dsubst sigma s2)
  | SSigma s1 s2 => SSigma (shape_dsubst sigma s1) (shape_dsubst sigma s2)
  | SPath s => SPath (shape_dsubst (dup sigma) s)
  | SGlue a s1 s2 => SGlue (csubst sigma a) (shape_dsubst sigma s1) (shape_dsubst sigma s2)
  end.

Lemma shape_of_dsubst sigma A :
  shape_of (ty_dsubst sigma A) = shape_dsubst sigma (shape_of A).
Proof. revert sigma; induction A; intros sigma; simpl; f_equal; auto. Qed.

Lemma shape_of_ren xi A : shape_of (ty_ren xi A) = shape_of A.
Proof. revert xi; induction A; intros xi; simpl; f_equal; auto. Qed.

Lemma shape_of_subst tau A : shape_of (ty_subst tau A) = shape_of A.
Proof. revert tau; induction A; intros tau; simpl; f_equal; auto. Qed.

Lemma shape_of_subst1 u B : shape_of (ty_subst1 u B) = shape_of B.
Proof. apply shape_of_subst. Qed.

Lemma shape_of_dsubst1 r A :
  shape_of (ty_dsubst1 r A) = shape_dsubst (dscons r dvar) (shape_of A).
Proof. apply shape_of_dsubst. Qed.

