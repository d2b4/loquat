(** Certificates of the Cons column of the system map. A system's Cons
    cell states one of three properties of its closed terms, each a
    record over the system's own judgments of closed terms: [Ty t A],
    that [t] has type [A], and [Eq t u A], that [t] and [u] are equal at
    [A]. Types and terms may be of one sort, as in a dependent system, or
    of two, as in a simply typed one. A system with no equality judgment
    gives its reduction as [Eq]. [Consistent] says no closed term has the empty type;
    [NonDegenerate] gives two closed terms of one type that are not
    equal; [Canonical] says each closed term of a base type equals a
    canonical one. A system whose judgments live in [Type] gives them
    through [inhabited]. The file ends with a toy language of booleans
    and an empty type, and one instance of each record.

    Source: Written here (owner request of 2026-11-16, recorded in
    docs/process/decisions.md, item 1), after the Dec column's
    [Decider] (Decider.v).

    System: LibCert. Layer: semantic metatheory.

    License: MIT. *)

(** * The records *)

(** No closed term has the type [empty]. *)
Record Consistent {term type : Type} (Ty : term -> type -> Prop) (empty : type) :
  Prop := {
  consistent : forall t, ~ Ty t empty
}.

(** Two closed terms of one type that are not equal: the system does
    not identify all its terms. *)
Record NonDegenerate {term type : Type} (Ty : term -> type -> Prop)
  (Eq : term -> term -> type -> Prop) : Type := {
  nd_ty : type;
  nd_l : term;
  nd_r : term;
  nd_ty_l : Ty nd_l nd_ty;
  nd_ty_r : Ty nd_r nd_ty;
  nd_neq : ~ Eq nd_l nd_r nd_ty
}.

(** Each closed term of the type [base] equals a term that [canonical]
    holds of. *)
Record Canonical {term type : Type} (Ty : term -> type -> Prop)
  (Eq : term -> term -> type -> Prop) (base : type) (canonical : term -> Prop) :
  Prop := {
  canonicity : forall t, Ty t base -> exists c, canonical c /\ Eq t c base
}.

Arguments consistent {term type Ty empty} _ _ _.
Arguments nd_ty {term type Ty Eq} _.
Arguments nd_l {term type Ty Eq} _.
Arguments nd_r {term type Ty Eq} _.
Arguments nd_ty_l {term type Ty Eq} _.
Arguments nd_ty_r {term type Ty Eq} _.
Arguments nd_neq {term type Ty Eq} _ _.
Arguments canonicity {term type Ty Eq base canonical} _ _ _.

(** * A toy instance of each *)

(** Closed terms of a language with booleans and an empty type. *)
Inductive toy_tm : Set := toy_true | toy_false | toy_bool | toy_empty.

(** Its typing: the two booleans have the type of booleans. *)
Inductive toy_ty : toy_tm -> toy_tm -> Prop :=
| toy_ty_true : toy_ty toy_true toy_bool
| toy_ty_false : toy_ty toy_false toy_bool.

(** Its equality: a typed term equals itself. *)
Definition toy_eq (t u A : toy_tm) : Prop := toy_ty t A /\ t = u.

Example toy_eq_true : toy_eq toy_true toy_true toy_bool.
Proof. split; [constructor | reflexivity]. Qed.

Example toy_consistent : Consistent toy_ty toy_empty.
Proof. constructor; intros t H; inversion H. Qed.

(** The two booleans are not equal. *)
Lemma toy_true_false : ~ toy_eq toy_true toy_false toy_bool.
Proof. intros [_ E]; discriminate E. Qed.

Example toy_nondegenerate : NonDegenerate toy_ty toy_eq := {|
  nd_ty := toy_bool;
  nd_l := toy_true;
  nd_r := toy_false;
  nd_ty_l := toy_ty_true;
  nd_ty_r := toy_ty_false;
  nd_neq := toy_true_false
|}.

Example toy_canonical :
  Canonical toy_ty toy_eq toy_bool (fun c => c = toy_true \/ c = toy_false).
Proof.
  constructor; intros t H; exists t; split; [|split; [exact H | reflexivity]].
  destruct H; [left | right]; reflexivity.
Qed.
