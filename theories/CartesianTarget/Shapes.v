(** The shape of a type of C5: the nesting of its type formers, read off
    the codes it decodes, which the normal forms of NormalForms.v ask
    of the types they are normal at.

    Source: Written here, following C4's Shapes.v (CartesianUniverses),
    whose shapes these are, with those of C5's new type formers. An
    identity type's shape records its type's, as a path type's records
    its line's.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Export Presupposition.

(** * Shapes *)

(** The shape of a type: the nesting of its type formers, without the
    terms it mentions, and with the cofibrations of its Glue types;
    [SU] is a universe's and [SEl] the decoding's of a code of no type
    former. *)
Inductive shape : Type :=
| SBool : shape
| SPi : shape -> shape -> shape
| SSigma : shape -> shape -> shape
| SPath : shape -> shape
| SGlue : cof -> shape -> shape -> shape
| SS1 : shape
| SU : shape
| SEl : shape
| SNat : shape
| SEmpty : shape
| SUnit : shape
| SSum : shape -> shape -> shape
| SId : shape -> shape.

(** The shape of the type a code decodes to. *)
Fixpoint code_shape (a : tm) : shape :=
  match a with
  | cbool _ => SBool
  | cs1 _ => SS1
  | cU _ _ => SU
  | cpi a b => SPi (code_shape a) (code_shape b)
  | csigma a b => SSigma (code_shape a) (code_shape b)
  | cpath a _ _ => SPath (code_shape a)
  | cglue c t _ b => SGlue c (code_shape t) (code_shape b)
  | clift a => code_shape a
  | cnat _ => SNat
  | cempty _ => SEmpty
  | cunit _ => SUnit
  | csum a b => SSum (code_shape a) (code_shape b)
  | cid a _ _ => SId (code_shape a)
  | _ => SEl
  end.

Fixpoint shape_of (A : ty) : shape :=
  match A with
  | TBool => SBool
  | TPi A B => SPi (shape_of A) (shape_of B)
  | TSigma A B => SSigma (shape_of A) (shape_of B)
  | TPath A _ _ => SPath (shape_of A)
  | TGlue a T _ B => SGlue a (shape_of T) (shape_of B)
  | TS1 => SS1
  | TU _ => SU
  | TEl a => code_shape a
  | TNat => SNat
  | TEmpty => SEmpty
  | TUnit => SUnit
  | TSum A B => SSum (shape_of A) (shape_of B)
  | TId A _ _ => SId (shape_of A)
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
  | SS1 => SS1
  | SU => SU
  | SEl => SEl
  | SNat => SNat
  | SEmpty => SEmpty
  | SUnit => SUnit
  | SSum s1 s2 => SSum (shape_dsubst sigma s1) (shape_dsubst sigma s2)
  | SId s => SId (shape_dsubst sigma s)
  end.

Lemma code_shape_dsubst sigma a :
  code_shape (tm_dsubst sigma a) = shape_dsubst sigma (code_shape a).
Proof. revert sigma; induction a; intros sigma; simpl; first [now auto | f_equal; auto]. Qed.

Lemma shape_of_dsubst sigma A :
  shape_of (ty_dsubst sigma A) = shape_dsubst sigma (shape_of A).
Proof.
  revert sigma; induction A; intros sigma; simpl;
    first [apply code_shape_dsubst | f_equal; auto].
Qed.

Lemma code_shape_ren xi a : code_shape (tm_ren xi a) = code_shape a.
Proof. revert xi; induction a; intros xi; simpl; first [now auto | f_equal; auto]. Qed.

Lemma shape_of_ren xi A : shape_of (ty_ren xi A) = shape_of A.
Proof.
  revert xi; induction A; intros xi; simpl;
    first [apply code_shape_ren | f_equal; auto].
Qed.

Lemma shape_of_dsubst1 r A :
  shape_of (ty_dsubst1 r A) = shape_dsubst (dscons r dvar) (shape_of A).
Proof. apply shape_of_dsubst. Qed.
