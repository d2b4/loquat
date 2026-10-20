(** Normal and neutral forms of C1b-SNe, and the shapes of types that
    index them.

    Source: Written here, following Sterling and Angiuli, Normalization
    for Cubical Type Theory, LICS 2021, arXiv 2101.11479v2: the normal
    and neutral forms of path types (Fig. 6, p. 9) and their explicit
    inductive definition (Appendix C, Fig. 12, p. 22). Departures:
    - A neutral form here is a raw term, stable at the stage where it
      is used: a path application in one has a dimension variable as
      argument. The paper's neutrals [ne_φ(A)] are indexed by a locus
      of instability [φ] and collapse to a point under it, so that they
      are stable under every substitution of dimensions; that is the
      job of Reflection.v here, which asks for a neutral form at each
      stage separately.
    - Normal forms are η-long and indexed by the shape of their type,
      which records only the nesting of path types; normal types carry
      normal endpoints. The paper's boundary equations on normal forms
      do not arise, since a neutral form is never applied at [0] or
      [1].
    - [if] is the fragment's eliminator of booleans, which the paper
      does not have; its neutral form needs a normal motive and normal
      branches.

    System: CartesianPaths_SNe. Layer: semantic metatheory.
    Dependencies: CartesianPaths_SNe.Stability.

    License: MIT. *)

From Loquat.CartesianPaths_SNe Require Export Stability.

(** * Shapes *)

(** The shape of a type: the nesting of its path types. *)
Inductive shape : Type :=
| SBool : shape
| SPath : shape -> shape.

Fixpoint shape_of (A : ty) : shape :=
  match A with
  | TBool => SBool
  | TPath A _ _ => SPath (shape_of A)
  end.

Lemma shape_of_dsubst sigma A : shape_of (ty_dsubst sigma A) = shape_of A.
Proof. revert sigma; induction A; intros sigma; simpl; f_equal; auto. Qed.

Lemma shape_of_ren xi A : shape_of (ty_ren xi A) = shape_of A.
Proof. induction A; simpl; f_equal; auto. Qed.

(** * Normal and neutral forms *)

Inductive ne : tm -> Prop :=
| ne_var n : ne (var n)
| ne_papp e i : ne e -> ne (papp e (dvar i))
| ne_if C e v1 v2 :
    nfty C -> ne e -> nf (shape_of C) v1 -> nf (shape_of C) v2 ->
    ne (tif (ty_ren S C) e v1 v2)

with nf : shape -> tm -> Prop :=
| nf_true : nf SBool ttrue
| nf_false : nf SBool tfalse
| nf_ne e : ne e -> nf SBool e
| nf_plam s t : nf s t -> nf (SPath s) (plam t)

with nfty : ty -> Prop :=
| nfty_bool : nfty TBool
| nfty_path A a0 a1 :
    nfty A -> nf (shape_of A) a0 -> nf (shape_of A) a1 ->
    nfty (TPath A a0 a1).

Scheme ne_mut := Induction for ne Sort Prop
  with nf_mut := Induction for nf Sort Prop
  with nfty_mut := Induction for nfty Sort Prop.
Combined Scheme normal_mut from ne_mut, nf_mut, nfty_mut.

(** * Renaming *)

Theorem normal_ren xi :
  (forall e, ne e -> ne (tm_ren xi e)) /\
  (forall s t, nf s t -> nf s (tm_ren xi t)) /\
  (forall A, nfty A -> nfty (ty_ren xi A)).
Proof.
  apply normal_mut; intros; cbn [tm_ren ty_ren]; try now constructor.
  all: rewrite ?ty_ren_up_shift; constructor; rewrite ?shape_of_ren; assumption.
Qed.

Corollary ne_ren xi e : ne e -> ne (tm_ren xi e).
Proof. apply normal_ren. Qed.

Corollary nf_ren xi s t : nf s t -> nf s (tm_ren xi t).
Proof. apply normal_ren. Qed.

Corollary nfty_ren xi A : nfty A -> nfty (ty_ren xi A).
Proof. apply normal_ren. Qed.

(** * Examples *)

(** The neutral form of [p x], for [p] a variable of a path type and
    [x] a dimension variable. *)
Example ne_papp_example : nf SBool (papp (var 0) (dvar 0)).
Proof. repeat constructor. Qed.

(** The η-long normal form of a variable of a path type. *)
Example nf_eta_example : nf (SPath SBool) (plam (papp (var 0) (dvar 0))).
Proof. repeat constructor. Qed.

Example nfty_example : nfty (TPath TBool ttrue tfalse).
Proof. repeat constructor. Qed.
