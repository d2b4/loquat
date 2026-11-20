(** The feature pilot's product of booleans and binary sums with their
    codes in the universes, without Π, over C1a-Conj's interval, as a
    feature set of the indexed syntax: its types, terms and
    constructors, each guard discharged, and the laws of its
    substitution of dimension terms, renaming of term variables and
    substitution of terms, each the library's at this feature set; and
    examples of the operations the typing rules read. It is not a
    prefix of the pilot's other products: it has sums and no Π.

    Source: Written here, following C5's [Syntax.v], [SyntaxLaws.v] and
    [SubstLaws.v] (CartesianTarget), whose constructors and laws these
    are at this product's formers, and Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.3 (dimension substitution and its
    composition law, p. 436). Part (p4) of the reuse plan, version
    (iii): one syntax indexed by a feature record.

    System: FeaturePilot_Indexed. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.FeatureIndexed Require Import SubstLaws.
From Loquat.FeaturePilot_Indexed Require Import Intervals.

Import ListNotations.

Module BoolSumU.

Definition F : Features :=
  {| fint := C1aConj.interval;
     has_bool := true; has_pi := false; has_sum := true; has_univ := true |}.

(** * Types and terms *)

Notation ty := (ty F).
Notation tm := (tm F).
Notation TBool := (TBool F eq_refl).
Notation TSum := (TSum F eq_refl).
Notation TU := (TU F eq_refl).
Notation TEl := (TEl F eq_refl).
Notation var := (var F).
Notation com := (com F).
Notation abort := (abort F).
Notation tsplit := (tsplit F).
Notation ttrue := (ttrue F eq_refl).
Notation tfalse := (tfalse F eq_refl).
Notation tif := (tif F eq_refl).
Notation tinl := (tinl F eq_refl).
Notation tinr := (tinr F eq_refl).
Notation sumrec := (sumrec F eq_refl).
Notation cU := (cU F eq_refl).
Notation clift := (clift F eq_refl).
Notation cbool := (cbool F eq_refl eq_refl).
Notation csum := (csum F eq_refl eq_refl).

(** * Laws of the substitution of dimension terms *)

Definition ty_dsubst_ext := ty_dsubst_ext (F := F).
Definition tm_dsubst_ext := tm_dsubst_ext (F := F).
Definition ty_dsubst_id := ty_dsubst_id (F := F).
Definition tm_dsubst_id := tm_dsubst_id (F := F).
Definition ty_dsubst_comp := ty_dsubst_comp (F := F).
Definition tm_dsubst_comp := tm_dsubst_comp (F := F).

(** * Laws of the renaming of term variables *)

Definition ty_ren_ext := ty_ren_ext (F := F).
Definition tm_ren_ext := tm_ren_ext (F := F).
Definition ty_ren_comp := ty_ren_comp (F := F).
Definition tm_ren_comp := tm_ren_comp (F := F).
Definition ty_dsubst_ren := ty_dsubst_ren (F := F).
Definition tm_dsubst_ren := tm_dsubst_ren (F := F).

(** * Laws of the substitution of terms *)

Definition ty_subst_ext := ty_subst_ext (F := F).
Definition tm_subst_ext := tm_subst_ext (F := F).
Definition ty_subst_ren := ty_subst_ren (F := F).
Definition tm_subst_ren := tm_subst_ren (F := F).
Definition ty_ren_subst := ty_ren_subst (F := F).
Definition tm_ren_subst := tm_ren_subst (F := F).
Definition ty_dsubst_subst := ty_dsubst_subst (F := F).
Definition tm_dsubst_subst := tm_dsubst_subst (F := F).
Definition ty_subst_id := ty_subst_id (F := F).
Definition tm_subst_id := tm_subst_id (F := F).
Definition ty_subst_comp := ty_subst_comp (F := F).
Definition tm_subst_comp := tm_subst_comp (F := F).

(** The laws rewrite as equations, and the constructors compute: the
    branches of [sumrec] are under a binder, its scrutinee is not. *)
Example dsubst_id_rewrites A : ty_dsubst dvar (TSum A A) = TSum A A.
Proof. rewrite ty_dsubst_id; reflexivity. Qed.
Example ren_sumrec xi C l r s : tm_ren xi (sumrec C l r s)
  = sumrec (ty_ren (up_ren xi) C) (tm_ren (up_ren xi) l) (tm_ren (up_ren xi) r)
      (tm_ren xi s).
Proof. reflexivity. Qed.

(** * Operations the typing rules read

    A variable's type in a context, and coercion, at this feature set. *)

Example in_ctx_second (A B : ty) : Ops.in_ctx [A; B] 1 (ty_ren S (ty_ren S B)).
Proof. repeat constructor. Qed.
Example coe_unfolds A r r' b : Ops.coe A r r' b = com A r r' cbot abort b.
Proof. reflexivity. Qed.

End BoolSumU.
