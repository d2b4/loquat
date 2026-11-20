(** The operations the typing rules read, at the feature pilot's
    product of booleans and Π with
    their codes: examples of a variable's type in a context
    and of the derived definitions, the interaction of Kan composition
    and Π included, computing at the product's instances.

    Source: Written here, following C5's [Syntax.v] and
    [KanEquations.v] (CartesianTarget), whose definitions these are at
    this product's formers. Part (p4) of the reuse plan, version (i):
    one class per former.

    System: FeaturePilot_Classes. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.FeatureClasses Require Import KanPi.
From Loquat.FeaturePilot_Classes Require Import Intervals BoolPiU.Syntax.
Import ListNotations.

Module BoolPiU.
Import C1aConj Syntax.BoolPiU.

(** The second variable of a context has the type of its entry,
    weakened past the first. *)
Example in_ctx_second (A B : S.ty) : in_ctx [A; B] 1 (ty_ren S (ty_ren S B)).
Proof. repeat constructor. Qed.

(** Coercion is composition with an empty tube, and Π's composition an
    abstraction. *)
Example coe_unfolds (A : S.ty) r r' (b : S.tm) :
  coe A r r' b = S.com A r r' cbot S.abort b.
Proof. reflexivity. Qed.
Example com_pi_lam (A B : S.ty) r r' a (t b : S.tm) :
  exists u, com_pi A B r r' a t b = S.lam u.
Proof. eexists; reflexivity. Qed.

End BoolPiU.
