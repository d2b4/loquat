(** The operations the typing rules read, at the feature pilot's
    product of booleans and Π with
    their codes: each functor of derived definitions
    applied, the interaction module of Kan composition and Π included,
    with examples of a variable's type in a context and of the
    definitions computing.

    Source: Written here, following C5's [Syntax.v] and
    [KanEquations.v] (CartesianTarget), whose definitions these are at
    this product's formers. Part (p4) of the reuse plan, version (ii):
    one module type per former.

    System: FeaturePilot_Modules. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.Features Require Import KanPi.
From Loquat.FeaturePilot_Modules Require Import Intervals BoolPiU.Syntax.
Import ListNotations.

Module BoolPiU.
Import C1aConj Syntax.BoolPiU.

Module Import ID := IntervalDefs C1aConj.
Module Import BD := BaseDefs C1aConj ID BaseRow.
Module Import KD := KanDefs C1aConj ID BaseRow KanRow.
Module Import KPD := KanPiDefs C1aConj ID BaseRow BD KanRow KD PiRow.

(** The second variable of a context has the type of its entry,
    weakened past the first. *)
Example in_ctx_second A B : in_ctx [A; B] 1 (ty_ren S (ty_ren S B)).
Proof. repeat constructor. Qed.

(** Coercion is composition with an empty tube, and Π's composition an
    abstraction. *)
Example coe_unfolds A r r' b : coe A r r' b = com A r r' cbot abort b.
Proof. reflexivity. Qed.
Example com_pi_lam A B r r' a t b : exists u, com_pi A B r r' a t b = lam u.
Proof. eexists; reflexivity. Qed.

End BoolPiU.
