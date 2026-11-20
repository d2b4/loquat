(** The operations the typing rules read, at the feature pilot's
    product of booleans and binary sums with their codes: each functor
    of derived definitions applied, with examples of a variable's type
    in a context and of the definitions computing. Sums have no
    definition of their own here: their Kan case is a typing rule.

    Source: Written here, following C5's [Syntax.v] and
    [KanEquations.v] (CartesianTarget), whose definitions these are at
    this product's formers. Part (p4) of the reuse plan, version (ii):
    one module type per former.

    System: FeaturePilot_Modules. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.Features Require Import Kan.
From Loquat.FeaturePilot_Modules Require Import Intervals BoolSumU.Syntax.
Import ListNotations.

Module BoolSumU.
Import C1aConj Syntax.BoolSumU.

Module Import ID := IntervalDefs C1aConj.
Module Import BD := BaseDefs C1aConj ID BaseRow.
Module Import KD := KanDefs C1aConj ID BaseRow KanRow.

(** The second variable of a context has the type of its entry,
    weakened past the first. *)
Example in_ctx_second A B : in_ctx [A; B] 1 (ty_ren S (ty_ren S B)).
Proof. repeat constructor. Qed.

(** Coercion is composition with an empty tube. *)
Example coe_unfolds A r r' b : coe A r r' b = com A r r' cbot abort b.
Proof. reflexivity. Qed.

End BoolSumU.
