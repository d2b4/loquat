(** The counterexample of Examples.v under two normalization functions:
    C2's gives the two terms one normal form, though their motives
    differ; C2-Plain's, whose readback keeps a motive's Glue parts
    (variant (a′) of the experiment "Lifting plainness from C2's Dec"),
    tells them apart. Until 2026-11-01 C2's readback wrote placeholders
    for those parts; it now reads the equivalence at C2's [equiv T B]
    (docs/plans/c2-plainness.md, part (l2)), whose second component is
    a proof of contractibility, not C2-Plain's inverse: there the
    inverse reads as [abort], so the two still agree.

    Source: Written here, after the finding of 2026-10-23 on C2's Dec
    part (d6).

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.Examples,
    CartesianGlue_Plain.Evaluation, CartesianGlue.Evaluation, CartesianInterval.FacesCanon, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import FacesCanon.
From Loquat.CartesianGlue_Plain Require Import Examples Evaluation.
From Loquat.CartesianGlue Require Evaluation.
Import ListNotations.

(** The type of both terms, in the context [x : bool]. *)
Definition ty_w : ty := ty_subst1 (var 0) mot_w.

(** C2's normal forms of the two terms agree. *)
Example c2_norm_agree :
  Loquat.CartesianGlue.Evaluation.norm 30 [TBool] ty_w t_w
  = Loquat.CartesianGlue.Evaluation.norm 30 [TBool] ty_w t_x
  /\ Loquat.CartesianGlue.Evaluation.norm 30 [TBool] ty_w t_w <> None.
Proof. split; vm_compute; [reflexivity | discriminate]. Qed.

(** C2-Plain's differ, in the inverse part of the motive. *)
Example plain_norm_differ :
  norm 8 [TBool] ty_w t_w <> norm 8 [TBool] ty_w t_x
  /\ norm 8 [TBool] ty_w t_w <> None.
Proof. split; vm_compute; discriminate. Qed.

(** The normal type of the motive at [w], its parts written as systems
    on the one face [i = 0]: [T] as a chain of Glue types over [bool],
    and the equivalence's open terms as [tsplit]s. *)
Example plain_normty_motive :
  normty 6 [TBool; TBool] mot_w
  = Some (TGlue (ccanon c_i0) (TGlue c_i0 TBool abort TBool)
            (qeqv (tsplit c_i0 (var 0) cbot abort)
               (tsplit c_i0 (tif TBool (var 1) (var 0) (var 0)) cbot abort))
            TBool).
Proof. vm_compute; reflexivity. Qed.
