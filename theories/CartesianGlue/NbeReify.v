(** Reflection, gluing, readback and eventual definedness in C2's
    completeness model at every type, by induction on the type from
    their cases at [bool], [Σ], [Π], path types and Glue types
    (NbeGlueBool.v, NbeGlueSigma.v, NbeGluePi.v, NbeGluePath.v,
    NbeGlueGlue.v, NbeGlueGlueRefl.v). Type readback is
    NbeReifyTyCases.v and NbeReifyTy.v.

    Source: Written here, following C1c's NbeReify.v (CartesianPiSigma),
    which follows Abel, Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU München, §4.5
    (pp. 47–48), whose earlier proofs show reflection and reification
    by induction on the type.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.NbeGlueBool, CartesianGlue.NbeGluePath,
    CartesianGlue.NbeGlueGlueRefl.

    License: MIT. *)

From Loquat.CartesianGlue Require Export NbeGlueBool NbeGluePath NbeGlueGlueRefl.

(** * At every type *)

Theorem creify A : crefl_at A /\ cglue_at A /\ crb_at A /\ cdef_at A.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB];
    try destruct IHA as (RA & GA & BA & DA); try destruct IHB as (RB & GB & BB & DB);
    try destruct IHT as (RT & GT & BT & DT).
  - exact (conj crefl_bool (conj cglue_bool (conj crb_bool cdef_bool))).
  - split; [| split; [| split]];
      first [apply crefl_pi | apply cglue_pi | apply crb_pi | apply cdef_pi]; assumption.
  - split; [| split; [| split]];
      first [apply crefl_sigma | apply cglue_sigma | apply crb_sigma | apply cdef_sigma];
      assumption.
  - split; [| split; [| split]];
      first [apply crefl_path | apply cglue_path | apply crb_path | apply cdef_path];
      assumption.
  - split; [| split; [| split]];
      first [apply crefl_glue | apply cglue_glue | apply crb_glue | apply cdef_glue];
      assumption.
Qed.

Corollary crefl A : crefl_at A.
Proof. apply creify. Qed.

Corollary cglue A : cglue_at A.
Proof. apply creify. Qed.

Corollary crb_rel A : crb_at A.
Proof. apply creify. Qed.

Corollary cdef A : cdef_at A.
Proof. apply creify. Qed.
