(** Normal and neutral forms of C4-SNe, and normal types: β-normal
    terms, not indexed by the shapes of their types.

    Source: Written here, following CartesianPaths_SNe.NormalForms
    (C1b-SNe), which follows Sterling and Angiuli, Normalization for
    Cubical Type Theory, LICS 2021, arXiv 2101.11479v2, Fig. 6 (p. 9)
    and Appendix C, Fig. 12 (p. 22), and the normal codes of
    CartesianUniverses.NormalForms (C4). Departures:
    - The forms are not indexed by the shape of their type, so a
      neutral counts as normal at every type, at a path type too: they
      are β-normal, and a path application in a neutral has a dimension
      variable as argument, but they are not shown η-long. C1b-SNe's
      and C4's are indexed; here the shape of the line of a path code
      at a fresh dimension need not be its shape at [0] and [1], and
      relating the two needs a type's reading stable from stage to
      stage, which the model of Model.v does not give (decisions.md,
      2026-11-02).
    - A normal code is the code of [bool], the code of a path type with
      normal parts, or a neutral; the decoding of a neutral code is a
      normal type, as in C4.

    System: CartesianUniverses_SNe. Layer: semantic metatheory.
    Dependencies: CartesianUniverses_SNe.Examples, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export Examples.
Import ListNotations.

(** * Normal and neutral forms *)

Inductive ne : tm -> Prop :=
| ne_var n : ne (var n)
| ne_papp e i : ne e -> ne (papp e (dvar i))
| ne_if C e v1 v2 :
    nfty C -> ne e -> nf v1 -> nf v2 -> ne (tif (ty_ren S C) e v1 v2)

with nf : tm -> Prop :=
| nf_true : nf ttrue
| nf_false : nf tfalse
| nf_ne e : ne e -> nf e
| nf_plam t : nf t -> nf (plam t)
| nf_cbool : nf (cbool 0)
| nf_cpath a a0 a1 : nf a -> nf a0 -> nf a1 -> nf (cpath a a0 a1)

with nfty : ty -> Prop :=
| nfty_bool : nfty TBool
| nfty_path A a0 a1 : nfty A -> nf a0 -> nf a1 -> nfty (TPath A a0 a1)
| nfty_U : nfty (TU 0)
| nfty_El e : ne e -> nfty (TEl e).

Scheme ne_mut := Induction for ne Sort Prop
  with nf_mut := Induction for nf Sort Prop
  with nfty_mut := Induction for nfty Sort Prop.
Combined Scheme normal_mut from ne_mut, nf_mut, nfty_mut.

(** A normal boolean: [true], [false] or a neutral, what a well-typed
    reading of [bool] holds. *)
Definition nfb (t : tm) : Prop := t = ttrue \/ t = tfalse \/ ne t.

Lemma nfb_nf t : nfb t -> nf t.
Proof. intros [-> | [-> | H]]; constructor; exact H. Qed.

(** * Examples *)

(** The code of the path type from [true] to [false] is normal, and so
    is its decoding's normal type. *)
Example nf_cpath_tf : nf cpath_tf.
Proof. apply nf_cpath; [apply nf_cbool | apply nf_true | apply nf_false]. Qed.

Example nfty_path_tf : nfty (TPath TBool ttrue tfalse).
Proof. apply nfty_path; [apply nfty_bool | apply nf_true | apply nf_false]. Qed.

(** A variable of a path type in the universe, applied to a fresh
    dimension and decoded, is a normal type. *)
Example nfty_El_papp : nfty (TEl (papp (var 0) (dvar 0))).
Proof. repeat constructor. Qed.

(** An [if] on a variable, with normal motive and branches. *)
Example ne_if_var : ne (tif (ty_ren S TBool) (var 0) ttrue tfalse).
Proof. apply ne_if; [apply nfty_bool | apply ne_var | apply nf_true | apply nf_false]. Qed.

(** A path application at an endpoint is a redex, not a neutral. *)
Example not_ne_papp0 : ~ ne (papp (var 0) d0).
Proof. inversion 1. Qed.
