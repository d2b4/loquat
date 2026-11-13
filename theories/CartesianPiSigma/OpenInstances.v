(** Instances and computable substitutions under binders, for the
    fundamental lemma of open terms of C1c (OpenFundamental.v): a
    judgment's binder of a dimension or of a term, after an instance of
    dimensions and a computable substitution, followed by a further
    substitution of dimensions and a renaming, is again an instance
    and a computable substitution; the premises of [com] hold at an
    instance; and the family of a Π or a Σ type whose parts are
    computable at every instance is computable.

    Source: Written here, following C1b's OpenFundamental.v
    (CartesianPaths), whose lemmas for the binder of a dimension and for
    the premises of [com] these restate for C1c's syntax, and through it
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, Remark
    4.2 (5) (p. 17), by which the premises of the rules for Π and Σ come
    down to the computability of the family's parts at every instance. The
    proofs are LibCubical's, taken at this rung's row of instances and
    computable substitutions under binders ([RowOpenInstances.v]) by the
    functor of LibCubical's [OpenInstancesRow.v].

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export OpenSubst.
From Loquat.CartesianPiSigma Require RowOpenInstances.
From Loquat.LibCubical Require OpenInstancesRow.
Import ListNotations.

Include Loquat.LibCubical.OpenInstancesRow.Make (Loquat.CartesianPiSigma.RowOpenInstances.R).

(** [bool] is computable in every well-formed context. *)
Lemma ocompty_bool_wf Delta : wf_ctx [] Delta -> ocompty Delta TBool.
Proof. intros HD; apply ocompty_bool; split; [exact HD | split; [now apply W_bool | exact I]]. Qed.

(** * Examples *)

(** The identity substitution of the empty context is computable. *)
Example osub_nil : osub var [] [].
Proof. split; [apply C_nil | intros n A Hn; inversion Hn]. Qed.
