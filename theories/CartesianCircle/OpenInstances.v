(** Instances and computable substitutions under binders, for the
    fundamental lemma of open terms of C3: a judgment's binder of a
    dimension or of a term, after an instance of dimensions and a
    computable substitution, followed by a further substitution of
    dimensions and a renaming, is again an instance and a computable
    substitution; the premises of [com] hold at an instance; and the
    family of a Π or a Σ type whose parts are computable at every
    instance is computable.

    Source: Written here, following C2's OpenInstances.v (CartesianGlue),
    and through it C1c's OpenInstances.v (CartesianPiSigma), whose
    statements and proofs hold unchanged over C3's terms and judgments, and
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, Remark
    4.2 (5) (p. 17). The proofs are LibCubical's, taken at this rung's row
    of instances and computable substitutions under binders
    ([RowOpenInstances.v]) by the functor of LibCubical's
    [OpenInstancesRow.v].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenSubst.
From Loquat.CartesianCircle Require RowOpenInstances.
From Loquat.LibCubical Require OpenInstancesRow.
Import ListNotations.

Include Loquat.LibCubical.OpenInstancesRow.Make (Loquat.CartesianCircle.RowOpenInstances.R).

(** [bool] is computable in every well-formed context. *)
Lemma ocompty_bool_wf Delta : wf_ctx [] Delta -> ocompty Delta TBool.
Proof. intros HD; apply ocompty_bool; split; [exact HD | split; [now apply W_bool | exact I]]. Qed.

(** * Examples *)

(** The identity substitution of the empty context is computable. *)
Example osub_nil : osub var [] [].
Proof. split; [apply C_nil | intros n A Hn; inversion Hn]. Qed.
