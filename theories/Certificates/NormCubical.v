(** Certificates of the Norm cells of map section 7: for each of C1b,
    C1b-SNe, C1c, C2, C2-Plain, C3, C4, C4-SNe and C5, the record
    [Normalizing] of [LibCert/Normalizing.v] over its system's typing
    judgment with no cofibration assumed, where the judgments take a
    list of them. Each but C2-Plain, C4 and C5 relates a typed term to a
    normal form by judgmental equality at its type, and its normal forms
    are read at the type's shape (C4-SNe's at none). C2-Plain, C4 and C5
    relate a term to readback's output by [nf_of], since their normal
    Glue types are not well typed, and their normal forms are
    readback's outputs at the type.

    Source: Written here (owner request of 2026-11-16, recorded in
    docs/process/decisions.md, item 5); each certificate restates its
    system's Norm theorem.

    System: Certificates. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibCert Require Import Normalizing.
From Loquat.CartesianPaths Require Typing Domain NormalForms Normalization.
From Loquat.CartesianPaths_SNe Require Typing NormalForms Normalization.
From Loquat.CartesianPiSigma Require Typing NormalForms Normalization.
From Loquat.CartesianGlue Require Typing Shapes NormalForms Normalization.
From Loquat.CartesianGlue_Plain Require Typing Evaluation NfOf Soundness NbeCompleteness.
From Loquat.CartesianCircle Require Typing Shapes NormalForms Normalization.
From Loquat.CartesianUniverses Require Typing Evaluation NfOf Soundness.
From Loquat.CartesianUniverses_SNe Require Typing NormalForms Normal.
From Loquat.CartesianTarget Require Typing Evaluation NfOf Soundness.

(** * C1b *)

Module C1b.
Import Loquat.CartesianPaths.Typing.

(** A typed term equals a normal form at its type's shape. *)
Definition normalizing :
  Normalizing (has_ty nil) (fun Gamma t v A => tm_eq nil Gamma t v A)
    (fun _ A v => Loquat.CartesianPaths.NormalForms.nf_tm (Loquat.CartesianPaths.Domain.shape_of A) v).
Proof.
  constructor; intros Gamma t A H.
  exact (Loquat.CartesianPaths.Normalization.normalization Gamma t A H).
Qed.

End C1b.

(** * C1b-SNe *)

Module C1bSNe.
Import Loquat.CartesianPaths_SNe.Typing.

(** A typed term equals a normal form at its type's shape. *)
Definition normalizing :
  Normalizing (has_ty ) (fun Gamma t v A => tm_eq  Gamma t v A)
    (fun _ A v => Loquat.CartesianPaths_SNe.NormalForms.nf (Loquat.CartesianPaths.Domain.shape_of A) v).
Proof.
  constructor; intros Gamma t A H.
  exact (Loquat.CartesianPaths_SNe.Normalization.normalization Gamma t A H).
Qed.

End C1bSNe.

(** * C1c *)

Module C1c.
Import Loquat.CartesianPiSigma.Typing.

(** A typed term equals a normal form at its type's shape. *)
Definition normalizing :
  Normalizing (has_ty nil) (fun Gamma t v A => tm_eq nil Gamma t v A)
    (fun _ A v => Loquat.CartesianPiSigma.NormalForms.nf_tm (Loquat.CartesianPiSigma.NormalForms.shape_of A) v).
Proof.
  constructor; intros Gamma t A H.
  exact (Loquat.CartesianPiSigma.Normalization.normalization Gamma t A H).
Qed.

End C1c.

(** * C2 *)

Module C2.
Import Loquat.CartesianGlue.Typing.

(** A typed term equals a normal form at its type's shape. *)
Definition normalizing :
  Normalizing (has_ty nil) (fun Gamma t v A => tm_eq nil Gamma t v A)
    (fun _ A v => Loquat.CartesianGlue.NormalForms.nf_tm (Loquat.CartesianGlue.Shapes.shape_of A) v).
Proof.
  constructor; intros Gamma t A H.
  exact (Loquat.CartesianGlue.Normalization.normalization Gamma t A H).
Qed.

End C2.

(** * C2-Plain *)

Module C2Plain.
Import Loquat.CartesianGlue_Plain.Typing.

(** A typed term is related by [nf_of] to readback's output. *)
Definition normalizing :
  Normalizing (has_ty nil) (fun Gamma t v A => Loquat.CartesianGlue_Plain.NfOf.nf_of Gamma A t v)
    (fun Gamma A v => exists n t, Loquat.CartesianGlue_Plain.Evaluation.norm n Gamma A t = Some v).
Proof.
  constructor; intros Gamma t A H.
  destruct (Loquat.CartesianGlue_Plain.NbeCompleteness.nbe_norm Gamma t A H) as [v [n Hn]].
  exists v; split; [exists n, t; exact Hn |].
  exact (Loquat.CartesianGlue_Plain.Soundness.nbe_sound Gamma A t n v H Hn).
Qed.

End C2Plain.

(** * C3 *)

Module C3.
Import Loquat.CartesianCircle.Typing.

(** A typed term equals a normal form at its type's shape. *)
Definition normalizing :
  Normalizing (has_ty nil) (fun Gamma t v A => tm_eq nil Gamma t v A)
    (fun _ A v => Loquat.CartesianCircle.NormalForms.nf_tm (Loquat.CartesianCircle.Shapes.shape_of A) v).
Proof.
  constructor; intros Gamma t A H.
  exact (Loquat.CartesianCircle.Normalization.normalization Gamma t A H).
Qed.

End C3.

(** * C4 *)

Module C4.
Import Loquat.CartesianUniverses.Typing.

(** A typed term is related by [nf_of] to readback's output. *)
Definition normalizing :
  Normalizing (has_ty nil) (fun Gamma t v A => Loquat.CartesianUniverses.NfOf.nf_of Gamma A t v)
    (fun Gamma A v => exists n t, Loquat.CartesianUniverses.Evaluation.norm n Gamma A t = Some v).
Proof.
  constructor; intros Gamma t A H.
  destruct (Loquat.CartesianUniverses.Soundness.nf_of_norm Gamma t A H) as [v [[n Hn] Hv]].
  exists v; split; [exists n, t; exact Hn | exact Hv].
Qed.

End C4.

(** * C4-SNe *)

Module C4SNe.
Import Loquat.CartesianUniverses_SNe.Typing.

(** A typed term equals a normal form at its type. *)
Definition normalizing :
  Normalizing has_ty tm_eq (fun _ _ v => Loquat.CartesianUniverses_SNe.NormalForms.nf v).
Proof.
  constructor; intros Gamma t A H.
  exact (Loquat.CartesianUniverses_SNe.Normal.normalization Gamma t A H).
Qed.

End C4SNe.

(** * C5 *)

Module C5.
Import Loquat.CartesianTarget.Typing.

(** A typed term is related by [nf_of] to readback's output. *)
Definition normalizing :
  Normalizing (has_ty nil) (fun Gamma t v A => Loquat.CartesianTarget.NfOf.nf_of Gamma A t v)
    (fun Gamma A v => exists n t, Loquat.CartesianTarget.Evaluation.norm n Gamma A t = Some v).
Proof.
  constructor; intros Gamma t A H.
  destruct (Loquat.CartesianTarget.Soundness.nf_of_norm Gamma t A H) as [v [[n Hn] Hv]].
  exists v; split; [exists n, t; exact Hn | exact Hv].
Qed.

End C5.
