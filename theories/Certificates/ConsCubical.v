(** Certificates of the Cons cells of map section 7: for each of C1b,
    C1b-SNe, C1c, C2, C2-Plain, C3, C4, C4-SNe and C5, a
    [NonDegenerate] record ([true] and [false] are closed booleans that
    are not equal), for C1b, C1b-SNe, C1c, C2-Plain and C4-SNe a
    [Canonical] one (a closed boolean equals [true] or [false]), and
    for C5 a [Consistent] one (no closed term has the empty type). Each record is over its system's typing and equality
    judgments in the empty context, with no cofibration assumed where
    the judgments take a list of them.

    Source: Written here (owner request of 2026-11-16, recorded in
    docs/process/decisions.md, items 2 and 3); each certificate
    restates its system's [Consistency.v] or [Canonicity.v].

    System: Certificates. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibCert Require Import Consistency.
From Loquat.CartesianPaths Require Typing Canonicity Consistency.
From Loquat.CartesianPaths_SNe Require Typing Canonicity.
From Loquat.CartesianPiSigma Require Typing Canonicity Consistency.
From Loquat.CartesianGlue Require Typing Consistency.
From Loquat.CartesianGlue_Plain Require Typing Consistency.
From Loquat.CartesianCircle Require Typing Consistency.
From Loquat.CartesianUniverses Require Typing Consistency.
From Loquat.CartesianUniverses_SNe Require Typing Canonicity.
From Loquat.CartesianTarget Require Typing Consistency ConsistencyEmpty.

(** * C1b *)

Module C1b.
Import Loquat.CartesianPaths.Typing.

(** [true] and [false] are closed booleans that are not equal. *)
Definition non_degenerate :
  NonDegenerate (has_ty nil nil) (tm_eq nil nil) :=
  {| nd_ty := TBool; nd_l := ttrue; nd_r := tfalse;
     nd_ty_l := T_true nil nil (C_nil nil); nd_ty_r := T_false nil nil (C_nil nil);
     nd_neq := Loquat.CartesianPaths.Consistency.consistency |}.

(** A closed boolean equals [true] or [false]. *)
Definition canonical :
  Canonical (has_ty nil nil) (tm_eq nil nil) TBool
    (fun c => c = ttrue \/ c = tfalse).
Proof.
  constructor; intros t H.
  destruct (Loquat.CartesianPaths.Canonicity.canonicity_disj t H); eauto.
Qed.

End C1b.

(** * C1b-SNe *)

Module C1bSNe.
Import Loquat.CartesianPaths_SNe.Typing.

(** [true] and [false] are closed booleans that are not equal. *)
Definition non_degenerate :
  NonDegenerate (has_ty nil) (tm_eq nil) :=
  {| nd_ty := TBool; nd_l := ttrue; nd_r := tfalse;
     nd_ty_l := T_true nil C_nil; nd_ty_r := T_false nil C_nil;
     nd_neq := Loquat.CartesianPaths_SNe.Canonicity.consistency |}.

(** A closed boolean equals [true] or [false]. *)
Definition canonical :
  Canonical (has_ty nil) (tm_eq nil) TBool
    (fun c => c = ttrue \/ c = tfalse).
Proof.
  constructor; intros t H.
  destruct (Loquat.CartesianPaths_SNe.Canonicity.canonicity t H) as [c [[Hc E] _]]; eauto.
Qed.

End C1bSNe.

(** * C1c *)

Module C1c.
Import Loquat.CartesianPiSigma.Typing.

(** [true] and [false] are closed booleans that are not equal. *)
Definition non_degenerate :
  NonDegenerate (has_ty nil nil) (tm_eq nil nil) :=
  {| nd_ty := TBool; nd_l := ttrue; nd_r := tfalse;
     nd_ty_l := T_true nil nil (C_nil nil); nd_ty_r := T_false nil nil (C_nil nil);
     nd_neq := Loquat.CartesianPiSigma.Consistency.consistency |}.

(** A closed boolean equals [true] or [false]. *)
Definition canonical :
  Canonical (has_ty nil nil) (tm_eq nil nil) TBool
    (fun c => c = ttrue \/ c = tfalse).
Proof.
  constructor; intros t H.
  destruct (Loquat.CartesianPiSigma.Canonicity.canonicity_disj t H); eauto.
Qed.

End C1c.

(** * C2 *)

Module C2.
Import Loquat.CartesianGlue.Typing.

(** [true] and [false] are closed booleans that are not equal. *)
Definition non_degenerate :
  NonDegenerate (has_ty nil nil) (tm_eq nil nil) :=
  {| nd_ty := TBool; nd_l := ttrue; nd_r := tfalse;
     nd_ty_l := T_true nil nil (C_nil nil); nd_ty_r := T_false nil nil (C_nil nil);
     nd_neq := Loquat.CartesianGlue.Consistency.consistency |}.

End C2.

(** * C2-Plain *)

Module C2Plain.
Import Loquat.CartesianGlue_Plain.Typing.

(** [true] and [false] are closed booleans that are not equal. *)
Definition non_degenerate :
  NonDegenerate (has_ty nil nil) (tm_eq nil nil) :=
  {| nd_ty := TBool; nd_l := ttrue; nd_r := tfalse;
     nd_ty_l := T_true nil nil (C_nil nil); nd_ty_r := T_false nil nil (C_nil nil);
     nd_neq := Loquat.CartesianGlue_Plain.Consistency.consistency |}.

(** A closed boolean equals [true] or [false]. *)
Definition canonical :
  Canonical (has_ty nil nil) (tm_eq nil nil) TBool
    (fun c => c = ttrue \/ c = tfalse).
Proof.
  constructor; intros t H.
  destruct (Loquat.CartesianGlue_Plain.Consistency.canonicity t H); eauto.
Qed.

End C2Plain.

(** * C3 *)

Module C3.
Import Loquat.CartesianCircle.Typing.

(** [true] and [false] are closed booleans that are not equal. *)
Definition non_degenerate :
  NonDegenerate (has_ty nil nil) (tm_eq nil nil) :=
  {| nd_ty := TBool; nd_l := ttrue; nd_r := tfalse;
     nd_ty_l := T_true nil nil (C_nil nil); nd_ty_r := T_false nil nil (C_nil nil);
     nd_neq := Loquat.CartesianCircle.Consistency.consistency |}.

End C3.

(** * C4 *)

Module C4.
Import Loquat.CartesianUniverses.Typing.

(** [true] and [false] are closed booleans that are not equal. *)
Definition non_degenerate :
  NonDegenerate (has_ty nil nil) (tm_eq nil nil) :=
  {| nd_ty := TBool; nd_l := ttrue; nd_r := tfalse;
     nd_ty_l := T_true nil nil (C_nil nil); nd_ty_r := T_false nil nil (C_nil nil);
     nd_neq := Loquat.CartesianUniverses.Consistency.consistency |}.

End C4.

(** * C4-SNe *)

Module C4SNe.
Import Loquat.CartesianUniverses_SNe.Typing.

(** [true] and [false] are closed booleans that are not equal. *)
Definition non_degenerate :
  NonDegenerate (has_ty nil) (tm_eq nil) :=
  {| nd_ty := TBool; nd_l := ttrue; nd_r := tfalse;
     nd_ty_l := T_true nil C_nil; nd_ty_r := T_false nil C_nil;
     nd_neq := Loquat.CartesianUniverses_SNe.Canonicity.consistency |}.

(** A closed boolean equals [true] or [false]. *)
Definition canonical :
  Canonical (has_ty nil) (tm_eq nil) TBool
    (fun c => c = ttrue \/ c = tfalse).
Proof.
  constructor; intros t H.
  destruct (Loquat.CartesianUniverses_SNe.Canonicity.canonicity t H) as [c [[Hc E] _]]; eauto.
Qed.

End C4SNe.

(** * C5 *)

Module C5.
Import Loquat.CartesianTarget.Typing.

(** [true] and [false] are closed booleans that are not equal. *)
Definition non_degenerate :
  NonDegenerate (has_ty nil nil) (tm_eq nil nil) :=
  {| nd_ty := TBool; nd_l := ttrue; nd_r := tfalse;
     nd_ty_l := T_true nil nil (C_nil nil); nd_ty_r := T_false nil nil (C_nil nil);
     nd_neq := Loquat.CartesianTarget.Consistency.consistency |}.

(** No closed term has the empty type. *)
Definition consistent : Consistent (has_ty nil nil) TEmpty :=
  {| consistent := Loquat.CartesianTarget.ConsistencyEmpty.consistency_empty |}.

End C5.
