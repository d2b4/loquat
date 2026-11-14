(** Judgmental equality under cofibration hypotheses, face by face,
    generic over the types and the judgments: two terms typed under
    [φ] are equal exactly when, on each face of [φ] that C1a's
    unification solves, their instances at its unifier are equal under
    no hypotheses; the faces it does not solve are inconsistent. So a
    decision of equality under no hypotheses gives one under [φ], for
    terms and for types. A module type [FaceDecisionJudgments] extends
    `RestrictionRow.v`'s [RestrictionJudgments] with C1a's unification
    and the lemma on the faces it solves, the decision of [Forall] on a
    list, and the row's judgments at an instance and from the choices
    of faces; a functor [Make] over it defines the deciders, which stay
    [Defined], so that a rung that includes them runs them by
    reduction. A rung's `RowFaceDecision.v` gives the fields, and its
    `FaceDecision.v` includes [Make] at that row.

    Source: Written here, for the shared cubical library; the
    definitions and proofs are those of C2's and C3's [FaceDecision.v]
    (CartesianGlue, CartesianCircle), which follow C1c's
    [FaceDecision.v] (CartesianPiSigma), after Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Remark 48 (p. 12), and Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23). The rungs'
    example computed the faces of a concrete cofibration, which a
    functor over its fields cannot; its example here is an instance of
    [tm_eq_on_faces] at any hypotheses. The module type and functor
    follow the reuse pilot (`docs/experiments/cubical-reuse.md`,
    "Variant (b)").

    System: LibCubical. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical Require RestrictionRow.
Import ListNotations.

(** The fields of [RestrictionJudgments], with C1a's unification and
    the lemma on the faces it solves, the decision of [Forall] on a
    list, and the row's judgments at an instance and from the choices
    of faces. *)
Module Type FaceDecisionJudgments.
  Include Loquat.LibCubical.RestrictionRow.RestrictionJudgments.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline solve : (nat -> dim) -> list eqn -> option (nat -> dim).
  Parameter Inline face_solve : forall phi C,
    In C (choices (map nf phi)) ->
    match solve dvar C with
    | Some theta => sat theta phi /\ entails_unifier (map eqc C ++ phi) theta
    | None => entails (map eqc C ++ phi) cbot
    end.
  Parameter Inline Forall_in_dec : forall {X : Type} (P : X -> Prop) (l : list X),
    (forall x, In x l -> {P x} + {~ P x}) -> {Forall P l} + {~ Forall P l}.

  (** ** The row's lemmas *)
  Parameter Inline has_ty_wf_ctx : forall phi Gamma t A, has_ty phi Gamma t A -> wf_ctx phi Gamma.
  Parameter Inline E_refl : forall phi Gamma t A, has_ty phi Gamma t A -> tm_eq phi Gamma t t A.
  Parameter Inline wf_ty_inst : forall phi Gamma A rho,
    wf_ty phi Gamma A -> sat rho phi -> wf_ty [] (map (ty_dsubst rho) Gamma) (ty_dsubst rho A).
  Parameter Inline has_ty_inst : forall phi Gamma t A rho,
    has_ty phi Gamma t A -> sat rho phi ->
    has_ty [] (map (ty_dsubst rho) Gamma) (tm_dsubst rho t) (ty_dsubst rho A).
  Parameter Inline ty_eq_inst : forall phi Gamma A B rho,
    ty_eq phi Gamma A B -> sat rho phi ->
    ty_eq [] (map (ty_dsubst rho) Gamma) (ty_dsubst rho A) (ty_dsubst rho B).
  Parameter Inline tm_eq_inst : forall phi Gamma t u A rho,
    tm_eq phi Gamma t u A -> sat rho phi ->
    tm_eq [] (map (ty_dsubst rho) Gamma) (tm_dsubst rho t) (tm_dsubst rho u) (ty_dsubst rho A).
  Parameter Inline tm_eq_choices : forall Ds phi Gamma t u A,
    (forall D, In D Ds -> entails phi (disj D)) ->
    wf_ty phi Gamma A -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
    (forall C, In C (choices Ds) -> tm_eq (map eqc C ++ phi) Gamma t u A) ->
    tm_eq phi Gamma t u A.
  Parameter Inline ty_eq_choices : forall Ds phi Gamma A B,
    (forall D, In D Ds -> entails phi (disj D)) ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    (forall C, In C (choices Ds) -> ty_eq (map eqc C ++ phi) Gamma A B) ->
    ty_eq phi Gamma A B.
End FaceDecisionJudgments.

Module Make (Import R : FaceDecisionJudgments).

(** * Faces *)

(** [face_tm Γ A t u C]: on the face [C], if unification solves it,
    the instances of [t] and [u] at its unifier are equal. *)
Definition face_tm Gamma A t u (C : list eqn) : Prop :=
  match solve dvar C with
  | Some theta =>
      tm_eq [] (map (ty_dsubst theta) Gamma) (tm_dsubst theta t) (tm_dsubst theta u) (ty_dsubst theta A)
  | None => True
  end.

Definition face_ty Gamma A B (C : list eqn) : Prop :=
  match solve dvar C with
  | Some theta => ty_eq [] (map (ty_dsubst theta) Gamma) (ty_dsubst theta A) (ty_dsubst theta B)
  | None => True
  end.

(** Deciders of equality under no hypotheses, for typed terms and
    for valid types. *)
Definition tm_eq_decider : Type := forall Gamma t u A,
  has_ty [] Gamma t A -> has_ty [] Gamma u A -> {tm_eq [] Gamma t u A} + {~ tm_eq [] Gamma t u A}.

Definition ty_eq_decider : Type := forall Gamma A B,
  wf_ty [] Gamma A -> wf_ty [] Gamma B -> {ty_eq [] Gamma A B} + {~ ty_eq [] Gamma A B}.

Definition face_tm_dec (dec : tm_eq_decider) phi Gamma A t u C :
  has_ty phi Gamma t A -> has_ty phi Gamma u A -> In C (choices (map nf phi)) ->
  {face_tm Gamma A t u C} + {~ face_tm Gamma A t u C}.
Proof.
  intros Ht Hu HC; pose proof (face_solve phi C HC) as Hf; unfold face_tm.
  destruct (solve dvar C) as [theta |]; [| now left].
  exact (dec _ _ _ _ (has_ty_inst _ _ _ _ _ Ht (proj1 Hf))
    (has_ty_inst _ _ _ _ _ Hu (proj1 Hf))).
Defined. (* computes: a decider, run by reduction *)

Definition face_ty_dec (dec : ty_eq_decider) phi Gamma A B C :
  wf_ty phi Gamma A -> wf_ty phi Gamma B -> In C (choices (map nf phi)) ->
  {face_ty Gamma A B C} + {~ face_ty Gamma A B C}.
Proof.
  intros HA HB HC; pose proof (face_solve phi C HC) as Hf; unfold face_ty.
  destruct (solve dvar C) as [theta |]; [| now left].
  exact (dec _ _ _ (wf_ty_inst _ _ _ _ HA (proj1 Hf)) (wf_ty_inst _ _ _ _ HB (proj1 Hf))).
Defined. (* computes: a decider, run by reduction *)

(** * Equality of terms *)

Theorem tm_eq_on_faces phi Gamma t u A :
  wf_ty phi Gamma A -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  tm_eq phi Gamma t u A <-> Forall (face_tm Gamma A t u) (choices (map nf phi)).
Proof.
  intros HA Ht Hu; rewrite Forall_forall; split.
  - intros H C HC; pose proof (face_solve phi C HC) as Hf; unfold face_tm.
    destruct (solve dvar C) as [theta |]; [| exact I].
    exact (tm_eq_inst _ _ _ _ _ _ H (proj1 Hf)).
  - intros H; apply (tm_eq_choices (map nf phi)); auto using entails_nf_all.
    intros C HC; specialize (H C HC); pose proof (face_solve phi C HC) as Hf; unfold face_tm in H.
    set (psi := map eqc C ++ phi) in *.
    pose proof (wf_ty_cof_le _ _ _ HA psi (cof_le_app phi C)) as HA'.
    pose proof (has_ty_cof_le _ _ _ _ Ht psi (cof_le_app phi C)) as Ht'.
    pose proof (has_ty_cof_le _ _ _ _ Hu psi (cof_le_app phi C)) as Hu'.
    destruct (solve dvar C) as [theta |].
    + destruct Hf as [Hs Hth].
      apply (tm_eq_unifier psi theta) in H; [| exact Hth | exact (has_ty_wf_ctx _ _ _ _ Ht')].
      apply (E_trans _ _ _ (tm_dsubst theta t)); [now apply tm_eq_dsubst_conv |].
      apply (E_trans _ _ _ (tm_dsubst theta u)).
      * apply E_conv with (ty_dsubst theta A); [exact H |].
        apply TE_sym; now apply ty_eq_dsubst_conv.
      * apply E_sym; now apply tm_eq_dsubst_conv.
    + apply (E_trans _ _ _ abort); [| apply E_sym]; now apply E_absurd.
Qed.

Definition tm_eq_hyp_dec (dec : tm_eq_decider) phi Gamma t u A :
  wf_ty phi Gamma A -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  {tm_eq phi Gamma t u A} + {~ tm_eq phi Gamma t u A}.
Proof.
  intros HA Ht Hu.
  destruct (Forall_in_dec _ _ (fun C HC => face_tm_dec dec _ _ _ _ _ C Ht Hu HC))
    as [E | E];
    [left | right]; rewrite (tm_eq_on_faces _ _ _ _ _ HA Ht Hu); exact E.
Defined. (* computes: a decider, run by reduction *)

(** * Equality of types *)

Theorem ty_eq_on_faces phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  ty_eq phi Gamma A B <-> Forall (face_ty Gamma A B) (choices (map nf phi)).
Proof.
  intros HA HB; rewrite Forall_forall; split.
  - intros H C HC; pose proof (face_solve phi C HC) as Hf; unfold face_ty.
    destruct (solve dvar C) as [theta |]; [| exact I].
    exact (ty_eq_inst _ _ _ _ _ H (proj1 Hf)).
  - intros H; apply (ty_eq_choices (map nf phi)); auto using entails_nf_all.
    intros C HC; specialize (H C HC); pose proof (face_solve phi C HC) as Hf; unfold face_ty in H.
    set (psi := map eqc C ++ phi) in *.
    pose proof (wf_ty_cof_le _ _ _ HA psi (cof_le_app phi C)) as HA'.
    pose proof (wf_ty_cof_le _ _ _ HB psi (cof_le_app phi C)) as HB'.
    destruct (solve dvar C) as [theta |].
    + destruct Hf as [Hs Hth].
      apply (ty_eq_unifier psi theta) in H; [| exact Hth | exact (wf_ty_wf_ctx _ _ _ HA')].
      apply (TE_trans _ _ _ (ty_dsubst theta A)); [now apply ty_eq_dsubst_conv |].
      apply (TE_trans _ _ _ (ty_dsubst theta B)); [exact H |].
      apply TE_sym; now apply ty_eq_dsubst_conv.
    + now apply TE_absurd.
Qed.

Definition ty_eq_hyp_dec (dec : ty_eq_decider) phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi Gamma B -> {ty_eq phi Gamma A B} + {~ ty_eq phi Gamma A B}.
Proof.
  intros HA HB.
  destruct (Forall_in_dec _ _ (fun C HC => face_ty_dec dec _ _ _ _ C HA HB HC))
    as [E | E];
    [left | right]; rewrite (ty_eq_on_faces _ _ _ _ HA HB); exact E.
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** [true] equals itself on each face of any hypotheses, by
    [tm_eq_on_faces] from its equality under them. *)
Example true_on_faces phi :
  Forall (face_tm [] TBool ttrue ttrue) (choices (map nf phi)).
Proof.
  apply (tm_eq_on_faces phi [] ttrue ttrue TBool);
    [apply W_bool, C_nil | apply T_true, C_nil | apply T_true, C_nil |].
  apply E_refl, T_true, C_nil.
Qed.

End Make.
