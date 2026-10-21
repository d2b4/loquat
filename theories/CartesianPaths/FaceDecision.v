(** Decision of judgmental equality in C1b under cofibration
    hypotheses, face by face: two terms typed under [φ] are equal
    exactly when, on each face of [φ] that C1a's unification solves,
    their instances at its unifier have the same normal form
    (Decision.v), and the faces it does not solve are inconsistent.
    So equality of terms, and of types, under [φ] is decidable, and
    tested by the booleans [conv_tm] and [conv_ty].

    Source: Written here, following Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Remark 48 (p. 12), which eliminates assumptions of
    cofibrations by left inversion, and Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23), whose faces
    and unifiers Restriction.v and NormalTrees.v build.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.Decision, CartesianPaths.NormalTrees,
    CartesianPaths.Fundamental, CartesianPaths.Examples,
    CartesianInterval.Unify,
    CartesianInterval.Decision, CartesianInterval.NormalEquiv,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify NormalEquiv Decision.
From Loquat.CartesianPaths Require Export Decision.
From Loquat.CartesianPaths Require Import NormalTrees Fundamental Examples.
Import ListNotations.

(** * Faces *)

(** [face_tm Γ A t u C]: on the face [C], if unification solves it,
    the instances of [t] and [u] at its unifier have one normal form. *)
Definition face_tm Gamma A t u (C : list eqn) : Prop :=
  match solve dvar C with
  | Some theta =>
      norm (dctx theta Gamma) (ty_dsubst theta A) (tm_dsubst theta t) =
      norm (dctx theta Gamma) (ty_dsubst theta A) (tm_dsubst theta u)
  | None => True
  end.

Definition face_ty Gamma A B (C : list eqn) : Prop :=
  match solve dvar C with
  | Some theta =>
      normty (dctx theta Gamma) (ty_dsubst theta A) = normty (dctx theta Gamma) (ty_dsubst theta B)
  | None => True
  end.

Definition face_tm_dec Gamma A t u C : {face_tm Gamma A t u C} + {~ face_tm Gamma A t u C}.
Proof.
  unfold face_tm; destruct (solve dvar C) as [theta |]; [apply tm_dec | now left].
Defined. (* computes: a decider, run by reduction *)

Definition face_ty_dec Gamma A B C : {face_ty Gamma A B C} + {~ face_ty Gamma A B C}.
Proof.
  unfold face_ty; destruct (solve dvar C) as [theta |]; [apply ty_dec | now left].
Defined. (* computes: a decider, run by reduction *)

(** The normal form of each cofibration of [φ] holds under [φ]. *)
Lemma entails_nf_all phi : forall D, In D (map nf phi) -> entails phi (disj D).
Proof.
  intros D HD; apply in_map_iff in HD as (c & <- & Hc).
  apply (proj1 (nf_equiv c phi)), E_hyp, Hc.
Qed.

(** * Equality of terms *)

Theorem tm_eq_on_faces phi Gamma t u A :
  wf_ty phi Gamma A -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  tm_eq phi Gamma t u A <-> Forall (face_tm Gamma A t u) (choices (map nf phi)).
Proof.
  intros HA Ht Hu; rewrite Forall_forall; split.
  - intros H C HC; pose proof (face_solve phi C HC) as Hf; unfold face_tm.
    destruct (solve dvar C) as [theta |]; [| exact I].
    exact (nbe_complete _ _ _ _ (tm_eq_inst _ _ _ _ _ _ H (proj1 Hf))).
  - intros H; apply (tm_eq_choices (map nf phi)); auto using entails_nf_all.
    intros C HC; specialize (H C HC); pose proof (face_solve phi C HC) as Hf; unfold face_tm in H.
    set (psi := map eqc C ++ phi) in *.
    pose proof (proj1 (proj2 judg_cof_le) _ _ _ HA psi (cof_le_app phi C)) as HA'.
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht psi (cof_le_app phi C)) as Ht'.
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hu psi (cof_le_app phi C)) as Hu'.
    destruct (solve dvar C) as [theta |].
    + destruct Hf as [Hs Hth].
      apply tm_eq_norm in H; [| exact (has_ty_inst _ _ _ _ _ Ht Hs)
        | exact (has_ty_inst _ _ _ _ _ Hu Hs)].
      apply (tm_eq_unifier psi theta) in H; [| exact Hth | exact (has_ty_wf_ctx _ _ _ _ Ht')].
      apply (E_trans _ _ _ (tm_dsubst theta t)); [now apply tm_eq_dsubst_conv |].
      apply (E_trans _ _ _ (tm_dsubst theta u)).
      * apply E_conv with (ty_dsubst theta A); [exact H |].
        apply TE_sym; now apply ty_eq_dsubst_conv.
      * apply E_sym; now apply tm_eq_dsubst_conv.
    + apply (E_trans _ _ _ abort); [| apply E_sym]; now apply E_absurd.
Qed.

Theorem tm_eq_hyp_dec phi Gamma t u A :
  wf_ty phi Gamma A -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  {tm_eq phi Gamma t u A} + {~ tm_eq phi Gamma t u A}.
Proof.
  intros HA Ht Hu; destruct (Forall_dec _ (face_tm_dec Gamma A t u) (choices (map nf phi)))
    as [E | E]; [left | right]; rewrite (tm_eq_on_faces _ _ _ _ _ HA Ht Hu); exact E.
Defined. (* computes: a decider, run by reduction *)

(** * Equality of types *)

Theorem ty_eq_on_faces phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  ty_eq phi Gamma A B <-> Forall (face_ty Gamma A B) (choices (map nf phi)).
Proof.
  intros HA HB; rewrite Forall_forall; split.
  - intros H C HC; pose proof (face_solve phi C HC) as Hf; unfold face_ty.
    destruct (solve dvar C) as [theta |]; [| exact I].
    exact (nbe_complete_ty _ _ _ (ty_eq_inst _ _ _ _ _ H (proj1 Hf))).
  - intros H; apply (ty_eq_choices (map nf phi)); auto using entails_nf_all.
    intros C HC; specialize (H C HC); pose proof (face_solve phi C HC) as Hf; unfold face_ty in H.
    set (psi := map eqc C ++ phi) in *.
    pose proof (proj1 (proj2 judg_cof_le) _ _ _ HA psi (cof_le_app phi C)) as HA'.
    pose proof (proj1 (proj2 judg_cof_le) _ _ _ HB psi (cof_le_app phi C)) as HB'.
    destruct (solve dvar C) as [theta |].
    + destruct Hf as [Hs Hth].
      apply ty_eq_normty in H; [| exact (wf_ty_inst _ _ _ _ HA Hs)
        | exact (wf_ty_inst _ _ _ _ HB Hs)].
      apply (ty_eq_unifier psi theta) in H;
        [| exact Hth | exact (proj1 (proj2 Normalization.judg_wf_ctx) _ _ _ HA')].
      apply (TE_trans _ _ _ (ty_dsubst theta A)); [now apply ty_eq_dsubst_conv |].
      apply (TE_trans _ _ _ (ty_dsubst theta B)); [exact H |].
      apply TE_sym; now apply ty_eq_dsubst_conv.
    + now apply TE_absurd.
Qed.

Theorem ty_eq_hyp_dec phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi Gamma B -> {ty_eq phi Gamma A B} + {~ ty_eq phi Gamma A B}.
Proof.
  intros HA HB; destruct (Forall_dec _ (face_ty_dec Gamma A B) (choices (map nf phi)))
    as [E | E]; [left | right]; rewrite (ty_eq_on_faces _ _ _ _ HA HB); exact E.
Defined. (* computes: a decider, run by reduction *)

(** * Boolean tests *)

Definition conv_ty phi Gamma A B : bool :=
  forallb (fun C => if face_ty_dec Gamma A B C then true else false) (choices (map nf phi)).

Definition conv_tm phi Gamma A t u : bool :=
  forallb (fun C => if face_tm_dec Gamma A t u C then true else false) (choices (map nf phi)).

Lemma forallb_dec_Forall {X} (P : X -> Prop) (d : forall x, {P x} + {~ P x}) l :
  forallb (fun x => if d x then true else false) l = true <-> Forall P l.
Proof.
  rewrite forallb_forall, Forall_forall; split; intros H x Hx; specialize (H x Hx).
  - destruct (d x); [assumption | discriminate].
  - destruct (d x); [reflexivity | contradiction].
Qed.

Theorem conv_ty_spec phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi Gamma B -> conv_ty phi Gamma A B = true <-> ty_eq phi Gamma A B.
Proof.
  intros HA HB; rewrite (ty_eq_on_faces _ _ _ _ HA HB); apply forallb_dec_Forall.
Qed.

Theorem conv_tm_spec phi Gamma A t u :
  wf_ty phi Gamma A -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  conv_tm phi Gamma A t u = true <-> tm_eq phi Gamma t u A.
Proof.
  intros HA Ht Hu; rewrite (tm_eq_on_faces _ _ _ _ _ HA Ht Hu); apply forallb_dec_Forall.
Qed.

(** * Examples *)

(** On the boundary [x = 0 ∨ x = 1], a variable [p : Path bool true
    true] at [x] is [true], as on each of the two faces; under no
    hypotheses it is not (Decision.v's [papp_var_not_true]). *)
Example papp_var_boundary : tm_eq [boundary] ctx_p (papp (var 0) (dvar 0)) ttrue TBool.
Proof.
  assert (HG : wf_ctx [boundary] ctx_p).
  { apply C_cons; [apply C_nil | apply W_path; [apply ty_bool_closed | apply true_closed
      | apply true_closed]]. }
  apply tm_eq_on_faces; [apply W_bool, HG | | apply T_true, HG |].
  - apply (T_papp _ _ TBool ttrue ttrue), T_var; [exact HG | constructor].
  - repeat constructor.
Qed.
