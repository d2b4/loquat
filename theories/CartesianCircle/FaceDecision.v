(** Judgmental equality in C3 under cofibration hypotheses, face by
    face: two terms typed under [φ] are equal exactly when, on each
    face of [φ] that C1a's unification solves, their instances at its
    unifier are equal under no hypotheses; the faces it does not solve
    are inconsistent. So a decision of equality under no hypotheses
    gives one under [φ], for terms and for types. Parts (d5) and (d7b)
    of C3's Dec (docs/plans/c3-dec.md): the decision of type equality by
    inversion (TypeDecision.v) compares the partial types and
    equivalences of two Glue types on their cofibration by these laws.

    Source: Written here, following C2's FaceDecision.v
    (CartesianGlue), which follows C1c's FaceDecision.v
    (CartesianPiSigma), after Sterling and Angiuli, Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Remark 48 (p. 12), which eliminates assumptions of
    cofibrations by left inversion, and Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23), whose faces
    and unifiers Restriction.v builds. As in C2, the deciders under
    [φ] take one under no hypotheses as an argument, which Decision.v
    gives; and since that one is for plain terms (Plain.v), so are
    they, plainness being kept by the instances at faces.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.Typing, CartesianCircle.Restriction,
    CartesianCircle.CtxConv, CartesianCircle.DimConv,
    CartesianCircle.Presupposition, CartesianCircle.EquivTyping,
    CartesianCircle.CofStability, CartesianCircle.Plain,
    CartesianInterval.Unify, CartesianInterval.Unifiers,
    CartesianInterval.Decision, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify Unifiers Decision Stability.
From Loquat.CartesianCircle Require Import Typing Restriction CtxConv DimConv Presupposition
  EquivTyping CofStability Plain.
Import ListNotations.

(** * Faces *)

(** [face_tm Γ A t u C]: on the face [C], if unification solves it,
    the instances of [t] and [u] at its unifier are equal. *)
Definition face_tm Gamma A t u (C : list eqn) : Prop :=
  match solve dvar C with
  | Some theta =>
      tm_eq [] (dctx theta Gamma) (tm_dsubst theta t) (tm_dsubst theta u) (ty_dsubst theta A)
  | None => True
  end.

Definition face_ty Gamma A B (C : list eqn) : Prop :=
  match solve dvar C with
  | Some theta => ty_eq [] (dctx theta Gamma) (ty_dsubst theta A) (ty_dsubst theta B)
  | None => True
  end.

(** Deciders of equality under no hypotheses, for typed plain terms
    of plain types and for valid plain types, in plain contexts. *)
Definition tm_eq_decider : Type := forall Gamma t u A,
  plain_ctx Gamma -> plain_ty A -> plain_tm t -> plain_tm u ->
  has_ty [] Gamma t A -> has_ty [] Gamma u A -> {tm_eq [] Gamma t u A} + {~ tm_eq [] Gamma t u A}.

Definition ty_eq_decider : Type := forall Gamma A B,
  plain_ctx Gamma -> plain_ty A -> plain_ty B ->
  wf_ty [] Gamma A -> wf_ty [] Gamma B -> {ty_eq [] Gamma A B} + {~ ty_eq [] Gamma A B}.

Definition face_tm_dec (dec : tm_eq_decider) phi Gamma A t u C :
  plain_ctx Gamma -> plain_ty A -> plain_tm t -> plain_tm u ->
  has_ty phi Gamma t A -> has_ty phi Gamma u A -> In C (choices (map nf phi)) ->
  {face_tm Gamma A t u C} + {~ face_tm Gamma A t u C}.
Proof.
  intros PG PA Pt Pu Ht Hu HC; pose proof (face_solve phi C HC) as Hf; unfold face_tm.
  destruct (solve dvar C) as [theta |]; [| now left].
  exact (dec _ _ _ _ (plain_ctx_dsubst _ _ PG) (plain_ty_dsubst _ _ PA) (plain_tm_dsubst _ _ Pt)
    (plain_tm_dsubst _ _ Pu) (has_ty_inst _ _ _ _ _ Ht (proj1 Hf))
    (has_ty_inst _ _ _ _ _ Hu (proj1 Hf))).
Defined. (* computes: a decider, run by reduction *)

Definition face_ty_dec (dec : ty_eq_decider) phi Gamma A B C :
  plain_ctx Gamma -> plain_ty A -> plain_ty B ->
  wf_ty phi Gamma A -> wf_ty phi Gamma B -> In C (choices (map nf phi)) ->
  {face_ty Gamma A B C} + {~ face_ty Gamma A B C}.
Proof.
  intros PG PA PB HA HB HC; pose proof (face_solve phi C HC) as Hf; unfold face_ty.
  destruct (solve dvar C) as [theta |]; [| now left].
  exact (dec _ _ _ (plain_ctx_dsubst _ _ PG) (plain_ty_dsubst _ _ PA) (plain_ty_dsubst _ _ PB)
    (wf_ty_inst _ _ _ _ HA (proj1 Hf)) (wf_ty_inst _ _ _ _ HB (proj1 Hf))).
Defined. (* computes: a decider, run by reduction *)

(** A property decided on each element of a list is decided on all. *)
Definition Forall_in_dec {X} (P : X -> Prop) (l : list X) :
  (forall x, In x l -> {P x} + {~ P x}) -> {Forall P l} + {~ Forall P l}.
Proof.
  induction l as [| x l IH]; intros d; [left; constructor |].
  destruct (d x (or_introl eq_refl)) as [Hx | Hx]; [| right; intros H; inversion H; contradiction].
  destruct (IH (fun y Hy => d y (or_intror Hy))) as [Hl | Hl]; [left; now constructor |].
  right; intros H; inversion H; contradiction.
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
    pose proof (proj1 (proj2 judg_cof_le) _ _ _ HA psi (cof_le_app phi C)) as HA'.
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht psi (cof_le_app phi C)) as Ht'.
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hu psi (cof_le_app phi C)) as Hu'.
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
  plain_ctx Gamma -> plain_ty A -> plain_tm t -> plain_tm u ->
  wf_ty phi Gamma A -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  {tm_eq phi Gamma t u A} + {~ tm_eq phi Gamma t u A}.
Proof.
  intros PG PA Pt Pu HA Ht Hu.
  destruct (Forall_in_dec _ _ (fun C HC => face_tm_dec dec _ _ _ _ _ C PG PA Pt Pu Ht Hu HC))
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
    pose proof (proj1 (proj2 judg_cof_le) _ _ _ HA psi (cof_le_app phi C)) as HA'.
    pose proof (proj1 (proj2 judg_cof_le) _ _ _ HB psi (cof_le_app phi C)) as HB'.
    destruct (solve dvar C) as [theta |].
    + destruct Hf as [Hs Hth].
      apply (ty_eq_unifier psi theta) in H; [| exact Hth | exact (wf_ty_wf_ctx _ _ _ HA')].
      apply (TE_trans _ _ _ (ty_dsubst theta A)); [now apply ty_eq_dsubst_conv |].
      apply (TE_trans _ _ _ (ty_dsubst theta B)); [exact H |].
      apply TE_sym; now apply ty_eq_dsubst_conv.
    + now apply TE_absurd.
Qed.

Definition ty_eq_hyp_dec (dec : ty_eq_decider) phi Gamma A B :
  plain_ctx Gamma -> plain_ty A -> plain_ty B ->
  wf_ty phi Gamma A -> wf_ty phi Gamma B -> {ty_eq phi Gamma A B} + {~ ty_eq phi Gamma A B}.
Proof.
  intros PG PA PB HA HB.
  destruct (Forall_in_dec _ _ (fun C HC => face_ty_dec dec _ _ _ _ C PG PA PB HA HB HC))
    as [E | E];
    [left | right]; rewrite (ty_eq_on_faces _ _ _ _ HA HB); exact E.
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** On the boundary [x = 0 ∨ x = 1], a variable [p : Path bool true
    true] at [x] is [true], as on each of the two faces, where it is an
    endpoint. *)
Example papp_var_boundary :
  tm_eq [cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)] [TPath TBool ttrue ttrue]
    (papp (var 0) (dvar 0)) ttrue TBool.
Proof.
  assert (HP : forall phi, wf_ty phi [] (TPath TBool ttrue ttrue)).
  { intros phi; apply W_path; [apply W_bool, C_nil | apply T_true, C_nil | apply T_true, C_nil]. }
  assert (HG : forall phi, wf_ctx phi [TPath TBool ttrue ttrue])
    by (intros phi; exact (C_cons _ _ _ (C_nil _) (HP phi))).
  assert (Hv : forall phi, has_ty phi [TPath TBool ttrue ttrue] (var 0) (TPath TBool ttrue ttrue))
    by (intros phi; exact (T_var _ _ _ _ (HG phi) (in_here [] _))).
  apply tm_eq_on_faces; [apply W_bool, HG | exact (T_papp _ _ TBool ttrue ttrue _ _ (Hv _))
    | apply T_true, HG |].
  rewrite Forall_forall; intros C HC; cbn in HC.
  repeat (destruct HC as [<- | HC]; [unfold face_tm; cbn |]); [.. | destruct HC].
  - exact (E_papp0 _ _ TBool ttrue ttrue _ (Hv _)).
  - exact (E_papp1 _ _ TBool ttrue ttrue _ (Hv _)).
Qed.
