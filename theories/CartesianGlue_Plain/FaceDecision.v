(** Judgmental equality in C2-Plain under cofibration hypotheses, face
    by face: two terms typed under [φ] are equal exactly when, on each
    face of [φ] that C1a's unification solves, their instances at its
    unifier are equal under no hypotheses; the faces it does not solve
    are inconsistent. So the decision of equality under no hypotheses
    (Decision.v) gives one under [φ], for terms and for types. Part (a)
    of C2-Plain's Dec beyond the experiments.

    Source: Written here, following C2's FaceDecision.v and the case
    analysis on the faces of its Restriction.v (CartesianGlue), after
    Sterling and Angiuli, Normalization for Cubical Type Theory, LICS
    2021, arXiv 2101.11479v2, Remark 48 (p. 12), which eliminates
    assumptions of cofibrations by left inversion, and Huber, Canonicity
    for Cubical Type Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23): a
    judgment under [φ] follows from its instances at the irreducible
    faces of [φ], each substituted back along the face. Departures from
    C2: the deciders under [φ] are those of Decision.v rather than
    arguments, and ask no valid type of terms, since a typed term's type
    is valid (Presupposition.v).

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.Decision, CartesianGlue_Plain.GluingEnv,
    CartesianGlue_Plain.Restriction, CartesianGlue_Plain.CtxConv,
    CartesianGlue_Plain.Stability,
    CartesianGlue_Plain.Inversion, CartesianGlue_Plain.Presupposition,
    CartesianGlue_Plain.DimConv, CartesianInterval.Unify,
    CartesianInterval.Unifiers, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify Unifiers Decision Stability.
From Loquat.CartesianGlue_Plain Require Import Decision GluingEnv Restriction CtxConv Stability Inversion
  Presupposition DimConv.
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

Definition face_tm_dec phi Gamma A t u C :
  has_ty phi Gamma t A -> has_ty phi Gamma u A -> In C (choices (map nf phi)) ->
  {face_tm Gamma A t u C} + {~ face_tm Gamma A t u C}.
Proof.
  intros Ht Hu HC; pose proof (face_solve phi C HC) as Hf; unfold face_tm.
  destruct (solve dvar C) as [theta |]; [| now left].
  exact (tm_eq_dec _ _ _ _ (has_ty_inst _ _ _ (proj1 Hf) _ _ Ht)
    (has_ty_inst _ _ _ (proj1 Hf) _ _ Hu)).
Defined. (* computes: a decider, run by reduction *)

Definition face_ty_dec phi Gamma A B C :
  wf_ty phi Gamma A -> wf_ty phi Gamma B -> In C (choices (map nf phi)) ->
  {face_ty Gamma A B C} + {~ face_ty Gamma A B C}.
Proof.
  intros HA HB HC; pose proof (face_solve phi C HC) as Hf; unfold face_ty.
  destruct (solve dvar C) as [theta |]; [| now left].
  exact (ty_eq_dec _ _ _ (wf_ty_inst _ _ _ (proj1 Hf) _ HA) (wf_ty_inst _ _ _ (proj1 Hf) _ HB)).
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
  has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  tm_eq phi Gamma t u A <-> Forall (face_tm Gamma A t u) (choices (map nf phi)).
Proof.
  intros Ht Hu; rewrite Forall_forall; split.
  - intros H C HC; pose proof (face_solve phi C HC) as Hf; unfold face_tm.
    destruct (solve dvar C) as [theta |]; [| exact I].
    exact (tm_eq_inst _ _ _ (proj1 Hf) _ _ _ H).
  - intros H; apply (tm_eq_choices (map nf phi)); auto using entails_nf_all.
    intros C HC; specialize (H C HC); pose proof (face_solve phi C HC) as Hf; unfold face_tm in H.
    set (psi := map eqc C ++ phi) in *.
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht psi (cof_le_app phi C)) as Ht'.
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hu psi (cof_le_app phi C)) as Hu'.
    destruct (solve dvar C) as [theta |].
    + destruct Hf as [Hs Hth].
      apply (tm_eq_unifier psi theta) in H; [| exact Hth | exact (has_ty_wf_ctx _ _ _ _ Ht')].
      apply (E_trans _ _ _ (tm_dsubst theta t)); [now apply tm_eq_dsubst_conv |].
      apply (E_trans _ _ _ (tm_dsubst theta u)).
      * apply E_conv with (ty_dsubst theta A); [exact H |].
        apply TE_sym; apply ty_eq_dsubst_conv; [exact (has_ty_wf_ty _ _ _ _ Ht') | exact Hth].
      * apply E_sym; now apply tm_eq_dsubst_conv.
    + exact (E_trans _ _ _ _ _ _ (E_absurd _ _ _ _ Hf Ht') (E_sym _ _ _ _ _ (E_absurd _ _ _ _ Hf Hu'))).
Qed.

Definition tm_eq_dec_cof phi Gamma t u A :
  has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  {tm_eq phi Gamma t u A} + {~ tm_eq phi Gamma t u A}.
Proof.
  intros Ht Hu.
  destruct (Forall_in_dec _ _ (fun C HC => face_tm_dec _ _ _ _ _ C Ht Hu HC)) as [E | E];
    [left | right]; rewrite (tm_eq_on_faces _ _ _ _ _ Ht Hu); exact E.
Defined. (* computes: a decider, run by reduction *)

(** * Equality of types *)

Theorem ty_eq_on_faces phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  ty_eq phi Gamma A B <-> Forall (face_ty Gamma A B) (choices (map nf phi)).
Proof.
  intros HA HB; rewrite Forall_forall; split.
  - intros H C HC; pose proof (face_solve phi C HC) as Hf; unfold face_ty.
    destruct (solve dvar C) as [theta |]; [| exact I].
    exact (ty_eq_inst _ _ _ (proj1 Hf) _ _ H).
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

Definition ty_eq_dec_cof phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi Gamma B -> {ty_eq phi Gamma A B} + {~ ty_eq phi Gamma A B}.
Proof.
  intros HA HB.
  destruct (Forall_in_dec _ _ (fun C HC => face_ty_dec _ _ _ _ C HA HB HC)) as [E | E];
    [left | right]; rewrite (ty_eq_on_faces _ _ _ _ HA HB); exact E.
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** On [x = 0 ∨ x = 1], the system [true] where [x = 0] and [false]
    where [x = 1] equals the same system written in the other order: on
    each face both instances are the same endpoint. *)
Example split_swap :
  let a := ceq (dvar 0) d0 in let b := ceq (dvar 0) d1 in
  tm_eq [cor a b] [] (tsplit a ttrue b tfalse) (tsplit b tfalse a ttrue) TBool.
Proof.
  assert (Hs : forall psi a b, entails psi (cor a b) -> entails psi (cor b a) ->
    entails (b :: a :: psi) cbot -> entails (a :: b :: psi) cbot ->
    has_ty psi [] (tsplit a ttrue b tfalse) TBool /\ has_ty psi [] (tsplit b tfalse a ttrue) TBool).
  { intros psi a b Hab Hba Hb Ha; split; apply T_split; auto using W_bool, C_nil, T_true, T_false;
      apply (E_trans _ _ _ abort); [| apply E_sym | | apply E_sym]; apply E_absurd;
      auto using C_nil, T_true, T_false. }
  intros a b.
  assert (Hc : forall c c', entails [c; c'] cbot -> entails (c :: c' :: [cor a b]) cbot).
  { intros c c' H; apply (entails_weaken _ _ H); intros x [<- | [<- | []]]; cbn; auto. }
  destruct (Hs [cor a b] a b) as [Ht Hu]; [apply entails_head | | apply Hc, decide_sound; reflexivity
    | apply Hc, decide_sound; reflexivity |].
  { apply entails_complete; intros s Hs'; apply (Semantics.entails_sound _ _ (entails_head _ _)) in Hs';
      cbn in *; tauto. }
  apply (tm_eq_on_faces _ _ _ _ _ Ht Hu).
  rewrite Forall_forall; intros C HC; cbn in HC.
  destruct HC as [<- | [<- | []]]; unfold face_tm; cbn.
  - destruct (Hs [] (ceq d0 d0) (ceq d0 d1)) as [Ht0 Hu0]; try (apply decide_sound; reflexivity).
    apply (E_trans _ _ _ ttrue); [apply E_split_l | apply E_sym, E_split_r];
      auto; apply decide_sound; reflexivity.
  - destruct (Hs [] (ceq d1 d0) (ceq d1 d1)) as [Ht1 Hu1]; try (apply decide_sound; reflexivity).
    apply (E_trans _ _ _ tfalse); [apply E_split_r | apply E_sym, E_split_l];
      auto; apply decide_sound; reflexivity.
Qed.
