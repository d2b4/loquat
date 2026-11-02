(** Equality under a system's cofibration from the instances at its
    faces, for C2-Plain: two terms, or two types, judged under
    cofibration hypotheses that entail the disjunction of a system's
    faces, and judgmentally equal at the instance of each face by its
    most general unifier, are judgmentally equal. Each face's unifier
    is entailed by the face, so the instance equals the term there
    (DimConv.v) and the instance's equality holds under the face
    (CtxConv.v); the faces' equalities join by [tm_eq_or] and
    [TE_split]. Uniqueness of (a′)'s normal forms relates a normal
    form's systems so: the entries of a [glue]'s part, and a normal
    Glue type's partial type and open terms. Part (r1) of the
    experiment "Uniqueness of (a′)'s normal forms on C2-Plain"
    (docs/experiments/plainness-uniqueness.md).

    Source: Written here, following C2's SysFaces.v and CofStability.v
    (CartesianGlue) for the fragment's systems, at the faces' most
    general unifiers. Departure from C2: the same for types, which (a′)
    keeps as systems in a normal Glue type.

    System: CartesianGlue_Plain. Layer: syntactic metatheory.
    Dependencies: CartesianGlue_Plain.CtxConv,
    CartesianGlue_Plain.Stability, CartesianGlue_Plain.Inversion,
    CartesianGlue_Plain.Presupposition, CartesianInterval.FaceSystems,
    CartesianInterval.Faces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces FaceSystems.
From Loquat.CartesianGlue_Plain Require Export CtxConv.
From Loquat.CartesianGlue_Plain Require Import Stability Inversion Presupposition.
Import ListNotations.

(** * Disjunctions *)

Lemma wf_ty_cof_weaken phi a Gamma A : wf_ty phi Gamma A -> wf_ty (a :: phi) Gamma A.
Proof. intros H; apply (proj1 (proj2 judg_cof_le) _ _ _ H), cof_le_tl. Qed.

(** Two terms equal on each side of a disjunction are equal. *)
Lemma tm_eq_or phi Gamma a b t u A :
  entails phi (cor a b) -> wf_ty phi Gamma A ->
  has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  tm_eq (a :: phi) Gamma t u A -> tm_eq (b :: phi) Gamma t u A ->
  tm_eq phi Gamma t u A.
Proof.
  intros Hab HA Ht Hu Ha Hb.
  apply (E_trans _ _ _ (tsplit a t b t)); [now apply E_split_eta |].
  apply (E_trans _ _ _ (tsplit a u b u)); [| apply E_sym; now apply E_split_eta].
  apply E_split; auto using E_hyp, in_eq.
  apply T_split; auto using has_ty_cof_weaken.
  apply Typing.E_refl; auto using has_ty_cof_weaken.
Qed.

(** * Equality from the instances at the faces *)

Section Faces.

Variables (e : eqn) (phi : list cof).
Hypothesis (He : proper e = true).

Let psi := eqc e :: phi.

Lemma face_entails_unifier : entails_unifier psi (face_mgu e).
Proof.
  intros n; apply (entails_weaken _ _ (face_mgu_unifier e He n)).
  intros x [<- | []]; now left.
Qed.

Lemma tm_eq_face Gamma t t' T :
  tm_eq [] (dctx (face_mgu e) Gamma) (tm_dsubst (face_mgu e) t) (tm_dsubst (face_mgu e) t')
    (ty_dsubst (face_mgu e) T) ->
  has_ty psi Gamma t T -> has_ty psi Gamma t' T -> tm_eq psi Gamma t t' T.
Proof.
  intros Hi Ht Ht'; pose proof (has_ty_wf_ctx _ _ _ _ Ht) as HG.
  pose proof (tm_eq_unifier _ _ _ _ _ _ face_entails_unifier HG Hi) as E.
  pose proof (ty_eq_dsubst_conv _ _ _ _ (has_ty_wf_ty _ _ _ _ Ht) face_entails_unifier) as ET.
  apply (E_trans _ _ _ (tm_dsubst (face_mgu e) t)); [exact (tm_eq_dsubst_conv _ _ _ _ _ Ht face_entails_unifier) |].
  apply (E_trans _ _ _ (tm_dsubst (face_mgu e) t'));
    [exact (E_conv _ _ _ _ _ _ E (TE_sym _ _ _ _ ET)) |].
  exact (E_sym _ _ _ _ _ (tm_eq_dsubst_conv _ _ _ _ _ Ht' face_entails_unifier)).
Qed.

Lemma ty_eq_face Gamma A A' :
  ty_eq [] (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) A) (ty_dsubst (face_mgu e) A') ->
  wf_ty psi Gamma A -> wf_ty psi Gamma A' -> ty_eq psi Gamma A A'.
Proof.
  intros Hi HA HA'; pose proof (wf_ty_wf_ctx _ _ _ HA) as HG.
  pose proof (ty_eq_unifier _ _ _ _ _ face_entails_unifier HG Hi) as E.
  apply (TE_trans _ _ _ (ty_dsubst (face_mgu e) A)); [exact (ty_eq_dsubst_conv _ _ _ _ HA face_entails_unifier) |].
  apply (TE_trans _ _ _ (ty_dsubst (face_mgu e) A')); [exact E |].
  exact (TE_sym _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ HA' face_entails_unifier)).
Qed.

End Faces.

(** Two terms equal at the instance of each face of a system are equal
    under its cofibration. *)
Theorem tm_eq_faces es : forall phi Gamma t t' T,
  (forall e, In e es -> proper e = true) ->
  (forall e, In e es ->
     tm_eq [] (dctx (face_mgu e) Gamma) (tm_dsubst (face_mgu e) t) (tm_dsubst (face_mgu e) t')
       (ty_dsubst (face_mgu e) T)) ->
  entails phi (disj es) -> has_ty phi Gamma t T -> has_ty phi Gamma t' T ->
  tm_eq phi Gamma t t' T.
Proof.
  induction es as [| e es IH]; intros phi Gamma t t' T Hp Hi Hc Ht Ht'; cbn [disj] in Hc.
  - exact (E_trans _ _ _ _ _ _ (E_absurd _ _ _ _ Hc Ht) (E_sym _ _ _ _ _ (E_absurd _ _ _ _ Hc Ht'))).
  - apply (tm_eq_or _ _ _ _ _ _ _ Hc (has_ty_wf_ty _ _ _ _ Ht) Ht Ht').
    + apply tm_eq_face; [apply Hp; now left | apply Hi; now left | now apply has_ty_cof_weaken
        | now apply has_ty_cof_weaken].
    + apply IH; auto.
      * intros e' He'; apply Hp; now right.
      * intros e' He'; apply Hi; now right.
      * apply entails_head.
      * now apply has_ty_cof_weaken.
      * now apply has_ty_cof_weaken.
Qed.

(** Two types equal at the instance of each face of a system are equal
    under its cofibration. *)
Theorem ty_eq_faces es : forall phi Gamma A A',
  (forall e, In e es -> proper e = true) ->
  (forall e, In e es ->
     ty_eq [] (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) A) (ty_dsubst (face_mgu e) A')) ->
  entails phi (disj es) -> wf_ty phi Gamma A -> wf_ty phi Gamma A' ->
  ty_eq phi Gamma A A'.
Proof.
  induction es as [| e es IH]; intros phi Gamma A A' Hp Hi Hc HA HA'; cbn [disj] in Hc.
  - exact (TE_absurd _ _ _ _ Hc HA HA').
  - apply (TE_split _ _ _ _ _ _ Hc HA HA').
    + apply ty_eq_face; [apply Hp; now left | apply Hi; now left | now apply wf_ty_cof_weaken
        | now apply wf_ty_cof_weaken].
    + apply IH; auto.
      * intros e' He'; apply Hp; now right.
      * intros e' He'; apply Hi; now right.
      * apply entails_head.
      * now apply wf_ty_cof_weaken.
      * now apply wf_ty_cof_weaken.
Qed.

(** * Examples *)

(** Under the absurd cofibration, the empty system relates any two
    terms of a type. *)
Example tm_eq_faces_nil : tm_eq [cbot] [] ttrue tfalse TBool.
Proof.
  apply (tm_eq_faces []); try easy.
  - apply entails_head.
  - apply T_true, C_nil.
  - apply T_false, C_nil.
Qed.
