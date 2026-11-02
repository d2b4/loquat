(** Equality under a system's cofibration from the instances at its
    faces, for C2: two terms typed under cofibration hypotheses that
    entail the disjunction of a system's faces, and judgmentally equal
    at the instance of each face by its unifier, are judgmentally
    equal. Each face's unifier is entailed by the face, so the
    instance is equal to the term there ([tm_eq_unifier],
    [tm_eq_dsubst_conv]), and the faces' equalities join by
    [tm_eq_or]; types likewise join by [TE_split] ([ty_eq_faces]).
    Uniqueness of normal forms (NfOfUnique.v) relates the
    systems of a [glue]'s part and of a composition's tube so. Part
    (d6b4) of C2's Dec (docs/plans/c2-dec.md); [ty_eq_faces], which
    relates the parts [T] of two normal Glue types, part (l3) of
    docs/plans/c2-plainness.md.

    Source: Written here, after C2's FaceDecision.v, which decides
    equality under cofibration hypotheses from the instances at all
    their faces; here the faces are a system's.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.Representatives,
    CartesianGlue.Presupposition, CartesianInterval.Faces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianGlue Require Export Representatives.
From Loquat.CartesianGlue Require Import Presupposition.
Import ListNotations.

(** * Equality from the instances at the faces *)

(** Two terms equal at the instance of each face of a system are equal
    under its cofibration. *)
Lemma tm_eq_faces k th es : forall phi Gamma t t' T,
  sys_ok k th -> (forall e, In e es -> proper e = true) ->
  (forall e es, k (disj (e :: es)) = cor (k (eqc e)) (k (disj es))) -> k cbot = cbot ->
  (forall e, In e es ->
     tm_eq [] (dctx (th e) Gamma) (tm_dsubst (th e) t) (tm_dsubst (th e) t') (ty_dsubst (th e) T)) ->
  entails phi (k (disj es)) -> has_ty phi Gamma t T -> has_ty phi Gamma t' T ->
  tm_eq phi Gamma t t' T.
Proof.
  induction es as [| e es IH]; intros phi Gamma t t' T Hok Hp Hk Hk0 Hi Hc Ht Ht'.
  - cbn [disj] in Hc; rewrite Hk0 in Hc.
    exact (E_trans _ _ _ _ _ _ (E_absurd _ _ _ _ Hc Ht) (E_sym _ _ _ _ _ (E_absurd _ _ _ _ Hc Ht'))).
  - rewrite Hk in Hc.
    apply (tm_eq_or _ _ _ _ _ _ _ Hc (has_ty_wf_ty _ _ _ _ Ht) Ht Ht').
    2: { apply IH; auto.
         - intros e' He'; apply Hp; now right.
         - intros e' He'; apply Hi; now right.
         - apply entails_head.
         - now apply has_ty_cof_weaken.
         - now apply has_ty_cof_weaken. }
    set (psi := k (eqc e) :: phi).
    destruct (proj1 Hok e (Hp e (or_introl eq_refl))) as [Hu _].
    assert (Hun : Unify.entails_unifier psi (th e)).
    { intros n; apply (entails_weaken _ _ (Hu n)); intros x [<- | []]; now left. }
    assert (Hpt : has_ty psi Gamma t T) by now apply has_ty_cof_weaken.
    assert (Hpt' : has_ty psi Gamma t' T) by now apply has_ty_cof_weaken.
    pose proof (has_ty_wf_ctx _ _ _ _ Hpt) as HG.
    pose proof (tm_eq_unifier _ _ _ _ _ _ Hun HG (Hi e (or_introl eq_refl))) as E.
    pose proof (ty_eq_dsubst_conv _ _ _ _ (has_ty_wf_ty _ _ _ _ Hpt) Hun) as ET.
    apply (E_trans _ _ _ (tm_dsubst (th e) t)); [exact (tm_eq_dsubst_conv _ _ _ _ _ Hpt Hun) |].
    apply (E_trans _ _ _ (tm_dsubst (th e) t'));
      [exact (E_conv _ _ _ _ _ _ E (TE_sym _ _ _ _ ET)) |].
    exact (E_sym _ _ _ _ _ (tm_eq_dsubst_conv _ _ _ _ _ Hpt' Hun)).
Qed.

(** Two types equal at the instance of each face of a Glue type's
    system are equal under its cofibration. *)
Lemma ty_eq_faces es : forall phi Gamma A A',
  (forall e, In e es -> proper e = true) ->
  (forall e, In e es ->
     ty_eq [] (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) A) (ty_dsubst (face_mgu e) A')) ->
  entails phi (disj es) -> wf_ty phi Gamma A -> wf_ty phi Gamma A' ->
  ty_eq phi Gamma A A'.
Proof.
  induction es as [| e es IH]; intros phi Gamma A A' Hp Hi Hc HA HA'; cbn [disj] in Hc.
  - exact (TE_absurd _ _ _ _ Hc HA HA').
  - apply (TE_split _ _ _ _ _ _ Hc HA HA').
    2: { apply IH; auto.
         - intros e' He'; apply Hp; now right.
         - intros e' He'; apply Hi; now right.
         - apply entails_head.
         - now apply wf_ty_cof_cons.
         - now apply wf_ty_cof_cons. }
    set (psi := eqc e :: phi).
    destruct (proj1 sys_ok_glue e (Hp e (or_introl eq_refl))) as [Hu _].
    assert (Hun : Unify.entails_unifier psi (face_mgu e)).
    { intros n; apply (entails_weaken _ _ (Hu n)); intros x [<- | []]; now left. }
    assert (HpA : wf_ty psi Gamma A) by now apply wf_ty_cof_cons.
    assert (HpA' : wf_ty psi Gamma A') by now apply wf_ty_cof_cons.
    pose proof (wf_ty_wf_ctx _ _ _ HpA) as HG.
    pose proof (ty_eq_unifier _ _ _ _ _ Hun HG (Hi e (or_introl eq_refl))) as E.
    apply (TE_trans _ _ _ (ty_dsubst (face_mgu e) A)); [exact (ty_eq_dsubst_conv _ _ _ _ HpA Hun) |].
    apply (TE_trans _ _ _ (ty_dsubst (face_mgu e) A')); [exact E |].
    exact (TE_sym _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ HpA' Hun)).
Qed.

(** * Examples *)

(** Under the absurd cofibration, the empty system relates any two
    terms of a type. *)
Example tm_eq_faces_nil : tm_eq [cbot] [] ttrue tfalse TBool.
Proof.
  apply (tm_eq_faces (fun c => c) face_mgu []); try easy.
  - exact sys_ok_glue.
  - apply entails_head.
  - apply T_true, C_nil.
  - apply T_false, C_nil.
Qed.
