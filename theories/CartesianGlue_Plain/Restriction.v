(** Equalities of terms, and of types, of C2-Plain under cofibration
    hypotheses [φ] from those on each face of [φ]: the faces are the
    choices of one equation from the normal form of each cofibration of
    [φ] (C1a's Decision.v), and the cases are joined by systems, through
    [tm_eq_or] (SysFaces.v), and for types by [TE_split]. Part (a) of
    C2-Plain's Dec beyond the experiments; FaceDecision.v uses it.

    Source: Written here, following the case analysis on the faces of
    C2's Restriction.v (CartesianGlue), and through it Huber, Canonicity
    for Cubical Type Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23).
    Departure from C2: no valid type is asked of terms, since a typed
    term's type is valid (Presupposition.v).

    System: CartesianGlue_Plain. Layer: syntactic metatheory.
    Dependencies: CartesianGlue_Plain.SysFaces, CartesianGlue_Plain.Stability,
    CartesianGlue_Plain.Presupposition, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianGlue_Plain Require Import SysFaces Stability Presupposition.
Import ListNotations.

(** * Case analysis on a cofibration *)

Lemma tm_eq_cof_le phi psi Gamma t u A :
  tm_eq phi Gamma t u A -> cof_le psi phi -> tm_eq psi Gamma t u A.
Proof. intros H; apply (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ H). Qed.

Lemma ty_eq_cof_le phi psi Gamma A B :
  ty_eq phi Gamma A B -> cof_le psi phi -> ty_eq psi Gamma A B.
Proof. intros H; apply (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ H). Qed.

(** Two terms equal on each equation of a disjunction are equal. *)
Lemma tm_eq_disj es :
  forall phi Gamma t u A, entails phi (disj es) ->
  has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  (forall e, In e es -> tm_eq (eqc e :: phi) Gamma t u A) ->
  tm_eq phi Gamma t u A.
Proof.
  induction es as [| e es IH]; intros phi Gamma t u A Hes Ht Hu He; simpl in Hes.
  - exact (E_trans _ _ _ _ _ _ (E_absurd _ _ _ _ Hes Ht) (E_sym _ _ _ _ _ (E_absurd _ _ _ _ Hes Hu))).
  - apply (tm_eq_or _ _ _ _ _ _ _ Hes (has_ty_wf_ty _ _ _ _ Ht) Ht Hu); [now apply He, in_eq |].
    apply IH; auto using has_ty_cof_weaken, E_hyp, in_eq.
    intros e' He'; apply (tm_eq_cof_le _ _ _ _ _ _ (He e' (in_cons _ _ _ He'))).
    apply cof_le_incl; intros c [<- | Hc]; [now left | right; now right].
Qed.

(** Two terms equal at each choice of one equation from each
    disjunction are equal. *)
Lemma tm_eq_choices Ds :
  forall phi Gamma t u A, (forall D, In D Ds -> entails phi (disj D)) ->
  has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  (forall C, In C (choices Ds) -> tm_eq (map eqc C ++ phi) Gamma t u A) ->
  tm_eq phi Gamma t u A.
Proof.
  induction Ds as [| D Ds IH]; intros phi Gamma t u A HD Ht Hu HC.
  - exact (HC [] (or_introl eq_refl)).
  - apply (tm_eq_disj D); auto using in_eq.
    intros e He; apply IH; auto using has_ty_cof_weaken.
    + intros D' HD'; apply (entails_weaken phi); [apply HD; now right |].
      apply incl_tl, incl_refl.
    + intros C HC'; apply (tm_eq_cof_le _ _ _ _ _ _ (HC _ (choices_cons _ _ _ _ He HC'))).
      apply cof_le_incl; intros c Hc; simpl in Hc; destruct Hc as [<- | Hc].
      * apply in_app_iff; right; now left.
      * apply in_app_iff in Hc as [Hc | Hc]; apply in_app_iff; [now left |].
        right; now right.
Qed.

(** Two types equal on each equation of a disjunction, or at each
    choice, are equal, likewise. *)
Lemma ty_eq_disj es :
  forall phi Gamma A B, entails phi (disj es) -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  (forall e, In e es -> ty_eq (eqc e :: phi) Gamma A B) ->
  ty_eq phi Gamma A B.
Proof.
  induction es as [| e es IH]; intros phi Gamma A B Hes HA HB He; simpl in Hes.
  - now apply TE_absurd.
  - apply (TE_split _ _ _ _ _ _ Hes HA HB); [now apply He, in_eq |].
    apply IH; auto using wf_ty_cof_weaken, E_hyp, in_eq.
    intros e' He'; apply (ty_eq_cof_le _ _ _ _ _ (He e' (in_cons _ _ _ He'))).
    apply cof_le_incl; intros c [<- | Hc]; [now left | right; now right].
Qed.

Lemma ty_eq_choices Ds :
  forall phi Gamma A B, (forall D, In D Ds -> entails phi (disj D)) ->
  wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  (forall C, In C (choices Ds) -> ty_eq (map eqc C ++ phi) Gamma A B) ->
  ty_eq phi Gamma A B.
Proof.
  induction Ds as [| D Ds IH]; intros phi Gamma A B HD HA HB HC.
  - exact (HC [] (or_introl eq_refl)).
  - apply (ty_eq_disj D); auto using in_eq.
    intros e He; apply IH; auto using wf_ty_cof_weaken.
    + intros D' HD'; apply (entails_weaken phi); [apply HD; now right |].
      apply incl_tl, incl_refl.
    + intros C HC'; apply (ty_eq_cof_le _ _ _ _ _ (HC _ (choices_cons _ _ _ _ He HC'))).
      apply cof_le_incl; intros c Hc; simpl in Hc; destruct Hc as [<- | Hc].
      * apply in_app_iff; right; now left.
      * apply in_app_iff in Hc as [Hc | Hc]; apply in_app_iff; [now left |].
        right; now right.
Qed.

(** * Examples *)

(** Under [x = 0 ∨ x = 1], whose one disjunction has the two faces
    [x = 0] and [x = 1], [true] equals itself on each face, and so
    under the disjunction. *)
Example true_choices :
  tm_eq [cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)] [] ttrue ttrue TBool.
Proof.
  apply (tm_eq_choices [[(dvar 0, d0); (dvar 0, d1)]]).
  - intros D [<- | []]; apply entails_complete; intros s Hs.
    apply (Semantics.entails_sound _ _ (entails_head _ _)) in Hs; cbn in *; tauto.
  - apply T_true, C_nil.
  - apply T_true, C_nil.
  - intros C _; apply Typing.E_refl, T_true, C_nil.
Qed.
