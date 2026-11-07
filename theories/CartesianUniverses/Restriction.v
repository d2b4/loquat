(** Equalities of C4's terms, and of types, under [φ] from those on
    each face of [φ]: a case analysis on the disjunctions of the
    hypotheses' normal forms, the cases joined by systems through
    [E_split_eta] and [E_split], and for types [TE_split]. Toward part
    (e2) of C4's Dec (docs/plans/c4-dec.md), deciding equality under
    hypotheses face by face (FaceDecision.v). C4's judgments at an
    instance of dimensions, the other half of C3's Restriction.v, are
    GluingEnvModel.v's.

    Source: Written here, following the case analysis of C3's
    Restriction.v (CartesianCircle), which follows C2's and C1c's. The
    faces are the choices of one equation from each disjunction, from
    C1a ([Decision.v]).

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import KanSystems.
Import ListNotations.

(** * Case analysis on a cofibration *)

Lemma tm_eq_disj es :
  forall phi Gamma t u A, entails phi (disj es) -> wf_ty phi Gamma A ->
  has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  (forall e, In e es -> tm_eq (eqc e :: phi) Gamma t u A) ->
  tm_eq phi Gamma t u A.
Proof.
  induction es as [| e es IH]; intros phi Gamma t u A Hes HA Ht Hu He; simpl in Hes.
  - apply (E_trans _ _ _ abort); [| apply E_sym]; now apply Typing.E_absurd.
  - apply (tm_eq_or _ _ _ _ _ _ _ Hes HA Ht Hu); [now apply He, in_eq |].
    apply IH; auto using wf_ty_cof_cons, has_ty_cof_weaken, E_hyp, in_eq.
    intros e' He'; apply (tm_eq_cof_le _ _ _ _ _ _ (He e' (in_cons _ _ _ He'))).
    apply cof_le_incl; intros c [<- | Hc]; [now left | right; now right].
Qed.

(** Two terms equal at each choice of one equation from each
    disjunction are equal. *)
Lemma tm_eq_choices Ds :
  forall phi Gamma t u A, (forall D, In D Ds -> entails phi (disj D)) ->
  wf_ty phi Gamma A -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  (forall C, In C (choices Ds) -> tm_eq (map eqc C ++ phi) Gamma t u A) ->
  tm_eq phi Gamma t u A.
Proof.
  induction Ds as [| D Ds IH]; intros phi Gamma t u A HD HA Ht Hu HC.
  - exact (HC [] (or_introl eq_refl)).
  - apply (tm_eq_disj D); auto using in_eq.
    intros e He; apply IH; auto using wf_ty_cof_cons, has_ty_cof_weaken.
    + intros D' HD'; apply (entails_weaken phi); [apply HD; now right |].
      apply incl_tl, incl_refl.
    + intros C HC'; apply (tm_eq_cof_le _ _ _ _ _ _ (HC _ (choices_cons _ _ _ _ He HC'))).
      apply cof_le_incl; intros c Hc; simpl in Hc; destruct Hc as [<- | Hc].
      * apply in_app_iff; right; now left.
      * apply in_app_iff in Hc as [Hc | Hc]; apply in_app_iff; [now left |].
        right; now right.
Qed.

(** Two types equal at each choice of one equation from each
    disjunction are equal, likewise. *)
Lemma ty_eq_cof_le phi psi Gamma A B :
  ty_eq phi Gamma A B -> cof_le psi phi -> ty_eq psi Gamma A B.
Proof. intros H; apply (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ H). Qed.

Lemma ty_eq_disj es :
  forall phi Gamma A B, entails phi (disj es) -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  (forall e, In e es -> ty_eq (eqc e :: phi) Gamma A B) ->
  ty_eq phi Gamma A B.
Proof.
  induction es as [| e es IH]; intros phi Gamma A B Hes HA HB He; simpl in Hes.
  - now apply TE_absurd.
  - apply (TE_split _ _ _ _ _ _ Hes HA HB); [now apply He, in_eq |].
    apply IH; auto using wf_ty_cof_cons, E_hyp, in_eq.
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
    intros e He; apply IH; auto using wf_ty_cof_cons.
    + intros D' HD'; apply (entails_weaken phi); [apply HD; now right |].
      apply incl_tl, incl_refl.
    + intros C HC'; apply (ty_eq_cof_le _ _ _ _ _ (HC _ (choices_cons _ _ _ _ He HC'))).
      apply cof_le_incl; intros c Hc; simpl in Hc; destruct Hc as [<- | Hc].
      * apply in_app_iff; right; now left.
      * apply in_app_iff in Hc as [Hc | Hc]; apply in_app_iff; [now left |].
        right; now right.
Qed.
