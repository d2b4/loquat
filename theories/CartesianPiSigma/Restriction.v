(** Judgments of C1c under a restriction, from their instances: two
    terms typed in a context of cofibrations [φ], without term
    variables, are judgmentally equal there when every substitution of
    dimensions that makes [φ] hold makes them equal. Equalities of
    terms, and of types, under [φ] follow from those on each face of
    [φ].

    Source: Written here, following C1b's Restriction.v
    (CartesianPaths), whose lemmas these restate for C1c's judgments,
    and through it Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, Remark 4.18 (p. 23): a judgment under
    [φ] follows from its instances at the irreducible faces of [φ], each
    substituted back along the face. The faces are the choices of one
    equation from the normal form of each cofibration of [φ], and the
    substitution of a face is its most general unifier, both from C1a
    ([Decision.v], [Normal.v], [Unifiers.v]); the cases are joined by
    systems, through [E_split_eta] and [E_split], and for types [TE_split].

    System: CartesianPiSigma. Layer: syntactic metatheory.
    Dependencies: CartesianPiSigma.DimConv, CartesianPiSigma.KanSystems,
    CartesianInterval.NormalEquiv, CartesianInterval.Unifiers,
    CartesianInterval.Decision, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import NormalEquiv Unifiers Decision Stability.
From Loquat.CartesianPiSigma Require Export DimConv KanSystems.
Import ListNotations.

(** * Case analysis on a cofibration *)

Lemma tm_eq_disj es :
  forall phi Gamma t u A, entails phi (disj es) -> wf_ty phi Gamma A ->
  has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  (forall e, In e es -> tm_eq (eqc e :: phi) Gamma t u A) ->
  tm_eq phi Gamma t u A.
Proof.
  induction es as [| e es IH]; intros phi Gamma t u A Hes HA Ht Hu He; simpl in Hes.
  - apply (E_trans _ _ _ abort); [| apply E_sym]; now apply E_absurd.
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

(** * Equality from instances *)

(** Huber's Remark 4.18, for equality of closed terms. *)
Theorem tm_eq_of_instances phi t u A :
  wf_ty phi [] A -> has_ty phi [] t A -> has_ty phi [] u A ->
  (forall theta, Instances.sat theta phi ->
     tm_eq [] [] (tm_dsubst theta t) (tm_dsubst theta u) (ty_dsubst theta A)) ->
  tm_eq phi [] t u A.
Proof.
  intros HA Ht Hu Hinst.
  apply (tm_eq_choices (map nf phi)); auto.
  - intros D HD; apply in_map_iff in HD as (c & <- & Hc).
    apply (proj1 (nf_equiv c phi)), E_hyp, Hc.
  - intros C HC; set (psi := map eqc C ++ phi).
    pose proof (proj1 (proj2 judg_cof_le) _ _ _ HA psi (cof_le_app phi C)) as HA'.
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht psi (cof_le_app phi C)) as Ht'.
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hu psi (cof_le_app phi C)) as Hu'.
    destruct (face_unifier phi C HC) as [Hbot | (theta & Hsat & Hs)].
    + apply (E_trans _ _ _ abort); [| apply E_sym]; now apply E_absurd.
    + pose proof (Hinst theta Hsat) as Hi.
      apply (tm_eq_cof_le _ psi) in Hi; [| intros c []].
      apply (E_trans _ _ _ (tm_dsubst theta t)); [now apply tm_eq_dsubst_conv |].
      apply (E_trans _ _ _ (tm_dsubst theta u)).
      * apply E_conv with (ty_dsubst theta A); [exact Hi |].
        apply TE_sym; now apply ty_eq_dsubst_conv.
      * apply E_sym; now apply tm_eq_dsubst_conv.
Qed.

(** * Examples *)

(** Under [0 = 1], [true] equals [false]: no instance satisfies it. *)
Example tm_eq_of_no_instance : tm_eq [cbot] [] ttrue tfalse TBool.
Proof.
  apply tm_eq_of_instances; [apply W_bool, C_nil | apply T_true, C_nil | apply T_false, C_nil |].
  intros theta Hs; exfalso; apply Semantics.consistent, (Hs cbot), in_eq.
Qed.
