(** Judgments of C3 under a restriction, from their instances:
    judgments at an instance of dimensions that satisfies their
    cofibrations; equalities of terms, and of types, under [φ] from
    those on each face of [φ]; and two types, or two terms, well typed
    under [φ] in any context are judgmentally equal there when every
    substitution of dimensions that makes [φ] hold makes them equal.

    Source: Written here, following C2's Restriction.v (CartesianGlue),
    and through it C1c's Restriction.v
    (CartesianPiSigma), whose case analysis on the faces this restates
    for C3's judgments, and whose equality from instances, stated there
    for closed terms, is stated here for types and terms in any context,
    each instance substituted back along a face's unifier through
    CtxConv.v; the judgments at an instance follow C1c's OpenSubst.v.
    Through them, Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, Remark 4.18 (p. 23): a judgment under [φ] follows
    from its instances at the irreducible faces of [φ], each
    substituted back along the face. The faces are the choices of one
    equation from the normal form of each cofibration of [φ], and the
    substitution of a face is its most general unifier, both from C1a
    ([Decision.v], [Normal.v], [Unifiers.v]); the cases are joined by
    systems, through [E_split_eta] and [E_split], and for types [TE_split].

    System: CartesianCircle. Layer: syntactic metatheory.
    Dependencies: CartesianCircle.DimConv, CartesianCircle.KanSystems,
    CartesianCircle.CtxConv, CartesianInterval.NormalEquiv,
    CartesianInterval.Unifiers, CartesianInterval.Decision,
    CartesianInterval.Stability, CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import NormalEquiv Unifiers Decision Stability Instances.
From Loquat.CartesianCircle Require Export DimConv KanSystems CtxConv.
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

(** * Judgments at an instance *)

(** As C1c's OpenSubst.v states them, at an instance of dimensions that
    satisfies the cofibrations (CartesianInterval's Instances.v); moved
    here from OpenGlue.v. *)

Lemma wf_ty_inst phi Gamma A rho :
  wf_ty phi Gamma A -> Instances.sat rho phi -> wf_ty [] (dctx rho Gamma) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj1 (proj2 judg_cof_le) _ _ _
    (proj1 (proj2 judg_dsubst) _ _ _ H rho) _ (Instances.sat_le _ _ Hs)).
Qed.

Lemma has_ty_inst phi Gamma t A rho :
  has_ty phi Gamma t A -> Instances.sat rho phi ->
  has_ty [] (dctx rho Gamma) (tm_dsubst rho t) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _
    (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H rho) _ (Instances.sat_le _ _ Hs)).
Qed.

Lemma ty_eq_inst phi Gamma A B rho :
  ty_eq phi Gamma A B -> Instances.sat rho phi ->
  ty_eq [] (dctx rho Gamma) (ty_dsubst rho A) (ty_dsubst rho B).
Proof.
  intros H Hs; exact (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _
    (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H rho) _ (Instances.sat_le _ _ Hs)).
Qed.

Lemma tm_eq_inst phi Gamma t u A rho :
  tm_eq phi Gamma t u A -> Instances.sat rho phi ->
  tm_eq [] (dctx rho Gamma) (tm_dsubst rho t) (tm_dsubst rho u) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _
    (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H rho) _ (Instances.sat_le _ _ Hs)).
Qed.

(** * Equality from instances *)

(** Huber's Remark 4.18, for equality of types in any context: each
    instance is substituted back along the unifier of a face
    (CtxConv.v), and a type equals its image under it (DimConv.v). *)
Theorem ty_eq_of_instances phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  (forall theta, Instances.sat theta phi ->
     ty_eq [] (dctx theta Gamma) (ty_dsubst theta A) (ty_dsubst theta B)) ->
  ty_eq phi Gamma A B.
Proof.
  intros HA HB Hinst.
  apply (ty_eq_choices (map nf phi)); [exact (entails_nf_all phi) | exact HA | exact HB |].
  intros C HC; set (psi := map eqc C ++ phi).
  pose proof (proj1 (proj2 judg_cof_le) _ _ _ HA psi (cof_le_app phi C)) as HA'.
  pose proof (proj1 (proj2 judg_cof_le) _ _ _ HB psi (cof_le_app phi C)) as HB'.
  destruct (face_unifier phi C HC) as [Hbot | (theta & Hsat & Hs)].
  - now apply TE_absurd.
  - pose proof (ty_eq_unifier _ _ _ _ _ Hs (wf_ty_wf_ctx _ _ _ HA') (Hinst theta Hsat)) as Hi.
    apply (TE_trans _ _ _ (ty_dsubst theta A)); [now apply ty_eq_dsubst_conv |].
    apply (TE_trans _ _ _ (ty_dsubst theta B)); [exact Hi |].
    apply TE_sym; now apply ty_eq_dsubst_conv.
Qed.

(** Huber's Remark 4.18, for equality of terms in any context. *)
Theorem tm_eq_of_instances phi Gamma t u A :
  wf_ty phi Gamma A -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  (forall theta, Instances.sat theta phi ->
     tm_eq [] (dctx theta Gamma) (tm_dsubst theta t) (tm_dsubst theta u)
       (ty_dsubst theta A)) ->
  tm_eq phi Gamma t u A.
Proof.
  intros HA Ht Hu Hinst.
  apply (tm_eq_choices (map nf phi)); [exact (entails_nf_all phi) | exact HA | exact Ht | exact Hu |].
  intros C HC; set (psi := map eqc C ++ phi).
  pose proof (proj1 (proj2 judg_cof_le) _ _ _ HA psi (cof_le_app phi C)) as HA'.
  pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht psi (cof_le_app phi C)) as Ht'.
  pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hu psi (cof_le_app phi C)) as Hu'.
  destruct (face_unifier phi C HC) as [Hbot | (theta & Hsat & Hs)].
  - apply (E_trans _ _ _ abort); [| apply E_sym]; now apply E_absurd.
  - pose proof (tm_eq_unifier _ _ _ _ _ _ Hs (wf_ty_wf_ctx _ _ _ HA') (Hinst theta Hsat))
      as Hi.
    apply (E_trans _ _ _ (tm_dsubst theta t)); [now apply tm_eq_dsubst_conv |].
    apply (E_trans _ _ _ (tm_dsubst theta u)).
    + apply E_conv with (ty_dsubst theta A); [exact Hi |].
      apply TE_sym; now apply ty_eq_dsubst_conv.
    + apply E_sym; now apply tm_eq_dsubst_conv.
Qed.

(** * Examples *)

(** Under [0 = 1], [true] equals [false]: no instance satisfies it. *)
Example tm_eq_of_no_instance : tm_eq [cbot] [] ttrue tfalse TBool.
Proof.
  apply tm_eq_of_instances; [apply W_bool, C_nil | apply T_true, C_nil | apply T_false, C_nil |].
  intros theta Hs; exfalso; apply Semantics.consistent, (Hs cbot), in_eq.
Qed.
