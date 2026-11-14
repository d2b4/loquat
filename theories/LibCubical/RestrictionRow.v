(** Judgments under a restriction, from their instances, generic over
    the types and the judgments: judgments at an instance of dimensions
    that satisfies their cofibrations; equalities of terms, and of
    types, under [φ] from those on each face of [φ]; and two types, or
    two terms, well typed under [φ] in any context are judgmentally
    equal there when every substitution of dimensions that makes [φ]
    hold makes them equal. A module type [RestrictionJudgments] holds
    C1a's cofibrations, their normal forms, faces, unifiers and
    instances, with the laws by which [disj] and [choices] compute, and
    the row's types, judgments, rules and laws the proofs use; a
    functor [Make] over it proves the lemmas. A rung's
    `RowRestriction.v` gives the fields, and its `Restriction.v`
    includes [Make] at that row.

    Source: Written here, for the shared cubical library; the
    statements and proofs are those of C2's and C3's [Restriction.v]
    (CartesianGlue, CartesianCircle), which follow C1c's
    [Restriction.v] and [OpenSubst.v] (CartesianPiSigma), and through
    them Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Remark 4.18 (p. 23): a judgment under [φ] follows from its
    instances at the irreducible faces of [φ], each substituted back
    along the face. The module type and functor follow the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** C1a's dimensions, cofibrations, equations, normal forms, faces,
    unifiers and instances, and the row's types, terms, judgments,
    rules and laws. *)
Module Type RestrictionJudgments.
  Parameter Inline dim cof eqn : Type.
  Parameter Inline cbot : cof.
  Parameter Inline cor : cof -> cof -> cof.
  Parameter Inline eqc : eqn -> cof.
  Parameter Inline disj : list eqn -> cof.
  Parameter Inline nf : cof -> list eqn.
  Parameter Inline choices : list (list eqn) -> list (list eqn).
  Parameter Inline csubst : (nat -> dim) -> cof -> cof.
  Parameter Inline entails : list cof -> cof -> Prop.
  Parameter Inline cof_le : list cof -> list cof -> Prop.
  Parameter Inline entails_unifier : list cof -> (nat -> dim) -> Prop.
  Parameter Inline sat : (nat -> dim) -> list cof -> Prop.

  (** ** C1a's laws *)
  Parameter Inline disj_nil : disj [] = cbot.
  Parameter Inline disj_cons : forall e es, disj (e :: es) = cor (eqc e) (disj es).
  Parameter Inline choices_nil : choices [] = [[]].
  Parameter Inline choices_cons : forall D Ds e C,
    In e D -> In C (choices Ds) -> In (e :: C) (choices (D :: Ds)).
  Parameter Inline entails_nf_all : forall phi D,
    In D (map nf phi) -> entails phi (disj D).
  Parameter Inline cof_le_app : forall phi C, cof_le (map eqc C ++ phi) phi.
  Parameter Inline cof_le_incl : forall phi psi, incl phi psi -> cof_le psi phi.
  Parameter Inline entails_weaken : forall phi a,
    entails phi a -> forall psi, incl phi psi -> entails psi a.
  Parameter Inline E_hyp : forall phi a, In a phi -> entails phi a.
  Parameter Inline face_unifier : forall phi C,
    In C (choices (map nf phi)) ->
    entails (map eqc C ++ phi) cbot \/
    (exists theta, sat theta phi /\ entails_unifier (map eqc C ++ phi) theta).
  Parameter Inline sat_le : forall rho phi, sat rho phi -> cof_le [] (map (csubst rho) phi).
  Parameter Inline sat_entails : forall rho phi a,
    sat rho phi -> entails phi a -> entails [] (csubst rho a).
  Parameter Inline csubst_cbot : forall sigma, csubst sigma cbot = cbot.
  Parameter Inline consistent : ~ entails [] cbot.

  (** ** The row's types, terms and judgments *)
  Parameter Inline ty tm : Type.
  Parameter Inline TBool : ty.
  Parameter Inline ttrue tfalse abort : tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.

  (** ** The row's stability under hypotheses and dimensions *)
  Parameter Inline wf_ty_cof_le : forall phi Gamma A, wf_ty phi Gamma A ->
    forall psi, cof_le psi phi -> wf_ty psi Gamma A.
  Parameter Inline has_ty_cof_le : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall psi, cof_le psi phi -> has_ty psi Gamma t A.
  Parameter Inline ty_eq_cof_le : forall phi Gamma A B, ty_eq phi Gamma A B ->
    forall psi, cof_le psi phi -> ty_eq psi Gamma A B.
  Parameter Inline tm_eq_cof_le : forall phi psi Gamma t u A,
    tm_eq phi Gamma t u A -> cof_le psi phi -> tm_eq psi Gamma t u A.
  Parameter Inline wf_ty_cof_cons : forall phi a Gamma A,
    wf_ty phi Gamma A -> wf_ty (a :: phi) Gamma A.
  Parameter Inline has_ty_cof_weaken : forall phi a Gamma t A,
    has_ty phi Gamma t A -> has_ty (a :: phi) Gamma t A.
  Parameter Inline wf_ty_dsubst : forall phi Gamma A, wf_ty phi Gamma A -> forall sigma,
    wf_ty (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma) (ty_dsubst sigma A).
  Parameter Inline has_ty_dsubst : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall sigma, has_ty (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
      (tm_dsubst sigma t) (ty_dsubst sigma A).
  Parameter Inline ty_eq_dsubst : forall phi Gamma A B, ty_eq phi Gamma A B ->
    forall sigma, ty_eq (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
      (ty_dsubst sigma A) (ty_dsubst sigma B).
  Parameter Inline tm_eq_dsubst : forall phi Gamma t u A, tm_eq phi Gamma t u A ->
    forall sigma, tm_eq (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
      (tm_dsubst sigma t) (tm_dsubst sigma u) (ty_dsubst sigma A).
  Parameter Inline ty_eq_unifier : forall psi theta Gamma A B,
    entails_unifier psi theta -> wf_ctx psi Gamma ->
    ty_eq [] (map (ty_dsubst theta) Gamma) A B -> ty_eq psi Gamma A B.
  Parameter Inline tm_eq_unifier : forall psi theta Gamma t u A,
    entails_unifier psi theta -> wf_ctx psi Gamma ->
    tm_eq [] (map (ty_dsubst theta) Gamma) t u A -> tm_eq psi Gamma t u A.
  Parameter Inline ty_eq_dsubst_conv : forall phi Gamma A sigma,
    wf_ty phi Gamma A -> entails_unifier phi sigma -> ty_eq phi Gamma A (ty_dsubst sigma A).
  Parameter Inline tm_eq_dsubst_conv : forall phi Gamma t A sigma,
    has_ty phi Gamma t A -> entails_unifier phi sigma ->
    tm_eq phi Gamma t (tm_dsubst sigma t) A.

  (** ** The row's rules *)
  Parameter Inline wf_ty_wf_ctx : forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma.
  Parameter Inline C_nil : forall phi, wf_ctx phi [].
  Parameter Inline W_bool : forall phi Gamma, wf_ctx phi Gamma -> wf_ty phi Gamma TBool.
  Parameter Inline T_true : forall phi Gamma, wf_ctx phi Gamma -> has_ty phi Gamma ttrue TBool.
  Parameter Inline T_false : forall phi Gamma, wf_ctx phi Gamma -> has_ty phi Gamma tfalse TBool.
  Parameter Inline TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A.
  Parameter Inline TE_trans : forall phi Gamma A B C,
    ty_eq phi Gamma A B -> ty_eq phi Gamma B C -> ty_eq phi Gamma A C.
  Parameter Inline TE_absurd : forall phi Gamma A B, entails phi cbot ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> ty_eq phi Gamma A B.
  Parameter Inline TE_split : forall phi Gamma A B a b, entails phi (cor a b) ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    ty_eq (a :: phi) Gamma A B -> ty_eq (b :: phi) Gamma A B -> ty_eq phi Gamma A B.
  Parameter Inline E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A.
  Parameter Inline E_trans : forall phi Gamma t u v A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A.
  Parameter Inline E_conv : forall phi Gamma t u A B,
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B.
  Parameter Inline E_absurd : forall phi Gamma t A,
    entails phi cbot -> has_ty phi Gamma t A -> tm_eq phi Gamma t abort A.
  Parameter Inline tm_eq_or : forall phi Gamma a b t u A, entails phi (cor a b) ->
    wf_ty phi Gamma A -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
    tm_eq (a :: phi) Gamma t u A -> tm_eq (b :: phi) Gamma t u A -> tm_eq phi Gamma t u A.
End RestrictionJudgments.

Module Make (Import R : RestrictionJudgments).

(** * Case analysis on a cofibration *)

Lemma tm_eq_disj es :
  forall phi Gamma t u A, entails phi (disj es) -> wf_ty phi Gamma A ->
  has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  (forall e, In e es -> tm_eq (eqc e :: phi) Gamma t u A) ->
  tm_eq phi Gamma t u A.
Proof.
  induction es as [| e es IH]; intros phi Gamma t u A Hes HA Ht Hu He.
  - rewrite disj_nil in Hes.
    apply (E_trans _ _ _ abort); [| apply E_sym]; now apply E_absurd.
  - rewrite disj_cons in Hes.
    apply (tm_eq_or _ _ _ _ _ _ _ Hes HA Ht Hu); [now apply He, in_eq |].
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
  - apply (HC []); rewrite choices_nil; now left.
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
Proof. intros H Hle; exact (R.ty_eq_cof_le _ _ _ _ H _ Hle). Qed.

Lemma ty_eq_disj es :
  forall phi Gamma A B, entails phi (disj es) -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  (forall e, In e es -> ty_eq (eqc e :: phi) Gamma A B) ->
  ty_eq phi Gamma A B.
Proof.
  induction es as [| e es IH]; intros phi Gamma A B Hes HA HB He.
  - rewrite disj_nil in Hes; now apply TE_absurd.
  - rewrite disj_cons in Hes.
    apply (TE_split _ _ _ _ _ _ Hes HA HB); [now apply He, in_eq |].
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
  - apply (HC []); rewrite choices_nil; now left.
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
    satisfies the cofibrations (CartesianInterval's Instances.v). *)

Lemma wf_ty_inst phi Gamma A rho :
  wf_ty phi Gamma A -> sat rho phi -> wf_ty [] (map (ty_dsubst rho) Gamma) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (wf_ty_cof_le _ _ _ (wf_ty_dsubst _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma has_ty_inst phi Gamma t A rho :
  has_ty phi Gamma t A -> sat rho phi ->
  has_ty [] (map (ty_dsubst rho) Gamma) (tm_dsubst rho t) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (has_ty_cof_le _ _ _ _ (has_ty_dsubst _ _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma ty_eq_inst phi Gamma A B rho :
  ty_eq phi Gamma A B -> sat rho phi ->
  ty_eq [] (map (ty_dsubst rho) Gamma) (ty_dsubst rho A) (ty_dsubst rho B).
Proof.
  intros H Hs; exact (R.ty_eq_cof_le _ _ _ _ (ty_eq_dsubst _ _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma tm_eq_inst phi Gamma t u A rho :
  tm_eq phi Gamma t u A -> sat rho phi ->
  tm_eq [] (map (ty_dsubst rho) Gamma) (tm_dsubst rho t) (tm_dsubst rho u) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (tm_eq_cof_le _ _ _ _ _ _ (tm_eq_dsubst _ _ _ _ _ H rho) (sat_le _ _ Hs)).
Qed.

(** * Equality from instances *)

(** Huber's Remark 4.18, for equality of types in any context: each
    instance is substituted back along the unifier of a face, and a
    type equals its image under it. *)
Theorem ty_eq_of_instances phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  (forall theta, sat theta phi ->
     ty_eq [] (map (ty_dsubst theta) Gamma) (ty_dsubst theta A) (ty_dsubst theta B)) ->
  ty_eq phi Gamma A B.
Proof.
  intros HA HB Hinst.
  apply (ty_eq_choices (map nf phi)); [exact (entails_nf_all phi) | exact HA | exact HB |].
  intros C HC; set (psi := map eqc C ++ phi).
  pose proof (wf_ty_cof_le _ _ _ HA psi (cof_le_app phi C)) as HA'.
  pose proof (wf_ty_cof_le _ _ _ HB psi (cof_le_app phi C)) as HB'.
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
  (forall theta, sat theta phi ->
     tm_eq [] (map (ty_dsubst theta) Gamma) (tm_dsubst theta t) (tm_dsubst theta u)
       (ty_dsubst theta A)) ->
  tm_eq phi Gamma t u A.
Proof.
  intros HA Ht Hu Hinst.
  apply (tm_eq_choices (map nf phi)); [exact (entails_nf_all phi) | exact HA | exact Ht | exact Hu |].
  intros C HC; set (psi := map eqc C ++ phi).
  pose proof (wf_ty_cof_le _ _ _ HA psi (cof_le_app phi C)) as HA'.
  pose proof (has_ty_cof_le _ _ _ _ Ht psi (cof_le_app phi C)) as Ht'.
  pose proof (has_ty_cof_le _ _ _ _ Hu psi (cof_le_app phi C)) as Hu'.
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
  intros theta Hs; exfalso; apply consistent.
  rewrite <- (csubst_cbot theta); apply (sat_entails _ _ _ Hs), E_hyp, in_eq.
Qed.

End Make.
