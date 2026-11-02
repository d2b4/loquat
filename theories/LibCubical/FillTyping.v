(** Filling and coercion, generic over the terms and the judgments of
    the cubical rows: when a [com] has its premises, so does the [com]
    that fills it, and the filler is typed at the line, is the base at
    [r] and the tube on [α]; coercion is a [com] with the empty
    cofibration, typed at the line's target. As in [KanTyping.v], each
    lemma takes C1a's dimensions, substitutions and cofibrations, the
    row's syntax, judgments and definitions, and the rules and laws its
    proof uses as arguments, every one of them in the order of the
    section below, so that a row takes a lemma as [gen x] with a
    notation [gen] that supplies them.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C1c's to C4's [FillTyping.v]
    (CartesianPiSigma, CartesianGlue, CartesianCircle,
    CartesianUniverses), written for the filling and coercion of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.7 (pp. 442 and
    444), which defines them by [com] and lists the three boundaries of
    filling (p. 442), two of which [fill_base] and [fill_tube] prove
    here; the third is the row's [fill_dsubst1], an argument here.

    System: LibCubical. Layer: syntactic metatheory.
    Dependencies: Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section FillTyping.

(** C1a's dimension terms, substitutions, cofibrations, entailment and
    order. *)
Variables (dim cof : Type) (dvar : nat -> dim)
  (dsubst : (nat -> dim) -> dim -> dim)
  (dscons : dim -> (nat -> dim) -> nat -> dim) (dshift : nat -> dim)
  (dup : (nat -> dim) -> nat -> dim) (dshift_dim : dim -> dim)
  (csubst : (nat -> dim) -> cof -> cof) (cshift : cof -> cof)
  (cshift_ctx : list cof -> list cof)
  (ceq : dim -> dim -> cof) (cbot : cof)
  (entails : list cof -> cof -> Prop)
  (cof_le : list cof -> list cof -> Prop).

(** The row's syntax, operations, judgments and definitions. *)
Variables (ty tm : Type)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_dshift : ty -> ty) (tm_dshift : tm -> tm)
  (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
  (dshift_ctx : list ty -> list ty) (abort : tm)
  (com : ty -> dim -> dim -> cof -> tm -> tm -> tm)
  (fill : ty -> dim -> cof -> tm -> tm -> tm) (coe : ty -> dim -> dim -> tm -> tm)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop).

(** C1a's definitions and its law of [dup dshift], and its rules of
    entailment and order. *)
Hypotheses
  (dshift_dim_def : forall r, dshift_dim r = dsubst dshift r)
  (cshift_def : forall a, cshift a = csubst dshift a)
  (cshift_ctx_def : forall phi, cshift_ctx phi = map cshift phi)
  (cshift_cbot : cshift cbot = cbot)
  (dvar0_dup_dshift : forall n, dsubst (dscons (dvar 0) dvar) (dup dshift n) = dvar n)
  (E_hyp : forall phi a, In a phi -> entails phi a)
  (entails_refl : forall phi r, entails phi (ceq r r))
  (cof_le_tl : forall phi a, cof_le (a :: phi) phi).

(** The row's definitions, which it proves by [eq_refl]. *)
Hypotheses
  (ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A)
  (tm_dshift_def : forall t, tm_dshift t = tm_dsubst dshift t)
  (ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A)
  (tm_dsubst1_def : forall r t, tm_dsubst1 r t = tm_dsubst (dscons r dvar) t)
  (dshift_ctx_def : forall Gamma, dshift_ctx Gamma = map ty_dshift Gamma)
  (fill_def : forall A r a t b, fill A r a t b
    = com (ty_dsubst (dup dshift) A) (dshift_dim r) (dvar 0) (cshift a)
        (tm_dsubst (dup dshift) t) (tm_dshift b))
  (tm_dsubst1_abort : forall r, tm_dsubst1 r abort = abort)
  (coe_def : forall A r r' b, coe A r r' b = com A r r' cbot abort b)
  (kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A))).

(** The row's laws, rules and lemmas that the proofs use. *)
Hypotheses
  (ty_dsubst_ext : forall A sigma tau,
    (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A)
  (tm_dsubst_ext : forall t sigma tau,
    (forall n, sigma n = tau n) -> tm_dsubst sigma t = tm_dsubst tau t)
  (ty_dsubst_id : forall A, ty_dsubst dvar A = A)
  (tm_dsubst_id : forall t, tm_dsubst dvar t = t)
  (ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A)
  (tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t)
  (fill_dsubst1 : forall A r a t b s, tm_dsubst1 s (fill A r a t b) = com A r s a t b)
  (kan_ok_dsubst : forall sigma phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b ->
    kan_ok (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
      (ty_dsubst (dup sigma) A) (dsubst sigma r) (dsubst sigma r')
      (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b))
  (has_ty_kan : forall phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b ->
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A))
  (wf_ty_cof_le : forall phi Gamma A, wf_ty phi Gamma A ->
    forall psi, cof_le psi phi -> wf_ty psi Gamma A)
  (has_ty_cof_weaken : forall phi a Gamma t A,
    has_ty phi Gamma t A -> has_ty (a :: phi) Gamma t A)
  (T_abort : forall phi Gamma A,
    entails phi cbot -> wf_ty phi Gamma A -> has_ty phi Gamma abort A)
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_absurd : forall phi Gamma t A,
    entails phi cbot -> has_ty phi Gamma t A -> tm_eq phi Gamma t abort A)
  (E_com_refl : forall phi Gamma A r r' a t b,
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi (ceq r r') ->
    tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A))
  (E_com_tube : forall phi Gamma A r r' a t b,
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi a ->
    tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A)).

(** The premises of a [com] do not depend on its target. *)
Local Lemma kan_ok_target phi Gamma A r r' s a t b :
  kan_ok phi Gamma A r r' a t b -> kan_ok phi Gamma A r s a t b.
Proof. now rewrite !kan_ok_def. Qed.

(** * Filling and coercion *)

Lemma kan_ok_fill phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  kan_ok (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst (dup dshift) A)
    (dshift_dim r) (dvar 0) (cshift a) (tm_dsubst (dup dshift) t) (tm_dshift b).
Proof.
  intros H; pose proof (kan_ok_dsubst dshift _ _ _ _ _ _ _ _ H) as H'.
  rewrite kan_ok_def in H' |- *.
  assert (Hc : cshift_ctx phi = map (csubst dshift) phi)
    by (rewrite cshift_ctx_def; apply map_ext, cshift_def).
  assert (Hg : dshift_ctx Gamma = map (ty_dsubst dshift) Gamma)
    by (rewrite dshift_ctx_def; apply map_ext, ty_dshift_def).
  rewrite <- Hc, <- Hg, <- cshift_def, <- dshift_dim_def, <- tm_dshift_def in H'; exact H'.
Qed.

Lemma ty_dsubst1_fill A : ty_dsubst1 (dvar 0) (ty_dsubst (dup dshift) A) = A.
Proof.
  rewrite ty_dsubst1_def, ty_dsubst_comp; etransitivity; [| apply ty_dsubst_id];
    apply ty_dsubst_ext, dvar0_dup_dshift.
Qed.

Lemma has_ty_fill phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) A.
Proof.
  intros H; pose proof (has_ty_kan _ _ _ _ _ _ _ _ (kan_ok_fill _ _ _ _ _ _ _ _ H)) as Hf.
  now rewrite ty_dsubst1_fill, <- fill_def in Hf.
Qed.

Lemma tm_dsubst1_fill_tube t : tm_dsubst1 (dvar 0) (tm_dsubst (dup dshift) t) = t.
Proof.
  rewrite tm_dsubst1_def, tm_dsubst_comp; etransitivity; [| apply tm_dsubst_id];
    apply tm_dsubst_ext, dvar0_dup_dshift.
Qed.

(** At [r] the filler is the base, and on [α] the tube. *)
Lemma fill_base phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  tm_eq phi Gamma (tm_dsubst1 r (fill A r a t b)) b (ty_dsubst1 r A).
Proof.
  intros H; rewrite fill_dsubst1.
  apply E_com_refl; [exact (has_ty_kan phi Gamma A r r a t b (kan_ok_target _ _ _ _ _ _ _ _ _ H)) | apply entails_refl].
Qed.

Lemma fill_tube phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) t A.
Proof.
  intros H; assert (Hf : has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma)
    (fill A r a t b) (ty_dsubst1 (dvar 0) (ty_dsubst (dup dshift) A)))
    by (rewrite ty_dsubst1_fill; apply has_ty_cof_weaken, (has_ty_fill _ _ _ _ _ _ _ _ H)).
  rewrite fill_def in Hf |- *.
  pose proof (E_com_tube _ _ _ _ _ _ _ _ Hf (E_hyp _ _ (in_eq _ _))) as He.
  rewrite tm_dsubst1_fill_tube, ty_dsubst1_fill in He; exact He.
Qed.

Lemma kan_ok_coe phi Gamma A r r' b :
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> has_ty phi Gamma b (ty_dsubst1 r A) ->
  kan_ok phi Gamma A r r' cbot abort b.
Proof.
  intros HA Hb; rewrite kan_ok_def; repeat split; [exact HA | | exact Hb |].
  - rewrite cshift_cbot; apply T_abort; [apply E_hyp; now left |].
    apply (wf_ty_cof_le _ _ _ HA), cof_le_tl.
  - rewrite tm_dsubst1_abort; apply E_sym, E_absurd; [apply E_hyp; now left | now apply has_ty_cof_weaken].
Qed.

Lemma has_ty_coe phi Gamma A r r' b :
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> has_ty phi Gamma b (ty_dsubst1 r A) ->
  has_ty phi Gamma (coe A r r' b) (ty_dsubst1 r' A).
Proof.
  intros HA Hb; rewrite coe_def.
  exact (has_ty_kan _ _ _ _ _ _ _ _ (kan_ok_coe _ _ _ _ r' _ HA Hb)).
Qed.

End FillTyping.
