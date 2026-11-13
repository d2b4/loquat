(** The formation of Π and Σ types and their equality in the cubical
    rows' fundamental lemma of open terms, generic over the terms, the
    judgments and the computability: a computable substitution and the
    computability of a type under a binder pass between binders of equal
    types; a computable Π or Σ type has computable parts; a Π or Σ type
    with computable parts is computable; and two Π or Σ types whose
    parts are equal, each pair passing computability both ways, pass it
    both ways. A module type [OpenTypeEqJudgments] holds C1a's
    instances, the row's syntax, judgments, computability and
    definitions, its computations of substitution through Π and Σ
    types, as laws, and the laws, rules and lemmas the proofs use; a
    functor [Make] over it proves the theorems. A rung's
    `RowOpenTypeEq.v` gives the fields, and its `OpenTypeEq.v` includes
    [Make] at that row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenTypeEq.v] (CartesianGlue,
    CartesianCircle), written beside Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness, p. 17), but for
    [osub_binder], which extends the substitution's tail by its head
    rather than inverting the row's membership of contexts.
    Theorem 4.3's [Γ ⊨ J] (Definition 4.1, p. 16) relates the images
    under two substitutions forced equal; the clauses here are unary,
    at one computable substitution. Folded from a section file of the
    shared library into this functor on 2026-11-13 (owner decision of
    that day, decisions.md); the module type and functor follow the
    reuse pilot (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** C1a's instances, the row's syntax, judgments, computability and
    definitions, and the laws, rules and lemmas the proofs of [Make]
    use. *)
Module Type OpenTypeEqJudgments.
  (** C1a's dimension terms, cofibrations and the instances that satisfy
      cofibrations. *)
  Parameter Inline dim cof : Type.
  Parameter Inline sat : (nat -> dim) -> list cof -> Prop.

  (** The row's syntax, operations, judgments, computability and
      definitions. *)
  Parameter Inline ty tm : Type.
  Parameter Inline TPi TSigma : ty -> ty -> ty.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline ty_subst : (nat -> tm) -> ty -> ty.
  Parameter Inline ty_subst1 : tm -> ty -> ty.
  Parameter Inline up : (nat -> tm) -> nat -> tm.
  Parameter Inline scons : tm -> (nat -> tm) -> nat -> tm.
  Parameter Inline in_ctx : list ty -> nat -> ty -> Prop.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline subst_ok : list cof -> (nat -> tm) -> list ty -> list ty -> Prop.
  Parameter Inline ocompty : list ty -> ty -> Prop.
  Parameter Inline ocomp : list ty -> ty -> tm -> Prop.
  Parameter Inline osub : (nat -> tm) -> list ty -> list ty -> Prop.
  Parameter Inline ocompfam : list ty -> ty -> ty -> Prop.
  Parameter Inline ofund_ty : list cof -> list ty -> ty -> Prop.

  (** The row's contexts under a substitution of dimensions. *)
  Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

  (** The row's definitions and computations, which it proves by
      [eq_refl]. *)
  Parameter Inline scons_0 : forall u tau, scons u tau 0 = u.
  Parameter Inline scons_S : forall u tau n, scons u tau (S n) = tau n.
  Parameter Inline ty_dsubst_pi : forall sigma A B,
    ty_dsubst sigma (TPi A B) = TPi (ty_dsubst sigma A) (ty_dsubst sigma B).
  Parameter Inline ty_dsubst_sigma : forall sigma A B,
    ty_dsubst sigma (TSigma A B) = TSigma (ty_dsubst sigma A) (ty_dsubst sigma B).
  Parameter Inline ty_subst_pi : forall tau A B,
    ty_subst tau (TPi A B) = TPi (ty_subst tau A) (ty_subst (up tau) B).
  Parameter Inline ty_subst_sigma : forall tau A B,
    ty_subst tau (TSigma A B) = TSigma (ty_subst tau A) (ty_subst (up tau) B).
  Parameter Inline osub_def : forall tau Gamma Delta, osub tau Gamma Delta =
    (wf_ctx [] Delta /\
     forall n A, in_ctx Gamma n A -> ocomp Delta (ty_subst tau A) (tau n)).
  Parameter Inline ofund_ty_def : forall phi Gamma A, ofund_ty phi Gamma A =
    forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    ocompty Delta (ty_subst tau (ty_dsubst rho A)).

  (** The row's laws of contexts and substitutions. *)
  Parameter Inline in_here : forall Gamma A, in_ctx (A :: Gamma) 0 (ty_ren S A).
  Parameter Inline ty_subst_ren : forall A tau xi,
    ty_subst tau (ty_ren xi A) = ty_subst (fun n => tau (xi n)) A.
  Parameter Inline ty_subst_ext : forall A tau rho,
    (forall n, tau n = rho n) -> ty_subst tau A = ty_subst rho A.
  Parameter Inline ty_subst1_up : forall v sigma X,
    ty_subst1 v (ty_subst (up sigma) X) = ty_subst (scons v sigma) X.

  (** The row's rules and the lemmas of its judgments and computability
      that the proofs use. *)
  Parameter Inline W_pi : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> wf_ty phi Gamma (TPi A B).
  Parameter Inline W_sigma : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> wf_ty phi Gamma (TSigma A B).
  Parameter Inline TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A.
  Parameter Inline ty_eq_wf_ty : forall phi Gamma A B,
    ty_eq phi Gamma A B -> wf_ty phi Gamma A /\ wf_ty phi Gamma B.
  Parameter Inline wf_ty_wf_ctx : forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma.
  Parameter Inline wf_ty_binder : forall phi Gamma A A',
    wf_ctx phi Gamma -> wf_ty phi Gamma A' -> ty_eq phi Gamma A' A ->
    forall B, wf_ty phi (A :: Gamma) B -> wf_ty phi (A' :: Gamma) B.
  Parameter Inline ocompty_pi : forall Gamma A B, ocompty Gamma (TPi A B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TPi A B) /\ ocompfam Gamma A B.
  Parameter Inline ocompty_sigma : forall Gamma A B, ocompty Gamma (TSigma A B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TSigma A B) /\ ocompfam Gamma A B.
  Parameter Inline ocomp_conv : forall Gamma A B u,
    wf_ctx [] Gamma -> ty_eq [] Gamma A B -> ocomp Gamma A u -> ocomp Gamma B u.
  Parameter Inline osub_ok : forall tau Gamma Delta,
    osub tau Gamma Delta -> subst_ok [] tau Gamma Delta.
  Parameter Inline osub_scons : forall tau Gamma Delta B u,
    osub tau Gamma Delta -> ocomp Delta (ty_subst tau B) u ->
    osub (scons u tau) (B :: Gamma) Delta.
  Parameter Inline osub_tail : forall tau A Gamma Delta,
    osub tau (A :: Gamma) Delta -> osub (fun n => tau (S n)) Gamma Delta.
  Parameter Inline wf_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A, wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst rho A)).
  Parameter Inline ty_eq_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A B, ty_eq phi Gamma A B ->
    ty_eq [] Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst tau (ty_dsubst rho B)).
  Parameter Inline ocompfam_here : forall Gamma A B, ocompfam Gamma A B -> wf_ctx [] Gamma ->
    ocompty Gamma A /\ (forall a, ocomp Gamma A a -> ocompty Gamma (ty_subst1 a B)).
  Parameter Inline ocompfam_inst : forall phi Gamma A B rho tau Delta,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    ofund_ty phi Gamma A -> ofund_ty phi (A :: Gamma) B ->
    sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    ocompfam Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst (up tau) (ty_dsubst rho B)).
End OpenTypeEqJudgments.

Module Make (Import R : OpenTypeEqJudgments).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** A substitution is its head added to its tail. *)
Local Lemma scons_tail tau n : scons (tau 0) (fun m => tau (S m)) n = tau n.
Proof. destruct n; [apply scons_0 | exact (scons_S _ _ n)]. Qed.

(** * A binder's type *)

(** A computable substitution for a context extended by [A'] is one for
    the context extended by a type [A] equal to it. *)
Lemma osub_binder phi Gamma A A' rho tau Delta :
  ty_eq phi Gamma A' A -> sat rho phi ->
  osub tau (dctx rho (A' :: Gamma)) Delta -> osub tau (dctx rho (A :: Gamma)) Delta.
Proof.
  intros E Hs Hos; pose proof (osub_tail _ _ _ _ Hos) as Hos'.
  pose proof (osub_ok _ _ _ Hos') as Hok.
  rewrite osub_def in Hos; destruct Hos as [HD H].
  pose proof (H _ _ (in_here _ _)) as H0; rewrite ty_subst_ren in H0.
  pose proof (ocomp_conv _ _ _ _ HD (ty_eq_os _ _ _ _ _ Hs Hok HD _ _ E) H0) as H1.
  pose proof (osub_scons _ _ _ _ _ Hos' H1) as Hsc; rewrite osub_def in Hsc |- *.
  destruct Hsc as [_ H2]; split; [exact HD |]; intros n C Hn.
  specialize (H2 _ _ Hn); rewrite scons_tail, (ty_subst_ext C _ tau (scons_tail tau)) in H2.
  exact H2.
Qed.

(** The computability of a type under a binder passes to a binder of an
    equal type. *)
Lemma ofund_ty_binder phi Gamma A A' B :
  ty_eq phi Gamma A' A ->
  ofund_ty phi (A :: Gamma) B -> ofund_ty phi (A' :: Gamma) B.
Proof.
  rewrite !ofund_ty_def; intros E H rho tau Delta Hs Hos.
  exact (H _ _ _ Hs (osub_binder _ _ _ _ _ _ _ E Hs Hos)).
Qed.

(** * The parts of a family *)

(** A computable family gives a computable domain and a computable
    family at every computable substitution of the extended context. *)
Lemma ofund_fam_parts phi Gamma A B :
  (forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
     ocompfam Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst (up tau) (ty_dsubst rho B))) ->
  ofund_ty phi Gamma A /\ ofund_ty phi (A :: Gamma) B.
Proof.
  intros H; rewrite !ofund_ty_def; split.
  - intros rho tau Delta Hs Hos; pose proof Hos as Hos0; rewrite osub_def in Hos0.
    exact (proj1 (ocompfam_here _ _ _ (H _ _ _ Hs Hos) (proj1 Hos0))).
  - intros rho tau Delta Hs Hos; pose proof (osub_tail _ _ _ _ Hos) as Hos'.
    rewrite osub_def in Hos.
    destruct (ocompfam_here _ _ _ (H _ _ _ Hs Hos') (proj1 Hos)) as [_ HB].
    pose proof (proj2 Hos _ _ (in_here _ _)) as H0; rewrite ty_subst_ren in H0.
    specialize (HB _ H0); rewrite ty_subst1_up in HB.
    rewrite <- (ty_subst_ext (ty_dsubst rho B) _ tau (scons_tail tau)); exact HB.
Qed.

Lemma ofund_ty_pi_parts phi Gamma A B :
  ofund_ty phi Gamma (TPi A B) -> ofund_ty phi Gamma A /\ ofund_ty phi (A :: Gamma) B.
Proof.
  rewrite ofund_ty_def; intros H; apply ofund_fam_parts; intros rho tau Delta Hs Hos.
  specialize (H _ _ _ Hs Hos); rewrite ty_dsubst_pi, ty_subst_pi in H.
  exact (proj2 (proj2 (proj1 (ocompty_pi _ _ _) H))).
Qed.

Lemma ofund_ty_sigma_parts phi Gamma A B :
  ofund_ty phi Gamma (TSigma A B) -> ofund_ty phi Gamma A /\ ofund_ty phi (A :: Gamma) B.
Proof.
  rewrite ofund_ty_def; intros H; apply ofund_fam_parts; intros rho tau Delta Hs Hos.
  specialize (H _ _ _ Hs Hos); rewrite ty_dsubst_sigma, ty_subst_sigma in H.
  exact (proj2 (proj2 (proj1 (ocompty_sigma _ _ _) H))).
Qed.

(** * Formation *)

(** The cases of the formation of Π and Σ types, as in C1c's
    OpenFundamental.v. *)
Lemma ofund_ty_pi phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  ofund_ty phi Gamma A -> ofund_ty phi (A :: Gamma) B -> ofund_ty phi Gamma (TPi A B).
Proof.
  intros HA HB IHA IHB; rewrite ofund_ty_def; intros rho tau Delta Hs Hos.
  pose proof Hos as Hos0; rewrite osub_def in Hos0.
  pose proof (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos0) _ (W_pi _ _ _ _ HA HB))
    as Hw.
  rewrite ty_dsubst_pi, ty_subst_pi in Hw |- *; apply ocompty_pi.
  split; [exact (proj1 Hos0) | split; [exact Hw |]].
  exact (ocompfam_inst _ _ _ _ _ _ _ HA HB IHA IHB Hs Hos).
Qed.

Lemma ofund_ty_sigma phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  ofund_ty phi Gamma A -> ofund_ty phi (A :: Gamma) B -> ofund_ty phi Gamma (TSigma A B).
Proof.
  intros HA HB IHA IHB; rewrite ofund_ty_def; intros rho tau Delta Hs Hos.
  pose proof Hos as Hos0; rewrite osub_def in Hos0.
  pose proof (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos0) _ (W_sigma _ _ _ _ HA HB))
    as Hw.
  rewrite ty_dsubst_sigma, ty_subst_sigma in Hw |- *; apply ocompty_sigma.
  split; [exact (proj1 Hos0) | split; [exact Hw |]].
  exact (ocompfam_inst _ _ _ _ _ _ _ HA HB IHA IHB Hs Hos).
Qed.

(** * Equal Π and Σ types *)

(** Two Π types whose domains and families are equal, each pair
    passing computability both ways, pass it both ways. *)
Theorem ofund_ty_pi_eq phi Gamma A A' B B' :
  ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
  (ofund_ty phi Gamma A <-> ofund_ty phi Gamma A') ->
  (ofund_ty phi (A :: Gamma) B <-> ofund_ty phi (A :: Gamma) B') ->
  ofund_ty phi Gamma (TPi A B) <-> ofund_ty phi Gamma (TPi A' B').
Proof.
  intros EA EB IA IB.
  destruct (ty_eq_wf_ty _ _ _ _ EA) as [HA HA'].
  destruct (ty_eq_wf_ty _ _ _ _ EB) as [HB HB'].
  pose proof (wf_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA' (TE_sym _ _ _ _ EA) _ HB') as HB''.
  split; intros H.
  - destruct (ofund_ty_pi_parts _ _ _ _ H) as [H1 H2].
    apply ofund_ty_pi; [exact HA' | exact HB'' | now apply IA |].
    apply (ofund_ty_binder _ _ A); [exact (TE_sym _ _ _ _ EA) |].
    now apply IB.
  - destruct (ofund_ty_pi_parts _ _ _ _ H) as [H1 H2].
    apply ofund_ty_pi; [exact HA | exact HB | now apply IA |].
    apply IB, (ofund_ty_binder _ _ A'); [exact EA | exact H2].
Qed.

Theorem ofund_ty_sigma_eq phi Gamma A A' B B' :
  ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
  (ofund_ty phi Gamma A <-> ofund_ty phi Gamma A') ->
  (ofund_ty phi (A :: Gamma) B <-> ofund_ty phi (A :: Gamma) B') ->
  ofund_ty phi Gamma (TSigma A B) <-> ofund_ty phi Gamma (TSigma A' B').
Proof.
  intros EA EB IA IB.
  destruct (ty_eq_wf_ty _ _ _ _ EA) as [HA HA'].
  destruct (ty_eq_wf_ty _ _ _ _ EB) as [HB HB'].
  pose proof (wf_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA' (TE_sym _ _ _ _ EA) _ HB') as HB''.
  split; intros H.
  - destruct (ofund_ty_sigma_parts _ _ _ _ H) as [H1 H2].
    apply ofund_ty_sigma; [exact HA' | exact HB'' | now apply IA |].
    apply (ofund_ty_binder _ _ A); [exact (TE_sym _ _ _ _ EA) |].
    now apply IB.
  - destruct (ofund_ty_sigma_parts _ _ _ _ H) as [H1 H2].
    apply ofund_ty_sigma; [exact HA | exact HB | now apply IA |].
    apply IB, (ofund_ty_binder _ _ A'); [exact EA | exact H2].
Qed.

End Make.
