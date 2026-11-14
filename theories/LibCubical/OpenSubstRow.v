(** Substitutions of terms whose values are computable, generic over
    the terms, the judgments and the computability of the cubical rows'
    fundamental lemma of open terms: they are stable under substitution
    of dimensions and renaming, extend under a binder of any computable
    type and by a computable term, and a judgment holds of its image
    under an instance of dimensions that satisfies its cofibrations
    followed by a well-typed substitution. A module type
    [OpenSubstJudgments] holds C1a's dimensions and instances, the row's
    syntax, judgments and computability, the row's definitions and its
    computations of [up] and [scons], as laws, its membership [in_ctx]
    by its constructor [in_here] and its induction principle, and the
    laws, rules and lemmas the proofs use; a functor [Make] over it
    defines the computable substitutions [osub], whose target is a
    well-formed context, and proves the theorems, among them the
    inversion of a membership in an extended context. A rung's `RowOpenSubst.v` gives the fields, and its `OpenSubst.v`
    includes [Make] at that row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C1c's to C3's [OpenSubst.v]
    (CartesianPiSigma, CartesianGlue, CartesianCircle), written after
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §4,
    the definition of [Γ ⊨ J] (Definition 4.1, p. 16), which quantifies
    over pairs of substitutions forced equal, [I ⊩ σ = τ : Γ]; the
    substitutions here are single ones, since the predicates are unary.
    Folded from a section file of the shared library into this functor
    on 2026-11-13 (owner decision of that day, decisions.md); the module
    type and functor follow the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)
From Stdlib Require Import List.
Import ListNotations.

(** C1a's dimensions and instances, the row's syntax, judgments,
    computability and definitions, and the laws, rules and lemmas the
    proofs of [Make] use. *)
Module Type OpenSubstJudgments.
  (** C1a's dimension terms and cofibrations, the shift of dimensions,
      and the instances that satisfy cofibrations. *)
  Parameter Inline dim cof : Type.
  Parameter Inline dshift : nat -> dim.
  Parameter Inline sat : (nat -> dim) -> list cof -> Prop.

  (** The row's syntax, operations, judgments, computability and
      definitions. *)
  Parameter Inline ty tm : Type.
  Parameter Inline var : nat -> tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline ty_subst : (nat -> tm) -> ty -> ty.
  Parameter Inline tm_subst : (nat -> tm) -> tm -> tm.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline dlift up : (nat -> tm) -> nat -> tm.
  Parameter Inline scons : tm -> (nat -> tm) -> nat -> tm.
  Parameter Inline in_ctx : list ty -> nat -> ty -> Prop.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline subst_ok : list cof -> (nat -> tm) -> list ty -> list ty -> Prop.
  Parameter Inline ren_ok : (nat -> nat) -> list ty -> list ty -> Prop.
  Parameter Inline ocompty : list ty -> ty -> Prop.
  Parameter Inline ocomp : list ty -> ty -> tm -> Prop.

  (** The row's contexts under a substitution of dimensions. *)
  Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

  (** The row's definitions and computations, which it proves by
      [eq_refl]. *)
  Parameter Inline dlift_def : forall tau, dlift tau = fun n => tm_dsubst dshift (tau n).
  Parameter Inline up_0 : forall tau, up tau 0 = var 0.
  Parameter Inline up_S : forall tau n, up tau (S n) = tm_ren S (tau n).
  Parameter Inline scons_0 : forall u tau, scons u tau 0 = u.
  Parameter Inline scons_S : forall u tau n, scons u tau (S n) = tau n.
  Parameter Inline subst_ok_def : forall phi tau Gamma Delta, subst_ok phi tau Gamma Delta =
    forall n A, in_ctx Gamma n A -> has_ty phi Delta (tau n) (ty_subst tau A).

  (** The row's membership, by its first constructor and its induction
      principle, and its laws of contexts and substitutions. *)
  Parameter Inline in_here : forall Gamma A, in_ctx (A :: Gamma) 0 (ty_ren S A).
  Parameter Inline in_ctx_ind : forall P : list ty -> nat -> ty -> Prop,
    (forall Gamma A, P (A :: Gamma) 0 (ty_ren S A)) ->
    (forall Gamma A B n, in_ctx Gamma n A -> P Gamma n A ->
       P (B :: Gamma) (S n) (ty_ren S A)) ->
    forall Gamma n A, in_ctx Gamma n A -> P Gamma n A.
  Parameter Inline in_ctx_dsubst_inv : forall sigma Gamma n B,
    in_ctx (dctx sigma Gamma) n B -> exists A, in_ctx Gamma n A /\ B = ty_dsubst sigma A.
  Parameter Inline dctx_dshift : forall Gamma, dctx dshift Gamma = dshift_ctx Gamma.
  Parameter Inline ren_ok_shift : forall Gamma B, ren_ok S Gamma (B :: Gamma).
  Parameter Inline ty_dsubst_subst : forall A sigma tau,
    ty_dsubst sigma (ty_subst tau A) =
    ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst sigma A).
  Parameter Inline ty_ren_subst : forall A xi tau,
    ty_ren xi (ty_subst tau A) = ty_subst (fun n => tm_ren xi (tau n)) A.
  Parameter Inline ty_subst_ren : forall A tau xi,
    ty_subst tau (ty_ren xi A) = ty_subst (fun n => tau (xi n)) A.
  Parameter Inline ty_subst_ext : forall A tau rho, (forall n, tau n = rho n) -> ty_subst tau A = ty_subst rho A.
  Parameter Inline ty_subst_up_shift : forall tau A, ty_subst (up tau) (ty_ren S A) = ty_ren S (ty_subst tau A).

  (** The row's rules and the lemmas of its judgments and computability
      that the proofs use. *)
  Parameter Inline C_cons : forall phi Gamma A, wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma).
  Parameter Inline T_var : forall phi Gamma n A, wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A.
  Parameter Inline wf_ctx_dsubst : forall sigma Gamma, wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma).
  Parameter Inline wf_ty_inst : forall phi Gamma A rho,
    wf_ty phi Gamma A -> sat rho phi -> wf_ty [] (dctx rho Gamma) (ty_dsubst rho A).
  Parameter Inline has_ty_inst : forall phi Gamma t A rho,
    has_ty phi Gamma t A -> sat rho phi ->
    has_ty [] (dctx rho Gamma) (tm_dsubst rho t) (ty_dsubst rho A).
  Parameter Inline ty_eq_inst : forall phi Gamma A B rho,
    ty_eq phi Gamma A B -> sat rho phi ->
    ty_eq [] (dctx rho Gamma) (ty_dsubst rho A) (ty_dsubst rho B).
  Parameter Inline tm_eq_inst : forall phi Gamma t u A rho,
    tm_eq phi Gamma t u A -> sat rho phi ->
    tm_eq [] (dctx rho Gamma) (tm_dsubst rho t) (tm_dsubst rho u) (ty_dsubst rho A).
  Parameter Inline wf_ty_subst : forall phi Gamma A, wf_ty phi Gamma A ->
    forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    wf_ty phi Delta (ty_subst tau A).
  Parameter Inline has_ty_subst : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    has_ty phi Delta (tm_subst tau t) (ty_subst tau A).
  Parameter Inline ty_eq_subst : forall phi Gamma A B, ty_eq phi Gamma A B ->
    forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    ty_eq phi Delta (ty_subst tau A) (ty_subst tau B).
  Parameter Inline tm_eq_subst : forall phi Gamma t u A, tm_eq phi Gamma t u A ->
    forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    tm_eq phi Delta (tm_subst tau t) (tm_subst tau u) (ty_subst tau A).
  Parameter Inline ocompty_wf : forall Gamma A, ocompty Gamma A -> wf_ctx [] Gamma /\ wf_ty [] Gamma A.
  Parameter Inline ocomp_typed : forall Gamma A u, ocomp Gamma A u -> has_ty [] Gamma u A.
  Parameter Inline reflect_var : forall Gamma A n,
    ocompty Gamma A -> has_ty [] Gamma (var n) A -> ocomp Gamma A (var n).
  Parameter Inline ocomp_dsubst : forall sigma Gamma A u,
    ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u).
  Parameter Inline ocomp_ren : forall xi Gamma Delta A u,
    ren_ok xi Gamma Delta -> wf_ctx [] Delta -> ocomp Gamma A u ->
    ocomp Delta (ty_ren xi A) (tm_ren xi u).
  Parameter Inline ocompty_ren : forall xi Gamma Delta A,
    ren_ok xi Gamma Delta -> wf_ctx [] Delta -> ocompty Gamma A -> ocompty Delta (ty_ren xi A).
End OpenSubstJudgments.

Module Make (Import R : OpenSubstJudgments).

(** The lemmas of the section below take all of its variables, in their
    order. *)
#[local] Set Default Proof Using "All".

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** * Computable substitutions *)

(** [osub τ Γ Δ]: [τ] sends each variable of [Γ] to a computable term
    of its type's image in [Δ]. *)
Definition osub (tau : nat -> tm) (Gamma Delta : list ty) : Prop :=
  wf_ctx [] Delta /\
  forall n A, in_ctx Gamma n A -> ocomp Delta (ty_subst tau A) (tau n).

Lemma osub_def tau Gamma Delta : osub tau Gamma Delta =
  (wf_ctx [] Delta /\
   forall n A, in_ctx Gamma n A -> ocomp Delta (ty_subst tau A) (tau n)).
Proof. reflexivity. Qed.

(** A computable substitution's target is well formed. *)
Lemma osub_wf tau Gamma Delta : osub tau Gamma Delta -> wf_ctx [] Delta.
Proof. exact (@proj1 _ _). Qed.

(** A membership in an extended context is the new variable or one of
    the context's, shifted. *)
Local Lemma in_ctx_cons_inv B Gamma n A :
  in_ctx (B :: Gamma) n A ->
  (n = 0 /\ A = ty_ren S B) \/
  exists n' A', n = S n' /\ A = ty_ren S A' /\ in_ctx Gamma n' A'.
Proof.
  intros H.
  refine (in_ctx_ind (fun L n A => forall B Gamma, L = B :: Gamma ->
    (n = 0 /\ A = ty_ren S B) \/
    exists n' A', n = S n' /\ A = ty_ren S A' /\ in_ctx Gamma n' A') _ _ _ _ _ H B Gamma eq_refl).
  - intros G C B' G' E; injection E as -> ->; now left.
  - intros G C B' m Hm _ B'' G' E; injection E as -> ->; right; now exists m, C.
Qed.

Lemma osub_ok tau Gamma Delta : osub tau Gamma Delta -> subst_ok [] tau Gamma Delta.
Proof.
  rewrite osub_def, subst_ok_def; intros [_ H] n A Hn; exact (ocomp_typed _ _ _ (H n A Hn)).
Qed.

Lemma osub_dsubst sigma tau Gamma Delta :
  osub tau Gamma Delta ->
  osub (fun n => tm_dsubst sigma (tau n)) (dctx sigma Gamma) (dctx sigma Delta).
Proof.
  rewrite !osub_def; intros [HD H]; split; [exact (wf_ctx_dsubst sigma _ HD) |]; intros n B Hn.
  apply in_ctx_dsubst_inv in Hn as (A & HA & ->).
  rewrite <- ty_dsubst_subst; exact (ocomp_dsubst sigma _ _ _ (H n A HA)).
Qed.

Lemma osub_dlift tau Gamma Delta :
  osub tau Gamma Delta -> osub (dlift tau) (dshift_ctx Gamma) (dshift_ctx Delta).
Proof.
  intros H; rewrite <- !dctx_dshift, dlift_def; exact (osub_dsubst dshift _ _ _ H).
Qed.

Lemma osub_ren xi tau Gamma Delta Delta' :
  osub tau Gamma Delta -> ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
  osub (fun n => tm_ren xi (tau n)) Gamma Delta'.
Proof.
  rewrite !osub_def; intros [_ H] Hxi HD'; split; [exact HD' |]; intros n A Hn.
  rewrite <- ty_ren_subst; exact (ocomp_ren _ _ _ _ _ Hxi HD' (H n A Hn)).
Qed.

(** Under a binder of a computable type, whose variable is reflected. *)
Lemma osub_up tau Gamma Delta B :
  osub tau Gamma Delta -> ocompty Delta (ty_subst tau B) ->
  osub (up tau) (B :: Gamma) (ty_subst tau B :: Delta).
Proof.
  rewrite !osub_def; intros [HD H] HB.
  assert (HD' : wf_ctx [] (ty_subst tau B :: Delta))
    by exact (C_cons _ _ _ HD (proj2 (ocompty_wf _ _ HB))).
  split; [exact HD' |]; intros n A Hn.
  destruct (in_ctx_cons_inv _ _ _ _ Hn) as [[-> ->] | (n' & A' & -> & -> & Hn')];
    rewrite ty_subst_up_shift.
  - rewrite up_0; apply reflect_var; [exact (ocompty_ren _ _ _ _ (ren_ok_shift _ _) HD' HB) |].
    apply T_var; [exact HD' | apply in_here].
  - rewrite up_S; exact (ocomp_ren _ _ _ _ _ (ren_ok_shift _ _) HD' (H _ _ Hn')).
Qed.

Lemma osub_scons tau Gamma Delta B u :
  osub tau Gamma Delta -> ocomp Delta (ty_subst tau B) u ->
  osub (scons u tau) (B :: Gamma) Delta.
Proof.
  rewrite !osub_def; intros [HD H] Hu; split; [exact HD |]; intros n A Hn.
  destruct (in_ctx_cons_inv _ _ _ _ Hn) as [[-> ->] | (n' & A' & -> & -> & Hn')];
    rewrite ty_subst_ren, (ty_subst_ext _ _ tau (scons_S u tau)).
  - rewrite scons_0; exact Hu.
  - rewrite scons_S; now apply H.
Qed.

(** * Judgments at an instance and a typed substitution *)

(** Only the typing of the substitution is used. *)
Section Instances.

Variables (phi : list cof) (Gamma : list ty) (rho : nat -> dim) (tau : nat -> tm)
  (Delta : list ty).
Hypotheses (Hs : sat rho phi) (Hok : subst_ok [] tau (dctx rho Gamma) Delta)
  (HD : wf_ctx [] Delta).

Lemma wf_ty_os A :
  wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst rho A)).
Proof. intros H; exact (wf_ty_subst _ _ _ (wf_ty_inst _ _ _ _ H Hs) _ _ Hok HD). Qed.

Lemma has_ty_os t A :
  has_ty phi Gamma t A ->
  has_ty [] Delta (tm_subst tau (tm_dsubst rho t)) (ty_subst tau (ty_dsubst rho A)).
Proof. intros H; exact (has_ty_subst _ _ _ _ (has_ty_inst _ _ _ _ _ H Hs) _ _ Hok HD). Qed.

Lemma ty_eq_os A B :
  ty_eq phi Gamma A B ->
  ty_eq [] Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst tau (ty_dsubst rho B)).
Proof. intros H; exact (ty_eq_subst _ _ _ _ (ty_eq_inst _ _ _ _ _ H Hs) _ _ Hok HD). Qed.

Lemma tm_eq_os t u A :
  tm_eq phi Gamma t u A ->
  tm_eq [] Delta (tm_subst tau (tm_dsubst rho t)) (tm_subst tau (tm_dsubst rho u))
    (ty_subst tau (ty_dsubst rho A)).
Proof. intros H; exact (tm_eq_subst _ _ _ _ _ (tm_eq_inst _ _ _ _ _ _ H Hs) _ _ Hok HD). Qed.

End Instances.

End Make.
