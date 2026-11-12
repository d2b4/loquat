(** Substitutions of terms whose values are computable, generic over
    the terms, the judgments and the computability of the cubical rows'
    fundamental lemma of open terms: they are stable under substitution
    of dimensions and renaming, extend under a binder of any computable
    type and by a computable term, and a judgment holds of its image
    under an instance of dimensions that satisfies its cofibrations
    followed by a well-typed substitution. As in [ComGlueTyping.v], each
    lemma takes C1a's dimensions and instances, the row's syntax,
    judgments, computability and definitions, and the rules and lemmas
    its proof uses as arguments, every one of them in the order of the
    section below, so that a row takes a lemma as [gen x] with a
    notation [gen] that supplies them. The row's definitions and its
    computations of [up] and [scons] are hypotheses that it proves by
    [eq_refl]; its membership [in_ctx] is given by its constructor
    [in_here] and its induction principle, from which the inversion of
    a membership in an extended context is proved here.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C1c's to C3's [OpenSubst.v]
    (CartesianPiSigma, CartesianGlue, CartesianCircle), written after
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §4,
    the definition of [Γ ⊨ J] (Definition 4.1, p. 16), which quantifies
    over pairs of substitutions forced equal, [I ⊩ σ = τ : Γ]; the
    substitutions here are single ones, since the predicates are unary.

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section OpenSubst.

(** C1a's dimension terms and cofibrations, the shift of dimensions,
    and the instances that satisfy cofibrations. *)
Variables (dim cof : Type) (dshift : nat -> dim) (sat : (nat -> dim) -> list cof -> Prop).

(** The row's syntax, operations, judgments, computability and
    definitions. *)
Variables (ty tm : Type) (var : nat -> tm)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_ren : (nat -> nat) -> ty -> ty) (tm_ren : (nat -> nat) -> tm -> tm)
  (ty_subst : (nat -> tm) -> ty -> ty) (tm_subst : (nat -> tm) -> tm -> tm)
  (dshift_ctx : list ty -> list ty) (dlift up : (nat -> tm) -> nat -> tm)
  (scons : tm -> (nat -> tm) -> nat -> tm)
  (in_ctx : list ty -> nat -> ty -> Prop)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (subst_ok : list cof -> (nat -> tm) -> list ty -> list ty -> Prop)
  (ren_ok : (nat -> nat) -> list ty -> list ty -> Prop)
  (ocompty : list ty -> ty -> Prop) (ocomp : list ty -> ty -> tm -> Prop)
  (osub : (nat -> tm) -> list ty -> list ty -> Prop).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** The row's definitions and computations, which it proves by
    [eq_refl]. *)
Hypotheses
  (dlift_def : forall tau, dlift tau = fun n => tm_dsubst dshift (tau n))
  (up_0 : forall tau, up tau 0 = var 0)
  (up_S : forall tau n, up tau (S n) = tm_ren S (tau n))
  (scons_0 : forall u tau, scons u tau 0 = u)
  (scons_S : forall u tau n, scons u tau (S n) = tau n)
  (subst_ok_def : forall phi tau Gamma Delta, subst_ok phi tau Gamma Delta =
    forall n A, in_ctx Gamma n A -> has_ty phi Delta (tau n) (ty_subst tau A))
  (osub_def : forall tau Gamma Delta, osub tau Gamma Delta =
    (wf_ctx [] Delta /\
     forall n A, in_ctx Gamma n A -> ocomp Delta (ty_subst tau A) (tau n))).

(** The row's membership, by its first constructor and its induction
    principle, and its laws of contexts and substitutions. *)
Hypotheses
  (in_here : forall Gamma A, in_ctx (A :: Gamma) 0 (ty_ren S A))
  (in_ctx_ind : forall P : list ty -> nat -> ty -> Prop,
    (forall Gamma A, P (A :: Gamma) 0 (ty_ren S A)) ->
    (forall Gamma A B n, in_ctx Gamma n A -> P Gamma n A ->
       P (B :: Gamma) (S n) (ty_ren S A)) ->
    forall Gamma n A, in_ctx Gamma n A -> P Gamma n A)
  (in_ctx_dsubst_inv : forall sigma Gamma n B,
    in_ctx (dctx sigma Gamma) n B -> exists A, in_ctx Gamma n A /\ B = ty_dsubst sigma A)
  (dctx_dshift : forall Gamma, dctx dshift Gamma = dshift_ctx Gamma)
  (ren_ok_shift : forall Gamma B, ren_ok S Gamma (B :: Gamma))
  (ty_dsubst_subst : forall A sigma tau,
    ty_dsubst sigma (ty_subst tau A) =
    ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst sigma A))
  (ty_ren_subst : forall A xi tau,
    ty_ren xi (ty_subst tau A) = ty_subst (fun n => tm_ren xi (tau n)) A)
  (ty_subst_ren : forall A tau xi,
    ty_subst tau (ty_ren xi A) = ty_subst (fun n => tau (xi n)) A)
  (ty_subst_ext : forall A tau rho, (forall n, tau n = rho n) -> ty_subst tau A = ty_subst rho A)
  (ty_subst_up_shift : forall tau A, ty_subst (up tau) (ty_ren S A) = ty_ren S (ty_subst tau A)).

(** The row's rules and the lemmas of its judgments and computability
    that the proofs use. *)
Hypotheses
  (C_cons : forall phi Gamma A, wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma))
  (T_var : forall phi Gamma n A, wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A)
  (wf_ctx_dsubst : forall sigma Gamma, wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma))
  (wf_ty_inst : forall phi Gamma A rho,
    wf_ty phi Gamma A -> sat rho phi -> wf_ty [] (dctx rho Gamma) (ty_dsubst rho A))
  (has_ty_inst : forall phi Gamma t A rho,
    has_ty phi Gamma t A -> sat rho phi ->
    has_ty [] (dctx rho Gamma) (tm_dsubst rho t) (ty_dsubst rho A))
  (ty_eq_inst : forall phi Gamma A B rho,
    ty_eq phi Gamma A B -> sat rho phi ->
    ty_eq [] (dctx rho Gamma) (ty_dsubst rho A) (ty_dsubst rho B))
  (tm_eq_inst : forall phi Gamma t u A rho,
    tm_eq phi Gamma t u A -> sat rho phi ->
    tm_eq [] (dctx rho Gamma) (tm_dsubst rho t) (tm_dsubst rho u) (ty_dsubst rho A))
  (wf_ty_subst : forall phi Gamma A tau Delta,
    wf_ty phi Gamma A -> subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    wf_ty phi Delta (ty_subst tau A))
  (has_ty_subst : forall phi Gamma t A tau Delta,
    has_ty phi Gamma t A -> subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    has_ty phi Delta (tm_subst tau t) (ty_subst tau A))
  (ty_eq_subst : forall phi Gamma A B tau Delta,
    ty_eq phi Gamma A B -> subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    ty_eq phi Delta (ty_subst tau A) (ty_subst tau B))
  (tm_eq_subst : forall phi Gamma t u A, tm_eq phi Gamma t u A ->
    forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    tm_eq phi Delta (tm_subst tau t) (tm_subst tau u) (ty_subst tau A))
  (ocompty_wf : forall Gamma A, ocompty Gamma A -> wf_ctx [] Gamma /\ wf_ty [] Gamma A)
  (ocomp_typed : forall Gamma A u, ocomp Gamma A u -> has_ty [] Gamma u A)
  (reflect_var : forall Gamma A n,
    ocompty Gamma A -> has_ty [] Gamma (var n) A -> ocomp Gamma A (var n))
  (ocomp_dsubst : forall sigma Gamma A u,
    ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u))
  (ocomp_ren : forall xi Gamma Delta A u,
    ren_ok xi Gamma Delta -> wf_ctx [] Delta -> ocomp Gamma A u ->
    ocomp Delta (ty_ren xi A) (tm_ren xi u))
  (ocompty_ren : forall xi Gamma Delta A,
    ren_ok xi Gamma Delta -> wf_ctx [] Delta -> ocompty Gamma A -> ocompty Delta (ty_ren xi A)).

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

(** * Computable substitutions *)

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
Proof. intros H; exact (wf_ty_subst _ _ _ _ _ (wf_ty_inst _ _ _ _ H Hs) Hok HD). Qed.

Lemma has_ty_os t A :
  has_ty phi Gamma t A ->
  has_ty [] Delta (tm_subst tau (tm_dsubst rho t)) (ty_subst tau (ty_dsubst rho A)).
Proof. intros H; exact (has_ty_subst _ _ _ _ _ _ (has_ty_inst _ _ _ _ _ H Hs) Hok HD). Qed.

Lemma ty_eq_os A B :
  ty_eq phi Gamma A B ->
  ty_eq [] Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst tau (ty_dsubst rho B)).
Proof. intros H; exact (ty_eq_subst _ _ _ _ _ _ (ty_eq_inst _ _ _ _ _ H Hs) Hok HD). Qed.

Lemma tm_eq_os t u A :
  tm_eq phi Gamma t u A ->
  tm_eq [] Delta (tm_subst tau (tm_dsubst rho t)) (tm_subst tau (tm_dsubst rho u))
    (ty_subst tau (ty_dsubst rho A)).
Proof. intros H; exact (tm_eq_subst _ _ _ _ _ (tm_eq_inst _ _ _ _ _ _ H Hs) _ _ Hok HD). Qed.

End Instances.

End OpenSubst.
