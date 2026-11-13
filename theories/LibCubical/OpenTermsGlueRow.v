(** The term clause of the fundamental lemma of open terms for the
    rules of Glue types, generic over the terms, the judgments and the
    computability of the cubical rows with Glue types: computability at
    every instance and computable substitution of a Glue type, of
    [glue] and of [unglue], from that of the premises, with the
    premises judged under the type's cofibration taken to an instance
    and substitution under the cofibration's instance. A module type
    [OpenTermsGlueJudgments] holds C1a's cofibrations, their entailment
    and order and the instances that satisfy them, the row's syntax,
    judgments and computability, the row's definitions of [ofund_ty]
    and [ofund_tm] and its computations of substitution through Glue
    types, [glue], [unglue] and the application of an equivalence's
    function, as laws, and the rules and lemmas the proofs use; a
    functor [Make] over it proves the clauses. A rung's
    `RowOpenTermsGlue.v` gives the fields, and its `OpenTermsGlue.v`
    includes [Make] at that row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenTermsGlue.v]
    (CartesianGlue, CartesianCircle), written beside Huber, Canonicity
    for Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.3
    (Soundness, p. 17).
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

(** C1a's dimensions, cofibrations and instances, the row's syntax,
    judgments, computability and definitions, and the laws, rules and
    lemmas the proofs of [Make] use. *)
Module Type OpenTermsGlueJudgments.

  (** C1a's dimension terms and substitutions, cofibrations, their
      substitution, entailment and order, and the instances that satisfy
      them. *)
  Parameter Inline dim cof : Type.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline dsubst : (nat -> dim) -> dim -> dim.
  Parameter Inline csubst : (nat -> dim) -> cof -> cof.
  Parameter Inline entails : list cof -> cof -> Prop.
  Parameter Inline cof_le : list cof -> list cof -> Prop.
  Parameter Inline sat : (nat -> dim) -> list cof -> Prop.

  (** The row's syntax, operations, judgments and computability. *)
  Parameter Inline ty tm : Type.
  Parameter Inline TGlue : cof -> ty -> tm -> ty -> ty.
  Parameter Inline equiv : ty -> ty -> ty.
  Parameter Inline app : tm -> tm -> tm.
  Parameter Inline equiv_fun : tm -> tm.
  Parameter Inline glue : cof -> tm -> tm -> tm.
  Parameter Inline unglue : cof -> tm -> tm -> tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline ty_subst : (nat -> tm) -> ty -> ty.
  Parameter Inline tm_subst : (nat -> tm) -> tm -> tm.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline subst_ok : list cof -> (nat -> tm) -> list ty -> list ty -> Prop.
  Parameter Inline ocompty : list ty -> ty -> Prop.
  Parameter Inline ocomp : list ty -> ty -> tm -> Prop.
  Parameter Inline osub : (nat -> tm) -> list ty -> list ty -> Prop.
  Parameter Inline ofund_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline ofund_tm : list cof -> list ty -> tm -> ty -> Prop.

  (** The row's contexts under a substitution of dimensions. *)
  Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

  (** The row's definitions and computations, which it proves by
      [eq_refl]. *)
  Parameter Inline ty_dsubst_glue : forall sigma a T f B,
    ty_dsubst sigma (TGlue a T f B)
    = TGlue (csubst sigma a) (ty_dsubst sigma T) (tm_dsubst sigma f) (ty_dsubst sigma B).
  Parameter Inline ty_subst_glue : forall tau a T f B,
    ty_subst tau (TGlue a T f B) = TGlue a (ty_subst tau T) (tm_subst tau f) (ty_subst tau B).
  Parameter Inline tm_dsubst_glue : forall sigma a t b,
    tm_dsubst sigma (glue a t b) = glue (csubst sigma a) (tm_dsubst sigma t) (tm_dsubst sigma b).
  Parameter Inline tm_subst_glue : forall tau a t b,
    tm_subst tau (glue a t b) = glue a (tm_subst tau t) (tm_subst tau b).
  Parameter Inline tm_dsubst_unglue : forall sigma a f g,
    tm_dsubst sigma (unglue a f g)
    = unglue (csubst sigma a) (tm_dsubst sigma f) (tm_dsubst sigma g).
  Parameter Inline tm_subst_unglue : forall tau a f g,
    tm_subst tau (unglue a f g) = unglue a (tm_subst tau f) (tm_subst tau g).
  Parameter Inline tm_dsubst_app_fun : forall sigma f t,
    tm_dsubst sigma (app (equiv_fun f) t)
    = app (equiv_fun (tm_dsubst sigma f)) (tm_dsubst sigma t).
  Parameter Inline tm_subst_app_fun : forall tau f t,
    tm_subst tau (app (equiv_fun f) t) = app (equiv_fun (tm_subst tau f)) (tm_subst tau t).
  Parameter Inline ofund_ty_def : forall phi Gamma A, ofund_ty phi Gamma A =
    forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    ocompty Delta (ty_subst tau (ty_dsubst rho A)).
  Parameter Inline ofund_tm_def : forall phi Gamma t A, ofund_tm phi Gamma t A =
    forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    ocompty Delta (ty_subst tau (ty_dsubst rho A)) /\
    ocomp Delta (ty_subst tau (ty_dsubst rho A)) (tm_subst tau (tm_dsubst rho t)).

  (** C1a's laws of cofibrations and instances. *)
  Parameter Inline csubst_comp : forall sigma tau a,
    csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a.
  Parameter Inline sat_le : forall rho phi, sat rho phi -> cof_le [] (map (csubst rho) phi).
  Parameter Inline sat_cons : forall rho phi a,
    sat rho phi -> entails [] (csubst rho a) -> sat rho (a :: phi).
  Parameter Inline sat_comp : forall rho sigma phi,
    sat rho phi -> sat (fun n => dsubst sigma (rho n)) phi.
  Parameter Inline cof_le_cons : forall phi psi a, cof_le psi phi -> cof_le (a :: psi) (a :: phi).

  (** The row's laws of substitution. *)
  Parameter Inline dctx_id : forall Gamma, dctx dvar Gamma = Gamma.
  Parameter Inline ty_dsubst_id : forall A, ty_dsubst dvar A = A.
  Parameter Inline ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A.
  Parameter Inline tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t.
  Parameter Inline ty_dsubst_subst : forall A sigma tau,
    ty_dsubst sigma (ty_subst tau A)
    = ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst sigma A).
  Parameter Inline tm_dsubst_subst : forall t sigma tau,
    tm_dsubst sigma (tm_subst tau t)
    = tm_subst (fun n => tm_dsubst sigma (tau n)) (tm_dsubst sigma t).
  Parameter Inline ty_dsubst_equiv : forall sigma T B,
    ty_dsubst sigma (equiv T B) = equiv (ty_dsubst sigma T) (ty_dsubst sigma B).
  Parameter Inline ty_subst_equiv : forall tau T B,
    ty_subst tau (equiv T B) = equiv (ty_subst tau T) (ty_subst tau B).

  (** The row's rule of formation of Glue types, and the lemmas of its
      judgments that the proofs use. *)
  Parameter Inline W_glue : forall phi Gamma a T f B,
    wf_ty phi Gamma B -> wf_ty (a :: phi) Gamma T -> has_ty (a :: phi) Gamma f (equiv T B) ->
    wf_ty phi Gamma (TGlue a T f B).
  Parameter Inline wf_ctx_cof_weaken : forall phi a Delta,
    wf_ctx phi Delta -> wf_ctx (a :: phi) Delta.
  Parameter Inline has_ty_dsubst_cof : forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
    has_ty (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A).
  Parameter Inline tm_eq_dsubst_cof : forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall sigma,
    tm_eq (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (tm_dsubst sigma u)
      (ty_dsubst sigma A).
  Parameter Inline has_ty_cof_le : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall psi, cof_le psi phi -> has_ty psi Gamma t A.
  Parameter Inline tm_eq_cof_le : forall phi psi Gamma t u A,
    tm_eq phi Gamma t u A -> cof_le psi phi -> tm_eq psi Gamma t u A.
  Parameter Inline has_ty_subst : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    has_ty phi Delta (tm_subst tau t) (ty_subst tau A).
  Parameter Inline tm_eq_subst : forall phi Gamma t u A, tm_eq phi Gamma t u A ->
    forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    tm_eq phi Delta (tm_subst tau t) (tm_subst tau u) (ty_subst tau A).
  Parameter Inline subst_ok_cof : forall phi a tau Gamma Delta,
    subst_ok phi tau Gamma Delta -> subst_ok (a :: phi) tau Gamma Delta.
  Parameter Inline wf_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A, wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst rho A)).

  (** The row's computable substitutions and its computability at Glue
      types, and the lemmas of them that the proofs use. *)
  Parameter Inline osub_wf : forall tau Gamma Delta, osub tau Gamma Delta -> wf_ctx [] Delta.
  Parameter Inline osub_ok : forall tau Gamma Delta,
    osub tau Gamma Delta -> subst_ok [] tau Gamma Delta.
  Parameter Inline osub_dstage : forall rho tau Gamma Delta rho',
    osub tau (dctx rho Gamma) Delta ->
    osub (fun n => tm_dsubst rho' (tau n)) (dctx (fun m => dsubst rho' (rho m)) Gamma)
      (dctx rho' Delta).
  Parameter Inline ofund_ty_stage : forall phi Gamma A rho tau Delta rho',
    ofund_ty phi Gamma A -> sat (fun m => dsubst rho' (rho m)) phi ->
    osub tau (dctx rho Gamma) Delta ->
    ocompty (dctx rho' Delta) (ty_dsubst rho' (ty_subst tau (ty_dsubst rho A))).
  Parameter Inline ocompty_glue : forall Gamma a T f B, ocompty Gamma (TGlue a T f B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TGlue a T f B) /\
    (forall rho, ocompty (dctx rho Gamma) (ty_dsubst rho B)) /\
    (forall rho, entails [] (csubst rho a) ->
       ocompty (dctx rho Gamma) (ty_dsubst rho T) /\
       ocomp (dctx rho Gamma) (equiv (ty_dsubst rho T) (ty_dsubst rho B)) (tm_dsubst rho f)).
  Parameter Inline ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A).
  Parameter Inline ocomp_glue_intro : forall Gamma a T f B t b,
    ocompty Gamma (TGlue a T f B) -> has_ty [a] Gamma t T ->
    tm_eq [a] Gamma (app (equiv_fun f) t) b B ->
    (forall rho, entails [] (csubst rho a) ->
     ocomp (dctx rho Gamma) (ty_dsubst rho T) (tm_dsubst rho t)) ->
    ocomp Gamma B b -> ocomp Gamma (TGlue a T f B) (glue a t b).
  Parameter Inline ocomp_unglue_any : forall Gamma a T f B u,
    ocompty Gamma (TGlue a T f B) -> ocomp Gamma (TGlue a T f B) u ->
    has_ty [a] Gamma f (equiv T B) -> ocomp Gamma B (unglue a f u).
End OpenTermsGlueJudgments.

Module Make (Import R : OpenTermsGlueJudgments).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** * Judgments under a cofibration *)

(** A judgment under [a] and [φ] holds, at an instance satisfying [φ]
    and a computable substitution, under the instance of [a]. *)
Local Lemma has_ty_os_cof phi a Gamma rho tau Delta t A :
  sat rho phi -> osub tau (dctx rho Gamma) Delta -> has_ty (a :: phi) Gamma t A ->
  has_ty [csubst rho a] Delta (tm_subst tau (tm_dsubst rho t)) (ty_subst tau (ty_dsubst rho A)).
Proof.
  intros Hs Hos H.
  pose proof (has_ty_cof_le _ _ _ _ (has_ty_dsubst_cof _ _ _ _ H rho) _
                (cof_le_cons _ _ _ (sat_le _ _ Hs))) as H'.
  exact (has_ty_subst _ _ _ _ H' _ _ (subst_ok_cof _ _ _ _ _ (osub_ok _ _ _ Hos))
           (wf_ctx_cof_weaken _ _ _ (osub_wf _ _ _ Hos))).
Qed.

Local Lemma tm_eq_os_cof phi a Gamma rho tau Delta t u A :
  sat rho phi -> osub tau (dctx rho Gamma) Delta -> tm_eq (a :: phi) Gamma t u A ->
  tm_eq [csubst rho a] Delta (tm_subst tau (tm_dsubst rho t)) (tm_subst tau (tm_dsubst rho u))
    (ty_subst tau (ty_dsubst rho A)).
Proof.
  intros Hs Hos H.
  pose proof (tm_eq_cof_le _ _ _ _ _ _ (tm_eq_dsubst_cof _ _ _ _ _ H rho)
                (cof_le_cons _ _ _ (sat_le _ _ Hs))) as H'.
  exact (tm_eq_subst _ _ _ _ _ H' _ _ (subst_ok_cof _ _ _ _ _ (osub_ok _ _ _ Hos))
           (wf_ctx_cof_weaken _ _ _ (osub_wf _ _ _ Hos))).
Qed.

(** At a stage where the instance of [a] holds, the instance satisfies
    [a] and [φ]. *)
Local Lemma sat_stage_cof phi a rho rho' :
  sat rho phi -> entails [] (csubst rho' (csubst rho a)) ->
  sat (fun m => dsubst rho' (rho m)) (a :: phi).
Proof.
  intros Hs Ha; apply sat_cons; [exact (sat_comp _ _ _ Hs) |].
  rewrite <- csubst_comp; exact Ha.
Qed.

(** * Formation *)

Lemma ofund_ty_glue phi Gamma a T f B :
  wf_ty phi Gamma B -> wf_ty (a :: phi) Gamma T -> has_ty (a :: phi) Gamma f (equiv T B) ->
  ofund_ty phi Gamma B -> ofund_ty (a :: phi) Gamma T -> ofund_tm (a :: phi) Gamma f (equiv T B) ->
  ofund_ty phi Gamma (TGlue a T f B).
Proof.
  intros HB HT Hf IHB IHT IHf; rewrite ofund_ty_def in IHB |- *; rewrite ofund_tm_def in IHf.
  intros rho tau Delta Hs Hos.
  pose proof (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (osub_wf _ _ _ Hos) _
                (W_glue _ _ _ _ _ _ HB HT Hf)) as Hw.
  rewrite ty_dsubst_glue, ty_subst_glue in Hw |- *; apply ocompty_glue.
  split; [exact (osub_wf _ _ _ Hos) | split; [exact Hw | split]].
  - intros rho'; apply ocompty_dsubst; exact (IHB rho tau Delta Hs Hos).
  - intros rho' Ha.
    pose proof (sat_stage_cof _ _ _ _ Hs Ha) as Hs'.
    split; [exact (ofund_ty_stage _ _ _ _ _ _ _ IHT Hs' Hos) |].
    destruct (IHf _ _ _ Hs' (osub_dstage _ _ _ _ rho' Hos)) as [_ K].
    rewrite !ty_dsubst_subst, !ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp.
    rewrite ty_dsubst_equiv, ty_subst_equiv in K; exact K.
Qed.

(** * Introduction and elimination *)

Lemma ofund_tm_glue phi Gamma a T f B t u :
  wf_ty phi Gamma (TGlue a T f B) -> has_ty (a :: phi) Gamma t T ->
  tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
  ofund_ty phi Gamma (TGlue a T f B) -> ofund_tm phi Gamma u B -> ofund_tm (a :: phi) Gamma t T ->
  ofund_tm phi Gamma (glue a t u) (TGlue a T f B).
Proof.
  intros Hw Ht Htu IHG IHu IHt; rewrite ofund_ty_def in IHG; rewrite !ofund_tm_def in IHu, IHt |- *.
  intros rho tau Delta Hs Hos.
  pose proof (IHG _ _ _ Hs Hos) as HG.
  split; [exact HG |].
  rewrite ty_dsubst_glue, ty_subst_glue in HG |- *; rewrite tm_dsubst_glue, tm_subst_glue.
  apply ocomp_glue_intro; [exact HG | exact (has_ty_os_cof _ _ _ _ _ _ _ _ Hs Hos Ht) | | |
    exact (proj2 (IHu _ _ _ Hs Hos))].
  - pose proof (tm_eq_os_cof _ _ _ _ _ _ _ _ _ Hs Hos Htu) as H.
    rewrite tm_dsubst_app_fun, tm_subst_app_fun in H; exact H.
  - intros rho' Ha.
    pose proof (sat_stage_cof _ _ _ _ Hs Ha) as Hs'.
    destruct (IHt _ _ _ Hs' (osub_dstage _ _ _ _ rho' Hos)) as [_ K].
    rewrite ty_dsubst_subst, ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp; exact K.
Qed.

Lemma ofund_tm_unglue phi Gamma a T f B g :
  has_ty (a :: phi) Gamma f (equiv T B) -> ofund_tm phi Gamma g (TGlue a T f B) ->
  ofund_tm phi Gamma (unglue a f g) B.
Proof.
  intros Hf IHg; rewrite !ofund_tm_def in IHg |- *; intros rho tau Delta Hs Hos.
  destruct (IHg _ _ _ Hs Hos) as [HG Hg].
  rewrite ty_dsubst_glue, ty_subst_glue in HG, Hg; rewrite tm_dsubst_unglue, tm_subst_unglue.
  split.
  - destruct (proj1 (ocompty_glue _ _ _ _ _) HG) as (_ & _ & HB & _).
    specialize (HB dvar); rewrite dctx_id, ty_dsubst_id in HB; exact HB.
  - apply (ocomp_unglue_any _ _ _ _ _ _ HG Hg).
    pose proof (has_ty_os_cof _ _ _ _ _ _ _ _ Hs Hos Hf) as H.
    rewrite ty_dsubst_equiv, ty_subst_equiv in H; exact H.
Qed.

End Make.
