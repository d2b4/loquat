(** Instances and computable substitutions under binders, generic over
    the terms, the judgments and the computability of the cubical rows'
    fundamental lemma of open terms: a judgment's binder of a dimension
    or of a term, after an instance of dimensions and a computable
    substitution, followed by a further substitution of dimensions and
    a renaming, is again an instance and a computable substitution; the
    premises of [com] hold at an instance; and the family of a Π or a Σ
    type whose parts are computable at every instance is computable. As
    in [OpenSubst.v], each lemma takes C1a's dimensions and instances,
    the row's syntax, judgments, computability and definitions, and the
    rules and lemmas its proof uses as arguments, every one of them in
    the order of the section below, so that a row takes a lemma as
    [gen x] with a notation [gen] that supplies them. The row's
    definitions and its computations through [var] and Π types are
    hypotheses that it proves by [eq_refl].

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C1c's to C3's [OpenInstances.v]
    (CartesianPiSigma, CartesianGlue, CartesianCircle). The family of a
    Π or a Σ type follows Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, Remark 4.2 (5) (p. 17), by which the premises
    of the rules for Π and Σ come down to the computability of the
    family's parts at every instance; the laws of binders and of
    [com]'s premises are the rows' own.

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibRen Require Import Renamings.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section OpenInstances.

(** C1a's dimension terms, substitutions, cofibrations, their order,
    and the instances that satisfy cofibrations. *)
Variables (dim cof : Type) (dvar : nat -> dim)
  (dsubst : (nat -> dim) -> dim -> dim)
  (dscons : dim -> (nat -> dim) -> nat -> dim) (dshift : nat -> dim)
  (dup : (nat -> dim) -> nat -> dim)
  (csubst : (nat -> dim) -> cof -> cof) (cshift : cof -> cof)
  (cshift_ctx : list cof -> list cof) (cof_le : list cof -> list cof -> Prop)
  (sat : (nat -> dim) -> list cof -> Prop).

(** The row's syntax, operations, judgments, computability and
    definitions. *)
Variables (ty tm : Type) (var : nat -> tm) (TPi : ty -> ty -> ty)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_ren : (nat -> nat) -> ty -> ty) (tm_ren : (nat -> nat) -> tm -> tm)
  (ty_subst : (nat -> tm) -> ty -> ty) (tm_subst : (nat -> tm) -> tm -> tm)
  (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
  (ty_subst1 : tm -> ty -> ty)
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
  (kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop)
  (ocompty : list ty -> ty -> Prop) (ocomp : list ty -> ty -> tm -> Prop)
  (osub : (nat -> tm) -> list ty -> list ty -> Prop)
  (ocompfam : list ty -> ty -> ty -> Prop).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** The row's definitions and computations, which it proves by
    [eq_refl]. *)
Hypotheses
  (dlift_def : forall tau, dlift tau = fun n => tm_dsubst dshift (tau n))
  (up_0 : forall tau, up tau 0 = var 0)
  (up_S : forall tau n, up tau (S n) = tm_ren S (tau n))
  (tm_dsubst_var : forall sigma n, tm_dsubst sigma (var n) = var n)
  (tm_ren_var : forall xi n, tm_ren xi (var n) = var (xi n))
  (ty_dsubst_pi : forall sigma A B,
    ty_dsubst sigma (TPi A B) = TPi (ty_dsubst sigma A) (ty_dsubst sigma B))
  (ty_ren_pi : forall xi A B,
    ty_ren xi (TPi A B) = TPi (ty_ren xi A) (ty_ren (up_ren xi) B))
  (ty_subst_pi : forall tau A B,
    ty_subst tau (TPi A B) = TPi (ty_subst tau A) (ty_subst (up tau) B))
  (osub_def : forall tau Gamma Delta, osub tau Gamma Delta =
    (wf_ctx [] Delta /\
     forall n A, in_ctx Gamma n A -> ocomp Delta (ty_subst tau A) (tau n)))
  (kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)))
  (ocompfam_def : forall Gamma A B, ocompfam Gamma A B =
    forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    ocompty Delta (ty_ren xi (ty_dsubst rho A)) /\
    (forall a, ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
       ocompty Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))) /\
    (forall a a', ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
       ocomp Delta (ty_ren xi (ty_dsubst rho A)) a' ->
       tm_eq [] Delta a a' (ty_ren xi (ty_dsubst rho A)) ->
       ty_eq [] Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))
         (ty_subst1 a' (ty_ren (up_ren xi) (ty_dsubst rho B))))).

(** C1a's laws of substitutions and instances. *)
Hypotheses
  (dup_dscons : forall rho rho' r n,
    dsubst (dscons r rho') (dup rho n) = dscons r (fun m => dsubst rho' (rho m)) n)
  (sat_shift : forall rho r phi, sat rho phi -> sat (dscons r rho) (cshift_ctx phi))
  (sat_comp : forall rho sigma phi, sat rho phi -> sat (fun n => dsubst sigma (rho n)) phi)
  (sat_le : forall rho phi, sat rho phi -> cof_le [] (map (csubst rho) phi))
  (cof_le_shift : forall phi psi, cof_le psi phi -> cof_le (cshift_ctx psi) (cshift_ctx phi))
  (cof_le_cons : forall phi psi a, cof_le psi phi -> cof_le (a :: psi) (a :: phi)).

(** The row's laws of contexts and substitutions. *)
Hypotheses
  (in_there : forall Gamma A B n, in_ctx Gamma n A -> in_ctx (B :: Gamma) (S n) (ty_ren S A))
  (dctx_id : forall Gamma, dctx dvar Gamma = Gamma)
  (dctx_comp : forall sigma tau Gamma,
    dctx tau (dctx sigma Gamma) = dctx (fun n => dsubst tau (sigma n)) Gamma)
  (dctx_dscons_dshift : forall r rho Gamma,
    dctx (dscons r rho) (dshift_ctx Gamma) = dctx rho Gamma)
  (ty_dsubst_id : forall A, ty_dsubst dvar A = A)
  (ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A)
  (ty_dsubst_dup_dscons : forall rho rho' r B,
    ty_dsubst (dscons r rho') (ty_dsubst (dup rho) B)
    = ty_dsubst (dscons r (fun m => dsubst rho' (rho m))) B)
  (tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t)
  (tm_dsubst_ext : forall t sigma tau,
    (forall n, sigma n = tau n) -> tm_dsubst sigma t = tm_dsubst tau t)
  (tm_dsubst_dscons_dshift : forall r rho t,
    tm_dsubst (dscons r rho) (tm_dsubst dshift t) = tm_dsubst rho t)
  (ty_dsubst_subst : forall A sigma tau,
    ty_dsubst sigma (ty_subst tau A) =
    ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst sigma A))
  (tm_dsubst_subst : forall t sigma tau,
    tm_dsubst sigma (tm_subst tau t) =
    tm_subst (fun n => tm_dsubst sigma (tau n)) (tm_dsubst sigma t))
  (tm_dsubst_ren : forall t sigma xi, tm_dsubst sigma (tm_ren xi t) = tm_ren xi (tm_dsubst sigma t))
  (tm_ren_comp : forall t xi zeta, tm_ren xi (tm_ren zeta t) = tm_ren (fun n => xi (zeta n)) t)
  (tm_ren_ext : forall t xi zeta, (forall n, xi n = zeta n) -> tm_ren xi t = tm_ren zeta t)
  (ty_ren_subst : forall A xi tau,
    ty_ren xi (ty_subst tau A) = ty_subst (fun n => tm_ren xi (tau n)) A)
  (tm_ren_subst : forall t xi tau,
    tm_ren xi (tm_subst tau t) = tm_subst (fun n => tm_ren xi (tau n)) t)
  (ty_subst_ren : forall A tau xi,
    ty_subst tau (ty_ren xi A) = ty_subst (fun n => tau (xi n)) A)
  (ty_subst_ext : forall A tau rho, (forall n, tau n = rho n) -> ty_subst tau A = ty_subst rho A)
  (tm_subst_ext : forall t tau rho, (forall n, tau n = rho n) -> tm_subst tau t = tm_subst rho t)
  (ty_subst1_up : forall v sigma X, ty_subst1 v (ty_subst (up sigma) X) = ty_subst (scons v sigma) X)
  (ty_subst_dsubst1 : forall tau r A,
    ty_subst tau (ty_dsubst1 r A) = ty_dsubst1 r (ty_subst (dlift tau) A))
  (tm_subst_dsubst1 : forall tau r t,
    tm_subst tau (tm_dsubst1 r t) = tm_dsubst1 r (tm_subst (dlift tau) t)).

(** The row's rules and the lemmas of its judgments and computability
    that the proofs use. *)
Hypotheses
  (W_pi : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> wf_ty phi Gamma (TPi A B))
  (wf_pi_inv : forall phi Gamma A B,
    wf_ty phi Gamma (TPi A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B)
  (wf_ctx_dshift : forall phi Gamma,
    wf_ctx phi Gamma -> wf_ctx (cshift_ctx phi) (dshift_ctx Gamma))
  (wf_ctx_cof_weaken : forall phi a Delta, wf_ctx phi Delta -> wf_ctx (a :: phi) Delta)
  (wf_ty_dsubst : forall sigma Gamma A,
    wf_ty [] Gamma A -> wf_ty [] (dctx sigma Gamma) (ty_dsubst sigma A))
  (wf_ty_ren : forall phi Gamma Delta xi A,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta -> wf_ty phi Gamma A ->
    wf_ty phi Delta (ty_ren xi A))
  (wf_ty_cof_le : forall phi Gamma A,
    wf_ty phi Gamma A -> forall psi, cof_le psi phi -> wf_ty psi Gamma A)
  (has_ty_cof_le : forall phi Gamma t A,
    has_ty phi Gamma t A -> forall psi, cof_le psi phi -> has_ty psi Gamma t A)
  (tm_eq_cof_le : forall phi Gamma t u A,
    tm_eq phi Gamma t u A -> forall psi, cof_le psi phi -> tm_eq psi Gamma t u A)
  (subst_ok_dshift : forall phi tau Gamma Delta,
    subst_ok phi tau Gamma Delta ->
    subst_ok (cshift_ctx phi) (dlift tau) (dshift_ctx Gamma) (dshift_ctx Delta))
  (subst_ok_cof : forall phi a tau Gamma Delta,
    subst_ok phi tau Gamma Delta -> subst_ok (a :: phi) tau Gamma Delta)
  (wf_ty_subst : forall phi Gamma A, wf_ty phi Gamma A ->
    forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    wf_ty phi Delta (ty_subst tau A))
  (has_ty_subst : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    has_ty phi Delta (tm_subst tau t) (ty_subst tau A))
  (tm_eq_subst : forall phi Gamma t u A, tm_eq phi Gamma t u A ->
    forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
    tm_eq phi Delta (tm_subst tau t) (tm_subst tau u) (ty_subst tau A))
  (ty_eq_subst1_arg : forall phi Gamma C u u' B,
    wf_ctx phi Gamma -> wf_ty phi (B :: Gamma) C -> has_ty phi Gamma u B ->
    tm_eq phi Gamma u u' B -> ty_eq phi Gamma (ty_subst1 u C) (ty_subst1 u' C))
  (kan_ok_dsubst : forall sigma phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b ->
    kan_ok (map (csubst sigma) phi) (dctx sigma Gamma) (ty_dsubst (dup sigma) A)
      (dsubst sigma r) (dsubst sigma r') (csubst sigma a) (tm_dsubst (dup sigma) t)
      (tm_dsubst sigma b))
  (ocomp_typed : forall Gamma A u, ocomp Gamma A u -> has_ty [] Gamma u A)
  (osub_ok : forall tau Gamma Delta, osub tau Gamma Delta -> subst_ok [] tau Gamma Delta)
  (osub_dsubst : forall sigma tau Gamma Delta,
    osub tau Gamma Delta ->
    osub (fun n => tm_dsubst sigma (tau n)) (dctx sigma Gamma) (dctx sigma Delta))
  (osub_ren : forall xi tau Gamma Delta Delta',
    osub tau Gamma Delta -> ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
    osub (fun n => tm_ren xi (tau n)) Gamma Delta')
  (osub_scons : forall tau Gamma Delta B u,
    osub tau Gamma Delta -> ocomp Delta (ty_subst tau B) u ->
    osub (scons u tau) (B :: Gamma) Delta)
  (wf_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A, wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst rho A)))
  (ocompfam_stage : forall Gamma A B rho,
    ocompfam Gamma A B -> wf_ctx [] (dctx rho Gamma) ->
    ocompty (dctx rho Gamma) (ty_dsubst rho A) /\
    (forall a, ocomp (dctx rho Gamma) (ty_dsubst rho A) a ->
       ocompty (dctx rho Gamma) (ty_subst1 a (ty_dsubst rho B))) /\
    (forall a a', ocomp (dctx rho Gamma) (ty_dsubst rho A) a ->
       ocomp (dctx rho Gamma) (ty_dsubst rho A) a' ->
       tm_eq [] (dctx rho Gamma) a a' (ty_dsubst rho A) ->
       ty_eq [] (dctx rho Gamma) (ty_subst1 a (ty_dsubst rho B))
         (ty_subst1 a' (ty_dsubst rho B)))).

(** * Going under a binder of a dimension *)

(** An instance of a judgment's binder of a dimension, after an
    instance [ρ] and a computable substitution [τ], is an instance
    and a computable substitution of the judgment under the binder. *)
Lemma binder_inst phi Gamma rho tau Delta rho' r :
  sat rho phi -> osub tau (dctx rho Gamma) Delta ->
  sat (dscons r (fun m => dsubst rho' (rho m))) (cshift_ctx phi) /\
  osub (fun n => tm_dsubst rho' (tau n))
    (dctx (dscons r (fun m => dsubst rho' (rho m))) (dshift_ctx Gamma)) (dctx rho' Delta).
Proof.
  intros Hs Hos; split; [now apply sat_shift, sat_comp |].
  rewrite dctx_dscons_dshift, <- dctx_comp; now apply osub_dsubst.
Qed.

Lemma ty_binder_inst r rho' tau rho A :
  ty_dsubst (dscons r rho') (ty_subst (dlift tau) (ty_dsubst (dup rho) A))
  = ty_subst (fun n => tm_dsubst rho' (tau n))
      (ty_dsubst (dscons r (fun m => dsubst rho' (rho m))) A).
Proof.
  rewrite ty_dsubst_subst, ty_dsubst_dup_dscons; apply ty_subst_ext; intros n.
  rewrite dlift_def; apply tm_dsubst_dscons_dshift.
Qed.

Lemma tm_binder_inst r rho' tau rho t :
  tm_dsubst (dscons r rho') (tm_subst (dlift tau) (tm_dsubst (dup rho) t))
  = tm_subst (fun n => tm_dsubst rho' (tau n))
      (tm_dsubst (dscons r (fun m => dsubst rho' (rho m))) t).
Proof.
  rewrite tm_dsubst_subst, tm_dsubst_comp, (tm_dsubst_ext t _ _ (dup_dscons rho rho' r)).
  apply tm_subst_ext; intros n; rewrite dlift_def; apply tm_dsubst_dscons_dshift.
Qed.

(** * A stage of an instance and a substitution *)

(** After an instance [ρ] and a substitution [τ], a substitution of
    dimensions [ρ'] and a renaming [ξ] give the instance [ρ'∘ρ] and the
    substitution [ξ∘ρ'∘τ]. *)
Lemma ty_stage xi rho' tau rho A :
  ty_ren xi (ty_dsubst rho' (ty_subst tau (ty_dsubst rho A)))
  = ty_subst (fun n => tm_ren xi (tm_dsubst rho' (tau n)))
      (ty_dsubst (fun m => dsubst rho' (rho m)) A).
Proof. now rewrite ty_dsubst_subst, ty_dsubst_comp, ty_ren_subst. Qed.

Lemma tm_stage xi rho' tau rho t :
  tm_ren xi (tm_dsubst rho' (tm_subst tau (tm_dsubst rho t)))
  = tm_subst (fun n => tm_ren xi (tm_dsubst rho' (tau n)))
      (tm_dsubst (fun m => dsubst rho' (rho m)) t).
Proof. now rewrite tm_dsubst_subst, tm_dsubst_comp, tm_ren_subst. Qed.

Lemma up_stage xi rho' tau n :
  tm_ren (up_ren xi) (tm_dsubst rho' (up tau n))
  = up (fun n => tm_ren xi (tm_dsubst rho' (tau n))) n.
Proof.
  destruct n as [|n]; [now rewrite !up_0, tm_dsubst_var, tm_ren_var |]; rewrite !up_S.
  rewrite tm_dsubst_ren, !tm_ren_comp; apply tm_ren_ext; now intros [|m].
Qed.

Lemma ty_stage_up xi rho' tau rho B :
  ty_ren (up_ren xi) (ty_dsubst rho' (ty_subst (up tau) (ty_dsubst rho B)))
  = ty_subst (up (fun n => tm_ren xi (tm_dsubst rho' (tau n))))
      (ty_dsubst (fun m => dsubst rho' (rho m)) B).
Proof. rewrite ty_stage; apply ty_subst_ext, up_stage. Qed.

Lemma tm_stage_up xi rho' tau rho t :
  tm_ren (up_ren xi) (tm_dsubst rho' (tm_subst (up tau) (tm_dsubst rho t)))
  = tm_subst (up (fun n => tm_ren xi (tm_dsubst rho' (tau n))))
      (tm_dsubst (fun m => dsubst rho' (rho m)) t).
Proof. rewrite tm_stage; apply tm_subst_ext, up_stage. Qed.

Lemma osub_stage rho tau Gamma Delta rho' xi Delta' :
  osub tau (dctx rho Gamma) Delta -> ren_ok xi (dctx rho' Delta) Delta' ->
  wf_ctx [] Delta' ->
  osub (fun n => tm_ren xi (tm_dsubst rho' (tau n)))
    (dctx (fun m => dsubst rho' (rho m)) Gamma) Delta'.
Proof.
  intros Hos Hxi HD; rewrite <- dctx_comp.
  exact (osub_ren _ _ _ _ _ (osub_dsubst rho' _ _ _ Hos) Hxi HD).
Qed.

(** A computable substitution restricted to the tail of its context. *)
Lemma osub_tail tau A Gamma Delta :
  osub tau (A :: Gamma) Delta -> osub (fun n => tau (S n)) Gamma Delta.
Proof.
  rewrite !osub_def; intros [HD H]; split; [exact HD |]; intros n B Hn.
  pose proof (H _ _ (in_there _ _ A _ Hn)) as H'.
  rewrite ty_subst_ren in H'; exact H'.
Qed.

(** * The premises of [com] at an instance and a substitution *)

Lemma kan_ok_inst_ctx phi Gamma A r r' a t b rho :
  kan_ok phi Gamma A r r' a t b -> sat rho phi ->
  kan_ok [] (dctx rho Gamma) (ty_dsubst (dup rho) A) (dsubst rho r) (dsubst rho r')
    (csubst rho a) (tm_dsubst (dup rho) t) (tm_dsubst rho b).
Proof.
  intros HK Hs; pose proof (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as HK'.
  rewrite kan_ok_def in HK' |- *; destruct HK' as (HA & Ht & Hb & Htb).
  pose proof (sat_le _ _ Hs) as Hle.
  split; [| split; [| split]].
  - exact (wf_ty_cof_le _ _ _ HA _ (cof_le_shift _ _ Hle)).
  - exact (has_ty_cof_le _ _ _ _ Ht _ (cof_le_cons _ _ _ (cof_le_shift _ _ Hle))).
  - exact (has_ty_cof_le _ _ _ _ Hb _ Hle).
  - exact (tm_eq_cof_le _ _ _ _ _ Htb _ (cof_le_cons _ _ _ Hle)).
Qed.

Lemma kan_ok_subst Gamma Delta tau A r r' a t b :
  kan_ok [] Gamma A r r' a t b -> subst_ok [] tau Gamma Delta -> wf_ctx [] Delta ->
  kan_ok [] Delta (ty_subst (dlift tau) A) r r' a (tm_subst (dlift tau) t)
    (tm_subst tau b).
Proof.
  rewrite !kan_ok_def; intros (HA & Ht & Hb & Htb) Hsub HD.
  pose proof (subst_ok_dshift _ _ _ _ Hsub) as Hsub'.
  pose proof (wf_ctx_dshift _ _ HD) as HD'.
  split; [| split; [| split]].
  - exact (wf_ty_subst _ _ _ HA _ _ Hsub' HD').
  - exact (has_ty_subst _ _ _ _ Ht _ _ (subst_ok_cof _ _ _ _ _ Hsub')
             (wf_ctx_cof_weaken _ _ _ HD')).
  - rewrite <- ty_subst_dsubst1; exact (has_ty_subst _ _ _ _ Hb _ _ Hsub HD).
  - rewrite <- ty_subst_dsubst1, <- tm_subst_dsubst1.
    exact (tm_eq_subst _ _ _ _ _ Htb _ _ (subst_ok_cof _ _ _ _ _ Hsub)
             (wf_ctx_cof_weaken _ _ _ HD)).
Qed.

(** * The family of a Π or a Σ type *)

(** A family whose parts are computable at every instance is
    computable, the equality of its instances at equal arguments
    coming from its well-formedness. The hypotheses [IHA] and [IHB] are
    the row's statement of the fundamental lemma for types, [ofund_ty],
    at [A] and at [B]. *)
Lemma ocompfam_inst phi Gamma A B rho tau Delta :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  (forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
     ocompty Delta (ty_subst tau (ty_dsubst rho A))) ->
  (forall rho tau Delta, sat rho phi -> osub tau (dctx rho (A :: Gamma)) Delta ->
     ocompty Delta (ty_subst tau (ty_dsubst rho B))) ->
  sat rho phi -> osub tau (dctx rho Gamma) Delta ->
  ocompfam Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst (up tau) (ty_dsubst rho B)).
Proof.
  rewrite ocompfam_def; intros HA HB IHA IHB Hs Hos rho' xi Delta' Hxi HD.
  pose proof (osub_stage _ _ _ _ _ _ _ Hos Hxi HD) as Hos'.
  pose proof (sat_comp _ rho' _ Hs) as Hs'.
  pose proof Hos as Hos0; rewrite osub_def in Hos0.
  pose proof (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos0) _ (W_pi _ _ _ _ HA HB))
    as Hw.
  pose proof (wf_ty_ren _ _ _ xi _ Hxi HD (wf_ty_dsubst rho' _ _ Hw)) as Hw'.
  rewrite ty_dsubst_pi, ty_subst_pi, ty_dsubst_pi, ty_ren_pi in Hw'.
  apply wf_pi_inv in Hw' as [_ HB'].
  split; [| split].
  - rewrite ty_stage; exact (IHA _ _ _ Hs' Hos').
  - intros a Ha; rewrite ty_stage_up, ty_subst1_up.
    rewrite ty_stage in Ha; exact (IHB _ _ _ Hs' (osub_scons _ _ _ _ _ Hos' Ha)).
  - intros a a' Ha _ Haa.
    exact (ty_eq_subst1_arg _ _ _ _ _ _ HD HB' (ocomp_typed _ _ _ Ha) Haa).
Qed.

(** A computable family at the stage itself. *)
Lemma ocompfam_here Gamma A B :
  ocompfam Gamma A B -> wf_ctx [] Gamma ->
  ocompty Gamma A /\ (forall a, ocomp Gamma A a -> ocompty Gamma (ty_subst1 a B)).
Proof.
  intros H HG; pose proof (ocompfam_stage _ _ _ dvar H) as H'.
  rewrite dctx_id, !ty_dsubst_id in H'; destruct (H' HG) as (H1 & H2 & _); now split.
Qed.

End OpenInstances.
