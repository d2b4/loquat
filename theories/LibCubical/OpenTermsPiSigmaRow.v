(** The term clause of the cubical rows' fundamental lemma of open
    terms for the rules of Π, Σ and path types and of [com], generic
    over the terms, the judgments and the computability: computability
    at every instance and computable substitution ([ofund_tm]) of the
    conclusion from that of the premises, for [λ], application, pairs,
    projections, path abstraction and application, and [com]. A module
    type [OpenTermsPiSigmaJudgments] holds C1a's dimensions,
    cofibrations and instances, the row's syntax, judgments,
    computability and definitions, its computations of substitution
    through these terms, as laws, and the laws, rules and lemmas the
    proofs use; a functor [Make] over it proves the theorems. A rung's
    `RowOpenTermsPiSigma.v` gives the fields, and its
    `OpenTermsPiSigma.v` includes [Make] at that row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenTermsPiSigma.v]
    (CartesianGlue, CartesianCircle), written after C1c's
    [OpenFundamental.v] (CartesianPiSigma), and through it Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.3
    (Soundness, p. 17).
    Theorem 4.3's [Γ ⊨ J] (Definition 4.1, p. 16) relates the images
    under two substitutions forced equal; the clauses here are unary,
    at one computable substitution. Folded from two section files of
    the shared library, `OpenTermsPiSigma.v` and `OpenTermsPathCom.v`,
    into this functor on 2026-11-13 (owner decision of that day,
    decisions.md); the module type and functor follow the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibRen Require Import Renamings.
Import ListNotations.

(** C1a's dimensions, cofibrations and instances, the row's syntax,
    judgments, computability and definitions, and the laws, rules and
    lemmas the proofs of [Make] use. *)
Module Type OpenTermsPiSigmaJudgments.
  (** C1a's dimension terms and substitutions, cofibrations, their
      substitution and entailment, and the instances that satisfy them. *)
  Parameter Inline dim cof : Type.
  Parameter Inline dsubst : (nat -> dim) -> dim -> dim.
  Parameter Inline sat : (nat -> dim) -> list cof -> Prop.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline d0 d1 : dim.
  Parameter Inline dscons : dim -> (nat -> dim) -> nat -> dim.
  Parameter Inline dup : (nat -> dim) -> nat -> dim.
  Parameter Inline csubst : (nat -> dim) -> cof -> cof.
  Parameter Inline cshift : cof -> cof.
  Parameter Inline cshift_ctx : list cof -> list cof.
  Parameter Inline entails : list cof -> cof -> Prop.

  (** The row's syntax, operations, judgments, computability and
      definitions. *)
  Parameter Inline ty tm : Type.
  Parameter Inline TPi TSigma : ty -> ty -> ty.
  Parameter Inline lam : tm -> tm.
  Parameter Inline app pair : tm -> tm -> tm.
  Parameter Inline fst snd : tm -> tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline ty_subst : (nat -> tm) -> ty -> ty.
  Parameter Inline tm_subst : (nat -> tm) -> tm -> tm.
  Parameter Inline ty_subst1 : tm -> ty -> ty.
  Parameter Inline tm_subst1 : tm -> tm -> tm.
  Parameter Inline up : (nat -> tm) -> nat -> tm.
  Parameter Inline scons : tm -> (nat -> tm) -> nat -> tm.
  Parameter Inline in_ctx : list ty -> nat -> ty -> Prop.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline subst_ok : list cof -> (nat -> tm) -> list ty -> list ty -> Prop.
  Parameter Inline ren_ok : (nat -> nat) -> list ty -> list ty -> Prop.
  Parameter Inline ocompty : list ty -> ty -> Prop.
  Parameter Inline ocomp : list ty -> ty -> tm -> Prop.
  Parameter Inline osub : (nat -> tm) -> list ty -> list ty -> Prop.
  Parameter Inline ocompfam : list ty -> ty -> ty -> Prop.
  Parameter Inline ofund_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline ofund_tm : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline TPath : ty -> tm -> tm -> ty.
  Parameter Inline plam : tm -> tm.
  Parameter Inline papp : tm -> dim -> tm.
  Parameter Inline com : ty -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline tm_dsubst1 : dim -> tm -> tm.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline dlift : (nat -> tm) -> nat -> tm.
  Parameter Inline kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop.
  Parameter Inline ocomp_on : cof -> list ty -> ty -> tm -> Prop.

  (** The row's contexts under a substitution of dimensions. *)
  Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

  (** The row's definitions and computations, which the row proves by
      [eq_refl]. *)
  Parameter Inline ty_dsubst_pi : forall sigma A B,
    ty_dsubst sigma (TPi A B) = TPi (ty_dsubst sigma A) (ty_dsubst sigma B).
  Parameter Inline ty_subst_pi : forall tau A B,
    ty_subst tau (TPi A B) = TPi (ty_subst tau A) (ty_subst (up tau) B).
  Parameter Inline ty_dsubst_sigma : forall sigma A B,
    ty_dsubst sigma (TSigma A B) = TSigma (ty_dsubst sigma A) (ty_dsubst sigma B).
  Parameter Inline ty_subst_sigma : forall tau A B,
    ty_subst tau (TSigma A B) = TSigma (ty_subst tau A) (ty_subst (up tau) B).
  Parameter Inline tm_dsubst_lam : forall sigma t,
    tm_dsubst sigma (lam t) = lam (tm_dsubst sigma t).
  Parameter Inline tm_subst_lam : forall tau t, tm_subst tau (lam t) = lam (tm_subst (up tau) t).
  Parameter Inline tm_ren_lam : forall xi t, tm_ren xi (lam t) = lam (tm_ren (up_ren xi) t).
  Parameter Inline tm_dsubst_app : forall sigma t u,
    tm_dsubst sigma (app t u) = app (tm_dsubst sigma t) (tm_dsubst sigma u).
  Parameter Inline tm_subst_app : forall tau t u,
    tm_subst tau (app t u) = app (tm_subst tau t) (tm_subst tau u).
  Parameter Inline tm_dsubst_pair : forall sigma u v,
    tm_dsubst sigma (pair u v) = pair (tm_dsubst sigma u) (tm_dsubst sigma v).
  Parameter Inline tm_subst_pair : forall tau u v,
    tm_subst tau (pair u v) = pair (tm_subst tau u) (tm_subst tau v).
  Parameter Inline tm_dsubst_fst : forall sigma t,
    tm_dsubst sigma (fst t) = fst (tm_dsubst sigma t).
  Parameter Inline tm_subst_fst : forall tau t, tm_subst tau (fst t) = fst (tm_subst tau t).
  Parameter Inline tm_dsubst_snd : forall sigma t,
    tm_dsubst sigma (snd t) = snd (tm_dsubst sigma t).
  Parameter Inline tm_subst_snd : forall tau t, tm_subst tau (snd t) = snd (tm_subst tau t).
  Parameter Inline osub_def : forall tau Gamma Delta, osub tau Gamma Delta =
    (wf_ctx [] Delta /\
     forall n A, in_ctx Gamma n A -> ocomp Delta (ty_subst tau A) (tau n)).
  Parameter Inline ofund_ty_def : forall phi Gamma A, ofund_ty phi Gamma A =
    forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    ocompty Delta (ty_subst tau (ty_dsubst rho A)).
  Parameter Inline ofund_tm_def : forall phi Gamma t A, ofund_tm phi Gamma t A =
    forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    ocompty Delta (ty_subst tau (ty_dsubst rho A)) /\
    ocomp Delta (ty_subst tau (ty_dsubst rho A)) (tm_subst tau (tm_dsubst rho t)).
  Parameter Inline ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A.
  Parameter Inline ty_dsubst_path : forall sigma A a0 a1,
    ty_dsubst sigma (TPath A a0 a1)
    = TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1).
  Parameter Inline ty_subst_path : forall tau A a0 a1,
    ty_subst tau (TPath A a0 a1)
    = TPath (ty_subst (dlift tau) A) (tm_subst tau a0) (tm_subst tau a1).
  Parameter Inline tm_dsubst_plam : forall sigma t,
    tm_dsubst sigma (plam t) = plam (tm_dsubst (dup sigma) t).
  Parameter Inline tm_subst_plam : forall tau t,
    tm_subst tau (plam t) = plam (tm_subst (dlift tau) t).
  Parameter Inline tm_dsubst_papp : forall sigma t r,
    tm_dsubst sigma (papp t r) = papp (tm_dsubst sigma t) (dsubst sigma r).
  Parameter Inline tm_subst_papp : forall tau t r,
    tm_subst tau (papp t r) = papp (tm_subst tau t) r.
  Parameter Inline tm_dsubst_com : forall sigma A r r' a t b,
    tm_dsubst sigma (com A r r' a t b)
    = com (ty_dsubst (dup sigma) A) (dsubst sigma r) (dsubst sigma r') (csubst sigma a)
        (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
  Parameter Inline tm_subst_com : forall tau A r r' a t b,
    tm_subst tau (com A r r' a t b)
    = com (ty_subst (dlift tau) A) r r' a (tm_subst (dlift tau) t) (tm_subst tau b).
  Parameter Inline kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)).
  Parameter Inline ocomp_on_def : forall a Gamma A t, ocomp_on a Gamma A t =
    (forall rho, entails [] (csubst rho a) ->
     ocomp (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho t)).

  (** C1a's laws of substitutions and instances. *)
  Parameter Inline sat_comp : forall rho sigma phi,
    sat rho phi -> sat (fun n => dsubst sigma (rho n)) phi.
  Parameter Inline sat_up : forall rho phi, sat rho phi -> sat (dup rho) (cshift_ctx phi).
  Parameter Inline sat_cons : forall rho phi a,
    sat rho phi -> entails [] (csubst rho a) -> sat rho (a :: phi).
  Parameter Inline csubst_comp : forall sigma tau a,
    csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a.
  Parameter Inline csubst_up_shift : forall sigma a,
    csubst (dup sigma) (cshift a) = cshift (csubst sigma a).

  (** The row's laws of substitution and of its instances under a binder
      of a dimension. *)
  Parameter Inline ty_stage : forall xi rho' tau rho A,
    ty_ren xi (ty_dsubst rho' (ty_subst tau (ty_dsubst rho A)))
    = ty_subst (fun n => tm_ren xi (tm_dsubst rho' (tau n)))
        (ty_dsubst (fun m => dsubst rho' (rho m)) A).
  Parameter Inline ty_stage_up : forall xi rho' tau rho B,
    ty_ren (up_ren xi) (ty_dsubst rho' (ty_subst (up tau) (ty_dsubst rho B)))
    = ty_subst (up (fun n => tm_ren xi (tm_dsubst rho' (tau n))))
        (ty_dsubst (fun m => dsubst rho' (rho m)) B).
  Parameter Inline tm_stage_up : forall xi rho' tau rho t,
    tm_ren (up_ren xi) (tm_dsubst rho' (tm_subst (up tau) (tm_dsubst rho t)))
    = tm_subst (up (fun n => tm_ren xi (tm_dsubst rho' (tau n))))
        (tm_dsubst (fun m => dsubst rho' (rho m)) t).
  Parameter Inline ty_subst1_up : forall v sigma X,
    ty_subst1 v (ty_subst (up sigma) X) = ty_subst (scons v sigma) X.
  Parameter Inline tm_subst1_up : forall v sigma t,
    tm_subst1 v (tm_subst (up sigma) t) = tm_subst (scons v sigma) t.
  Parameter Inline ty_dsubst_subst1 : forall sigma u C,
    ty_dsubst sigma (ty_subst1 u C) = ty_subst1 (tm_dsubst sigma u) (ty_dsubst sigma C).
  Parameter Inline ty_subst_subst1 : forall tau u C,
    ty_subst tau (ty_subst1 u C) = ty_subst1 (tm_subst tau u) (ty_subst (up tau) C).
  Parameter Inline dctx_id : forall Gamma, dctx dvar Gamma = Gamma.
  Parameter Inline dctx_comp : forall sigma tau Gamma,
    dctx tau (dctx sigma Gamma) = dctx (fun n => dsubst tau (sigma n)) Gamma.
  Parameter Inline dshift_ctx_dsubst : forall sigma Gamma,
    dshift_ctx (dctx sigma Gamma) = dctx (dup sigma) (dshift_ctx Gamma).
  Parameter Inline dshift_ctx_dsubst1 : forall r Gamma,
    dctx (dscons r dvar) (dshift_ctx Gamma) = Gamma.
  Parameter Inline ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A.
  Parameter Inline tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t.
  Parameter Inline tm_dsubst_id : forall t, tm_dsubst dvar t = t.
  Parameter Inline ty_dsubst_subst : forall A sigma tau,
    ty_dsubst sigma (ty_subst tau A) =
    ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst sigma A).
  Parameter Inline tm_dsubst_subst : forall t sigma tau,
    tm_dsubst sigma (tm_subst tau t) =
    tm_subst (fun n => tm_dsubst sigma (tau n)) (tm_dsubst sigma t).
  Parameter Inline ty_dsubst_dsubst1 : forall sigma r A,
    ty_dsubst sigma (ty_dsubst1 r A) = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A).
  Parameter Inline ty_subst_dsubst1 : forall tau r A,
    ty_subst tau (ty_dsubst1 r A) = ty_dsubst1 r (ty_subst (dlift tau) A).
  Parameter Inline ty_binder_inst : forall r rho' tau rho A,
    ty_dsubst (dscons r rho') (ty_subst (dlift tau) (ty_dsubst (dup rho) A))
    = ty_subst (fun n => tm_dsubst rho' (tau n))
        (ty_dsubst (dscons r (fun m => dsubst rho' (rho m))) A).
  Parameter Inline tm_binder_inst : forall r rho' tau rho t,
    tm_dsubst (dscons r rho') (tm_subst (dlift tau) (tm_dsubst (dup rho) t))
    = tm_subst (fun n => tm_dsubst rho' (tau n))
        (tm_dsubst (dscons r (fun m => dsubst rho' (rho m))) t).
  Parameter Inline binder_inst : forall phi Gamma rho tau Delta rho' r,
    sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    sat (dscons r (fun m => dsubst rho' (rho m))) (cshift_ctx phi) /\
    osub (fun n => tm_dsubst rho' (tau n))
      (dctx (dscons r (fun m => dsubst rho' (rho m))) (dshift_ctx Gamma)) (dctx rho' Delta).

  (** The row's rules, the lemmas of its judgments under computable
      substitutions, and its computability at path types and of [com] and
      the lemmas of it that the proofs use. *)
  Parameter Inline T_lam : forall phi Gamma A B t,
    wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B -> has_ty phi Gamma (lam t) (TPi A B).
  Parameter Inline T_pair : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) -> has_ty phi Gamma (pair u v) (TSigma A B).
  Parameter Inline C_cons : forall phi Gamma A,
    wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma).
  Parameter Inline E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A.
  Parameter Inline E_app_beta : forall phi Gamma A B t u,
    wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B -> has_ty phi Gamma u A ->
    tm_eq phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B).
  Parameter Inline tm_eq_has_ty : forall phi Gamma t u A,
    tm_eq phi Gamma t u A -> has_ty phi Gamma t A /\ has_ty phi Gamma u A.
  Parameter Inline has_ty_wf_ty : forall phi Gamma t A, has_ty phi Gamma t A -> wf_ty phi Gamma A.
  Parameter Inline wf_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A, wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst rho A)).
  Parameter Inline has_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall t A, has_ty phi Gamma t A ->
    has_ty [] Delta (tm_subst tau (tm_dsubst rho t)) (ty_subst tau (ty_dsubst rho A)).
  Parameter Inline subst_ok_up : forall phi tau Gamma Delta B,
    subst_ok phi tau Gamma Delta -> wf_ctx phi (ty_subst tau B :: Delta) ->
    subst_ok phi (up tau) (B :: Gamma) (ty_subst tau B :: Delta).
  Parameter Inline osub_ok : forall tau Gamma Delta,
    osub tau Gamma Delta -> subst_ok [] tau Gamma Delta.
  Parameter Inline osub_stage : forall rho tau Gamma Delta rho' xi Delta',
    osub tau (dctx rho Gamma) Delta -> ren_ok xi (dctx rho' Delta) Delta' -> wf_ctx [] Delta' ->
    osub (fun n => tm_ren xi (tm_dsubst rho' (tau n)))
      (dctx (fun m => dsubst rho' (rho m)) Gamma) Delta'.
  Parameter Inline osub_scons : forall tau Gamma Delta B u,
    osub tau Gamma Delta -> ocomp Delta (ty_subst tau B) u -> osub (scons u tau) (B :: Gamma) Delta.
  Parameter Inline ocompfam_inst : forall phi Gamma A B rho tau Delta,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    ofund_ty phi Gamma A -> ofund_ty phi (A :: Gamma) B ->
    sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    ocompfam Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst (up tau) (ty_dsubst rho B)).
  Parameter Inline ocompfam_here : forall Gamma A B, ocompfam Gamma A B -> wf_ctx [] Gamma ->
    ocompty Gamma A /\ (forall a, ocomp Gamma A a -> ocompty Gamma (ty_subst1 a B)).
  Parameter Inline ocompty_pi : forall Gamma A B, ocompty Gamma (TPi A B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TPi A B) /\ ocompfam Gamma A B.
  Parameter Inline ocomp_pi : forall Gamma A B u, ocomp Gamma (TPi A B) u <->
    has_ty [] Gamma u (TPi A B) /\
    (forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
     forall a, ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
     ocomp Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))
       (app (tm_ren xi (tm_dsubst rho u)) a)).
  Parameter Inline ocompty_sigma : forall Gamma A B, ocompty Gamma (TSigma A B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TSigma A B) /\ ocompfam Gamma A B.
  Parameter Inline ocomp_pair : forall Delta A B u v,
    ocompty Delta (TSigma A B) -> ocomp Delta A u -> ocomp Delta (ty_subst1 u B) v ->
    ocomp Delta (TSigma A B) (pair u v).
  Parameter Inline ocomp_proj : forall Gamma A B u, ocomp Gamma (TSigma A B) u ->
    ocomp Gamma A (fst u) /\ ocomp Gamma (ty_subst1 (fst u) B) (snd u).
  Parameter Inline ocomp_app_here : forall Gamma A B u a,
    wf_ctx [] Gamma -> ocomp Gamma (TPi A B) u -> ocomp Gamma A a ->
    ocomp Gamma (ty_subst1 a B) (app u a).
  Parameter Inline ocomp_typed : forall Gamma A u, ocomp Gamma A u -> has_ty [] Gamma u A.
  Parameter Inline ocomp_tm_eq : forall Gamma A u v,
    ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A -> has_ty [] Gamma v A ->
    ocomp Gamma A v.
  Parameter Inline T_plam : forall phi Gamma A t a0 a1,
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
    tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
    tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
    has_ty phi Gamma (plam t) (TPath A a0 a1).
  Parameter Inline osub_dlift : forall tau Gamma Delta,
    osub tau Gamma Delta -> osub (dlift tau) (dshift_ctx Gamma) (dshift_ctx Delta).
  Parameter Inline osub_dsubst : forall sigma tau Gamma Delta,
    osub tau Gamma Delta ->
    osub (fun n => tm_dsubst sigma (tau n)) (dctx sigma Gamma) (dctx sigma Delta).
  Parameter Inline kan_ok_inst_ctx : forall phi Gamma A r r' a t b rho,
    kan_ok phi Gamma A r r' a t b -> sat rho phi ->
    kan_ok [] (dctx rho Gamma) (ty_dsubst (dup rho) A) (dsubst rho r) (dsubst rho r')
      (csubst rho a) (tm_dsubst (dup rho) t) (tm_dsubst rho b).
  Parameter Inline kan_ok_subst : forall Gamma Delta tau A r r' a t b,
    kan_ok [] Gamma A r r' a t b -> subst_ok [] tau Gamma Delta -> wf_ctx [] Delta ->
    kan_ok [] Delta (ty_subst (dlift tau) A) r r' a (tm_subst (dlift tau) t) (tm_subst tau b).
  Parameter Inline ocompty_path : forall Gamma B a0 a1, ocompty Gamma (TPath B a0 a1) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TPath B a0 a1) /\
    (forall rho r, ocompty (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
    ocomp Gamma (ty_dsubst1 d0 B) a0 /\ ocomp Gamma (ty_dsubst1 d1 B) a1.
  Parameter Inline ocomp_path : forall Gamma B a0 a1 u, ocomp Gamma (TPath B a0 a1) u <->
    has_ty [] Gamma u (TPath B a0 a1) /\
    (forall rho r,
     ocomp (dctx rho Gamma) (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r)).
  Parameter Inline ocomp_plam : forall Delta A a0 a1 t,
    wf_ctx [] Delta -> has_ty [] Delta (plam t) (TPath A a0 a1) ->
    (forall rho r,
     ocompty (dctx rho Delta) (ty_dsubst (dscons r rho) A) /\
     ocomp (dctx rho Delta) (ty_dsubst (dscons r rho) A) (tm_dsubst (dscons r rho) t)) ->
    ocompty Delta (TPath A a0 a1) /\ ocomp Delta (TPath A a0 a1) (plam t).
  Parameter Inline ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A).
  Parameter Inline ocomp_com : forall Gamma A r r' a t b,
    wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
    ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
    ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b).
End OpenTermsPiSigmaJudgments.

Module Make (Import R : OpenTermsPiSigmaJudgments).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** A computable substitution's target is well formed. *)
Local Lemma osub_wf tau Gamma Delta : osub tau Gamma Delta -> wf_ctx [] Delta.
Proof. rewrite osub_def; exact (@proj1 _ _). Qed.

(** * Π *)

Lemma ofund_tm_lam phi Gamma A B t :
  wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B ->
  ofund_ty phi Gamma A -> ofund_tm phi (A :: Gamma) t B ->
  ofund_tm phi Gamma (lam t) (TPi A B).
Proof.
  intros HA Ht IHA IHt; rewrite ofund_tm_def in IHt |- *.
  intros rho tau Delta Hs Hos; pose proof (osub_wf _ _ _ Hos) as HD.
  pose proof (has_ty_wf_ty _ _ _ _ Ht) as HB.
  pose proof (has_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) HD _ _ (T_lam _ _ _ _ _ HA Ht)) as Hl.
  rewrite tm_dsubst_lam, tm_subst_lam, ty_dsubst_pi, ty_subst_pi in Hl |- *.
  split.
  { apply ocompty_pi; split; [exact HD | split; [exact (has_ty_wf_ty _ _ _ _ Hl) |]].
    apply (ocompfam_inst _ _ _ _ _ _ _ HA HB IHA); [| exact Hs | exact Hos].
    rewrite ofund_ty_def; intros rho0 tau0 Delta0 Hs0 Hos0.
    exact (proj1 (IHt rho0 tau0 Delta0 Hs0 Hos0)). }
  apply ocomp_pi; split; [exact Hl |]; intros rho' xi Delta' Hxi HD' a Ha.
  pose proof (osub_stage _ _ _ _ _ _ _ Hos Hxi HD') as Hos'.
  pose proof (sat_comp _ rho' _ Hs) as Hs'.
  rewrite tm_dsubst_lam, tm_ren_lam, ty_stage_up, tm_stage_up, ty_subst1_up.
  rewrite ty_stage in Ha.
  destruct (IHt _ _ _ Hs' (osub_scons _ _ _ _ _ Hos' Ha)) as [HT Hb].
  pose proof (wf_ty_os _ _ _ _ _ Hs' (osub_ok _ _ _ Hos') HD' _ HA) as HA'.
  pose proof (has_ty_os phi (A :: Gamma) _ _ _ Hs' (subst_ok_up _ _ _ _ _ (osub_ok _ _ _ Hos')
                (C_cons _ _ _ HD' HA')) (C_cons _ _ _ HD' HA') _ _ Ht) as Ht'.
  pose proof (E_app_beta _ _ _ _ _ _ HA' Ht' (ocomp_typed _ _ _ Ha)) as Hbeta.
  rewrite tm_subst1_up, ty_subst1_up in Hbeta.
  apply ocomp_tm_eq with (tm_subst (scons a (fun n => tm_ren xi (tm_dsubst rho' (tau n))))
                            (tm_dsubst (fun m => dsubst rho' (rho m)) t));
    [exact HT | exact Hb | apply E_sym, Hbeta | exact (proj1 (tm_eq_has_ty _ _ _ _ _ Hbeta))].
Qed.

Lemma ofund_tm_app phi Gamma A B t u :
  ofund_tm phi Gamma t (TPi A B) -> ofund_tm phi Gamma u A ->
  ofund_tm phi Gamma (app t u) (ty_subst1 u B).
Proof.
  rewrite !ofund_tm_def; intros IHt IHu rho tau Delta Hs Hos; pose proof (osub_wf _ _ _ Hos) as HD.
  destruct (IHt rho tau Delta Hs Hos) as [HT Ht']; destruct (IHu rho tau Delta Hs Hos) as [_ Hu'].
  rewrite ty_dsubst_pi, ty_subst_pi in HT, Ht'; rewrite tm_dsubst_app, tm_subst_app.
  rewrite ty_dsubst_subst1, ty_subst_subst1.
  apply ocompty_pi in HT as (_ & _ & Hf).
  destruct (ocompfam_here _ _ _ Hf HD) as [_ Hf'].
  split; [exact (Hf' _ Hu') | exact (ocomp_app_here _ _ _ _ _ HD Ht' Hu')].
Qed.

(** * Σ *)

Lemma ofund_tm_pair phi Gamma A B u v :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) ->
  ofund_ty phi Gamma A -> ofund_ty phi (A :: Gamma) B ->
  ofund_tm phi Gamma u A -> ofund_tm phi Gamma v (ty_subst1 u B) ->
  ofund_tm phi Gamma (pair u v) (TSigma A B).
Proof.
  intros HA HB Hu Hv IHA IHB IHu IHv; rewrite ofund_tm_def in IHu, IHv |- *.
  intros rho tau Delta Hs Hos; pose proof (osub_wf _ _ _ Hos) as HD.
  pose proof (has_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) HD _ _
                (T_pair _ _ _ _ _ _ HA HB Hu Hv)) as Hp.
  pose proof (ocompfam_inst _ _ _ _ _ _ _ HA HB IHA IHB Hs Hos) as Hf.
  pose proof (proj2 (IHu rho tau Delta Hs Hos)) as Hu'.
  pose proof (proj2 (IHv rho tau Delta Hs Hos)) as Hv'.
  rewrite ty_dsubst_subst1, ty_subst_subst1 in Hv'.
  rewrite tm_dsubst_pair, tm_subst_pair, ty_dsubst_sigma, ty_subst_sigma in Hp |- *.
  assert (HT : ocompty Delta (TSigma (ty_subst tau (ty_dsubst rho A))
                                (ty_subst (up tau) (ty_dsubst rho B)))).
  { apply ocompty_sigma; split; [exact HD | split; [exact (has_ty_wf_ty _ _ _ _ Hp) | exact Hf]]. }
  split; [exact HT | exact (ocomp_pair _ _ _ _ _ HT Hu' Hv')].
Qed.

Lemma ofund_tm_fst phi Gamma A B t :
  ofund_tm phi Gamma t (TSigma A B) -> ofund_tm phi Gamma (fst t) A.
Proof.
  rewrite !ofund_tm_def; intros IHt rho tau Delta Hs Hos; pose proof (osub_wf _ _ _ Hos) as HD.
  destruct (IHt rho tau Delta Hs Hos) as [HT Ht'].
  rewrite ty_dsubst_sigma, ty_subst_sigma in HT, Ht'; rewrite tm_dsubst_fst, tm_subst_fst.
  apply ocompty_sigma in HT as (_ & _ & Hf).
  split; [exact (proj1 (ocompfam_here _ _ _ Hf HD)) | exact (proj1 (ocomp_proj _ _ _ _ Ht'))].
Qed.

Lemma ofund_tm_snd phi Gamma A B t :
  ofund_tm phi Gamma t (TSigma A B) -> ofund_tm phi Gamma (snd t) (ty_subst1 (fst t) B).
Proof.
  rewrite !ofund_tm_def; intros IHt rho tau Delta Hs Hos; pose proof (osub_wf _ _ _ Hos) as HD.
  destruct (IHt rho tau Delta Hs Hos) as [HT Ht'].
  rewrite ty_dsubst_sigma, ty_subst_sigma in HT, Ht'; rewrite tm_dsubst_snd, tm_subst_snd.
  rewrite ty_dsubst_subst1, ty_subst_subst1, tm_dsubst_fst, tm_subst_fst.
  apply ocompty_sigma in HT as (_ & _ & Hf).
  destruct (ocomp_proj _ _ _ _ Ht') as [H1 H2].
  split; [exact (proj2 (ocompfam_here _ _ _ Hf HD) _ H1) | exact H2].
Qed.

(** * Paths *)

Lemma ofund_tm_plam phi Gamma A t a0 a1 :
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
  tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
  ofund_tm (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  ofund_tm phi Gamma (plam t) (TPath A a0 a1).
Proof.
  rewrite !ofund_tm_def; intros Ht H0 H1 IHt rho tau Delta Hs Hos.
  pose proof (osub_wf _ _ _ Hos) as HD.
  pose proof (has_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) HD _ _
                (T_plam _ _ _ _ _ _ Ht H0 H1)) as Hp.
  rewrite tm_dsubst_plam, tm_subst_plam, ty_dsubst_path, ty_subst_path in Hp |- *.
  apply (ocomp_plam _ _ _ _ _ HD Hp); intros rho' r.
  destruct (binder_inst phi Gamma rho tau Delta rho' r Hs Hos) as [Hs' Hos'].
  destruct (IHt _ _ _ Hs' Hos') as [HT Hb].
  rewrite <- ty_binder_inst in HT, Hb; rewrite <- tm_binder_inst in Hb.
  split; [exact HT | exact Hb].
Qed.

Lemma ofund_tm_papp phi Gamma A a0 a1 t r :
  ofund_tm phi Gamma t (TPath A a0 a1) -> ofund_tm phi Gamma (papp t r) (ty_dsubst1 r A).
Proof.
  rewrite !ofund_tm_def; intros IHt rho tau Delta Hs Hos.
  destruct (IHt rho tau Delta Hs Hos) as [HT Ht']; rewrite ty_dsubst_path, ty_subst_path in HT, Ht'.
  apply ocompty_path in HT as (_ & _ & HL & _); rewrite ocomp_path in Ht'.
  destruct Ht' as [_ Ht']; specialize (Ht' dvar (dsubst rho r)); specialize (HL dvar (dsubst rho r)).
  rewrite dctx_id, tm_dsubst_id in Ht'; rewrite dctx_id in HL.
  rewrite ty_dsubst_dsubst1, ty_subst_dsubst1, tm_dsubst_papp, tm_subst_papp, ty_dsubst1_def.
  split; [exact HL | exact Ht'].
Qed.

(** * Composition *)

Lemma ofund_tm_com phi Gamma A r r' a t b :
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  has_ty phi Gamma b (ty_dsubst1 r A) ->
  tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  ofund_tm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  ofund_tm phi Gamma b (ty_dsubst1 r A) ->
  ofund_tm phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
Proof.
  rewrite ofund_ty_def, !ofund_tm_def; intros HA Ht Hb Htb IHA IHt IHb rho tau Delta Hs Hos.
  pose proof (osub_wf _ _ _ Hos) as HD.
  assert (HK0 : kan_ok phi Gamma A r r' a t b)
    by (rewrite kan_ok_def; exact (conj HA (conj Ht (conj Hb Htb)))).
  pose proof (kan_ok_subst _ _ _ _ _ _ _ _ _ (kan_ok_inst_ctx _ _ _ _ _ _ _ _ rho HK0 Hs)
    (osub_ok _ _ _ Hos) HD) as HK.
  pose proof (osub_dlift _ _ _ Hos) as Hos'; rewrite dshift_ctx_dsubst in Hos'.
  pose proof (IHA _ _ _ (sat_up _ _ Hs) Hos') as HL.
  rewrite tm_dsubst_com, tm_subst_com, ty_dsubst_dsubst1, ty_subst_dsubst1.
  split.
  { pose proof (ocompty_dsubst (dscons (dsubst rho r') dvar) _ _ HL) as H.
    rewrite dshift_ctx_dsubst1 in H; rewrite ty_dsubst1_def; exact H. }
  apply ocomp_com; [exact HD | exact HK | exact HL | | ].
  - rewrite ocomp_on_def; intros theta Hth.
    rewrite ty_dsubst_subst, ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp.
    refine (proj2 (IHt _ _ _ _ _)).
    + apply sat_cons; [exact (sat_comp _ _ _ (sat_up _ _ Hs)) |].
      rewrite <- csubst_comp, csubst_up_shift; exact Hth.
    + rewrite <- dctx_comp; exact (osub_dsubst theta _ _ _ Hos').
  - pose proof (proj2 (IHb rho tau Delta Hs Hos)) as H.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in H; exact H.
Qed.

End Make.
