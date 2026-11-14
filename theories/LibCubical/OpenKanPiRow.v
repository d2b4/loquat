(** Computability of the Kan operation at Π types for open terms, given
    it at smaller types, generic over the terms, the judgments and the
    computability of the cubical rows' fundamental lemma of open terms:
    [com] is [com_pi], a λ whose body, applied to a computable argument
    [u], is a [com] in the codomain at the filler of the coercion of
    [u], with the tube and the base applied to that filler and to the
    coercion of [u] to [r]. Coercion is a [com] with the empty tube, so
    it is computable when [com] is. A module type [OpenKanPiJudgments]
    holds C1a's dimensions and cofibrations, the row's syntax, judgments
    and computability, the row's definitions of [ocomp_on], [kan_comp]
    and coercion and its computations of substitution through Π types
    and application, and that [kan_ok] does not name the target of
    [com], as laws, and the laws, rules and lemmas the proofs use, among
    them the computability of filling, the row's [ocomp_fill]; a functor
    [Make] over it proves the theorems. A rung's `RowOpenKanPi.v` gives
    the fields, and its `OpenKanPi.v` includes [Make] at that row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C1c's to C3's [OpenKanPi.v]
    (CartesianPiSigma, CartesianGlue, CartesianCircle), for the equation
    of [com] in Π types of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.9 (p. 446), after Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.19 (1), case Pi-C
    (p. 25). Its [kan_comp_pi] states the first conclusion of
    Theorem 4.19 (1), the composition computable, from any [r] to any
    [r'] where the theorem's goes from [i0] to [i1]; the second, the
    composition forced equal to its reduct, is not stated. Folded from a
    section file of the shared library into this functor on 2026-11-13
    (owner decision of that day, decisions.md); the module type and
    functor follow the reuse pilot (`docs/experiments/cubical-reuse.md`,
    "Variant (b)").

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.LibRen Require Import Renamings.
Import ListNotations.

(** C1a's dimensions and cofibrations, the row's syntax, judgments,
    computability and definitions, and the laws, rules and lemmas the
    proofs of [Make] use. *)
Module Type OpenKanPiJudgments.
  (** C1a's dimension terms and substitutions, cofibrations, their
      substitution and entailment. *)
  Parameter Inline dim cof : Type.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline dsubst : (nat -> dim) -> dim -> dim.
  Parameter Inline dscons : dim -> (nat -> dim) -> nat -> dim.
  Parameter Inline dshift : nat -> dim.
  Parameter Inline dup : (nat -> dim) -> nat -> dim.
  Parameter Inline csubst : (nat -> dim) -> cof -> cof.
  Parameter Inline cshift : cof -> cof.
  Parameter Inline cshift_ctx : list cof -> list cof.
  Parameter Inline cbot : cof.
  Parameter Inline ceq : dim -> dim -> cof.
  Parameter Inline entails : list cof -> cof -> Prop.

  (** The row's syntax, operations, judgments, computability and
      definitions. *)
  Parameter Inline ty tm : Type.
  Parameter Inline TPi : ty -> ty -> ty.
  Parameter Inline app : tm -> tm -> tm.
  Parameter Inline abort : tm.
  Parameter Inline com : ty -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline com_pi : ty -> ty -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline coe : ty -> dim -> dim -> tm -> tm.
  Parameter Inline fill : ty -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline tm_dsubst1 : dim -> tm -> tm.
  Parameter Inline ty_subst1 : tm -> ty -> ty.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline ty_size : ty -> nat.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop.
  Parameter Inline ren_ok : (nat -> nat) -> list ty -> list ty -> Prop.
  Parameter Inline ocompty : list ty -> ty -> Prop.
  Parameter Inline ocomp : list ty -> ty -> tm -> Prop.
  Parameter Inline ocompfam : list ty -> ty -> ty -> Prop.
  Parameter Inline ocomp_on : cof -> list ty -> ty -> tm -> Prop.
  Parameter Inline kan_comp : ty -> Prop.

  (** The row's contexts under a substitution of dimensions. *)
  Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

  (** C1a's and the row's definitions and computations, which the row
      proves by [eq_refl]. *)
  Parameter Inline dsubst_dvar : forall sigma n, dsubst sigma (dvar n) = sigma n.
  Parameter Inline dscons_0 : forall r sigma, dscons r sigma 0 = r.
  Parameter Inline dscons_S : forall r sigma n, dscons r sigma (S n) = sigma n.
  Parameter Inline csubst_cbot : forall sigma, csubst sigma cbot = cbot.
  Parameter Inline cshift_cbot : cshift cbot = cbot.
  Parameter Inline cshift_ctx_nil : cshift_ctx [] = [].
  Parameter Inline coe_def : forall A r r' b, coe A r r' b = com A r r' cbot abort b.
  Parameter Inline ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A.
  Parameter Inline ty_size_pi : forall A B, ty_size (TPi A B) = S (ty_size A + ty_size B).
  Parameter Inline ty_dsubst_pi : forall sigma A B,
    ty_dsubst sigma (TPi A B) = TPi (ty_dsubst sigma A) (ty_dsubst sigma B).
  Parameter Inline ty_ren_pi : forall xi A B,
    ty_ren xi (TPi A B) = TPi (ty_ren xi A) (ty_ren (up_ren xi) B).
  Parameter Inline tm_dsubst_app : forall sigma t u,
    tm_dsubst sigma (app t u) = app (tm_dsubst sigma t) (tm_dsubst sigma u).
  Parameter Inline kan_ok_target : forall phi Gamma A r r' r'' a t b,
    kan_ok phi Gamma A r r' a t b = kan_ok phi Gamma A r r'' a t b.
  Parameter Inline ocomp_on_def : forall a Gamma A t, ocomp_on a Gamma A t =
    (forall rho, entails [] (csubst rho a) ->
     ocomp (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho t)).
  Parameter Inline kan_comp_def : forall A, kan_comp A =
    (forall Gamma r r' a t b,
     wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
     ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
     ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b)).

  (** C1a's laws. *)
  Parameter Inline csubst_up_shift : forall sigma a, csubst (dup sigma) (cshift a) = cshift (csubst sigma a).
  Parameter Inline entails_refl : forall phi r, entails phi (ceq r r).
  Parameter Inline consistent : ~ entails [] cbot.

  (** The row's laws of substitution, renaming, size and filling. *)
  Parameter Inline ty_dsubst_ext : forall A sigma tau,
    (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A.
  Parameter Inline ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A.
  Parameter Inline ty_dsubst_id : forall A, ty_dsubst dvar A = A.
  Parameter Inline dctx_id : forall Gamma, dctx dvar Gamma = Gamma.
  Parameter Inline dctx_dscons_dshift : forall r rho Gamma, dctx (dscons r rho) (dshift_ctx Gamma) = dctx rho Gamma.
  Parameter Inline dshift_ctx_dsubst : forall sigma Gamma,
    dshift_ctx (dctx sigma Gamma) = dctx (dup sigma) (dshift_ctx Gamma).
  Parameter Inline ty_dsubst1_dup : forall r rho B, ty_dsubst1 r (ty_dsubst (dup rho) B) = ty_dsubst (dscons r rho) B.
  Parameter Inline ty_dsubst_subst1 : forall sigma u C,
    ty_dsubst sigma (ty_subst1 u C) = ty_subst1 (tm_dsubst sigma u) (ty_dsubst sigma C).
  Parameter Inline ty_dsubst1_subst1 : forall s u C,
    ty_dsubst1 s (ty_subst1 u C) = ty_subst1 (tm_dsubst1 s u) (ty_dsubst1 s C).
  Parameter Inline ty_ren_id : forall A, ty_ren (fun n => n) A = A.
  Parameter Inline tm_ren_id : forall u, tm_ren (fun n => n) u = u.
  Parameter Inline ty_ren_ext : forall A xi zeta, (forall n, xi n = zeta n) -> ty_ren xi A = ty_ren zeta A.
  Parameter Inline ty_dsubst_ren : forall A sigma xi, ty_dsubst sigma (ty_ren xi A) = ty_ren xi (ty_dsubst sigma A).
  Parameter Inline tm_dsubst_ren : forall t sigma xi, tm_dsubst sigma (tm_ren xi t) = tm_ren xi (tm_dsubst sigma t).
  Parameter Inline ty_ren_dsubst1 : forall xi r A, ty_ren xi (ty_dsubst1 r A) = ty_dsubst1 r (ty_ren xi A).
  Parameter Inline ty_size_dsubst : forall sigma A, ty_size (ty_dsubst sigma A) = ty_size A.
  Parameter Inline ty_size_subst1 : forall u A, ty_size (ty_subst1 u A) = ty_size A.
  Parameter Inline ty_size_ren : forall xi A, ty_size (ty_ren xi A) = ty_size A.
  Parameter Inline fill_dsubst1 : forall A r a t b s, tm_dsubst1 s (fill A r a t b) = com A r s a t b.
  Parameter Inline tm_dsubst_com_pi : forall sigma A B r r' a t b,
    tm_dsubst sigma (com_pi A B r r' a t b)
    = com_pi (ty_dsubst (dup sigma) A) (ty_dsubst (dup sigma) B) (dsubst sigma r)
        (dsubst sigma r') (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
  Parameter Inline tm_ren_com_pi : forall xi A B r r' a t b,
    tm_ren xi (com_pi A B r r' a t b)
    = com_pi (ty_ren xi A) (ty_ren (up_ren xi) B) r r' a (tm_ren xi t) (tm_ren xi b).

  (** The row's rules and the lemmas of its judgments that the proofs
      use. *)
  Parameter Inline T_app : forall phi Gamma A B t u,
    has_ty phi Gamma t (TPi A B) -> has_ty phi Gamma u A -> has_ty phi Gamma (app t u) (ty_subst1 u B).
  Parameter Inline E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A.
  Parameter Inline E_com_refl : forall phi Gamma A r r' a t b,
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) -> entails phi (ceq r r') ->
    tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A).
  Parameter Inline E_com_pi : forall phi Gamma A B r r' a t b,
    has_ty phi Gamma (com (TPi A B) r r' a t b) (ty_dsubst1 r' (TPi A B)) ->
    tm_eq phi Gamma (com (TPi A B) r r' a t b) (com_pi A B r r' a t b)
      (ty_dsubst1 r' (TPi A B)).
  Parameter Inline has_ty_kan : forall phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b -> has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
  Parameter Inline has_ty_com_pi : forall phi Gamma A B r r' a t b,
    wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
    has_ty phi Gamma (com_pi A B r r' a t b) (ty_dsubst1 r' (TPi A B)).
  Parameter Inline com_pi_app : forall phi Gamma A B r r' a t b u,
    wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
    has_ty phi Gamma u (ty_dsubst1 r' A) ->
    tm_eq phi Gamma (app (com_pi A B r r' a t b) u)
      (com (ty_subst1 (fill A r' cbot abort u) B) r r' a
         (app t (fill A r' cbot abort u)) (app b (coe A r' r u)))
      (ty_subst1 u (ty_dsubst1 r' B)).
  Parameter Inline kan_ok_coe : forall phi Gamma A r r' b,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> has_ty phi Gamma b (ty_dsubst1 r A) ->
    kan_ok phi Gamma A r r' cbot abort b.
  Parameter Inline kan_ok_pi_app : forall phi Gamma A B r r' a t b u,
    wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
    has_ty phi Gamma u (ty_dsubst1 r' A) ->
    kan_ok phi Gamma (ty_subst1 (fill A r' cbot abort u) B) r r' a
      (app t (fill A r' cbot abort u)) (app b (coe A r' r u)).
  Parameter Inline kan_ok_dsubst : forall sigma phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b ->
    kan_ok (map (csubst sigma) phi) (dctx sigma Gamma) (ty_dsubst (dup sigma) A)
      (dsubst sigma r) (dsubst sigma r') (csubst sigma a) (tm_dsubst (dup sigma) t)
      (tm_dsubst sigma b).
  Parameter Inline kan_ok_ren : forall xi phi Gamma Delta A r r' a t b,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta -> kan_ok phi Gamma A r r' a t b ->
    kan_ok phi Delta (ty_ren xi A) r r' a (tm_ren xi t) (tm_ren xi b).
  Parameter Inline ren_ok_id : forall Gamma, ren_ok (fun n => n) Gamma Gamma.
  Parameter Inline ren_ok_dsubst : forall sigma xi Gamma Delta,
    ren_ok xi Gamma Delta -> ren_ok xi (dctx sigma Gamma) (dctx sigma Delta).
  Parameter Inline ren_ok_dshift : forall xi Gamma Delta,
    ren_ok xi Gamma Delta -> ren_ok xi (dshift_ctx Gamma) (dshift_ctx Delta).
  Parameter Inline wf_ctx_dshift : forall Gamma, wf_ctx [] Gamma -> wf_ctx [] (dshift_ctx Gamma).
  Parameter Inline wf_ctx_dsubst : forall sigma Gamma, wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma).

  (** The row's computability at Π types and the lemmas of it that the
      proofs use, among them the computability of filling. *)
  Parameter Inline ocompty_pi : forall Gamma A B, ocompty Gamma (TPi A B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TPi A B) /\ ocompfam Gamma A B.
  Parameter Inline ocomp_pi : forall Gamma A B u, ocomp Gamma (TPi A B) u <->
    has_ty [] Gamma u (TPi A B) /\
    (forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
     forall a, ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
     ocomp Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))
       (app (tm_ren xi (tm_dsubst rho u)) a)).
  Parameter Inline ocompty_wf : forall Gamma A, ocompty Gamma A -> wf_ctx [] Gamma /\ wf_ty [] Gamma A.
  Parameter Inline ocomp_typed : forall Gamma A u, ocomp Gamma A u -> has_ty [] Gamma u A.
  Parameter Inline ocompfam_stage : forall Gamma A B rho,
    ocompfam Gamma A B -> wf_ctx [] (dctx rho Gamma) ->
    ocompty (dctx rho Gamma) (ty_dsubst rho A) /\
    (forall a, ocomp (dctx rho Gamma) (ty_dsubst rho A) a ->
       ocompty (dctx rho Gamma) (ty_subst1 a (ty_dsubst rho B))) /\
    (forall a a', ocomp (dctx rho Gamma) (ty_dsubst rho A) a ->
       ocomp (dctx rho Gamma) (ty_dsubst rho A) a' ->
       tm_eq [] (dctx rho Gamma) a a' (ty_dsubst rho A) ->
       ty_eq [] (dctx rho Gamma) (ty_subst1 a (ty_dsubst rho B))
         (ty_subst1 a' (ty_dsubst rho B))).
  Parameter Inline ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A).
  Parameter Inline ocomp_dsubst : forall sigma Gamma A u,
    ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u).
  Parameter Inline ocomp_on_dsubst : forall a Gamma A t sigma,
    ocomp_on a Gamma A t ->
    ocomp_on (csubst sigma a) (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma t).
  Parameter Inline ocompty_ren : forall xi Gamma Delta A,
    ren_ok xi Gamma Delta -> wf_ctx [] Delta -> ocompty Gamma A -> ocompty Delta (ty_ren xi A).
  Parameter Inline ocomp_ren : forall xi Gamma Delta A u,
    ren_ok xi Gamma Delta -> wf_ctx [] Delta -> ocomp Gamma A u ->
    ocomp Delta (ty_ren xi A) (tm_ren xi u).
  Parameter Inline ocomp_app : forall Gamma Delta A B u xi a,
    ocomp Gamma (TPi A B) u -> ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
    ocomp Delta (ty_ren xi A) a ->
    ocomp Delta (ty_subst1 a (ty_ren (up_ren xi) B)) (app (tm_ren xi u) a).
  Parameter Inline ocomp_conv : forall Gamma A B u,
    wf_ctx [] Gamma -> ty_eq [] Gamma A B -> ocomp Gamma A u -> ocomp Gamma B u.
  Parameter Inline ocomp_tm_eq : forall Gamma A u v,
    ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A -> has_ty [] Gamma v A ->
    ocomp Gamma A v.
  Parameter Inline ocomp_fill : forall Gamma A r r' a t b,
    kan_comp (ty_dsubst (dup dshift) A) ->
    wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
    ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
    ocomp (dshift_ctx Gamma) A (fill A r a t b).
End OpenKanPiJudgments.

Module Make (Import R : OpenKanPiJudgments).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** * Coercion *)

(** No stage satisfies the empty cofibration. *)
Lemma ocomp_on_cbot Gamma A t : ocomp_on cbot Gamma A t.
Proof.
  rewrite ocomp_on_def; intros rho H; rewrite csubst_cbot in H; exfalso; exact (consistent H).
Qed.

Lemma ocomp_coe Gamma A r r' u :
  kan_comp A -> wf_ctx [] Gamma -> ocompty (dshift_ctx Gamma) A ->
  ocomp Gamma (ty_dsubst1 r A) u -> ocomp Gamma (ty_dsubst1 r' A) (coe A r r' u).
Proof.
  intros IH HG HA Hu; rewrite kan_comp_def in IH; rewrite coe_def.
  apply IH; [exact HG | | exact HA | rewrite cshift_cbot; apply ocomp_on_cbot | exact Hu].
  apply kan_ok_coe; [rewrite cshift_ctx_nil; exact (proj2 (ocompty_wf _ _ HA)) |
    exact (ocomp_typed _ _ _ Hu)].
Qed.

(** * Application and renaming *)

(** Application at the stage itself. *)
Lemma ocomp_app_here Gamma A B u a :
  wf_ctx [] Gamma -> ocomp Gamma (TPi A B) u -> ocomp Gamma A a ->
  ocomp Gamma (ty_subst1 a B) (app u a).
Proof.
  intros HG Hu Ha.
  pose proof (ocomp_app _ _ _ _ _ (fun n => n) a Hu (ren_ok_id _) HG) as H.
  rewrite ty_ren_id, (ty_ren_ext B _ (fun n => n)), ty_ren_id, tm_ren_id in H;
    [exact (H Ha) | intros [|n]; reflexivity].
Qed.

Lemma ocomp_on_ren xi a Gamma Delta A t :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  ocomp_on a Gamma A t -> ocomp_on a Delta (ty_ren xi A) (tm_ren xi t).
Proof.
  rewrite !ocomp_on_def; intros Hxi HD H rho Hr; rewrite ty_dsubst_ren, tm_dsubst_ren.
  exact (ocomp_ren _ _ _ _ _ (ren_ok_dsubst rho _ _ _ Hxi) (wf_ctx_dsubst rho _ HD) (H rho Hr)).
Qed.

(** * [com_pi] applied, at one stage *)

Lemma com_pi_app_ocomp Gamma A B r r' a t b u :
  (forall C, ty_size C < ty_size (TPi A B) -> kan_comp C) ->
  wf_ctx [] Gamma -> kan_ok [] Gamma (TPi A B) r r' a t b ->
  ocompty (dshift_ctx Gamma) (TPi A B) ->
  ocomp_on (cshift a) (dshift_ctx Gamma) (TPi A B) t ->
  ocomp Gamma (ty_dsubst1 r (TPi A B)) b ->
  ocomp Gamma (ty_dsubst1 r' A) u ->
  ocomp Gamma (ty_subst1 u (ty_dsubst1 r' B)) (app (com_pi A B r r' a t b) u).
Proof.
  intros IH HG HK HtyA Hton Hb Hu.
  pose proof (wf_ctx_dshift _ HG) as HG1.
  pose proof HtyA as Hfam; rewrite ocompty_pi in Hfam; destruct Hfam as (_ & _ & Hfam).
  pose proof (ocompfam_stage _ _ _ dvar Hfam) as Hid; rewrite dctx_id, !ty_dsubst_id in Hid.
  destruct (Hid HG1) as (HA & HBf & _).
  pose proof (ocompfam_stage _ _ _ (dscons r' dvar) Hfam) as Hr';
    rewrite dctx_dscons_dshift, dctx_id in Hr'.
  destruct (Hr' HG) as (_ & HBr & HBreq).
  rewrite <- (ty_dsubst1_def r' A) in HBr, HBreq.
  rewrite <- (ty_dsubst1_def r' B) in HBr, HBreq.
  assert (HIA : kan_comp A) by (apply IH; rewrite ty_size_pi; lia).
  pose proof (ocomp_typed _ _ _ Hu) as Hu'.
  pose proof (proj2 (ocompty_wf _ _ HA)) as HAw; rewrite <- cshift_ctx_nil in HAw.
  pose proof (kan_ok_coe [] _ _ r' r _ HAw Hu') as HKc.
  pose proof (kan_ok_pi_app _ _ _ _ _ _ _ _ _ u HG HK Hu') as HK1.
  (* The filler [F] of the coercion of [u] from [r'], and the coercion
     to [r] and to [r'], are computable. *)
  pose proof (ocomp_fill Gamma A r' r cbot abort u
    (IH (ty_dsubst (dup dshift) A) ltac:(rewrite ty_size_dsubst, ty_size_pi; lia))
    HG HKc HA ltac:(rewrite cshift_cbot; apply ocomp_on_cbot) Hu) as HF.
  pose proof (ocomp_coe _ _ r' r _ HIA HG HA Hu) as Hc.
  pose proof (ocomp_coe _ _ r' r' _ HIA HG HA Hu) as Hc'; rewrite coe_def in Hc'.
  set (F := fill A r' cbot abort u) in *.
  (* The tube applied to [F], computable where [α] holds. *)
  assert (Hon : ocomp_on (cshift a) (dshift_ctx Gamma) (ty_subst1 F B) (app t F)).
  { rewrite ocomp_on_def in Hton |- *; intros theta Hth; specialize (Hton theta Hth).
    rewrite ty_dsubst_pi in Hton; rewrite ty_dsubst_subst1, tm_dsubst_app.
    exact (ocomp_app_here _ _ _ _ _ (wf_ctx_dsubst theta _ HG1) Hton
             (ocomp_dsubst theta _ _ _ HF)). }
  (* The base applied to the coercion of [u] to [r], at which [F] is
     that coercion. *)
  assert (Hb' : ocomp Gamma (ty_dsubst1 r (ty_subst1 F B)) (app b (coe A r' r u))).
  { unfold F; rewrite ty_dsubst1_subst1, fill_dsubst1, <- coe_def.
    rewrite ty_dsubst1_def, ty_dsubst_pi, <- !ty_dsubst1_def in Hb.
    exact (ocomp_app_here _ _ _ _ _ HG Hb Hc). }
  pose proof (IH (ty_subst1 F B) ltac:(rewrite ty_size_subst1, ty_size_pi; lia)) as IB.
  rewrite kan_comp_def in IB.
  pose proof (IB Gamma r r' a (app t F) (app b (coe A r' r u)) HG HK1 (HBf _ HF) Hon Hb')
    as Hcom.
  unfold F in Hcom; rewrite ty_dsubst1_subst1, fill_dsubst1 in Hcom.
  (* At [r'], [F] is [u]. *)
  assert (HKc' : kan_ok [] Gamma A r' r' cbot abort u)
    by (rewrite (kan_ok_target _ _ _ _ r' r); exact HKc).
  pose proof (E_com_refl _ _ _ _ _ _ _ _ (has_ty_kan _ _ _ _ _ _ _ _ HKc')
    (entails_refl _ r')) as Hrefl.
  pose proof (HBreq _ _ Hc' Hu Hrefl) as HBe.
  pose proof (has_ty_com_pi _ _ _ _ _ _ _ _ _ HG HK) as Hcp.
  rewrite ty_dsubst1_def, ty_dsubst_pi, <- !ty_dsubst1_def in Hcp.
  apply ocomp_tm_eq with (com (ty_subst1 F B) r r' a (app t F) (app b (coe A r' r u))).
  - exact (HBr _ Hu).
  - exact (ocomp_conv _ _ _ _ HG HBe Hcom).
  - apply E_sym, com_pi_app; assumption.
  - exact (T_app _ _ _ _ _ _ Hcp Hu').
Qed.

(** * [com] at a Π type *)

Theorem kan_comp_pi A B :
  (forall C, ty_size C < ty_size (TPi A B) -> kan_comp C) -> kan_comp (TPi A B).
Proof.
  intros IH; rewrite kan_comp_def; intros Gamma r r' a t b HG HK HtyA Hton Hb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  (* A Π type: [com] is [com_pi], whose applications the lemma above
     makes computable at every stage. *)
  pose proof (ocompty_dsubst (dscons r' dvar) _ _ HtyA) as HtyR.
  rewrite dctx_dscons_dshift, dctx_id, <- ty_dsubst1_def in HtyR.
  apply ocomp_tm_eq with (com_pi A B r r' a t b);
    [exact HtyR | | apply E_sym, E_com_pi, Hcom | exact Hcom].
  pose proof (has_ty_com_pi _ _ _ _ _ _ _ _ _ HG HK) as Hcp.
  rewrite ty_dsubst1_def, ty_dsubst_pi in Hcp |- *.
  apply ocomp_pi; split; [exact Hcp |]; intros rho xi Delta Hxi HD u Hu.
  rewrite tm_dsubst_com_pi, tm_ren_com_pi.
  pose proof (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as Kr; cbn [map] in Kr.
  rewrite ty_dsubst_pi in Kr.
  apply (kan_ok_ren xi _ _ _ _ _ _ _ _ _ Hxi HD) in Kr; rewrite ty_ren_pi in Kr.
  pose proof (ocomp_on_dsubst _ _ _ _ (dup rho) Hton) as Hr.
  rewrite csubst_up_shift, <- dshift_ctx_dsubst in Hr.
  apply (ocomp_on_ren xi _ _ (dshift_ctx Delta)) in Hr;
    [| apply ren_ok_dshift, Hxi | exact (wf_ctx_dshift _ HD)].
  pose proof (ocompty_dsubst (dup rho) _ _ HtyA) as Hty; rewrite <- dshift_ctx_dsubst in Hty.
  apply (ocompty_ren xi _ (dshift_ctx Delta)) in Hty;
    [| apply ren_ok_dshift, Hxi | exact (wf_ctx_dshift _ HD)].
  pose proof (ocomp_ren xi _ _ _ _ Hxi HD (ocomp_dsubst rho _ _ _ Hb)) as Hbr.
  rewrite ty_dsubst_pi, ty_ren_pi in Hr, Hty.
  assert (Hc : forall s C, ty_dsubst rho (ty_dsubst (dscons s dvar) C)
                         = ty_dsubst1 (dsubst rho s) (ty_dsubst (dup rho) C))
    by (intros s C; rewrite ty_dsubst1_dup, ty_dsubst_comp; apply ty_dsubst_ext;
        intros [|n]; rewrite ?dscons_0, ?dscons_S, ?dsubst_dvar; reflexivity).
  rewrite ty_dsubst1_def, Hc, ty_ren_dsubst1, ty_dsubst_pi, ty_ren_pi in Hbr.
  rewrite !Hc, ty_ren_dsubst1 in Hu |- *.
  apply com_pi_app_ocomp; [| exact HD | exact Kr | exact Hty | exact Hr | exact Hbr | exact Hu].
  intros C HC; apply IH; rewrite ty_size_pi in HC |- *; rewrite !ty_size_ren, !ty_size_dsubst in HC.
  exact HC.
Qed.

End Make.
