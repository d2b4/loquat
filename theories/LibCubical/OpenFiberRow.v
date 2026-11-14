(** Computability of systems, of the homotopy fiber and of contractions
    for open terms, generic over the terms, the judgments and the
    computability of the cubical rows with Glue types: a system
    [tsplit] of terms computable on its faces is computable on their
    union; the fiber of a computable function over a computable element
    is a computable type, and [com] in it is computable when it is in
    the fiber's components; a computable contraction joins its centre
    to any computable element by a computable path; the second
    component of a computable equivalence at a computable element is a
    computable contraction of its fiber; [contr_extend] by a computable
    contraction of a partial element computable where it is defined is
    computable; and, where the cofibration holds, [glue_to_fiber] of a
    computable element of a Glue type is computable in the fiber over
    its [unglue]. A module type [OpenFiberJudgments] holds C1a's
    dimensions and cofibrations, the row's syntax, judgments,
    computability and definitions, its computations of substitution and
    renaming, as laws, and the laws, rules and lemmas the proofs use; a
    functor [Make] over it proves the theorems. A rung's
    `RowOpenFiber.v` gives the fields, and its `OpenFiber.v` includes
    [Make] at that row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenFiber.v] (CartesianGlue,
    CartesianCircle), written for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 ([HFiber] and
    [contr_extend_partial], pp. 442–443) and §2.11 ([glue_to_fiber],
    p. 448), with the computability predicates of Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, §3 (Cases Si-C and Pa-C,
    pp. 7–8). Folded from two section files of the shared library,
    `OpenFiber.v` and `OpenContr.v`, into this functor on 2026-11-13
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

Module Type OpenFiberJudgments.
  (** C1a's dimension terms and substitutions, cofibrations, their
      substitution and entailment. *)
  Parameter Inline dim cof : Type.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline d0 d1 : dim.
  Parameter Inline dsubst : (nat -> dim) -> dim -> dim.
  Parameter Inline dscons : dim -> (nat -> dim) -> nat -> dim.
  Parameter Inline dshift : nat -> dim.
  Parameter Inline csubst : (nat -> dim) -> cof -> cof.
  Parameter Inline entails : list cof -> cof -> Prop.
  Parameter Inline cor : cof -> cof -> cof.
  Parameter Inline cshift : cof -> cof.
  Parameter Inline cshift_ctx : list cof -> list cof.

  (** The row's syntax, operations, judgments, computability and
      definitions. *)
  Parameter Inline ty tm : Type.
  Parameter Inline TPi TSigma : ty -> ty -> ty.
  Parameter Inline TPath : ty -> tm -> tm -> ty.
  Parameter Inline TGlue : cof -> ty -> tm -> ty -> ty.
  Parameter Inline var : nat -> tm.
  Parameter Inline app pair : tm -> tm -> tm.
  Parameter Inline plam : tm -> tm.
  Parameter Inline unglue : cof -> tm -> tm -> tm.
  Parameter Inline equiv : ty -> ty -> ty.
  Parameter Inline equiv_fun : tm -> tm.
  Parameter Inline hfiber : ty -> ty -> tm -> tm -> ty.
  Parameter Inline glue_to_fiber : cof -> tm -> tm -> tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline ty_subst1 : tm -> ty -> ty.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline ty_dshift : ty -> ty.
  Parameter Inline tm_dshift : tm -> tm.
  Parameter Inline ty_size : ty -> nat.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline ren_ok : (nat -> nat) -> list ty -> list ty -> Prop.
  Parameter Inline ocompty : list ty -> ty -> Prop.
  Parameter Inline ocomp : list ty -> ty -> tm -> Prop.
  Parameter Inline ocompfam : list ty -> ty -> ty -> Prop.
  Parameter Inline kan_comp : ty -> Prop.
  Parameter Inline fst snd : tm -> tm.
  Parameter Inline papp : tm -> dim -> tm.
  Parameter Inline com : ty -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline tsplit : cof -> tm -> cof -> tm -> tm.
  Parameter Inline contractible : ty -> ty.
  Parameter Inline contr_extend : ty -> tm -> cof -> tm -> tm.
  Parameter Inline ty_subst : (nat -> tm) -> ty -> ty.
  Parameter Inline up : (nat -> tm) -> nat -> tm.
  Parameter Inline scons : tm -> (nat -> tm) -> nat -> tm.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop.
  Parameter Inline ocomp_on : cof -> list ty -> ty -> tm -> Prop.

  (** The row's contexts under a substitution of dimensions. *)
  Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

  (** The second component of the fiber of [F] over [v], under the
      binder of the first. *)
  Local Notation fpath B F v :=
    (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)).

  (** The row's definitions and computations, which it proves by
      [eq_refl]. *)
  Parameter Inline hfiber_def : forall T B f b, hfiber T B f b = TSigma T (fpath B f b).
  Parameter Inline glue_to_fiber_def : forall a f g,
    glue_to_fiber a f g = pair g (plam (tm_dshift (unglue a f g))).
  Parameter Inline ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A.
  Parameter Inline tm_dshift_def : forall t, tm_dshift t = tm_dsubst dshift t.
  Parameter Inline ty_dsubst_pi : forall sigma A B,
    ty_dsubst sigma (TPi A B) = TPi (ty_dsubst sigma A) (ty_dsubst sigma B).
  Parameter Inline ty_dsubst_sigma : forall sigma A B,
    ty_dsubst sigma (TSigma A B) = TSigma (ty_dsubst sigma A) (ty_dsubst sigma B).
  Parameter Inline ty_ren_pi : forall xi A B,
    ty_ren xi (TPi A B) = TPi (ty_ren xi A) (ty_ren (up_ren xi) B).
  Parameter Inline ty_size_path : forall A a0 a1, ty_size (TPath A a0 a1) = S (ty_size A).
  Parameter Inline ocompfam_def : forall Gamma A B, ocompfam Gamma A B =
    forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    ocompty Delta (ty_ren xi (ty_dsubst rho A)) /\
    (forall a, ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
       ocompty Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))) /\
    (forall a a', ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
       ocomp Delta (ty_ren xi (ty_dsubst rho A)) a' ->
       tm_eq [] Delta a a' (ty_ren xi (ty_dsubst rho A)) ->
       ty_eq [] Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))
         (ty_subst1 a' (ty_ren (up_ren xi) (ty_dsubst rho B)))).
  Parameter Inline contractible_def : forall A, contractible A =
    TSigma A (TPi (ty_ren S A) (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0))).
  Parameter Inline equiv_def : forall T B, equiv T B =
    TSigma (TPi T (ty_ren S B))
      (TPi (ty_ren S B)
         (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)))).
  Parameter Inline equiv_fun_def : forall f, equiv_fun f = fst f.
  Parameter Inline contr_extend_def : forall A c b x, contr_extend A c b x =
    com (ty_dshift A) d0 d1 b (papp (tm_dshift (app (snd c) x)) (dvar 0)) (fst c).
  Parameter Inline cshift_def : forall a, cshift a = csubst dshift a.
  Parameter Inline csubst_cor : forall sigma a b,
    csubst sigma (cor a b) = cor (csubst sigma a) (csubst sigma b).
  Parameter Inline ty_subst1_def : forall u C, ty_subst1 u C = ty_subst (scons u var) C.
  Parameter Inline ty_subst_pi : forall tau A B,
    ty_subst tau (TPi A B) = TPi (ty_subst tau A) (ty_subst (up tau) B).
  Parameter Inline tm_dsubst_tsplit : forall sigma a t b u,
    tm_dsubst sigma (tsplit a t b u)
    = tsplit (csubst sigma a) (tm_dsubst sigma t) (csubst sigma b) (tm_dsubst sigma u).
  Parameter Inline tm_dsubst_papp : forall sigma t r,
    tm_dsubst sigma (papp t r) = papp (tm_dsubst sigma t) (dsubst sigma r).
  Parameter Inline tm_dsubst_app : forall sigma t u,
    tm_dsubst sigma (app t u) = app (tm_dsubst sigma t) (tm_dsubst sigma u).
  Parameter Inline tm_dsubst_snd : forall sigma t,
    tm_dsubst sigma (snd t) = snd (tm_dsubst sigma t).
  Parameter Inline ocomp_on_def : forall a Gamma A t, ocomp_on a Gamma A t =
    (forall rho, entails [] (csubst rho a) ->
     ocomp (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho t)).
  Parameter Inline kan_comp_def : forall A, kan_comp A =
    (forall Gamma r r' a t b,
     wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
     ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
     ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b)).

  (** C1a's laws, and the row's laws of substitution, renaming and size;
      the row proves [ty_dsubst_fpath] and [ty_ren_fpath] from the second
      component of its laws of [hfiber]. *)
  Parameter Inline csubst_id : forall a, csubst dvar a = a.
  Parameter Inline dctx_id : forall Gamma, dctx dvar Gamma = Gamma.
  Parameter Inline ty_dsubst_id : forall A, ty_dsubst dvar A = A.
  Parameter Inline tm_dsubst_id : forall t, tm_dsubst dvar t = t.
  Parameter Inline ty_dsubst_ren : forall A sigma xi,
    ty_dsubst sigma (ty_ren xi A) = ty_ren xi (ty_dsubst sigma A).
  Parameter Inline ty_ren_up_shift : forall xi C,
    ty_ren (up_ren xi) (ty_ren S C) = ty_ren S (ty_ren xi C).
  Parameter Inline ty_subst1_shift : forall v B, ty_subst1 v (ty_ren S B) = B.
  Parameter Inline ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A.
  Parameter Inline ty_dsubst_dscons_dshift : forall r rho A,
    ty_dsubst (dscons r rho) (ty_dshift A) = ty_dsubst rho A.
  Parameter Inline tm_dsubst_dscons_dshift : forall r rho t,
    tm_dsubst (dscons r rho) (tm_dsubst dshift t) = tm_dsubst rho t.
  Parameter Inline hfiber_path_ty : forall B F v g,
    ty_subst1 g (fpath B F v) = TPath (ty_dshift B) (app F g) v.
  Parameter Inline ty_dsubst_fpath : forall sigma B F v,
    ty_dsubst sigma (fpath B F v) = fpath (ty_dsubst sigma B) (tm_dsubst sigma F) (tm_dsubst sigma v).
  Parameter Inline ty_ren_fpath : forall xi B F v,
    ty_ren (up_ren xi) (fpath B F v) = fpath (ty_ren xi B) (tm_ren xi F) (tm_ren xi v).
  Parameter Inline ty_size_pos : forall A, 0 < ty_size A.
  Parameter Inline ty_size_dsubst : forall sigma A, ty_size (ty_dsubst sigma A) = ty_size A.
  Parameter Inline ty_size_ren : forall xi A, ty_size (ty_ren xi A) = ty_size A.
  Parameter Inline csubst_comp : forall sigma tau a,
    csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a.
  Parameter Inline entails_nil_or : forall a b,
    entails [] (cor a b) -> entails [] a \/ entails [] b.
  Parameter Inline dctx_comp : forall sigma tau Gamma,
    dctx tau (dctx sigma Gamma) = dctx (fun n => dsubst tau (sigma n)) Gamma.
  Parameter Inline dctx_dshift : forall Gamma, dctx dshift Gamma = dshift_ctx Gamma.
  Parameter Inline ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A.
  Parameter Inline tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t.
  Parameter Inline ty_dsubst_contractible : forall sigma A,
    ty_dsubst sigma (contractible A) = contractible (ty_dsubst sigma A).
  Parameter Inline contr_path_ty : forall A u x,
    ty_subst1 x (ty_subst (up (scons u var)) (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0)))
    = TPath (ty_dshift A) u x.
  Parameter Inline equiv_contr_ty : forall T B f v,
    ty_subst1 v (ty_subst (up (scons f var))
      (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0))))
    = contractible (hfiber T B f v).

  (** The row's rules and the lemmas of its judgments that the proofs
      use, each over any context of cofibrations, which the proofs
      take empty. *)
  Parameter Inline W_path : forall phi Gamma A a0 a1,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) -> has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
    wf_ty phi Gamma (TPath A a0 a1).
  Parameter Inline wf_ty_dshift : forall phi Gamma A, wf_ty phi Gamma A ->
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A).
  Parameter Inline hfiber_wf : forall phi Gamma T B f b,
    wf_ty phi Gamma T -> wf_ty phi Gamma B ->
    has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
    wf_ty phi Gamma (hfiber T B f b).
  Parameter Inline wf_sigma_inv : forall phi Gamma A B,
    wf_ty phi Gamma (TSigma A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.
  Parameter Inline ty_eq_subst1_arg : forall phi Gamma C u u' B,
    wf_ctx phi Gamma -> wf_ty phi (B :: Gamma) C -> has_ty phi Gamma u B ->
    tm_eq phi Gamma u u' B -> ty_eq phi Gamma (ty_subst1 u C) (ty_subst1 u' C).
  Parameter Inline wf_glue_inv : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) ->
    wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\ has_ty (a :: phi) Gamma f (equiv T B).
  Parameter Inline glue_to_fiber_parts : forall phi Gamma a T f B g v,
    wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
    has_ty phi Gamma g (TGlue a T f B) -> has_ty phi Gamma v B ->
    tm_eq phi Gamma (unglue a f g) v B ->
    wf_ty phi Gamma T /\ wf_ty phi (T :: Gamma) (fpath B (equiv_fun f) v) /\
    has_ty phi Gamma g T /\
    has_ty phi Gamma (plam (tm_dshift (unglue a f g))) (TPath (ty_dshift B) (app (equiv_fun f) g) v).
  Parameter Inline E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A.
  Parameter Inline E_split_l : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi a -> tm_eq phi Gamma (tsplit a t b u) t A.
  Parameter Inline E_split_r : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi b -> tm_eq phi Gamma (tsplit a t b u) u A.
  Parameter Inline has_ty_cof_cut : forall phi a Gamma t A,
    entails phi a -> has_ty (a :: phi) Gamma t A -> has_ty phi Gamma t A.
  Parameter Inline has_ty_dsubst_cof : forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
    has_ty (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A).
  Parameter Inline wf_ctx_dsubst : forall sigma Gamma,
    wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma).
  Parameter Inline kan_ok_contr_extend : forall phi Gamma A c b x,
    wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) -> has_ty (b :: phi) Gamma x A ->
    kan_ok phi Gamma (ty_dshift A) d0 d1 b (papp (tm_dshift (app (snd c) x)) (dvar 0)) (fst c).

  (** The row's computability and the lemmas of it that the proofs use. *)
  Parameter Inline ocompty_wf : forall Gamma A,
    ocompty Gamma A -> wf_ctx [] Gamma /\ wf_ty [] Gamma A.
  Parameter Inline ocomp_typed : forall Gamma A u, ocomp Gamma A u -> has_ty [] Gamma u A.
  Parameter Inline ocompty_path : forall Gamma B a0 a1, ocompty Gamma (TPath B a0 a1) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TPath B a0 a1) /\
    (forall rho r, ocompty (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
    ocomp Gamma (ty_dsubst1 d0 B) a0 /\ ocomp Gamma (ty_dsubst1 d1 B) a1.
  Parameter Inline ocompty_sigma : forall Gamma A B, ocompty Gamma (TSigma A B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TSigma A B) /\ ocompfam Gamma A B.
  Parameter Inline ocompty_glue : forall Gamma a T f B, ocompty Gamma (TGlue a T f B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TGlue a T f B) /\
    (forall rho, ocompty (dctx rho Gamma) (ty_dsubst rho B)) /\
    (forall rho, entails [] (csubst rho a) ->
       ocompty (dctx rho Gamma) (ty_dsubst rho T) /\
       ocomp (dctx rho Gamma) (equiv (ty_dsubst rho T) (ty_dsubst rho B)) (tm_dsubst rho f)).
  Parameter Inline ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A).
  Parameter Inline ocomp_dsubst : forall sigma Gamma A u,
    ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u).
  Parameter Inline ocompty_ren : forall xi Gamma Delta A,
    ren_ok xi Gamma Delta -> wf_ctx [] Delta -> ocompty Gamma A -> ocompty Delta (ty_ren xi A).
  Parameter Inline ocomp_ren : forall xi Gamma Delta A u,
    ren_ok xi Gamma Delta -> wf_ctx [] Delta -> ocomp Gamma A u ->
    ocomp Delta (ty_ren xi A) (tm_ren xi u).
  Parameter Inline ocomp_app_here : forall Gamma A B u a,
    wf_ctx [] Gamma -> ocomp Gamma (TPi A B) u -> ocomp Gamma A a ->
    ocomp Gamma (ty_subst1 a B) (app u a).
  Parameter Inline ocomp_pair : forall Delta A B u v,
    ocompty Delta (TSigma A B) -> ocomp Delta A u -> ocomp Delta (ty_subst1 u B) v ->
    ocomp Delta (TSigma A B) (pair u v).
  Parameter Inline ocomp_plam : forall Delta A a0 a1 t,
    wf_ctx [] Delta -> has_ty [] Delta (plam t) (TPath A a0 a1) ->
    (forall rho r,
     ocompty (dctx rho Delta) (ty_dsubst (dscons r rho) A) /\
     ocomp (dctx rho Delta) (ty_dsubst (dscons r rho) A) (tm_dsubst (dscons r rho) t)) ->
    ocompty Delta (TPath A a0 a1) /\ ocomp Delta (TPath A a0 a1) (plam t).
  Parameter Inline ocomp_glue_face : forall Gamma a T f B u,
    ocomp Gamma (TGlue a T f B) u -> entails [] a -> ocomp Gamma T u.
  Parameter Inline ocomp_unglue_any : forall Gamma a T f B u,
    ocompty Gamma (TGlue a T f B) -> ocomp Gamma (TGlue a T f B) u ->
    has_ty [a] Gamma f (equiv T B) -> ocomp Gamma B (unglue a f u).
  Parameter Inline kan_comp_sigma_parts : forall A B,
    (forall C, ty_size C <= ty_size A -> kan_comp C) ->
    (forall C, ty_size C <= ty_size B -> kan_comp C) -> kan_comp (TSigma A B).
  Parameter Inline ocomp_tm_eq : forall Gamma A u v,
    ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A -> has_ty [] Gamma v A ->
    ocomp Gamma A v.
  Parameter Inline ocomp_proj : forall Gamma A B u, ocomp Gamma (TSigma A B) u ->
    ocomp Gamma A (fst u) /\ ocomp Gamma (ty_subst1 (fst u) B) (snd u).
  Parameter Inline ocomp_path : forall Gamma B a0 a1 u, ocomp Gamma (TPath B a0 a1) u <->
    has_ty [] Gamma u (TPath B a0 a1) /\
    (forall rho r,
     ocomp (dctx rho Gamma) (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r)).
End OpenFiberJudgments.

Module Make (Import R : OpenFiberJudgments).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** The second component of the fiber of [F] over [v], under the
    binder of the first. *)
Local Notation fpath B F v :=
  (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)).

(** The first component of a computable equivalence is a computable
    function. *)
Local Lemma ocomp_equiv_fun Gamma T B f :
  ocomp Gamma (equiv T B) f -> ocomp Gamma (TPi T (ty_ren S B)) (equiv_fun f).
Proof.
  rewrite equiv_def, equiv_fun_def; intros H; exact (proj1 (ocomp_proj _ _ _ _ H)).
Qed.

(** * Systems *)

(** At a stage where [a ∨ b] holds, one of [a] and [b] holds, by the
    disjunction property, and [tsplit] is the term of that face. *)
Lemma ocomp_on_split Gamma A a t b u :
  ocompty Gamma A -> has_ty [cor a b] Gamma (tsplit a t b u) A ->
  ocomp_on a Gamma A t -> ocomp_on b Gamma A u ->
  ocomp_on (cor a b) Gamma A (tsplit a t b u).
Proof.
  rewrite !ocomp_on_def; intros HA Hs Ht Hu theta Hth.
  pose proof (has_ty_dsubst_cof _ _ _ _ Hs theta) as Hs'.
  cbn [map] in Hs'; apply (has_ty_cof_cut _ _ _ _ _ Hth) in Hs'.
  pose proof (ocompty_dsubst theta _ _ HA) as HAt.
  rewrite csubst_cor in Hth; rewrite tm_dsubst_tsplit in Hs' |- *.
  destruct (entails_nil_or _ _ Hth) as [Ha | Hb].
  - eapply ocomp_tm_eq; [exact HAt | exact (Ht theta Ha) | | exact Hs'].
    apply E_sym, E_split_l; [exact Hs' | exact Ha].
  - eapply ocomp_tm_eq; [exact HAt | exact (Hu theta Hb) | | exact Hs'].
    apply E_sym, E_split_r; [exact Hs' | exact Hb].
Qed.

(** * The fiber type *)

(** The path component of the fiber at a computable element. *)
Lemma ocompty_fiber_path Delta T B F a v :
  ocompty Delta B -> ocomp Delta (TPi T (ty_ren S B)) F -> ocomp Delta T a ->
  ocomp Delta B v -> ocompty Delta (TPath (ty_dshift B) (app F a) v).
Proof.
  intros HB HF Ha Hv; destruct (ocompty_wf _ _ HB) as [HD HwB].
  pose proof (ocomp_app_here _ _ _ _ _ HD HF Ha) as HFa; rewrite ty_subst1_shift in HFa.
  apply ocompty_path; split; [exact HD | split; [| split]].
  - apply W_path; [exact (wf_ty_dshift _ _ _ HwB) | |];
      rewrite ty_dsubst1_shift; [exact (ocomp_typed _ _ _ HFa) | exact (ocomp_typed _ _ _ Hv)].
  - intros rho r; rewrite ty_dsubst_dscons_dshift; exact (ocompty_dsubst rho _ _ HB).
  - rewrite !ty_dsubst1_shift; split; assumption.
Qed.

(** The family of the fiber at the stage itself. *)
Lemma hfiber_fam_here Delta T B F v :
  ocompty Delta T -> ocompty Delta B -> ocomp Delta (TPi T (ty_ren S B)) F ->
  ocomp Delta B v ->
  ocompty Delta T /\
  (forall a, ocomp Delta T a -> ocompty Delta (ty_subst1 a (fpath B F v))) /\
  (forall a a', ocomp Delta T a -> ocomp Delta T a' -> tm_eq [] Delta a a' T ->
     ty_eq [] Delta (ty_subst1 a (fpath B F v)) (ty_subst1 a' (fpath B F v))).
Proof.
  intros HT HB HF Hv; destruct (ocompty_wf _ _ HT) as [HD HwT].
  pose proof (hfiber_wf [] Delta T B F v HwT (proj2 (ocompty_wf _ _ HB))
    (ocomp_typed _ _ _ HF) (ocomp_typed _ _ _ Hv)) as Hw.
  rewrite hfiber_def in Hw; apply wf_sigma_inv in Hw as [_ HP].
  split; [exact HT | split].
  - intros a Ha; rewrite hfiber_path_ty; exact (ocompty_fiber_path _ _ _ _ _ _ HB HF Ha Hv).
  - intros a a' Ha _ Haa; exact (ty_eq_subst1_arg _ _ _ _ _ _ HD HP (ocomp_typed _ _ _ Ha) Haa).
Qed.

(** The fiber of a computable function over a computable element is a
    computable type. *)
Theorem ocompty_hfiber Delta T B F v :
  ocompty Delta T -> ocompty Delta B -> ocomp Delta (TPi T (ty_ren S B)) F ->
  ocomp Delta B v -> ocompty Delta (hfiber T B F v).
Proof.
  intros HT HB HF Hv; destruct (ocompty_wf _ _ HT) as [HD HwT].
  pose proof (hfiber_wf [] Delta T B F v HwT (proj2 (ocompty_wf _ _ HB))
    (ocomp_typed _ _ _ HF) (ocomp_typed _ _ _ Hv)) as Hw.
  rewrite hfiber_def in Hw |- *.
  apply ocompty_sigma; split; [exact HD | split; [exact Hw |]].
  rewrite ocompfam_def; intros rho xi Delta' Hxi HD'.
  rewrite ty_dsubst_fpath, ty_ren_fpath.
  pose proof (ocomp_ren _ _ _ _ _ Hxi HD' (ocomp_dsubst rho _ _ _ HF)) as HF'.
  rewrite ty_dsubst_pi, ty_ren_pi, ty_dsubst_ren, ty_ren_up_shift in HF'.
  exact (hfiber_fam_here _ _ _ _ _ (ocompty_ren _ _ _ _ Hxi HD' (ocompty_dsubst rho _ _ HT))
    (ocompty_ren _ _ _ _ Hxi HD' (ocompty_dsubst rho _ _ HB)) HF'
    (ocomp_ren _ _ _ _ _ Hxi HD' (ocomp_dsubst rho _ _ _ Hv))).
Qed.

(** [com] in the fiber, constant along the line, from [com] at the
    types no larger than its components. *)
Theorem kan_comp_hfiber T B F v :
  (forall C, ty_size C <= ty_size T + ty_size B -> kan_comp C) ->
  kan_comp (ty_dshift (hfiber T B F v)).
Proof.
  intros IH; rewrite ty_dshift_def, hfiber_def, ty_dsubst_sigma, ty_dsubst_fpath.
  pose proof (ty_size_pos T).
  apply kan_comp_sigma_parts; intros C HC; apply IH;
    rewrite ?ty_size_path, ?ty_dshift_def, ?ty_size_dsubst, ?ty_size_ren, ?ty_size_dsubst in HC;
    lia.
Qed.

(** * Contractions *)

(** A computable contraction joins its centre to any computable
    element by a computable path. *)
Lemma ocomp_contr_path Delta A c x :
  wf_ctx [] Delta -> ocomp Delta (contractible A) c -> ocomp Delta A x ->
  ocomp Delta (TPath (ty_dshift A) (fst c) x) (app (snd c) x).
Proof.
  intros HD Hc Hx; rewrite contractible_def in Hc; destruct (ocomp_proj _ _ _ _ Hc) as [_ Hs].
  rewrite ty_subst1_def, ty_subst_pi, <- ty_subst1_def, ty_subst1_shift in Hs.
  rewrite <- contr_path_ty; exact (ocomp_app_here _ _ _ _ _ HD Hs Hx).
Qed.

(** The second component of a computable equivalence at a computable
    element contracts the fiber over it. *)
Lemma ocomp_equiv_contr Delta T B f v :
  wf_ctx [] Delta -> ocomp Delta (equiv T B) f -> ocomp Delta B v ->
  ocomp Delta (contractible (hfiber T B (equiv_fun f) v)) (app (snd f) v).
Proof.
  intros HD Hf Hv; rewrite equiv_def in Hf; destruct (ocomp_proj _ _ _ _ Hf) as [_ Hs].
  rewrite ty_subst1_def, ty_subst_pi, <- ty_subst1_def, ty_subst1_shift in Hs.
  pose proof (ocomp_app_here _ _ _ _ _ HD Hs Hv) as H.
  rewrite equiv_contr_ty in H; rewrite equiv_fun_def; exact H.
Qed.

(** [contr_extend] is a [com] in the constant line of [A], whose tube
    is computable where [b] holds, by the contraction's paths, and
    whose base is the contraction's centre. *)
Theorem ocomp_contr_extend Gamma A c b x :
  kan_comp (ty_dshift A) -> ocompty Gamma A -> ocomp Gamma (contractible A) c ->
  has_ty [b] Gamma x A -> ocomp_on b Gamma A x -> ocomp Gamma A (contr_extend A c b x).
Proof.
  intros HK HA Hc Hx Hon; destruct (ocompty_wf _ _ HA) as [HG Hw].
  pose proof (kan_ok_contr_extend _ _ _ _ _ _ Hw (ocomp_typed _ _ _ Hc) Hx) as Hk.
  rewrite contr_extend_def; rewrite kan_comp_def in HK.
  pose proof (HK Gamma d0 d1 b _ _ HG Hk) as H; rewrite !ty_dsubst1_shift in H; apply H; clear H.
  - rewrite <- dctx_dshift, ty_dshift_def; exact (ocompty_dsubst dshift _ _ HA).
  - rewrite ocomp_on_def in Hon |- *; intros theta Hth; set (nu := fun n => dsubst theta (dshift n)).
    rewrite cshift_def, csubst_comp in Hth; fold nu in Hth.
    rewrite <- dctx_dshift, dctx_comp, ty_dshift_def, ty_dsubst_comp; fold nu.
    rewrite tm_dsubst_papp, tm_dshift_def, tm_dsubst_comp; fold nu.
    pose proof (wf_ctx_dsubst nu _ HG) as HGn.
    pose proof (ocomp_dsubst nu _ _ _ Hc) as Hcn; rewrite ty_dsubst_contractible in Hcn.
    pose proof (ocomp_contr_path _ _ _ _ HGn Hcn (Hon nu Hth)) as Hp.
    apply ocomp_path in Hp as [_ Hp]; specialize (Hp dvar (dsubst theta (dvar 0))).
    rewrite dctx_id, tm_dsubst_id, ty_dsubst_dscons_dshift, ty_dsubst_id in Hp.
    rewrite tm_dsubst_app, tm_dsubst_snd; exact Hp.
  - rewrite contractible_def in Hc; exact (proj1 (ocomp_proj _ _ _ _ Hc)).
Qed.

(** * The fiber of an element of a Glue type *)

(** Where the cofibration holds, [glue_to_fiber a f g] of a computable
    [g] whose [unglue] is [v] is computable in the fiber over [v]. *)
Theorem ocomp_glue_to_fiber Gamma a T f B g v :
  ocompty Gamma (TGlue a T f B) -> entails [] a -> ocomp Gamma (TGlue a T f B) g ->
  ocomp Gamma B v -> tm_eq [] Gamma (unglue a f g) v B ->
  ocomp Gamma (hfiber T B (equiv_fun f) v) (glue_to_fiber a f g).
Proof.
  intros HA Ha Hg Hv Ev.
  destruct (proj1 (ocompty_glue _ _ _ _ _) HA) as (HG & Hw & HB & HT).
  pose proof (HB dvar) as HB0; specialize (HT dvar).
  rewrite dctx_id, ty_dsubst_id in HB0; rewrite dctx_id, csubst_id, !ty_dsubst_id, tm_dsubst_id in HT.
  destruct (HT Ha) as [HTc Hfc].
  pose proof (ocomp_equiv_fun _ _ _ _ Hfc) as Hfun.
  destruct (glue_to_fiber_parts [] Gamma a T f B g v Hw Ha (ocomp_typed _ _ _ Hg)
    (ocomp_typed _ _ _ Hv) Ev) as (_ & _ & _ & Hp).
  destruct (wf_glue_inv _ _ _ _ _ _ Hw) as (_ & _ & Hf).
  pose proof (ocompty_hfiber _ _ _ _ _ HTc HB0 Hfun Hv) as HH.
  rewrite hfiber_def in HH |- *; rewrite glue_to_fiber_def.
  apply ocomp_pair; [exact HH | exact (ocomp_glue_face _ _ _ _ _ _ Hg Ha) |].
  rewrite hfiber_path_ty.
  apply (ocomp_plam _ _ _ _ _ HG Hp); intros rho r.
  rewrite ty_dsubst_dscons_dshift, tm_dshift_def, tm_dsubst_dscons_dshift.
  split; [exact (HB rho) |].
  exact (ocomp_dsubst rho _ _ _ (ocomp_unglue_any _ _ _ _ _ _ HA Hg Hf)).
Qed.

End Make.
