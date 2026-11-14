(** Computability of weak glue and of the incoherent composition in a
    Glue type for open terms, generic over the terms, the judgments and
    the computability of the cubical rows with Glue types: [unglue] of
    a term computable where a cofibration holds is computable there; a
    path computable where [a] holds, applied to the fresh dimension of
    the weakened line, is computable where [a] holds in that line;
    [wglue] of computable parts, whose base in [B] is a [com] of the
    fiber's paths and the [unglue]s, is computable in the Glue type; and
    [icom_glue] of computable parts is computable, given [com] at the
    types smaller than the Glue type. A module type
    [OpenWeakGlueJudgments] holds C1a's dimensions, cofibrations and
    instances, the row's syntax, judgments, computability and
    definitions, its computations of substitution, as laws, and the
    laws, rules and lemmas the proofs use; a functor [Make] over it
    proves the theorems. A rung's `RowOpenWeakGlue.v` gives the fields,
    and its `OpenWeakGlue.v` includes [Make] at that row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenWeakGlue.v]
    (CartesianGlue, CartesianCircle), written for the definitions of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.11 ([wglue] and
    [icom], pp. 448–449), with the computability predicates of Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §3
    (pp. 6–8). Folded from two section files of the shared library,
    `OpenWeakGlue.v` and `OpenIcomGlue.v`, into this functor on
    2026-11-13 (owner decision of that day, decisions.md); the module
    type and functor follow the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
Import ListNotations.

(** An inclusion of explicit lists of cofibrations. *)
Local Ltac inc := intros ? ?; simpl in *; tauto.

Module Type OpenWeakGlueJudgments.
  (** C1a's dimension terms and substitutions, cofibrations, their
      substitutions and entailment, and the instances that satisfy
      them. *)
  Parameter Inline dim cof : Type.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline d0 d1 : dim.
  Parameter Inline dsubst : (nat -> dim) -> dim -> dim.
  Parameter Inline dscons : dim -> (nat -> dim) -> nat -> dim.
  Parameter Inline dshift : nat -> dim.
  Parameter Inline cor : cof -> cof -> cof.
  Parameter Inline csubst : (nat -> dim) -> cof -> cof.
  Parameter Inline cshift : cof -> cof.
  Parameter Inline cshift_ctx : list cof -> list cof.
  Parameter Inline entails : list cof -> cof -> Prop.
  Parameter Inline ceq : dim -> dim -> cof.
  Parameter Inline csubst1 : dim -> cof -> cof.
  Parameter Inline sat : (nat -> dim) -> list cof -> Prop.
  Parameter Inline cof_le : list cof -> list cof -> Prop.

  (** The row's syntax, operations, judgments, computability and
      definitions. *)
  Parameter Inline ty tm : Type.
  Parameter Inline TSigma : ty -> ty -> ty.
  Parameter Inline TPath : ty -> tm -> tm -> ty.
  Parameter Inline TGlue : cof -> ty -> tm -> ty -> ty.
  Parameter Inline var : nat -> tm.
  Parameter Inline app : tm -> tm -> tm.
  Parameter Inline fst snd : tm -> tm.
  Parameter Inline papp : tm -> dim -> tm.
  Parameter Inline com : ty -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline glue : cof -> tm -> tm -> tm.
  Parameter Inline unglue : cof -> tm -> tm -> tm.
  Parameter Inline tsplit : cof -> tm -> cof -> tm -> tm.
  Parameter Inline equiv : ty -> ty -> ty.
  Parameter Inline equiv_fun : tm -> tm.
  Parameter Inline hfiber : ty -> ty -> tm -> tm -> ty.
  Parameter Inline glue_to_fiber : cof -> tm -> tm -> tm.
  Parameter Inline wglue : cof -> tm -> ty -> tm -> tm -> cof -> tm -> tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline ty_subst1 : tm -> ty -> ty.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline ty_dshift : ty -> ty.
  Parameter Inline tm_dshift : tm -> tm.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop.
  Parameter Inline ocompty : list ty -> ty -> Prop.
  Parameter Inline ocomp : list ty -> ty -> tm -> Prop.
  Parameter Inline ocomp_on : cof -> list ty -> ty -> tm -> Prop.
  Parameter Inline kan_comp : ty -> Prop.
  Parameter Inline TPi : ty -> ty -> ty.
  Parameter Inline contractible : ty -> ty.
  Parameter Inline contr_extend : ty -> tm -> cof -> tm -> tm.
  Parameter Inline icom_glue : cof -> ty -> tm -> ty -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline tm_dsubst1 : dim -> tm -> tm.
  Parameter Inline ty_size : ty -> nat.

  (** The row's contexts under a substitution of dimensions. *)
  Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

  (** The second component of the fiber of [F] over [v], under the
      binder of the first. *)
  Local Notation fpath B F v :=
    (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)).

  (** The tube of the [com] in [B] that [wglue] glues. *)
  Local Notation wtube a f h c g :=
    (tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0)) (cshift c) (tm_dshift (unglue a f g))).

  (** The parts of [icom_glue a T f B r r' c t b]: the [com] in [B] of
      the [unglue]s, and the tube at [r'] or the base. *)
  Local Notation icom_base a f B r r' c t b :=
    (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)).
  Local Notation icom_tube r r' c t b := (tsplit c (tm_dsubst1 r' t) (ceq r r') b).

  (** The row's definitions and computations, which it proves by
      [eq_refl]. *)
  Parameter Inline hfiber_def : forall T B f b, hfiber T B f b = TSigma T (fpath B f b).
  Parameter Inline wglue_def : forall a f B h b c g,
    wglue a f B h b c g = glue a (fst h) (com (ty_dshift B) d1 d0 (cor a c) (wtube a f h c g) b).
  Parameter Inline ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A.
  Parameter Inline tm_dshift_def : forall t, tm_dshift t = tm_dsubst dshift t.
  Parameter Inline cshift_def : forall a, cshift a = csubst dshift a.
  Parameter Inline csubst_cor : forall sigma a b,
    csubst sigma (cor a b) = cor (csubst sigma a) (csubst sigma b).
  Parameter Inline ty_dsubst_glue : forall sigma a T f B,
    ty_dsubst sigma (TGlue a T f B)
    = TGlue (csubst sigma a) (ty_dsubst sigma T) (tm_dsubst sigma f) (ty_dsubst sigma B).
  Parameter Inline tm_dsubst_unglue : forall sigma a f g,
    tm_dsubst sigma (unglue a f g)
    = unglue (csubst sigma a) (tm_dsubst sigma f) (tm_dsubst sigma g).
  Parameter Inline tm_dsubst_papp : forall sigma t r,
    tm_dsubst sigma (papp t r) = papp (tm_dsubst sigma t) (dsubst sigma r).
  Parameter Inline tm_dsubst_fst : forall sigma t,
    tm_dsubst sigma (fst t) = fst (tm_dsubst sigma t).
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
  Parameter Inline icom_glue_def : forall a T f B r r' c t b, icom_glue a T f B r r' c t b =
    wglue (csubst1 r' a) (tm_dsubst1 r' f) (ty_dsubst1 r' B)
      (contr_extend
         (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f))
            (icom_base a f B r r' c t b))
         (app (snd (tm_dsubst1 r' f)) (icom_base a f B r r' c t b)) (cor c (ceq r r'))
         (glue_to_fiber (csubst1 r' a) (tm_dsubst1 r' f) (icom_tube r r' c t b)))
      (icom_base a f B r r' c t b) (cor c (ceq r r')) (icom_tube r r' c t b).
  Parameter Inline csubst1_def : forall r a, csubst1 r a = csubst (dscons r dvar) a.
  Parameter Inline ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A.
  Parameter Inline tm_dsubst1_def : forall r t, tm_dsubst1 r t = tm_dsubst (dscons r dvar) t.
  Parameter Inline ty_dsubst1_glue : forall r a T f B, ty_dsubst1 r (TGlue a T f B)
    = TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B).
  Parameter Inline csubst_ceq : forall sigma r s,
    csubst sigma (ceq r s) = ceq (dsubst sigma r) (dsubst sigma s).
  Parameter Inline dscons_0 : forall r sigma, dscons r sigma 0 = r.
  Parameter Inline dscons_S : forall r sigma n, dscons r sigma (S n) = sigma n.
  Parameter Inline tm_dsubst_app : forall sigma t u,
    tm_dsubst sigma (app t u) = app (tm_dsubst sigma t) (tm_dsubst sigma u).
  Parameter Inline tm_dsubst_equiv_fun : forall sigma f,
    tm_dsubst sigma (equiv_fun f) = equiv_fun (tm_dsubst sigma f).
  Parameter Inline ty_size_glue : forall a T f B,
    ty_size (TGlue a T f B) = S (ty_size T + ty_size B).
  Parameter Inline kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)).
  Parameter Inline cshift_ctx_nil : cshift_ctx [] = [].
  Parameter Inline equiv_def : forall T B, equiv T B =
    TSigma (TPi T (ty_ren S B))
      (TPi (ty_ren S B)
         (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)))).
  Parameter Inline equiv_fun_def : forall f, equiv_fun f = fst f.

  (** C1a's laws of cofibrations, entailment and instances, and the
      row's laws of substitution and size. *)
  Parameter Inline csubst_comp : forall sigma tau a,
    csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a.
  Parameter Inline dctx_id : forall Gamma, dctx dvar Gamma = Gamma.
  Parameter Inline dctx_comp : forall sigma tau Gamma,
    dctx tau (dctx sigma Gamma) = dctx (fun n => dsubst tau (sigma n)) Gamma.
  Parameter Inline dctx_dshift : forall Gamma, dctx dshift Gamma = dshift_ctx Gamma.
  Parameter Inline ty_dsubst_id : forall A, ty_dsubst dvar A = A.
  Parameter Inline tm_dsubst_id : forall t, tm_dsubst dvar t = t.
  Parameter Inline ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A.
  Parameter Inline tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t.
  Parameter Inline ty_dsubst_equiv : forall sigma T B,
    ty_dsubst sigma (equiv T B) = equiv (ty_dsubst sigma T) (ty_dsubst sigma B).
  Parameter Inline ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A.
  Parameter Inline ty_dsubst_dscons_dshift : forall r rho A,
    ty_dsubst (dscons r rho) (ty_dshift A) = ty_dsubst rho A.
  Parameter Inline ty_dsubst_hfiber : forall sigma T B f b,
    ty_dsubst sigma (hfiber T B f b)
    = hfiber (ty_dsubst sigma T) (ty_dsubst sigma B) (tm_dsubst sigma f) (tm_dsubst sigma b).
  Parameter Inline hfiber_path_ty : forall B F v g,
    ty_subst1 g (fpath B F v) = TPath (ty_dshift B) (app F g) v.
  Parameter Inline csubst1_shift : forall r a, csubst1 r (cshift a) = a.
  Parameter Inline E_hyp : forall phi a, In a phi -> entails phi a.
  Parameter Inline entails_nil_eq : forall r s, entails [] (ceq r s) -> r = s.
  Parameter Inline entails_weaken : forall phi a,
    entails phi a -> forall psi, incl phi psi -> entails psi a.
  Parameter Inline entails_subst : forall phi a, entails phi a -> forall sigma,
    entails (map (csubst sigma) phi) (csubst sigma a).
  Parameter Inline sat_nil : forall rho, sat rho [].
  Parameter Inline sat_cons : forall rho phi a,
    sat rho phi -> entails [] (csubst rho a) -> sat rho (a :: phi).
  Parameter Inline cof_le_intro : forall psi phi,
    (forall c, In c phi -> entails psi c) -> cof_le psi phi.
  Parameter Inline dctx_dscons_dshift : forall r rho Gamma,
    dctx (dscons r rho) (dshift_ctx Gamma) = dctx rho Gamma.
  Parameter Inline ty_dsubst_ext : forall A sigma tau,
    (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A.
  Parameter Inline ty_size_dsubst : forall sigma A, ty_size (ty_dsubst sigma A) = ty_size A.
  Parameter Inline tm_dsubst_glue_to_fiber : forall sigma a f g,
    tm_dsubst sigma (glue_to_fiber a f g)
    = glue_to_fiber (csubst sigma a) (tm_dsubst sigma f) (tm_dsubst sigma g).
  Parameter Inline tm_dsubst_contr_extend : forall sigma A c b x,
    tm_dsubst sigma (contr_extend A c b x)
    = contr_extend (ty_dsubst sigma A) (tm_dsubst sigma c) (csubst sigma b) (tm_dsubst sigma x).

  (** The row's rules and the lemmas of its judgments that the proofs
      use. *)
  Parameter Inline T_fst : forall phi Gamma A B t,
    has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (fst t) A.
  Parameter Inline has_ty_dsubst_cof : forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
    has_ty (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A).
  Parameter Inline wf_glue_inv : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) ->
    wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\ has_ty (a :: phi) Gamma f (equiv T B).
  Parameter Inline kan_ok_wglue : forall phi Gamma a T f B h b c g,
    wf_ty phi Gamma (TGlue a T f B) -> has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
    has_ty phi Gamma b B -> has_ty (c :: phi) Gamma g (TGlue a T f B) ->
    tm_eq (c :: phi) Gamma (unglue a f g) b B ->
    tm_eq (c :: a :: phi) Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
    kan_ok phi Gamma (ty_dshift B) d1 d0 (cor a c) (wtube a f h c g) b.
  Parameter Inline wglue_fun_eq : forall phi Gamma a T f B h b c g,
    wf_ty phi Gamma (TGlue a T f B) -> has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
    has_ty phi Gamma b B -> has_ty (c :: phi) Gamma g (TGlue a T f B) ->
    tm_eq (c :: phi) Gamma (unglue a f g) b B ->
    tm_eq (c :: a :: phi) Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
    tm_eq (a :: phi) Gamma (app (equiv_fun f) (fst h))
      (com (ty_dshift B) d1 d0 (cor a c) (wtube a f h c g) b) B.
  Parameter Inline icom_glue_parts : forall phi Gamma a T f B r r' c t b,
    kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
    kan_ok phi Gamma B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b) /\
    has_ty (cor c (ceq r r') :: phi) Gamma (icom_tube r r' c t b)
      (TGlue (csubst1 r' a) (ty_dsubst1 r' T) (tm_dsubst1 r' f) (ty_dsubst1 r' B)) /\
    tm_eq (cor c (ceq r r') :: phi) Gamma
      (unglue (csubst1 r' a) (tm_dsubst1 r' f) (icom_tube r r' c t b))
      (icom_base a f B r r' c t b) (ty_dsubst1 r' B) /\
    has_ty (cor c (ceq r r') :: csubst1 r' a :: phi) Gamma
      (glue_to_fiber (csubst1 r' a) (tm_dsubst1 r' f) (icom_tube r r' c t b))
      (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f))
         (icom_base a f B r r' c t b)).
  Parameter Inline has_ty_kan : forall phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b -> has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
  Parameter Inline hfiber_wf : forall phi Gamma T B f b,
    wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
    has_ty phi Gamma b B -> wf_ty phi Gamma (hfiber T B f b).
  Parameter Inline wf_ty_incl : forall phi psi Gamma A,
    wf_ty phi Gamma A -> incl phi psi -> wf_ty psi Gamma A.
  Parameter Inline has_ty_incl : forall phi psi Gamma t A,
    has_ty phi Gamma t A -> incl phi psi -> has_ty psi Gamma t A.
  Parameter Inline has_ty_contr_extend : forall phi Gamma A c b x,
    wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) -> has_ty (b :: phi) Gamma x A ->
    has_ty phi Gamma (contr_extend A c b x) A /\ tm_eq (b :: phi) Gamma (contr_extend A c b x) x A.
  Parameter Inline has_ty_equiv_contr : forall phi Gamma T B f v,
    has_ty phi Gamma f (equiv T B) -> has_ty phi Gamma v B ->
    has_ty phi Gamma (app (snd f) v) (contractible (hfiber T B (equiv_fun f) v)).
  Parameter Inline has_ty_cof_le : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall psi, cof_le psi phi -> has_ty psi Gamma t A.
  Parameter Inline tm_eq_inst : forall phi Gamma t u A rho, tm_eq phi Gamma t u A -> sat rho phi ->
    tm_eq [] (dctx rho Gamma) (tm_dsubst rho t) (tm_dsubst rho u) (ty_dsubst rho A).
  Parameter Inline wf_ctx_dsubst : forall sigma Gamma,
    wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma).

  (** The row's computability and the lemmas of it that the proofs use. *)
  Parameter Inline ocompty_wf : forall Gamma A,
    ocompty Gamma A -> wf_ctx [] Gamma /\ wf_ty [] Gamma A.
  Parameter Inline ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A).
  Parameter Inline ocompty_glue : forall Gamma a T f B, ocompty Gamma (TGlue a T f B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TGlue a T f B) /\
    (forall rho, ocompty (dctx rho Gamma) (ty_dsubst rho B)) /\
    (forall rho, entails [] (csubst rho a) ->
       ocompty (dctx rho Gamma) (ty_dsubst rho T) /\
       ocomp (dctx rho Gamma) (equiv (ty_dsubst rho T) (ty_dsubst rho B)) (tm_dsubst rho f)).
  Parameter Inline ocomp_proj : forall Gamma A B u, ocomp Gamma (TSigma A B) u ->
    ocomp Gamma A (fst u) /\ ocomp Gamma (ty_subst1 (fst u) B) (snd u).
  Parameter Inline ocomp_path : forall Gamma B a0 a1 u, ocomp Gamma (TPath B a0 a1) u <->
    has_ty [] Gamma u (TPath B a0 a1) /\
    (forall rho r,
     ocomp (dctx rho Gamma) (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r)).
  Parameter Inline ocomp_glue_intro : forall Gamma a T f B t b,
    ocompty Gamma (TGlue a T f B) -> has_ty [a] Gamma t T ->
    tm_eq [a] Gamma (app (equiv_fun f) t) b B ->
    (forall rho, entails [] (csubst rho a) ->
     ocomp (dctx rho Gamma) (ty_dsubst rho T) (tm_dsubst rho t)) ->
    ocomp Gamma B b -> ocomp Gamma (TGlue a T f B) (glue a t b).
  Parameter Inline ocomp_unglue_any : forall Gamma a T f B u,
    ocompty Gamma (TGlue a T f B) -> ocomp Gamma (TGlue a T f B) u ->
    has_ty [a] Gamma f (equiv T B) -> ocomp Gamma B (unglue a f u).
  Parameter Inline ocomp_on_split : forall Gamma A a t b u,
    ocompty Gamma A -> has_ty [cor a b] Gamma (tsplit a t b u) A ->
    ocomp_on a Gamma A t -> ocomp_on b Gamma A u ->
    ocomp_on (cor a b) Gamma A (tsplit a t b u).
  Parameter Inline ocomp_on_dsubst : forall a Gamma A t sigma,
    ocomp_on a Gamma A t ->
    ocomp_on (csubst sigma a) (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma t).
  Parameter Inline ocomp_dsubst : forall sigma Gamma A u,
    ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u).
  Parameter Inline ocomp_equiv_fun : forall Gamma T B f,
    ocomp Gamma (equiv T B) f -> ocomp Gamma (TPi T (ty_ren S B)) (equiv_fun f).
  Parameter Inline ocompty_hfiber : forall Delta T B F v,
    ocompty Delta T -> ocompty Delta B -> ocomp Delta (TPi T (ty_ren S B)) F ->
    ocomp Delta B v -> ocompty Delta (hfiber T B F v).
  Parameter Inline kan_comp_hfiber : forall T B F v,
    (forall C, ty_size C <= ty_size T + ty_size B -> kan_comp C) ->
    kan_comp (ty_dshift (hfiber T B F v)).
  Parameter Inline ocomp_equiv_contr : forall Delta T B f v,
    wf_ctx [] Delta -> ocomp Delta (equiv T B) f -> ocomp Delta B v ->
    ocomp Delta (contractible (hfiber T B (equiv_fun f) v)) (app (snd f) v).
  Parameter Inline ocomp_contr_extend : forall Gamma A c b x,
    kan_comp (ty_dshift A) -> ocompty Gamma A -> ocomp Gamma (contractible A) c ->
    has_ty [b] Gamma x A -> ocomp_on b Gamma A x -> ocomp Gamma A (contr_extend A c b x).
  Parameter Inline ocomp_glue_to_fiber : forall Gamma a T f B g v,
    ocompty Gamma (TGlue a T f B) -> entails [] a -> ocomp Gamma (TGlue a T f B) g ->
    ocomp Gamma B v -> tm_eq [] Gamma (unglue a f g) v B ->
    ocomp Gamma (hfiber T B (equiv_fun f) v) (glue_to_fiber a f g).
End OpenWeakGlueJudgments.

Module Make (Import R : OpenWeakGlueJudgments).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** The tube of the [com] in [B] that [wglue] glues. *)
Local Notation wtube a f h c g :=
  (tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0)) (cshift c) (tm_dshift (unglue a f g))).

(** The parts of [icom_glue a T f B r r' c t b]: the [com] in [B] of
    the [unglue]s, and the tube at [r'] or the base. *)
Local Notation icom_base a f B r r' c t b :=
  (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)).
Local Notation icom_tube r r' c t b := (tsplit c (tm_dsubst1 r' t) (ceq r r') b).

(** The tube of a composition at the empty cofibration context. *)
Local Lemma kan_ok_tube Gamma A r r' a t b :
  kan_ok [] Gamma A r r' a t b -> has_ty [cshift a] (dshift_ctx Gamma) t A.
Proof. rewrite kan_ok_def, cshift_ctx_nil; intros H; exact (proj1 (proj2 H)). Qed.

(** The first component of an equivalence is a function. *)
Local Lemma has_ty_equiv_fun phi Gamma T B f :
  has_ty phi Gamma f (equiv T B) -> has_ty phi Gamma (equiv_fun f) (TPi T (ty_ren S B)).
Proof. rewrite equiv_def, equiv_fun_def; apply T_fst. Qed.

(** * Two systems of a weakened line *)

(** [unglue] of a term computable where [c] holds. *)
Lemma ocomp_on_unglue c Gamma a T f B g :
  ocompty Gamma (TGlue a T f B) -> ocomp_on c Gamma (TGlue a T f B) g ->
  ocomp_on c Gamma B (unglue a f g).
Proof.
  rewrite !ocomp_on_def; intros HA Hg rho Hr; destruct (ocompty_wf _ _ HA) as [_ Hw].
  destruct (wf_glue_inv _ _ _ _ _ _ Hw) as (_ & _ & Hf).
  pose proof (ocompty_dsubst rho _ _ HA) as HAr; rewrite ty_dsubst_glue in HAr.
  pose proof (has_ty_dsubst_cof _ _ _ _ Hf rho) as Hfr.
  cbn [map] in Hfr; rewrite ty_dsubst_equiv in Hfr.
  specialize (Hg rho Hr); rewrite ty_dsubst_glue in Hg; rewrite tm_dsubst_unglue.
  exact (ocomp_unglue_any _ _ _ _ _ _ HAr Hg Hfr).
Qed.

(** A path computable where [a] holds, applied to the fresh dimension
    of the weakened line. *)
Lemma ocomp_on_papp_shift a Gamma A p :
  (forall rho, entails [] (csubst rho a) -> exists x y,
     ocomp (dctx rho Gamma) (TPath (ty_dshift (ty_dsubst rho A)) x y) (tm_dsubst rho p)) ->
  ocomp_on (cshift a) (dshift_ctx Gamma) (ty_dshift A) (papp (tm_dshift p) (dvar 0)).
Proof.
  rewrite ocomp_on_def; intros H theta Hth; set (nu := fun n => dsubst theta (dshift n)).
  rewrite cshift_def, csubst_comp in Hth; fold nu in Hth.
  destruct (H nu Hth) as (x & y & Hp).
  apply ocomp_path in Hp as [_ Hp]; specialize (Hp dvar (dsubst theta (dvar 0))).
  rewrite dctx_id, tm_dsubst_id, ty_dsubst_dscons_dshift, ty_dsubst_id in Hp.
  rewrite <- dctx_dshift, dctx_comp, ty_dshift_def, ty_dsubst_comp; fold nu.
  rewrite tm_dsubst_papp, tm_dshift_def, tm_dsubst_comp; fold nu; exact Hp.
Qed.

(** * Weak glue *)

Theorem ocomp_wglue Gamma a T f B h b c g :
  kan_comp (ty_dshift B) -> ocompty Gamma (TGlue a T f B) ->
  has_ty [a] Gamma h (hfiber T B (equiv_fun f) b) -> has_ty [] Gamma b B ->
  has_ty [c] Gamma g (TGlue a T f B) -> tm_eq [c] Gamma (unglue a f g) b B ->
  tm_eq [c; a] Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
  ocomp_on a Gamma (hfiber T B (equiv_fun f) b) h -> ocomp Gamma B b ->
  ocomp_on c Gamma (TGlue a T f B) g ->
  ocomp Gamma (TGlue a T f B) (wglue a f B h b c g).
Proof.
  intros HK HA Hh Hb Hg Ev Eh Hhc Hbc Hgc.
  destruct (proj1 (ocompty_glue _ _ _ _ _) HA) as (HG & Hw & HBc & _).
  pose proof (kan_ok_wglue _ _ _ _ _ _ _ _ _ _ Hw Hh Hb Hg Ev Eh) as Hk.
  pose proof (HBc dvar) as HB0; rewrite dctx_id, ty_dsubst_id in HB0.
  assert (HBs : ocompty (dshift_ctx Gamma) (ty_dshift B))
    by (rewrite <- dctx_dshift, ty_dshift_def; exact (ocompty_dsubst dshift _ _ HB0)).
  rewrite wglue_def; apply ocomp_glue_intro;
    [exact HA | rewrite hfiber_def in Hh; exact (T_fst _ _ _ _ _ Hh)
      | exact (wglue_fun_eq _ _ _ _ _ _ _ _ _ _ Hw Hh Hb Hg Ev Eh) | |].
  - (* Where [α] holds, the fiber's first component. *)
    rewrite ocomp_on_def in Hhc; intros rho Ha; specialize (Hhc rho Ha).
    rewrite ty_dsubst_hfiber, hfiber_def in Hhc.
    rewrite tm_dsubst_fst; exact (proj1 (ocomp_proj _ _ _ _ Hhc)).
  - (* The [com] in [B]: on [α] the fiber's path, on [β] the [unglue]. *)
    rewrite kan_comp_def in HK; pose proof (HK Gamma d1 d0 _ _ _ HG Hk) as H.
    rewrite !ty_dsubst1_shift in H; apply H; clear H; [exact HBs | | exact Hbc].
    pose proof (kan_ok_tube _ _ _ _ _ _ _ Hk) as Ht.
    rewrite (cshift_def (cor a c)), csubst_cor, <- !cshift_def in Ht |- *.
    apply ocomp_on_split; [exact HBs | exact Ht | |].
    + apply ocomp_on_papp_shift; intros rho Ha.
      rewrite ocomp_on_def in Hhc; specialize (Hhc rho Ha).
      rewrite ty_dsubst_hfiber, hfiber_def in Hhc.
      apply ocomp_proj in Hhc as [_ Hs]; rewrite hfiber_path_ty in Hs.
      rewrite tm_dsubst_snd; eexists; eexists; exact Hs.
    + rewrite cshift_def, <- dctx_dshift, ty_dshift_def, tm_dshift_def.
      exact (ocomp_on_dsubst _ _ _ _ dshift (ocomp_on_unglue _ _ _ _ _ _ _ HA Hgc)).
Qed.

(** * The incoherent composition *)

(** By [ocomp_wglue]: the [com] [b'] of the [unglue]s is a [com] in
    [B]; the tube [g] is the tube at [r'] or the base; where [α] holds
    at [r'], [g]'s fiber is computable, and so is its extension by the
    contraction that the equivalence at [r'] gives, by [com] in the
    fiber. *)
Theorem ocomp_icom_glue Gamma a T f B r r' c t b :
  (forall C, ty_size C < ty_size (TGlue a T f B) -> kan_comp C) ->
  wf_ctx [] Gamma -> kan_ok [] Gamma (TGlue a T f B) r r' c t b ->
  ocompty (dshift_ctx Gamma) (TGlue a T f B) ->
  ocomp_on (cshift c) (dshift_ctx Gamma) (TGlue a T f B) t ->
  ocomp Gamma (ty_dsubst1 r (TGlue a T f B)) b ->
  ocomp Gamma (ty_dsubst1 r' (TGlue a T f B)) (icom_glue a T f B r r' c t b).
Proof.
  intros IH HG Hk HA Ht Hb.
  destruct (icom_glue_parts _ _ _ _ _ _ _ _ _ _ _ Hk) as (HkB & Hg & Eu & Hx).
  assert (Hst : forall s, ocompty Gamma (ty_dsubst1 s (TGlue a T f B))).
  { intros s; pose proof (ocompty_dsubst (dscons s dvar) _ _ HA) as H.
    rewrite dctx_dscons_dshift, dctx_id in H; rewrite ty_dsubst1_def; exact H. }
  pose proof (Hst r') as HA'; pose proof (Hst r) as HAr; clear Hst.
  (* the base, at the instances where [r] and [r'] agree *)
  assert (Hbr : forall rho, dsubst rho r = dsubst rho r' ->
    ocomp (dctx rho Gamma) (ty_dsubst rho (ty_dsubst1 r' (TGlue a T f B))) (tm_dsubst rho b)).
  { intros rho Hr.
    replace (ty_dsubst rho (ty_dsubst1 r' (TGlue a T f B)))
      with (ty_dsubst rho (ty_dsubst1 r (TGlue a T f B))).
    - exact (ocomp_dsubst rho _ _ _ Hb).
    - rewrite !ty_dsubst1_def, !ty_dsubst_comp; apply ty_dsubst_ext.
      intros [|n]; rewrite ?dscons_0, ?dscons_S; [exact Hr | reflexivity]. }
  rewrite ty_dsubst1_glue in HAr, Hb, HA', Hbr |- *.
  pose proof (proj2 (ocompty_wf _ _ HAr)) as Hwr.
  rewrite icom_glue_def.
  set (a' := csubst1 r' a) in *; set (f' := tm_dsubst1 r' f) in *;
    set (B' := ty_dsubst1 r' B) in *; set (T' := ty_dsubst1 r' T) in *.
  set (b' := icom_base a f B r r' c t b) in *.
  set (d := cor c (ceq r r')) in *; set (g := icom_tube r r' c t b) in *.
  set (A := hfiber T' B' (equiv_fun f') b') in *.
  destruct (proj1 (ocompty_glue _ _ _ _ _) HA) as (_ & _ & HBc & _).
  destruct (proj1 (ocompty_glue _ _ _ _ _) HA') as (_ & Hw' & HBc' & HTc').
  destruct (wf_glue_inv _ _ _ _ _ _ Hw') as (HB' & HT' & Hf').
  destruct (wf_glue_inv _ _ _ _ _ _ Hwr) as (_ & _ & Hfr).
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HkB) as Hb'.
  (* the composition [b'] of the [unglue]s, in [B] *)
  assert (Hb'c : ocomp Gamma B' b').
  { pose proof (HBc dvar) as HB0; rewrite dctx_id, ty_dsubst_id in HB0.
    pose proof (IH B ltac:(rewrite ty_size_glue; lia)) as K; rewrite kan_comp_def in K.
    apply (K _ _ _ _ _ _ HG HkB HB0).
    - exact (ocomp_on_unglue _ _ _ _ _ _ _ HA Ht).
    - exact (ocomp_unglue_any _ _ _ _ _ _ HAr Hb Hfr). }
  (* the tube [g], in the Glue type at [r'] *)
  assert (Hgc : ocomp_on d Gamma (TGlue a' T' f' B') g).
  { apply ocomp_on_split; [exact HA' | exact Hg | |].
    - pose proof (ocomp_on_dsubst _ _ _ _ (dscons r' dvar) Ht) as H.
      rewrite <- csubst1_def, csubst1_shift, dctx_dscons_dshift, dctx_id, <- ty_dsubst1_def,
        <- tm_dsubst1_def, ty_dsubst1_glue in H.
      exact H.
    - rewrite ocomp_on_def; intros rho Hr; rewrite csubst_ceq in Hr; apply entails_nil_eq in Hr.
      exact (Hbr rho Hr). }
  rewrite ocomp_on_def in Hgc.
  (* the fiber of [g], where [a'] and [d] hold *)
  assert (Hxs : forall sigma, entails [] (csubst sigma a') -> entails [] (csubst sigma d) ->
    ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma (glue_to_fiber a' f' g))).
  { intros sigma Ha Hd; unfold A; rewrite ty_dsubst_hfiber, tm_dsubst_glue_to_fiber.
    rewrite tm_dsubst_equiv_fun.
    pose proof (ocompty_dsubst sigma _ _ HA') as HAs; rewrite ty_dsubst_glue in HAs.
    pose proof (Hgc sigma Hd) as Hgs; rewrite ty_dsubst_glue in Hgs.
    apply (ocomp_glue_to_fiber _ _ _ _ _ _ _ HAs Ha Hgs (ocomp_dsubst sigma _ _ _ Hb'c)).
    pose proof (tm_eq_inst _ _ _ _ _ sigma Eu (sat_cons _ _ _ (sat_nil _) Hd)) as H.
    rewrite tm_dsubst_unglue in H; exact H. }
  (* its extension, where [a'] holds *)
  assert (HwA : wf_ty [a'] Gamma A)
    by (apply hfiber_wf; [exact HT' | eapply wf_ty_incl; [exact HB' | inc] |
        exact (has_ty_equiv_fun _ _ _ _ _ Hf') | eapply has_ty_incl; [exact Hb' | inc]]).
  destruct (has_ty_contr_extend _ _ _ _ _ _ HwA
    (has_ty_equiv_contr _ _ _ _ _ _ Hf' (has_ty_incl [] [a'] _ _ _ Hb' ltac:(inc))) Hx)
    as [Hh Eh].
  apply ocomp_wglue; [| exact HA' | exact Hh | exact Hb' | exact Hg | exact Eu | exact Eh | |
    exact Hb'c | rewrite ocomp_on_def; exact Hgc].
  - apply IH; unfold B'; rewrite ty_dshift_def, ty_dsubst1_def, !ty_size_dsubst, ty_size_glue; lia.
  - rewrite ocomp_on_def; intros rho Ha; rewrite tm_dsubst_contr_extend.
    destruct (HTc' rho Ha) as [HTr Hfr'].
    apply ocomp_contr_extend.
    + unfold A; rewrite ty_dsubst_hfiber; apply kan_comp_hfiber; intros C HC; apply IH.
      unfold T', B' in HC; rewrite !ty_dsubst1_def, !ty_size_dsubst in HC.
      rewrite ty_size_glue; lia.
    + unfold A; rewrite ty_dsubst_hfiber, tm_dsubst_equiv_fun.
      apply ocompty_hfiber; [exact HTr | exact (HBc' rho) | exact (ocomp_equiv_fun _ _ _ _ Hfr') |
        exact (ocomp_dsubst rho _ _ _ Hb'c)].
    + unfold A; rewrite ty_dsubst_hfiber, tm_dsubst_app, tm_dsubst_snd, tm_dsubst_equiv_fun.
      exact (ocomp_equiv_contr _ _ _ _ _ (wf_ctx_dsubst rho _ HG) Hfr'
        (ocomp_dsubst rho _ _ _ Hb'c)).
    + pose proof (has_ty_dsubst_cof _ _ _ _ Hx rho) as Hxr; cbn [map] in Hxr.
      apply (has_ty_cof_le _ _ _ _ Hxr), cof_le_intro.
      intros e [<- | [<- | []]]; [apply E_hyp; now left |].
      apply (entails_weaken _ _ Ha); intros ? [].
    + rewrite ocomp_on_def; intros theta Hth; rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
      rewrite csubst_comp in Hth; apply Hxs; [| exact Hth].
      pose proof (entails_subst _ _ Ha theta) as H; cbn [map] in H; now rewrite csubst_comp in H.
Qed.

End Make.
