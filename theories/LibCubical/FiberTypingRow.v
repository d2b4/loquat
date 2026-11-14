(** The typing of the parts of the cubical rows' Kan equation of Glue
    types that do not compose in a Glue type, generic over the terms and
    the judgments: a contraction joins its centre to any element;
    [contr_extend] extends a partial element of a contractible type;
    where [α] holds, [glue_to_fiber] puts an element of a Glue type in
    the fiber of its equivalence over its [unglue]; the first component
    of an equivalence is a function, and the second contracts each
    fiber; with the laws of substitution of one term into the types of a
    contraction's paths, of a fiber's path and of an equivalence's
    contractions, and of one dimension into a path applied to a fresh
    dimension, which the proofs use. A module type
    [FiberTypingJudgments] holds C1a's dimensions and cofibrations, the
    row's syntax, judgments and definitions, its computations, as laws,
    and the laws, rules and lemmas the proofs use; a functor [Make] over
    it proves the lemmas. A rung's `RowFiberTyping.v` gives the fields,
    and its `FiberTyping.v` includes [Make] at that row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's to C5's [FiberTyping.v]
    (CartesianGlue, CartesianCircle, CartesianUniverses,
    CartesianTarget), written for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 ([Contractible],
    [HFiber], [Equiv] and [contr_extend_partial], pp. 442–443) and §2.11
    ([glue_to_fiber], p. 448), which give the types of
    [contr_extend_partial] (p. 442) and [glue_to_fiber] (p. 448), the
    latter with the reasons its two components are typed, but derive
    neither. Folded from the shared library's section file
    `FiberTyping.v` into this functor on 2026-11-13 (owner decision of
    that day, decisions.md), with the five laws of syntax that each
    rung proved for itself; the module type and functor follow the reuse
    pilot (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

Module Type FiberTypingJudgments.
  (** C1a's dimension terms, cofibrations and dimension substitutions,
      and its entailment and order. *)
  Parameter Inline dim cof : Type.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline d0 d1 : dim.
  Parameter Inline dshift : nat -> dim.
  Parameter Inline dup : (nat -> dim) -> nat -> dim.
  Parameter Inline dsubst : (nat -> dim) -> dim -> dim.
  Parameter Inline dscons : dim -> (nat -> dim) -> nat -> dim.
  Parameter Inline ceq : dim -> dim -> cof.
  Parameter Inline cshift : cof -> cof.
  Parameter Inline cshift_ctx : list cof -> list cof.
  Parameter Inline entails : list cof -> cof -> Prop.
  Parameter Inline cof_le : list cof -> list cof -> Prop.

  (** The row's syntax, operations, judgments and definitions. *)
  Parameter Inline ty tm : Type.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline tm_dsubst1 : dim -> tm -> tm.
  Parameter Inline ty_dshift : ty -> ty.
  Parameter Inline tm_dshift : tm -> tm.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline ty_subst : (nat -> tm) -> ty -> ty.
  Parameter Inline tm_subst : (nat -> tm) -> tm -> tm.
  Parameter Inline dlift : (nat -> tm) -> nat -> tm.
  Parameter Inline up : (nat -> tm) -> nat -> tm.
  Parameter Inline scons : tm -> (nat -> tm) -> nat -> tm.
  Parameter Inline ty_subst1 : tm -> ty -> ty.
  Parameter Inline TPi TSigma : ty -> ty -> ty.
  Parameter Inline TPath : ty -> tm -> tm -> ty.
  Parameter Inline TGlue : cof -> ty -> tm -> ty -> ty.
  Parameter Inline var : nat -> tm.
  Parameter Inline app pair : tm -> tm -> tm.
  Parameter Inline fst snd plam : tm -> tm.
  Parameter Inline papp : tm -> dim -> tm.
  Parameter Inline unglue : cof -> tm -> tm -> tm.
  Parameter Inline com : ty -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline contractible : ty -> ty.
  Parameter Inline hfiber : ty -> ty -> tm -> tm -> ty.
  Parameter Inline equiv : ty -> ty -> ty.
  Parameter Inline equiv_fun : tm -> tm.
  Parameter Inline contr_extend : ty -> tm -> cof -> tm -> tm.
  Parameter Inline glue_to_fiber : cof -> tm -> tm -> tm.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop.

  (** The row's contexts under a substitution of dimensions. *)
  Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

  (** C1a's and the row's definitions and computations, which the row
      proves by [eq_refl]. *)
  Parameter Inline cshift_ctx_cons : forall a phi,
    cshift_ctx (a :: phi) = cshift a :: cshift_ctx phi.
  Parameter Inline ty_dshift_path : forall A a0 a1,
    ty_dshift (TPath A a0 a1) = TPath (ty_dsubst (dup dshift) A) (tm_dshift a0) (tm_dshift a1).
  Parameter Inline contractible_def : forall A, contractible A =
    TSigma A (TPi (ty_ren S A) (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0))).
  Parameter Inline hfiber_def : forall T B f b, hfiber T B f b =
    TSigma T (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S f) (var 0)) (tm_ren S b)).
  Parameter Inline equiv_def : forall T B, equiv T B =
    TSigma (TPi T (ty_ren S B))
      (TPi (ty_ren S B)
         (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)))).
  Parameter Inline equiv_fun_def : forall f, equiv_fun f = fst f.
  Parameter Inline contr_extend_def : forall A c b x, contr_extend A c b x =
    com (ty_dshift A) d0 d1 b (papp (tm_dshift (app (snd c) x)) (dvar 0)) (fst c).
  Parameter Inline glue_to_fiber_def : forall a f g,
    glue_to_fiber a f g = pair g (plam (tm_dshift (unglue a f g))).
  Parameter Inline kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)).
  Parameter Inline ty_subst1_def : forall u C, ty_subst1 u C = ty_subst (scons u var) C.
  Parameter Inline tm_dsubst1_def : forall r t, tm_dsubst1 r t = tm_dsubst (dscons r dvar) t.
  Parameter Inline scons_0 : forall u tau, scons u tau 0 = u.
  Parameter Inline scons_S : forall u tau n, scons u tau (S n) = tau n.
  Parameter Inline dscons_0 : forall r sigma, dscons r sigma 0 = r.
  Parameter Inline dsubst_dvar : forall sigma n, dsubst sigma (dvar n) = sigma n.
  Parameter Inline ty_subst_TPi : forall tau A B,
    ty_subst tau (TPi A B) = TPi (ty_subst tau A) (ty_subst (up tau) B).
  Parameter Inline ty_subst_TPath : forall tau A a0 a1, ty_subst tau (TPath A a0 a1) =
    TPath (ty_subst (dlift tau) A) (tm_subst tau a0) (tm_subst tau a1).
  Parameter Inline tm_subst_var : forall tau n, tm_subst tau (var n) = tau n.
  Parameter Inline tm_subst_app : forall tau t u,
    tm_subst tau (app t u) = app (tm_subst tau t) (tm_subst tau u).
  Parameter Inline tm_dsubst_papp : forall sigma t r,
    tm_dsubst sigma (papp t r) = papp (tm_dsubst sigma t) (dsubst sigma r).

  (** C1a's rules of entailment and order, and the row's laws, stated at
      the types they rewrite. *)
  Parameter Inline E_hyp : forall phi a, In a phi -> entails phi a.
  Parameter Inline entails_refl : forall phi r, entails phi (ceq r r).
  Parameter Inline cof_le_cut : forall phi a, entails phi a -> cof_le phi (a :: phi).
  Parameter Inline ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A.
  Parameter Inline tm_dsubst1_shift : forall r t, tm_dsubst1 r (tm_dshift t) = t.
  Parameter Inline ty_subst_dshift : forall tau A,
    ty_subst (dlift tau) (ty_dshift A) = ty_dshift (ty_subst tau A).
  Parameter Inline ty_subst1_up : forall v sigma X,
    ty_subst1 v (ty_subst (up sigma) X) = ty_subst (scons v sigma) X.
  Parameter Inline ty_subst_ren : forall A tau xi,
    ty_subst tau (ty_ren xi A) = ty_subst (fun n => tau (xi n)) A.
  Parameter Inline tm_subst_ren : forall t tau xi,
    tm_subst tau (tm_ren xi t) = tm_subst (fun n => tau (xi n)) t.
  Parameter Inline ty_subst_id : forall A, ty_subst var A = A.
  Parameter Inline tm_subst_id : forall t, tm_subst var t = t.
  Parameter Inline ty_subst_ext : forall A tau rho,
    (forall n, tau n = rho n) -> ty_subst tau A = ty_subst rho A.
  Parameter Inline tm_subst_ext : forall t tau rho,
    (forall n, tau n = rho n) -> tm_subst tau t = tm_subst rho t.
  Parameter Inline ty_subst_contractible : forall tau A,
    ty_subst tau (contractible A) = contractible (ty_subst tau A).
  Parameter Inline ty_subst_hfiber : forall tau T B f b, ty_subst tau (hfiber T B f b)
    = hfiber (ty_subst tau T) (ty_subst tau B) (tm_subst tau f) (tm_subst tau b).
  Parameter Inline ty_dsubst1_fill : forall A, ty_dsubst1 (dvar 0) (ty_dsubst (dup dshift) A) = A.

  (** The row's rules; [T_plam_wf] and [T_unglue_wf] take the premises of
      well-formedness that some rows' rules ask for and others do not. *)
  Parameter Inline T_app : forall phi Gamma A B t u,
    has_ty phi Gamma t (TPi A B) -> has_ty phi Gamma u A -> has_ty phi Gamma (app t u) (ty_subst1 u B).
  Parameter Inline T_pair : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) -> has_ty phi Gamma (pair u v) (TSigma A B).
  Parameter Inline T_fst : forall phi Gamma A B t,
    has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (fst t) A.
  Parameter Inline T_snd : forall phi Gamma A B t,
    has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (snd t) (ty_subst1 (fst t) B).
  Parameter Inline T_plam_wf : forall phi Gamma A t a0 a1,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
    tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
    tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
    has_ty phi Gamma (plam t) (TPath A a0 a1).
  Parameter Inline T_papp : forall phi Gamma A a0 a1 t r,
    has_ty phi Gamma t (TPath A a0 a1) -> has_ty phi Gamma (papp t r) (ty_dsubst1 r A).
  Parameter Inline T_unglue_wf : forall phi Gamma a T f B g,
    wf_ty phi Gamma (TGlue a T f B) ->
    has_ty (a :: phi) Gamma f (equiv T B) -> has_ty phi Gamma g (TGlue a T f B) ->
    has_ty phi Gamma (unglue a f g) B.
  Parameter Inline T_conv : forall phi Gamma t A B,
    has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B.
  Parameter Inline TE_glue_face : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) -> entails phi a -> ty_eq phi Gamma (TGlue a T f B) T.
  Parameter Inline E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A.
  Parameter Inline E_trans : forall phi Gamma t u v A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A.
  Parameter Inline E_conv : forall phi Gamma t u A B,
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B.
  Parameter Inline E_fst : forall phi Gamma A B t t',
    tm_eq phi Gamma t t' (TSigma A B) -> tm_eq phi Gamma (fst t) (fst t') A.
  Parameter Inline E_snd : forall phi Gamma A B t t',
    tm_eq phi Gamma t t' (TSigma A B) -> tm_eq phi Gamma (snd t) (snd t') (ty_subst1 (fst t) B).
  Parameter Inline E_fst_beta : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) -> tm_eq phi Gamma (fst (pair u v)) u A.
  Parameter Inline E_snd_beta : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) -> tm_eq phi Gamma (snd (pair u v)) v (ty_subst1 u B).
  Parameter Inline E_papp : forall phi Gamma A a0 a1 t t' r r',
    tm_eq phi Gamma t t' (TPath A a0 a1) -> entails phi (ceq r r') ->
    tm_eq phi Gamma (papp t r) (papp t' r') (ty_dsubst1 r A).
  Parameter Inline E_papp0 : forall phi Gamma A a0 a1 t,
    has_ty phi Gamma t (TPath A a0 a1) -> tm_eq phi Gamma (papp t d0) a0 (ty_dsubst1 d0 A).
  Parameter Inline E_papp1 : forall phi Gamma A a0 a1 t,
    has_ty phi Gamma t (TPath A a0 a1) -> tm_eq phi Gamma (papp t d1) a1 (ty_dsubst1 d1 A).
  Parameter Inline E_com_tube : forall phi Gamma A r r' a t b,
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) -> entails phi a ->
    tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A).
  Parameter Inline E_unglue_face : forall phi Gamma a T f B g,
    has_ty phi Gamma g (TGlue a T f B) -> entails phi a ->
    tm_eq phi Gamma (unglue a f g) (app (equiv_fun f) g) B.

  (** The lemmas of the row's judgments that the proofs use. *)
  Parameter Inline wf_ty_wf_ctx : forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma.
  Parameter Inline wf_ty_dshift : forall phi Gamma A,
    wf_ty phi Gamma A -> wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A).
  Parameter Inline has_ty_dshift : forall phi Gamma t A,
    has_ty phi Gamma t A -> has_ty (cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift t) (ty_dshift A).
  Parameter Inline tm_eq_dshift : forall phi Gamma t u A,
    tm_eq phi Gamma t u A ->
    tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift t) (tm_dshift u) (ty_dshift A).
  Parameter Inline has_ty_cof_weaken : forall phi a Gamma t A,
    has_ty phi Gamma t A -> has_ty (a :: phi) Gamma t A.
  Parameter Inline has_ty_cof_cut : forall phi a Gamma t A,
    entails phi a -> has_ty (a :: phi) Gamma t A -> has_ty phi Gamma t A.
  Parameter Inline wf_ty_cof_le : forall phi Gamma A, wf_ty phi Gamma A ->
    forall psi, cof_le psi phi -> wf_ty psi Gamma A.
  Parameter Inline wf_sigma_inv : forall phi Gamma A B,
    wf_ty phi Gamma (TSigma A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.
  Parameter Inline wf_glue_inv : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) ->
    wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\ has_ty (a :: phi) Gamma f (equiv T B).
  Parameter Inline ty_eq_subst1_arg : forall phi Gamma C u u' B,
    wf_ctx phi Gamma -> wf_ty phi (B :: Gamma) C -> has_ty phi Gamma u B ->
    tm_eq phi Gamma u u' B -> ty_eq phi Gamma (ty_subst1 u C) (ty_subst1 u' C).
  Parameter Inline has_ty_kan : forall phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b -> has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
  Parameter Inline hfiber_wf : forall phi Gamma T B f b,
    wf_ty phi Gamma T -> wf_ty phi Gamma B ->
    has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
    wf_ty phi Gamma (hfiber T B f b).
End FiberTypingJudgments.

Module Make (Import R : FiberTypingJudgments).

(** * Laws of the row's syntax *)

(** A substitution that is the identity on every variable. *)
Local Lemma ty_subst_var_ext tau A : (forall n, tau n = var n) -> ty_subst tau A = A.
Proof. intros H; rewrite (ty_subst_ext A tau var H); apply ty_subst_id. Qed.

Local Lemma tm_subst_var_ext tau t : (forall n, tau n = var n) -> tm_subst tau t = t.
Proof. intros H; rewrite (tm_subst_ext t tau var H); apply tm_subst_id. Qed.

(** The type of a contraction's paths, at its centre [u] and [x]. *)
Lemma contr_path_ty A u x :
  ty_subst1 x (ty_subst (up (scons u var))
    (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0))) =
  TPath (ty_dshift A) u x.
Proof.
  rewrite ty_subst1_up, ty_subst_TPath, !tm_subst_var, scons_S, !scons_0, ty_subst_dshift,
    !ty_subst_ren, (ty_subst_var_ext _ A); [reflexivity |].
  intros n; cbv beta; now rewrite !scons_S.
Qed.

(** A path applied to a fresh dimension, at [r]. *)
Lemma papp_shift_end r p :
  tm_dsubst1 r (papp (tm_dshift p) (dvar 0)) = papp p r.
Proof.
  rewrite tm_dsubst1_def, tm_dsubst_papp, dsubst_dvar, dscons_0, <- tm_dsubst1_def.
  now rewrite tm_dsubst1_shift.
Qed.

(** The type of a fiber's path, at the fiber's first component [g]. *)
Lemma hfiber_path_ty B F v g :
  ty_subst1 g (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)) =
  TPath (ty_dshift B) (app F g) v.
Proof.
  rewrite ty_subst1_def, ty_subst_TPath, tm_subst_app, tm_subst_var, scons_0, ty_subst_dshift,
    ty_subst_ren, !tm_subst_ren, (ty_subst_var_ext _ B), (tm_subst_var_ext _ F),
    (tm_subst_var_ext _ v); [reflexivity | ..]; intros n; cbv beta; now rewrite scons_S.
Qed.

(** A Π type over a weakened domain, at [u]. *)
Lemma ty_subst1_pi_shift u A B :
  ty_subst1 u (TPi (ty_ren S A) B) = TPi A (ty_subst (up (scons u var)) B).
Proof.
  rewrite ty_subst1_def, ty_subst_TPi, ty_subst_ren, (ty_subst_var_ext _ A); [reflexivity |].
  intros n; cbv beta; now rewrite scons_S.
Qed.

(** The type of an equivalence's contractions, at [f] and [v]. *)
Lemma equiv_contr_ty T B f v :
  ty_subst1 v (ty_subst (up (scons f var))
    (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)))) =
  contractible (hfiber T B f v).
Proof.
  rewrite ty_subst1_up, ty_subst_contractible, ty_subst_hfiber, !tm_subst_var, scons_S,
    !scons_0, !ty_subst_ren, (ty_subst_var_ext _ T), (ty_subst_var_ext _ B);
    [reflexivity | ..]; intros n; cbv beta; now rewrite !scons_S.
Qed.

(** The first component of an equivalence is a function. *)
Lemma has_ty_equiv_fun phi Gamma T B f :
  has_ty phi Gamma f (equiv T B) -> has_ty phi Gamma (equiv_fun f) (TPi T (ty_ren S B)).
Proof. rewrite equiv_def, equiv_fun_def; apply T_fst. Qed.

(** * Paths of a contraction *)

(** A contraction [c] of [A] joins its centre to any [x] in [A]. *)
Lemma has_ty_contr_path phi Gamma A c x :
  has_ty phi Gamma c (contractible A) -> has_ty phi Gamma x A ->
  has_ty phi Gamma (app (snd c) x) (TPath (ty_dshift A) (fst c) x).
Proof.
  intros Hc Hx; rewrite <- (contr_path_ty A (fst c) x).
  apply (T_app _ _ A); [| exact Hx].
  rewrite contractible_def in Hc; pose proof (T_snd _ _ _ _ _ Hc) as Hs.
  rewrite ty_subst1_pi_shift in Hs; exact Hs.
Qed.

(** A path in a type that does not depend on its dimension, applied to
    a fresh dimension. *)
Lemma has_ty_papp_shift phi Gamma A a0 a1 p :
  has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) (papp (tm_dshift p) (dvar 0)) (ty_dshift A).
Proof.
  intros Hp; pose proof (has_ty_dshift _ _ _ _ Hp) as H0; rewrite ty_dshift_path in H0.
  pose proof (T_papp _ _ _ _ _ _ (dvar 0) H0) as H.
  now rewrite ty_dsubst1_fill in H.
Qed.

Lemma tm_eq_papp_shift phi Gamma A a0 a1 p q :
  tm_eq phi Gamma p q (TPath (ty_dshift A) a0 a1) ->
  tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (papp (tm_dshift p) (dvar 0))
    (papp (tm_dshift q) (dvar 0)) (ty_dshift A).
Proof.
  intros E; pose proof (tm_eq_dshift _ _ _ _ _ E) as E'; rewrite ty_dshift_path in E'.
  pose proof (E_papp _ _ _ _ _ _ _ (dvar 0) (dvar 0) E' (entails_refl _ _)) as H.
  now rewrite ty_dsubst1_fill in H.
Qed.

(** * Extension of a partial element of a contractible type *)

(** The premises of the [com] of [contr_extend]. *)
Lemma kan_ok_contr_extend phi Gamma A c b x :
  wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) -> has_ty (b :: phi) Gamma x A ->
  kan_ok phi Gamma (ty_dshift A) d0 d1 b (papp (tm_dshift (app (snd c) x)) (dvar 0)) (fst c).
Proof.
  intros HA Hc Hx.
  assert (Hp : has_ty (b :: phi) Gamma (app (snd c) x) (TPath (ty_dshift A) (fst c) x))
    by (apply has_ty_contr_path; [apply has_ty_cof_weaken |]; assumption).
  rewrite kan_ok_def; split; [exact (wf_ty_dshift _ _ _ HA) |].
  split; [rewrite <- cshift_ctx_cons; exact (has_ty_papp_shift _ _ _ _ _ _ Hp) |].
  rewrite contractible_def in Hc.
  split; [rewrite ty_dsubst1_shift; exact (T_fst _ _ _ _ _ Hc) |].
  rewrite papp_shift_end; exact (E_papp0 _ _ _ _ _ _ Hp).
Qed.

(** [contr_extend] is an element of [A] that is [x] where [b] holds. *)
Lemma has_ty_contr_extend phi Gamma A c b x :
  wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) -> has_ty (b :: phi) Gamma x A ->
  has_ty phi Gamma (contr_extend A c b x) A /\
  tm_eq (b :: phi) Gamma (contr_extend A c b x) x A.
Proof.
  intros HA Hc Hx.
  assert (Hp : has_ty (b :: phi) Gamma (app (snd c) x) (TPath (ty_dshift A) (fst c) x))
    by (apply has_ty_contr_path; [apply has_ty_cof_weaken |]; assumption).
  pose proof (kan_ok_contr_extend _ _ _ _ _ _ HA Hc Hx) as Hk.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ Hk) as H.
  rewrite contr_extend_def; split; [now rewrite ty_dsubst1_shift in H |].
  apply has_ty_cof_weaken with (a := b) in H.
  pose proof (E_com_tube _ _ _ _ _ _ _ _ H (E_hyp _ _ (in_eq _ _))) as E.
  rewrite papp_shift_end in E.
  pose proof (E_trans _ _ _ _ _ _ E (E_papp1 _ _ _ _ _ _ Hp)) as E'.
  now rewrite ty_dsubst1_shift in E'.
Qed.

(** * The fiber of an element of a Glue type *)

(** The premises of the pair [glue_to_fiber a f g]. *)
Lemma glue_to_fiber_parts phi Gamma a T f B g v :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  has_ty phi Gamma g (TGlue a T f B) -> has_ty phi Gamma v B ->
  tm_eq phi Gamma (unglue a f g) v B ->
  wf_ty phi Gamma T /\
  wf_ty phi (T :: Gamma)
    (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S (equiv_fun f)) (var 0)) (tm_ren S v)) /\
  has_ty phi Gamma g T /\
  has_ty phi Gamma (plam (tm_dshift (unglue a f g))) (TPath (ty_dshift B) (app (equiv_fun f) g) v).
Proof.
  intros HG Ha Hg Hv Ev.
  destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  pose proof (wf_ty_cof_le _ _ _ HT _ (cof_le_cut _ _ Ha)) as HT'.
  pose proof (has_ty_cof_cut _ _ _ _ _ Ha Hf) as Hf'; rewrite equiv_def in Hf'.
  assert (HF : has_ty phi Gamma (equiv_fun f) (TPi T (ty_ren S B)))
    by (rewrite equiv_fun_def; exact (T_fst _ _ _ _ _ Hf')).
  pose proof (hfiber_wf _ _ _ _ _ _ HT' HB HF Hv) as Hw; rewrite hfiber_def in Hw.
  split; [exact HT' |]; split; [exact (proj2 (wf_sigma_inv _ _ _ _ Hw)) |].
  split; [exact (T_conv _ _ _ _ _ Hg (TE_glue_face _ _ _ _ _ _ HG Ha)) |].
  apply T_plam_wf.
  - exact (wf_ty_dshift _ _ _ HB).
  - exact (has_ty_dshift _ _ _ _ (T_unglue_wf _ _ _ _ _ _ _ HG Hf Hg)).
  - rewrite tm_dsubst1_shift, ty_dsubst1_shift; exact (E_unglue_face _ _ _ _ _ _ _ Hg Ha).
  - rewrite tm_dsubst1_shift, ty_dsubst1_shift; exact Ev.
Qed.

(** Where [α] holds, [glue_to_fiber a f g] is in the fiber of [f] over
    [v] when [unglue a f g] is [v]. *)
Lemma has_ty_glue_to_fiber phi Gamma a T f B g v :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  has_ty phi Gamma g (TGlue a T f B) -> has_ty phi Gamma v B ->
  tm_eq phi Gamma (unglue a f g) v B ->
  has_ty phi Gamma (glue_to_fiber a f g) (hfiber T B (equiv_fun f) v).
Proof.
  intros HG Ha Hg Hv Ev.
  destruct (glue_to_fiber_parts _ _ _ _ _ _ _ _ HG Ha Hg Hv Ev) as (HT & HP & HgT & Hp).
  rewrite glue_to_fiber_def, hfiber_def.
  apply T_pair; [exact HT | exact HP | exact HgT | now rewrite hfiber_path_ty].
Qed.

(** Where [α] holds, a term equal to [glue_to_fiber a f g] has the path
    of [glue_to_fiber a f g]. *)
Lemma fiber_snd_eq phi Gamma a T f B g v h :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  has_ty phi Gamma g (TGlue a T f B) -> has_ty phi Gamma v B ->
  tm_eq phi Gamma (unglue a f g) v B ->
  tm_eq phi Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) v) ->
  tm_eq phi Gamma (snd h) (plam (tm_dshift (unglue a f g)))
    (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) v).
Proof.
  intros HG Ha Hg Hv Ev E.
  destruct (glue_to_fiber_parts _ _ _ _ _ _ _ _ HG Ha Hg Hv Ev) as (HT & HP & HgT & Hp).
  rewrite glue_to_fiber_def, hfiber_def in E.
  rewrite <- hfiber_path_ty; rewrite <- hfiber_path_ty in Hp.
  pose proof (E_snd _ _ _ _ _ _ E) as E1.
  pose proof (E_snd_beta _ _ _ _ _ _ HT HP HgT Hp) as E2.
  pose proof (E_trans _ _ _ _ _ _ (E_fst _ _ _ _ _ _ E)
    (E_fst_beta _ _ _ _ _ _ HT HP HgT Hp)) as Ef.
  pose proof (ty_eq_subst1_arg _ _ _ _ _ _ (wf_ty_wf_ctx _ _ _ HT) HP HgT
    (E_sym _ _ _ _ _ Ef)) as TE.
  exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ E2 TE)).
Qed.

(** * Contractions of fibers *)

(** The second component of an equivalence at [v] contracts the fiber
    over [v]. *)
Lemma has_ty_equiv_contr phi Gamma T B f v :
  has_ty phi Gamma f (equiv T B) -> has_ty phi Gamma v B ->
  has_ty phi Gamma (app (snd f) v) (contractible (hfiber T B (equiv_fun f) v)).
Proof.
  intros Hf Hv; rewrite equiv_def in Hf; pose proof (T_snd _ _ _ _ _ Hf) as Hs.
  rewrite ty_subst1_pi_shift in Hs.
  pose proof (T_app _ _ _ _ _ _ Hs Hv) as H.
  rewrite equiv_contr_ty in H; rewrite equiv_fun_def; exact H.
Qed.

End Make.
