(** Computability of systems and contractions for open terms, generic
    over the terms, the judgments and the computability of the cubical
    rows with Glue types: a system [tsplit] of terms computable on its
    faces is computable on their union; a computable contraction joins
    its centre to any computable element by a computable path; the
    second component of a computable equivalence at a computable
    element is a computable contraction of its fiber; and
    [contr_extend] by a computable contraction of a partial element
    computable where it is defined is computable. As in
    [OpenInstances.v], each lemma takes C1a's dimensions and
    cofibrations, the row's syntax, judgments and computability, and
    the rules and lemmas its proof uses as arguments, every one of them
    in the order of the section below, so that a row takes a lemma as
    [gen x] with a notation [gen] that supplies them. The row's
    definitions of [contractible], [equiv], [equiv_fun],
    [contr_extend], [ocomp_on], [kan_comp] and its shifts, and its
    computations of substitution through Π types, [tsplit], path
    application, application and the second projection, are hypotheses
    that it proves by [eq_refl].

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenFiber.v] (CartesianGlue,
    CartesianCircle), written for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 ([contr_extend_partial],
    p. 442), with the computability predicates of Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, §3 (Cases Si-C and Pa-C,
    pp. 7–8).

    System: LibCubical. Layer: semantic metatheory.
    Dependencies: Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section OpenContr.

(** C1a's dimension terms and substitutions, cofibrations, their
    substitution and entailment. *)
Variables (dim cof : Type) (dvar : nat -> dim) (d0 d1 : dim)
  (dsubst : (nat -> dim) -> dim -> dim)
  (dscons : dim -> (nat -> dim) -> nat -> dim) (dshift : nat -> dim)
  (cor : cof -> cof -> cof) (csubst : (nat -> dim) -> cof -> cof) (cshift : cof -> cof)
  (entails : list cof -> cof -> Prop).

(** The row's syntax, operations, judgments, computability and
    definitions. *)
Variables (ty tm : Type) (TPi TSigma : ty -> ty -> ty) (TPath : ty -> tm -> tm -> ty)
  (var : nat -> tm) (app : tm -> tm -> tm) (fst snd : tm -> tm) (papp : tm -> dim -> tm)
  (com : ty -> dim -> dim -> cof -> tm -> tm -> tm) (tsplit : cof -> tm -> cof -> tm -> tm)
  (contractible : ty -> ty) (hfiber : ty -> ty -> tm -> tm -> ty) (equiv : ty -> ty -> ty)
  (equiv_fun : tm -> tm) (contr_extend : ty -> tm -> cof -> tm -> tm)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_ren : (nat -> nat) -> ty -> ty) (ty_subst : (nat -> tm) -> ty -> ty)
  (up : (nat -> tm) -> nat -> tm) (scons : tm -> (nat -> tm) -> nat -> tm)
  (ty_subst1 : tm -> ty -> ty) (ty_dsubst1 : dim -> ty -> ty)
  (ty_dshift : ty -> ty) (tm_dshift : tm -> tm) (dshift_ctx : list ty -> list ty)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop)
  (ocompty : list ty -> ty -> Prop) (ocomp : list ty -> ty -> tm -> Prop)
  (ocomp_on : cof -> list ty -> ty -> tm -> Prop) (kan_comp : ty -> Prop).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** The row's definitions and computations, which it proves by
    [eq_refl]. *)
Hypotheses
  (contractible_def : forall A, contractible A =
    TSigma A (TPi (ty_ren S A) (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0))))
  (equiv_def : forall T B, equiv T B =
    TSigma (TPi T (ty_ren S B))
      (TPi (ty_ren S B)
         (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)))))
  (equiv_fun_def : forall f, equiv_fun f = fst f)
  (contr_extend_def : forall A c b x, contr_extend A c b x =
    com (ty_dshift A) d0 d1 b (papp (tm_dshift (app (snd c) x)) (dvar 0)) (fst c))
  (ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A)
  (tm_dshift_def : forall t, tm_dshift t = tm_dsubst dshift t)
  (cshift_def : forall a, cshift a = csubst dshift a)
  (csubst_cor : forall sigma a b, csubst sigma (cor a b) = cor (csubst sigma a) (csubst sigma b))
  (ty_subst1_def : forall u C, ty_subst1 u C = ty_subst (scons u var) C)
  (ty_subst_pi : forall tau A B, ty_subst tau (TPi A B) = TPi (ty_subst tau A) (ty_subst (up tau) B))
  (tm_dsubst_tsplit : forall sigma a t b u,
    tm_dsubst sigma (tsplit a t b u)
    = tsplit (csubst sigma a) (tm_dsubst sigma t) (csubst sigma b) (tm_dsubst sigma u))
  (tm_dsubst_papp : forall sigma t r,
    tm_dsubst sigma (papp t r) = papp (tm_dsubst sigma t) (dsubst sigma r))
  (tm_dsubst_app : forall sigma t u, tm_dsubst sigma (app t u) = app (tm_dsubst sigma t) (tm_dsubst sigma u))
  (tm_dsubst_snd : forall sigma t, tm_dsubst sigma (snd t) = snd (tm_dsubst sigma t))
  (ocomp_on_def : forall a Gamma A t, ocomp_on a Gamma A t =
    (forall rho, entails [] (csubst rho a) ->
     ocomp (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho t)))
  (kan_comp_def : forall A, kan_comp A =
    (forall Gamma r r' a t b,
     wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
     ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
     ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b))).

(** C1a's laws, and the row's laws of substitution. *)
Hypotheses
  (csubst_comp : forall sigma tau a,
    csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a)
  (entails_nil_or : forall a b, entails [] (cor a b) -> entails [] a \/ entails [] b)
  (dctx_id : forall Gamma, dctx dvar Gamma = Gamma)
  (dctx_comp : forall sigma tau Gamma,
    dctx tau (dctx sigma Gamma) = dctx (fun n => dsubst tau (sigma n)) Gamma)
  (dctx_dshift : forall Gamma, dctx dshift Gamma = dshift_ctx Gamma)
  (ty_dsubst_id : forall A, ty_dsubst dvar A = A)
  (tm_dsubst_id : forall t, tm_dsubst dvar t = t)
  (ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A)
  (tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t)
  (ty_subst1_shift : forall v B, ty_subst1 v (ty_ren S B) = B)
  (ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A)
  (ty_dsubst_dscons_dshift : forall r rho A, ty_dsubst (dscons r rho) (ty_dshift A) = ty_dsubst rho A)
  (ty_dsubst_contractible : forall sigma A,
    ty_dsubst sigma (contractible A) = contractible (ty_dsubst sigma A))
  (contr_path_ty : forall A u x,
    ty_subst1 x (ty_subst (up (scons u var)) (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0)))
    = TPath (ty_dshift A) u x)
  (equiv_contr_ty : forall T B f v,
    ty_subst1 v (ty_subst (up (scons f var))
      (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0))))
    = contractible (hfiber T B f v)).

(** The row's rules and the lemmas of its judgments that the proofs
    use. *)
Hypotheses
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_split_l : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi a -> tm_eq phi Gamma (tsplit a t b u) t A)
  (E_split_r : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi b -> tm_eq phi Gamma (tsplit a t b u) u A)
  (has_ty_cof_cut : forall phi a Gamma t A,
    entails phi a -> has_ty (a :: phi) Gamma t A -> has_ty phi Gamma t A)
  (has_ty_dsubst_cof : forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
    has_ty (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A))
  (wf_ctx_dsubst : forall sigma Gamma, wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma))
  (kan_ok_contr_extend : forall phi Gamma A c b x,
    wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) -> has_ty (b :: phi) Gamma x A ->
    kan_ok phi Gamma (ty_dshift A) d0 d1 b (papp (tm_dshift (app (snd c) x)) (dvar 0)) (fst c)).

(** The row's computability and the lemmas of it that the proofs use. *)
Hypotheses
  (ocompty_wf : forall Gamma A, ocompty Gamma A -> wf_ctx [] Gamma /\ wf_ty [] Gamma A)
  (ocomp_typed : forall Gamma A u, ocomp Gamma A u -> has_ty [] Gamma u A)
  (ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A))
  (ocomp_dsubst : forall sigma Gamma A u,
    ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u))
  (ocomp_tm_eq : forall Gamma A u v,
    ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A -> has_ty [] Gamma v A ->
    ocomp Gamma A v)
  (ocomp_proj : forall Gamma A B u, ocomp Gamma (TSigma A B) u ->
    ocomp Gamma A (fst u) /\ ocomp Gamma (ty_subst1 (fst u) B) (snd u))
  (ocomp_app_here : forall Gamma A B u a,
    wf_ctx [] Gamma -> ocomp Gamma (TPi A B) u -> ocomp Gamma A a ->
    ocomp Gamma (ty_subst1 a B) (app u a))
  (ocomp_path : forall Gamma B a0 a1 u, ocomp Gamma (TPath B a0 a1) u <->
    has_ty [] Gamma u (TPath B a0 a1) /\
    (forall rho r,
     ocomp (dctx rho Gamma) (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r))).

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

End OpenContr.
