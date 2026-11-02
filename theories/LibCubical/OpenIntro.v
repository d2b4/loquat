(** Computability of the introductions of Σ and path types for open
    terms, generic over the terms, the judgments and the computability
    of the cubical rows' fundamental lemma of open terms: a pair of
    computable terms, the second at the family's instance at the first,
    is computable in a computable Σ type; and an abstraction of a
    dimension whose body is computable, with its line, at every stage
    and every dimension term is computable, in a path type that is then
    computable. As in [OpenInstances.v], each lemma takes C1a's
    dimensions, the row's syntax, judgments and computability, and the
    rules and lemmas its proof uses as arguments, every one of them in
    the order of the section below, so that a row takes a lemma as
    [gen x] with a notation [gen] that supplies them. The row's
    single substitution of a dimension and its computations of
    dimension substitution through Σ and path types, pairs and
    abstractions are hypotheses that it proves by [eq_refl].

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C1c's to C3's [OpenIntro.v]
    (CartesianPiSigma, CartesianGlue, CartesianCircle), written after
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §3,
    Case Si-C (p. 7) and Case Pa-C (p. 8).

    System: LibCubical. Layer: semantic metatheory.
    Dependencies: Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section OpenIntro.

(** C1a's dimension terms and substitutions, and its contexts of
    cofibrations under a binder of a dimension. *)
Variables (dim cof : Type) (dvar : nat -> dim) (d0 d1 : dim)
  (dscons : dim -> (nat -> dim) -> nat -> dim) (dup : (nat -> dim) -> nat -> dim)
  (cshift_ctx : list cof -> list cof).

(** The row's syntax, operations, judgments and computability. *)
Variables (ty tm : Type) (TSigma : ty -> ty -> ty) (TPath : ty -> tm -> tm -> ty)
  (pair : tm -> tm -> tm) (fst snd : tm -> tm) (plam : tm -> tm) (papp : tm -> dim -> tm)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
  (ty_subst1 : tm -> ty -> ty) (dshift_ctx : list ty -> list ty)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (ocompty : list ty -> ty -> Prop) (ocomp : list ty -> ty -> tm -> Prop)
  (ocompfam : list ty -> ty -> ty -> Prop).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** The row's definitions and computations, which it proves by
    [eq_refl]. *)
Hypotheses
  (ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A)
  (ty_dsubst_sigma : forall sigma A B,
    ty_dsubst sigma (TSigma A B) = TSigma (ty_dsubst sigma A) (ty_dsubst sigma B))
  (ty_dsubst_path : forall sigma A a0 a1,
    ty_dsubst sigma (TPath A a0 a1)
    = TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1))
  (tm_dsubst_pair : forall sigma u v,
    tm_dsubst sigma (pair u v) = pair (tm_dsubst sigma u) (tm_dsubst sigma v))
  (tm_dsubst_plam : forall sigma t, tm_dsubst sigma (plam t) = plam (tm_dsubst (dup sigma) t)).

(** The row's laws of substitutions of dimensions. *)
Hypotheses
  (dctx_id : forall Gamma, dctx dvar Gamma = Gamma)
  (tm_dsubst_id : forall t, tm_dsubst dvar t = t)
  (ty_dsubst_subst1 : forall sigma u C,
    ty_dsubst sigma (ty_subst1 u C) = ty_subst1 (tm_dsubst sigma u) (ty_dsubst sigma C))
  (ty_dsubst1_dup : forall r rho B,
    ty_dsubst1 r (ty_dsubst (dup rho) B) = ty_dsubst (dscons r rho) B)
  (tm_dsubst1_dup : forall r rho t,
    tm_dsubst1 r (tm_dsubst (dup rho) t) = tm_dsubst (dscons r rho) t).

(** The row's rules and the lemmas of its judgments that the proofs
    use. *)
Hypotheses
  (T_pair : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) -> has_ty phi Gamma (pair u v) (TSigma A B))
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_fst_beta : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) -> tm_eq phi Gamma (fst (pair u v)) u A)
  (E_snd_beta : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) ->
    tm_eq phi Gamma (snd (pair u v)) v (ty_subst1 u B))
  (E_path_beta : forall phi Gamma A a0 a1 t r,
    has_ty phi Gamma (plam t) (TPath A a0 a1) ->
    tm_eq phi Gamma (papp (plam t) r) (tm_dsubst1 r t) (ty_dsubst1 r A))
  (E_papp0 : forall phi Gamma A a0 a1 t,
    has_ty phi Gamma t (TPath A a0 a1) -> tm_eq phi Gamma (papp t d0) a0 (ty_dsubst1 d0 A))
  (E_papp1 : forall phi Gamma A a0 a1 t,
    has_ty phi Gamma t (TPath A a0 a1) -> tm_eq phi Gamma (papp t d1) a1 (ty_dsubst1 d1 A))
  (wf_sigma_inv : forall phi Gamma A B,
    wf_ty phi Gamma (TSigma A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B)
  (wf_path_inv : forall phi Gamma A a0 a1,
    wf_ty phi Gamma (TPath A a0 a1) ->
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) /\ has_ty phi Gamma a1 (ty_dsubst1 d1 A))
  (has_ty_wf_ty : forall phi Gamma t A, has_ty phi Gamma t A -> wf_ty phi Gamma A)
  (tm_eq_has_ty : forall phi Gamma t u A,
    tm_eq phi Gamma t u A -> has_ty phi Gamma t A /\ has_ty phi Gamma u A)
  (wf_ctx_dsubst : forall sigma Gamma, wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma))
  (has_ty_dsubst : forall sigma Gamma t A,
    has_ty [] Gamma t A -> has_ty [] (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A))
  (ty_eq_subst1_arg : forall phi Gamma C u u' B,
    wf_ctx phi Gamma -> wf_ty phi (B :: Gamma) C -> has_ty phi Gamma u B ->
    tm_eq phi Gamma u u' B -> ty_eq phi Gamma (ty_subst1 u C) (ty_subst1 u' C)).

(** The row's computability at Σ and path types and the lemmas of it
    that the proofs use. *)
Hypotheses
  (ocompty_wf : forall Gamma A, ocompty Gamma A -> wf_ctx [] Gamma /\ wf_ty [] Gamma A)
  (ocompty_sigma : forall Gamma A B, ocompty Gamma (TSigma A B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TSigma A B) /\ ocompfam Gamma A B)
  (ocompty_path : forall Gamma B a0 a1, ocompty Gamma (TPath B a0 a1) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TPath B a0 a1) /\
    (forall rho r, ocompty (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
    ocomp Gamma (ty_dsubst1 d0 B) a0 /\ ocomp Gamma (ty_dsubst1 d1 B) a1)
  (ocomp_sigma : forall Gamma A B u, ocomp Gamma (TSigma A B) u <->
    has_ty [] Gamma u (TSigma A B) /\
    (forall rho,
      ocomp (dctx rho Gamma) (ty_dsubst rho A) (fst (tm_dsubst rho u)) /\
      ocomp (dctx rho Gamma) (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B))
        (snd (tm_dsubst rho u))))
  (ocomp_path : forall Gamma B a0 a1 u, ocomp Gamma (TPath B a0 a1) u <->
    has_ty [] Gamma u (TPath B a0 a1) /\
    (forall rho r,
      ocomp (dctx rho Gamma) (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r)))
  (ocomp_typed : forall Gamma A u, ocomp Gamma A u -> has_ty [] Gamma u A)
  (ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A))
  (ocomp_dsubst : forall sigma Gamma A u,
    ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u))
  (ocompfam_here : forall Gamma A B, ocompfam Gamma A B -> wf_ctx [] Gamma ->
    ocompty Gamma A /\ (forall a, ocomp Gamma A a -> ocompty Gamma (ty_subst1 a B)))
  (ocomp_conv : forall Gamma A B u,
    wf_ctx [] Gamma -> ty_eq [] Gamma A B -> ocomp Gamma A u -> ocomp Gamma B u)
  (ocomp_tm_eq : forall Gamma A u v,
    ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A -> has_ty [] Gamma v A ->
    ocomp Gamma A v).

(** * Pairs *)

Theorem ocomp_pair Delta A B u v :
  ocompty Delta (TSigma A B) -> ocomp Delta A u -> ocomp Delta (ty_subst1 u B) v ->
  ocomp Delta (TSigma A B) (pair u v).
Proof.
  intros HT Hu Hv.
  destruct (ocompty_wf _ _ HT) as [HG Hw]; apply wf_sigma_inv in Hw as [HA HB].
  apply ocomp_sigma; split;
    [exact (T_pair _ _ _ _ _ _ HA HB (ocomp_typed _ _ _ Hu) (ocomp_typed _ _ _ Hv)) |].
  intros rho; pose proof (wf_ctx_dsubst rho _ HG) as HD.
  pose proof (ocompty_dsubst rho _ _ HT) as HT'; rewrite ty_dsubst_sigma in HT'.
  pose proof (proj2 (ocompty_wf _ _ HT')) as Hw; apply wf_sigma_inv in Hw as [HA' HB'].
  apply ocompty_sigma in HT' as (_ & _ & Hf).
  destruct (ocompfam_here _ _ _ Hf HD) as [HTA HTB].
  pose proof (ocomp_dsubst rho _ _ _ Hu) as Hu'.
  pose proof (ocomp_dsubst rho _ _ _ Hv) as Hv'; rewrite ty_dsubst_subst1 in Hv'.
  pose proof (E_fst_beta _ _ _ _ _ _ HA' HB' (ocomp_typed _ _ _ Hu') (ocomp_typed _ _ _ Hv'))
    as Hfst.
  pose proof (E_snd_beta _ _ _ _ _ _ HA' HB' (ocomp_typed _ _ _ Hu') (ocomp_typed _ _ _ Hv'))
    as Hsnd.
  rewrite tm_dsubst_pair; split.
  - apply ocomp_tm_eq with (tm_dsubst rho u);
      [exact HTA | exact Hu' | apply E_sym, Hfst | exact (proj1 (tm_eq_has_ty _ _ _ _ _ Hfst))].
  - apply ocomp_conv with (ty_subst1 (tm_dsubst rho u) (ty_dsubst rho B)); [exact HD | |].
    + exact (ty_eq_subst1_arg _ _ _ _ _ _ HD HB' (ocomp_typed _ _ _ Hu') (E_sym _ _ _ _ _ Hfst)).
    + apply ocomp_tm_eq with (tm_dsubst rho v);
        [exact (HTB _ Hu') | exact Hv' | apply E_sym, Hsnd |
         exact (proj1 (tm_eq_has_ty _ _ _ _ _ Hsnd))].
Qed.

(** * Abstractions of a dimension *)

Theorem ocomp_plam Delta A a0 a1 t :
  wf_ctx [] Delta -> has_ty [] Delta (plam t) (TPath A a0 a1) ->
  (forall rho r,
     ocompty (dctx rho Delta) (ty_dsubst (dscons r rho) A) /\
     ocomp (dctx rho Delta) (ty_dsubst (dscons r rho) A) (tm_dsubst (dscons r rho) t)) ->
  ocompty Delta (TPath A a0 a1) /\ ocomp Delta (TPath A a0 a1) (plam t).
Proof.
  intros HG Hp Hb.
  assert (Hline : forall rho r,
    ocompty (dctx rho Delta) (ty_dsubst (dscons r rho) A) /\
    ocomp (dctx rho Delta) (ty_dsubst (dscons r rho) A) (papp (tm_dsubst rho (plam t)) r)).
  { intros rho r; destruct (Hb rho r) as [HT Hc]; split; [exact HT |].
    pose proof (has_ty_dsubst rho _ _ _ Hp) as Hp'; rewrite ty_dsubst_path, tm_dsubst_plam in Hp'.
    pose proof (E_path_beta _ _ _ _ _ _ r Hp') as Hbeta.
    rewrite ty_dsubst1_dup, tm_dsubst1_dup in Hbeta.
    rewrite tm_dsubst_plam; apply ocomp_tm_eq with (tm_dsubst (dscons r rho) t);
      [exact HT | exact Hc | apply E_sym, Hbeta | exact (proj1 (tm_eq_has_ty _ _ _ _ _ Hbeta))]. }
  assert (Hpc : ocomp Delta (TPath A a0 a1) (plam t)).
  { apply ocomp_path; split; [exact Hp |]; intros rho r; exact (proj2 (Hline rho r)). }
  split; [| exact Hpc].
  pose proof (has_ty_wf_ty _ _ _ _ Hp) as Hw.
  pose proof (wf_path_inv _ _ _ _ _ Hw) as (_ & Ha0 & Ha1).
  apply ocompty_path; split; [exact HG | split; [exact Hw | split]].
  { intros rho r; exact (proj1 (Hline rho r)). }
  destruct (Hline dvar d0) as [HT0 Hc0]; destruct (Hline dvar d1) as [HT1 Hc1].
  rewrite dctx_id, <- ty_dsubst1_def in HT0, Hc0, HT1, Hc1; rewrite tm_dsubst_id in Hc0, Hc1.
  split.
  - apply ocomp_tm_eq with (papp (plam t) d0);
      [exact HT0 | exact Hc0 | exact (E_papp0 _ _ _ _ _ _ Hp) | exact Ha0].
  - apply ocomp_tm_eq with (papp (plam t) d1);
      [exact HT1 | exact Hc1 | exact (E_papp1 _ _ _ _ _ _ Hp) | exact Ha1].
Qed.

End OpenIntro.
