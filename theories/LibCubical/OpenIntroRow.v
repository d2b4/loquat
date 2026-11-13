(** Computability of the introductions of Σ and path types for open
    terms, over any cubical rung's judgments and the computability of
    its fundamental lemma of open terms: a pair of computable terms, the
    second at the family's instance at the first, is computable in a
    computable Σ type; and an abstraction of a dimension whose body is
    computable, with its line, at every stage and every dimension term
    is computable, in a path type that is then computable. A module type
    [OpenIntroJudgments] holds C1a's dimension terms, the row's syntax,
    judgments and computability, and the laws, rules and lemmas the
    proofs use, and a functor [Make] over it proves the two theorems. A
    rung's `RowOpenIntro.v` gives the fields, and its `OpenIntro.v`
    includes [Make] at that row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C1c's to C3's [OpenIntro.v]
    (CartesianPiSigma, CartesianGlue, CartesianCircle), written after
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §3,
    Case Si-C (p. 7) and Case Pa-C (p. 8). Folded from a section file
    of the shared library into this functor on 2026-11-13 (owner
    decision of that day, decisions.md); the module type and functor
    follow the reuse pilot (`docs/experiments/cubical-reuse.md`,
    "Variant (b)").

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** C1a's dimension terms and substitutions, the row's syntax,
    judgments and computability, and the laws, rules and lemmas the
    proofs of [Make] use; [has_ty_dsubst_nil] is the substitution of
    dimensions in a judgment with no cofibrations. *)
Module Type OpenIntroJudgments.
  Parameter Inline dim cof : Type.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline d0 d1 : dim.
  Parameter Inline dscons : dim -> (nat -> dim) -> nat -> dim.
  Parameter Inline dup : (nat -> dim) -> nat -> dim.
  Parameter Inline cshift_ctx : list cof -> list cof.

  Parameter Inline ty tm : Type.
  Parameter Inline TSigma : ty -> ty -> ty.
  Parameter Inline TPath : ty -> tm -> tm -> ty.
  Parameter Inline pair : tm -> tm -> tm.
  Parameter Inline fst snd plam : tm -> tm.
  Parameter Inline papp : tm -> dim -> tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline tm_dsubst1 : dim -> tm -> tm.
  Parameter Inline ty_subst1 : tm -> ty -> ty.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline ocompty : list ty -> ty -> Prop.
  Parameter Inline ocomp : list ty -> ty -> tm -> Prop.
  Parameter Inline ocompfam : list ty -> ty -> ty -> Prop.

  (** ** The row's definitions and computations, which it proves by
      [eq_refl] *)
  Parameter Inline ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A.
  Parameter Inline ty_dsubst_sigma : forall sigma A B,
    ty_dsubst sigma (TSigma A B) = TSigma (ty_dsubst sigma A) (ty_dsubst sigma B).
  Parameter Inline ty_dsubst_path : forall sigma A a0 a1,
    ty_dsubst sigma (TPath A a0 a1)
    = TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1).
  Parameter Inline tm_dsubst_pair : forall sigma u v,
    tm_dsubst sigma (pair u v) = pair (tm_dsubst sigma u) (tm_dsubst sigma v).
  Parameter Inline tm_dsubst_plam : forall sigma t,
    tm_dsubst sigma (plam t) = plam (tm_dsubst (dup sigma) t).

  (** ** The row's laws of substitutions of dimensions *)
  Parameter Inline dctx_id : forall Gamma, map (ty_dsubst dvar) Gamma = Gamma.
  Parameter Inline tm_dsubst_id : forall t, tm_dsubst dvar t = t.
  Parameter Inline ty_dsubst_subst1 : forall sigma u C,
    ty_dsubst sigma (ty_subst1 u C) = ty_subst1 (tm_dsubst sigma u) (ty_dsubst sigma C).
  Parameter Inline ty_dsubst1_dup : forall r rho B,
    ty_dsubst1 r (ty_dsubst (dup rho) B) = ty_dsubst (dscons r rho) B.
  Parameter Inline tm_dsubst1_dup : forall r rho t,
    tm_dsubst1 r (tm_dsubst (dup rho) t) = tm_dsubst (dscons r rho) t.

  (** ** The row's rules and the lemmas of its judgments *)
  Parameter Inline T_pair : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) -> has_ty phi Gamma (pair u v) (TSigma A B).
  Parameter Inline E_sym : forall phi Gamma t u A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A.
  Parameter Inline E_fst_beta : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) -> tm_eq phi Gamma (fst (pair u v)) u A.
  Parameter Inline E_snd_beta : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) ->
    tm_eq phi Gamma (snd (pair u v)) v (ty_subst1 u B).
  Parameter Inline E_path_beta : forall phi Gamma A a0 a1 t r,
    has_ty phi Gamma (plam t) (TPath A a0 a1) ->
    tm_eq phi Gamma (papp (plam t) r) (tm_dsubst1 r t) (ty_dsubst1 r A).
  Parameter Inline E_papp0 : forall phi Gamma A a0 a1 t,
    has_ty phi Gamma t (TPath A a0 a1) -> tm_eq phi Gamma (papp t d0) a0 (ty_dsubst1 d0 A).
  Parameter Inline E_papp1 : forall phi Gamma A a0 a1 t,
    has_ty phi Gamma t (TPath A a0 a1) -> tm_eq phi Gamma (papp t d1) a1 (ty_dsubst1 d1 A).
  Parameter Inline wf_sigma_inv : forall phi Gamma A B,
    wf_ty phi Gamma (TSigma A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.
  Parameter Inline wf_path_inv : forall phi Gamma A a0 a1,
    wf_ty phi Gamma (TPath A a0 a1) ->
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) /\ has_ty phi Gamma a1 (ty_dsubst1 d1 A).
  Parameter Inline has_ty_wf_ty : forall phi Gamma t A, has_ty phi Gamma t A -> wf_ty phi Gamma A.
  Parameter Inline tm_eq_has_ty : forall phi Gamma t u A,
    tm_eq phi Gamma t u A -> has_ty phi Gamma t A /\ has_ty phi Gamma u A.
  Parameter Inline wf_ctx_dsubst : forall sigma Gamma,
    wf_ctx [] Gamma -> wf_ctx [] (map (ty_dsubst sigma) Gamma).
  Parameter Inline has_ty_dsubst_nil : forall sigma Gamma t A,
    has_ty [] Gamma t A ->
    has_ty [] (map (ty_dsubst sigma) Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A).
  Parameter Inline ty_eq_subst1_arg : forall phi Gamma C u u' B,
    wf_ctx phi Gamma -> wf_ty phi (B :: Gamma) C -> has_ty phi Gamma u B ->
    tm_eq phi Gamma u u' B -> ty_eq phi Gamma (ty_subst1 u C) (ty_subst1 u' C).

  (** ** The row's computability at Σ and path types and its lemmas *)
  Parameter Inline ocompty_wf : forall Gamma A,
    ocompty Gamma A -> wf_ctx [] Gamma /\ wf_ty [] Gamma A.
  Parameter Inline ocompty_sigma : forall Gamma A B, ocompty Gamma (TSigma A B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TSigma A B) /\ ocompfam Gamma A B.
  Parameter Inline ocompty_path : forall Gamma B a0 a1, ocompty Gamma (TPath B a0 a1) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TPath B a0 a1) /\
    (forall rho r, ocompty (map (ty_dsubst rho) Gamma) (ty_dsubst (dscons r rho) B)) /\
    ocomp Gamma (ty_dsubst1 d0 B) a0 /\ ocomp Gamma (ty_dsubst1 d1 B) a1.
  Parameter Inline ocomp_sigma : forall Gamma A B u, ocomp Gamma (TSigma A B) u <->
    has_ty [] Gamma u (TSigma A B) /\
    (forall rho,
      ocomp (map (ty_dsubst rho) Gamma) (ty_dsubst rho A) (fst (tm_dsubst rho u)) /\
      ocomp (map (ty_dsubst rho) Gamma) (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B))
        (snd (tm_dsubst rho u))).
  Parameter Inline ocomp_path : forall Gamma B a0 a1 u, ocomp Gamma (TPath B a0 a1) u <->
    has_ty [] Gamma u (TPath B a0 a1) /\
    (forall rho r,
      ocomp (map (ty_dsubst rho) Gamma) (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r)).
  Parameter Inline ocomp_typed : forall Gamma A u, ocomp Gamma A u -> has_ty [] Gamma u A.
  Parameter Inline ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (map (ty_dsubst sigma) Gamma) (ty_dsubst sigma A).
  Parameter Inline ocomp_dsubst : forall sigma Gamma A u,
    ocomp Gamma A u ->
    ocomp (map (ty_dsubst sigma) Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u).
  Parameter Inline ocompfam_here : forall Gamma A B, ocompfam Gamma A B -> wf_ctx [] Gamma ->
    ocompty Gamma A /\ (forall a, ocomp Gamma A a -> ocompty Gamma (ty_subst1 a B)).
  Parameter Inline ocomp_conv : forall Gamma A B u,
    wf_ctx [] Gamma -> ty_eq [] Gamma A B -> ocomp Gamma A u -> ocomp Gamma B u.
  Parameter Inline ocomp_tm_eq : forall Gamma A u v,
    ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A -> has_ty [] Gamma v A ->
    ocomp Gamma A v.
End OpenIntroJudgments.

Module Make (Import R : OpenIntroJudgments).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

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
    pose proof (has_ty_dsubst_nil rho _ _ _ Hp) as Hp'; rewrite ty_dsubst_path, tm_dsubst_plam in Hp'.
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

End Make.
