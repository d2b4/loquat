(** Computability of the Kan operation at Σ types for open terms, given
    it at the types no larger than either component, generic over the
    terms, the judgments and the computability of the cubical rows'
    fundamental lemma of open terms: [com] is [com_sigma], a pair whose
    first component is a [com] in the line of the first components and
    whose second is a [com] in the line of the second, over the filling
    of the first; filling is computable when [com] is at the weakened
    line. A module type [OpenKanSigmaJudgments] holds C1a's dimensions
    and cofibrations, the row's syntax, judgments and computability, the
    row's definitions of [ocomp_on], [kan_comp], [kan_ok] and filling
    and its computations of substitution through Σ types and
    projections, as laws, and the laws, rules and lemmas the proofs use;
    a functor [Make] over it proves the theorems. A rung's
    `RowOpenKanSigma.v` gives the fields, and its `OpenKanSigma.v`
    includes [Make] at that row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenKanSigma.v]
    (CartesianGlue, CartesianCircle), written after C1c's
    [OpenKanSigma.v] (CartesianPiSigma), for the equation of [com] in Σ
    types of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.8 (p. 445), after Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.19 (1), filling, (14)
    (pp. 23–24), and case Si-C (pp. 25–26). Its [kan_comp_sigma] states
    the first conclusion of Theorem 4.19 (1), the composition
    computable, from any [r] to any [r'] where the theorem's goes from
    [i0] to [i1]; the second, the composition forced equal to its
    reduct, is not stated. Filling is here a composition from [r] to a
    fresh dimension, computable when [com] is at the weakened line
    ([ocomp_fill]), where the paper's is a composition along the
    connection [i ∧ j] (p. 24). Folded from a section file of the
    shared library into this functor on 2026-11-13 (owner decision of
    that day, decisions.md); the module type and functor follow the
    reuse pilot (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
Import ListNotations.

(** C1a's dimensions and cofibrations, the row's syntax, judgments,
    computability and definitions, and the laws, rules and lemmas the
    proofs of [Make] use. *)
Module Type OpenKanSigmaJudgments.
  (** C1a's dimension terms and substitutions, cofibrations, their
      substitution, entailment and order. *)
  Parameter Inline dim cof : Type.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline dsubst : (nat -> dim) -> dim -> dim.
  Parameter Inline dscons : dim -> (nat -> dim) -> nat -> dim.
  Parameter Inline dshift : nat -> dim.
  Parameter Inline dup : (nat -> dim) -> nat -> dim.
  Parameter Inline dshift_dim : dim -> dim.
  Parameter Inline csubst : (nat -> dim) -> cof -> cof.
  Parameter Inline cshift : cof -> cof.
  Parameter Inline cshift_ctx : list cof -> list cof.
  Parameter Inline ceq : dim -> dim -> cof.
  Parameter Inline entails : list cof -> cof -> Prop.
  Parameter Inline cof_le : list cof -> list cof -> Prop.

  (** The row's syntax, operations, judgments, computability and
      definitions. *)
  Parameter Inline ty tm : Type.
  Parameter Inline TSigma : ty -> ty -> ty.
  Parameter Inline fst snd : tm -> tm.
  Parameter Inline com : ty -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline com_sigma : ty -> ty -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline fill : ty -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline tm_dshift : tm -> tm.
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
  Parameter Inline cshift_def : forall a, cshift a = csubst dshift a.
  Parameter Inline dshift_ctx_def : forall Gamma, dshift_ctx Gamma = dctx dshift Gamma.
  Parameter Inline tm_dshift_def : forall t, tm_dshift t = tm_dsubst dshift t.
  Parameter Inline fill_def : forall A r a t b, fill A r a t b
    = com (ty_dsubst (dup dshift) A) (dshift_dim r) (dvar 0) (cshift a)
        (tm_dsubst (dup dshift) t) (tm_dshift b).
  Parameter Inline ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A.
  Parameter Inline ty_size_sigma : forall A B, ty_size (TSigma A B) = S (ty_size A + ty_size B).
  Parameter Inline ty_dsubst_sigma : forall sigma A B,
    ty_dsubst sigma (TSigma A B) = TSigma (ty_dsubst sigma A) (ty_dsubst sigma B).
  Parameter Inline tm_dsubst_fst : forall sigma t, tm_dsubst sigma (fst t) = fst (tm_dsubst sigma t).
  Parameter Inline tm_dsubst_snd : forall sigma t, tm_dsubst sigma (snd t) = snd (tm_dsubst sigma t).
  Parameter Inline kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)).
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
  Parameter Inline dscons_comp_shift : forall r n,
    dsubst dshift (dscons r dvar n) = dsubst (dscons (dshift_dim r) dvar) (dup dshift n).
  Parameter Inline entails_refl : forall phi r, entails phi (ceq r r).
  Parameter Inline cof_le_intro : forall psi phi,
    (forall c, In c phi -> entails psi c) -> cof_le psi phi.

  (** The row's laws of substitution, size and filling. *)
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
  Parameter Inline ty_size_dsubst : forall sigma A, ty_size (ty_dsubst sigma A) = ty_size A.
  Parameter Inline ty_size_subst1 : forall u A, ty_size (ty_subst1 u A) = ty_size A.
  Parameter Inline ty_dsubst1_fill : forall A, ty_dsubst1 (dvar 0) (ty_dsubst (dup dshift) A) = A.
  Parameter Inline fill_dsubst1 : forall A r a t b s, tm_dsubst1 s (fill A r a t b) = com A r s a t b.
  Parameter Inline tm_dsubst_com_sigma : forall sigma A B r r' a t b,
    tm_dsubst sigma (com_sigma A B r r' a t b)
    = com_sigma (ty_dsubst (dup sigma) A) (ty_dsubst (dup sigma) B) (dsubst sigma r)
        (dsubst sigma r') (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).

  (** The row's rules and the lemmas of its judgments that the proofs
      use. *)
  Parameter Inline T_fst : forall phi Gamma A B t, has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (fst t) A.
  Parameter Inline T_snd : forall phi Gamma A B t,
    has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (snd t) (ty_subst1 (fst t) B).
  Parameter Inline TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A.
  Parameter Inline E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A.
  Parameter Inline E_conv : forall phi Gamma t u A B,
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B.
  Parameter Inline E_com_refl : forall phi Gamma A r r' a t b,
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) -> entails phi (ceq r r') ->
    tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A).
  Parameter Inline E_com_sigma : forall phi Gamma A B r r' a t b,
    has_ty phi Gamma (com (TSigma A B) r r' a t b) (ty_dsubst1 r' (TSigma A B)) ->
    tm_eq phi Gamma (com (TSigma A B) r r' a t b) (com_sigma A B r r' a t b)
      (ty_dsubst1 r' (TSigma A B)).
  Parameter Inline has_ty_kan : forall phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b -> has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
  Parameter Inline has_ty_com_sigma : forall phi Gamma A B r r' a t b,
    wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
    has_ty phi Gamma (com_sigma A B r r' a t b) (ty_dsubst1 r' (TSigma A B)).
  Parameter Inline com_sigma_fst : forall phi Gamma A B r r' a t b,
    wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
    tm_eq phi Gamma (fst (com_sigma A B r r' a t b)) (com A r r' a (fst t) (fst b))
      (ty_dsubst1 r' A).
  Parameter Inline com_sigma_snd : forall phi Gamma A B r r' a t b,
    wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
    tm_eq phi Gamma (snd (com_sigma A B r r' a t b))
      (com (ty_subst1 (fill A r a (fst t) (fst b)) B) r r' a (snd t) (snd b))
      (ty_subst1 (com A r r' a (fst t) (fst b)) (ty_dsubst1 r' B)).
  Parameter Inline kan_ok_fill : forall Gamma A r r' a t b,
    kan_ok [] Gamma A r r' a t b ->
    kan_ok [] (dshift_ctx Gamma) (ty_dsubst (dup dshift) A) (dshift_dim r) (dvar 0)
      (cshift a) (tm_dsubst (dup dshift) t) (tm_dshift b).
  Parameter Inline kan_ok_sigma_fst : forall phi Gamma A B r r' a t b,
    kan_ok phi Gamma (TSigma A B) r r' a t b -> kan_ok phi Gamma A r r' a (fst t) (fst b).
  Parameter Inline kan_ok_sigma_snd : forall phi Gamma A B r r' a t b,
    wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
    kan_ok phi Gamma (ty_subst1 (fill A r a (fst t) (fst b)) B) r r' a (snd t) (snd b).
  Parameter Inline kan_ok_dsubst : forall sigma phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b ->
    kan_ok (map (csubst sigma) phi) (dctx sigma Gamma) (ty_dsubst (dup sigma) A)
      (dsubst sigma r) (dsubst sigma r') (csubst sigma a) (tm_dsubst (dup sigma) t)
      (tm_dsubst sigma b).
  Parameter Inline fill_tube : forall phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) t A.
  Parameter Inline cshift_ctx_nil : cshift_ctx [] = [].
  Parameter Inline tm_eq_dsubst_cof : forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall sigma,
    tm_eq (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (tm_dsubst sigma u)
      (ty_dsubst sigma A).
  Parameter Inline tm_eq_cof_le : forall phi psi Gamma t u A,
    tm_eq phi Gamma t u A -> cof_le psi phi -> tm_eq psi Gamma t u A.
  Parameter Inline wf_ctx_dshift : forall Gamma, wf_ctx [] Gamma -> wf_ctx [] (dshift_ctx Gamma).
  Parameter Inline wf_ctx_dsubst : forall sigma Gamma, wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma).

  (** The row's computability at Σ types and the lemmas of it that the
      proofs use. *)
  Parameter Inline ocompty_sigma : forall Gamma A B, ocompty Gamma (TSigma A B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TSigma A B) /\ ocompfam Gamma A B.
  Parameter Inline ocomp_sigma : forall Gamma A B u, ocomp Gamma (TSigma A B) u <->
    has_ty [] Gamma u (TSigma A B) /\
    (forall rho,
      ocomp (dctx rho Gamma) (ty_dsubst rho A) (fst (tm_dsubst rho u)) /\
      ocomp (dctx rho Gamma) (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B))
        (snd (tm_dsubst rho u))).
  Parameter Inline ocomp_proj : forall Gamma A B u, ocomp Gamma (TSigma A B) u ->
    ocomp Gamma A (fst u) /\ ocomp Gamma (ty_subst1 (fst u) B) (snd u).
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
  Parameter Inline ocomp_conv : forall Gamma A B u,
    wf_ctx [] Gamma -> ty_eq [] Gamma A B -> ocomp Gamma A u -> ocomp Gamma B u.
  Parameter Inline ocomp_tm_eq : forall Gamma A u v,
    ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A -> has_ty [] Gamma v A ->
    ocomp Gamma A v.
End OpenKanSigmaJudgments.

Module Make (Import R : OpenKanSigmaJudgments).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** * Filling *)

(** Filling is the [com] to a fresh dimension in the weakened line, so
    it is computable when [com] is there. *)
Lemma ocomp_fill Gamma A r r' a t b :
  kan_comp (ty_dsubst (dup dshift) A) ->
  wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
  ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
  ocomp (dshift_ctx Gamma) A (fill A r a t b).
Proof.
  intros IH HG HK HtyA Hton Hb; rewrite kan_comp_def in IH.
  pose proof (kan_ok_fill _ _ _ _ _ _ _ HK) as HKf.
  pose proof (IH _ _ _ _ _ _ (wf_ctx_dshift _ HG) HKf) as H.
  rewrite ty_dsubst1_fill in H; rewrite fill_def; apply H; rewrite (dshift_ctx_def Gamma), ?dshift_ctx_dsubst.
  - apply ocompty_dsubst, HtyA.
  - rewrite (cshift_def a), <- csubst_up_shift.
    apply ocomp_on_dsubst, Hton.
  - pose proof (ocomp_dsubst dshift _ _ _ Hb) as Hs.
    rewrite tm_dshift_def.
    replace (ty_dsubst1 (dshift_dim r) (ty_dsubst (dup dshift) A))
      with (ty_dsubst dshift (ty_dsubst1 r A)); [exact Hs |].
    rewrite !ty_dsubst1_def, !ty_dsubst_comp; apply ty_dsubst_ext; intros n;
      apply dscons_comp_shift.
Qed.

(** * The components of [com_sigma], at one stage *)

Lemma com_sigma_ocomp Gamma A B r r' a t b :
  (forall C, ty_size C <= ty_size A -> kan_comp C) ->
  (forall C, ty_size C <= ty_size B -> kan_comp C) ->
  wf_ctx [] Gamma -> kan_ok [] Gamma (TSigma A B) r r' a t b ->
  ocompty (dshift_ctx Gamma) (TSigma A B) ->
  ocomp_on (cshift a) (dshift_ctx Gamma) (TSigma A B) t ->
  ocomp Gamma (ty_dsubst1 r (TSigma A B)) b ->
  ocomp Gamma (ty_dsubst1 r' A) (fst (com_sigma A B r r' a t b)) /\
  ocomp Gamma (ty_subst1 (fst (com_sigma A B r r' a t b)) (ty_dsubst1 r' B))
    (snd (com_sigma A B r r' a t b)).
Proof.
  intros IHA IHB HG HK HtyA Hton Hb.
  pose proof (wf_ctx_dshift _ HG) as HG1.
  pose proof HtyA as Hfam; rewrite ocompty_sigma in Hfam; destruct Hfam as (_ & _ & Hfam).
  pose proof (ocompfam_stage _ _ _ dvar Hfam) as Hid; rewrite dctx_id, !ty_dsubst_id in Hid.
  destruct (Hid HG1) as (HA & HBf & _).
  pose proof (ocompfam_stage _ _ _ (dscons r' dvar) Hfam) as Hr';
    rewrite dctx_dscons_dshift, dctx_id in Hr'.
  destruct (Hr' HG) as (HAr & HBr & HBreq).
  rewrite <- (ty_dsubst1_def r' A) in HAr, HBr, HBreq.
  rewrite <- (ty_dsubst1_def r' B) in HBr, HBreq.
  pose proof (kan_ok_sigma_fst _ _ _ _ _ _ _ _ _ HK) as HK1.
  rewrite ocomp_on_def in Hton.
  assert (Hon1 : ocomp_on (cshift a) (dshift_ctx Gamma) A (fst t)).
  { rewrite ocomp_on_def; intros theta Hth; specialize (Hton theta Hth).
    rewrite ty_dsubst_sigma in Hton; rewrite tm_dsubst_fst.
    exact (proj1 (ocomp_proj _ _ _ _ Hton)). }
  rewrite ty_dsubst1_def, ty_dsubst_sigma in Hb; apply ocomp_proj in Hb as [Hb1 Hb2].
  rewrite <- !ty_dsubst1_def in Hb1, Hb2.
  pose proof (has_ty_com_sigma _ _ _ _ _ _ _ _ _ HG HK) as Hcs.
  rewrite ty_dsubst1_def, ty_dsubst_sigma, <- !ty_dsubst1_def in Hcs.
  (* The first component: a [com] in the line [A]. *)
  pose proof (IHA A (le_n _)) as IA; rewrite kan_comp_def in IA.
  pose proof (IA Gamma r r' a (fst t) (fst b) HG HK1 HA Hon1 Hb1) as Hc1.
  pose proof (com_sigma_fst _ _ _ _ _ _ _ _ _ HG HK) as Hf.
  assert (Hfst : ocomp Gamma (ty_dsubst1 r' A) (fst (com_sigma A B r r' a t b)))
    by exact (ocomp_tm_eq _ _ _ _ HAr Hc1 (E_sym _ _ _ _ _ Hf) (T_fst _ _ _ _ _ Hcs)).
  split; [exact Hfst |].
  (* The second: a [com] in the line [B] over the filling [F] of the
     first. *)
  pose proof (ocomp_fill Gamma A r r' a (fst t) (fst b)
    (IHA (ty_dsubst (dup dshift) A) ltac:(rewrite ty_size_dsubst; lia)) HG HK1 HA Hon1 Hb1)
    as HF.
  set (F := fill A r a (fst t) (fst b)) in *.
  assert (Hon2 : ocomp_on (cshift a) (dshift_ctx Gamma) (ty_subst1 F B) (snd t)).
  { (* On [α], [F] is the tube's first component. *)
    rewrite ocomp_on_def; intros theta Hth; specialize (Hton theta Hth).
    rewrite ty_dsubst_sigma in Hton; rewrite tm_dsubst_snd.
    apply ocomp_proj in Hton as [H1 H2].
    pose proof (wf_ctx_dsubst theta _ HG1) as HGt.
    rewrite ty_dsubst_subst1.
    apply ocomp_conv with (ty_subst1 (fst (tm_dsubst theta t)) (ty_dsubst theta B));
      [exact HGt | | exact H2].
    destruct (ocompfam_stage _ _ _ theta Hfam HGt) as (_ & _ & Heq).
    apply Heq; [exact H1 | exact (ocomp_dsubst theta _ _ _ HF) |].
    pose proof (fill_tube [] _ _ _ _ _ _ _ HK1) as Ht; rewrite cshift_ctx_nil in Ht.
    pose proof (tm_eq_dsubst_cof _ _ _ _ _ Ht theta) as Ht'.
    rewrite tm_dsubst_fst in Ht'.
    apply E_sym, (tm_eq_cof_le _ _ _ _ _ _ Ht'), cof_le_intro; intros c [<- | []]; exact Hth. }
  assert (Hb2' : ocomp Gamma (ty_dsubst1 r (ty_subst1 F B)) (snd b)).
  { (* At [r], [F] is the [com] from [r] to [r], the base's first
       component. *)
    unfold F; rewrite ty_dsubst1_subst1, fill_dsubst1.
    assert (HK1r : kan_ok [] Gamma A r r a (fst t) (fst b))
      by (pose proof HK1 as H; rewrite kan_ok_def in H |- *; exact H).
    pose proof (ocompfam_stage _ _ _ (dscons r dvar) Hfam) as Hr0;
      rewrite dctx_dscons_dshift, dctx_id in Hr0.
    destruct (Hr0 HG) as (_ & _ & Heq); rewrite <- !ty_dsubst1_def in Heq.
    pose proof (E_com_refl _ _ _ _ _ _ _ _ (has_ty_kan _ _ _ _ _ _ _ _ HK1r)
      (entails_refl _ r)) as Hrefl.
    pose proof (IA Gamma r r a (fst t) (fst b) HG HK1r HA Hon1 Hb1) as Hc.
    apply ocomp_conv with (ty_subst1 (fst b) (ty_dsubst1 r B)); [exact HG | | exact Hb2].
    apply Heq; [exact Hb1 | exact Hc | apply E_sym, Hrefl]. }
  pose proof (IHB (ty_subst1 F B) ltac:(rewrite ty_size_subst1; lia)) as IB.
  rewrite kan_comp_def in IB.
  pose proof (IB Gamma r r' a (snd t) (snd b) HG (kan_ok_sigma_snd _ _ _ _ _ _ _ _ _ HG HK)
    (HBf _ HF) Hon2 Hb2') as Hsnd.
  unfold F in Hsnd; rewrite ty_dsubst1_subst1, fill_dsubst1 in Hsnd.
  pose proof (HBreq _ _ Hfst Hc1 Hf) as HBe.
  apply ocomp_tm_eq with (com (ty_subst1 F B) r r' a (snd t) (snd b)).
  - exact (HBr _ Hfst).
  - exact (ocomp_conv _ _ _ _ HG (TE_sym _ _ _ _ HBe) Hsnd).
  - apply E_conv with (ty_subst1 (com A r r' a (fst t) (fst b)) (ty_dsubst1 r' B));
      [| exact (TE_sym _ _ _ _ HBe)].
    apply E_sym, com_sigma_snd; assumption.
  - exact (T_snd _ _ _ _ _ Hcs).
Qed.

(** * [com] at a Σ type *)

(** From [com] at the types no larger than either component, as the
    fiber of an equivalence needs, whose path component is no smaller
    than the Glue type that composes in it. *)
Theorem kan_comp_sigma_parts A B :
  (forall C, ty_size C <= ty_size A -> kan_comp C) ->
  (forall C, ty_size C <= ty_size B -> kan_comp C) -> kan_comp (TSigma A B).
Proof.
  intros IHA IHB; rewrite kan_comp_def; intros Gamma r r' a t b HG HK HtyA Hton Hb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  (* A Σ type: [com] is [com_sigma], whose components the lemma above
     makes computable at every stage. *)
  pose proof (ocompty_dsubst (dscons r' dvar) _ _ HtyA) as HtyR.
  rewrite dctx_dscons_dshift, dctx_id, <- ty_dsubst1_def in HtyR.
  apply ocomp_tm_eq with (com_sigma A B r r' a t b);
    [exact HtyR | | apply E_sym, E_com_sigma, Hcom | exact Hcom].
  pose proof (has_ty_com_sigma _ _ _ _ _ _ _ _ _ HG HK) as Hcs.
  rewrite ty_dsubst1_def, ty_dsubst_sigma in Hcs |- *.
  apply ocomp_sigma; split; [exact Hcs |]; intros rho.
  rewrite tm_dsubst_com_sigma.
  pose proof (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as Kr; cbn [map] in Kr.
  rewrite ty_dsubst_sigma in Kr.
  pose proof (ocomp_on_dsubst _ _ _ _ (dup rho) Hton) as Hr.
  rewrite csubst_up_shift, <- dshift_ctx_dsubst in Hr.
  pose proof (ocompty_dsubst (dup rho) _ _ HtyA) as Hty; rewrite <- dshift_ctx_dsubst in Hty.
  pose proof (ocomp_dsubst rho _ _ _ Hb) as Hbr.
  rewrite ty_dsubst_sigma in Hr, Hty.
  assert (Hc : forall s C, ty_dsubst rho (ty_dsubst (dscons s dvar) C)
                         = ty_dsubst1 (dsubst rho s) (ty_dsubst (dup rho) C))
    by (intros s C; rewrite ty_dsubst1_dup, ty_dsubst_comp; apply ty_dsubst_ext;
        intros [|n]; rewrite ?dscons_0, ?dscons_S, ?dsubst_dvar; reflexivity).
  rewrite ty_dsubst1_def, Hc, ty_dsubst_sigma in Hbr; rewrite !Hc.
  apply com_sigma_ocomp; [| | apply wf_ctx_dsubst, HG | exact Kr | exact Hty | exact Hr | exact Hbr].
  - intros C HC; apply IHA; rewrite ty_size_dsubst in HC; exact HC.
  - intros C HC; apply IHB; rewrite ty_size_dsubst in HC; exact HC.
Qed.

Corollary kan_comp_sigma A B :
  (forall C, ty_size C < ty_size (TSigma A B) -> kan_comp C) -> kan_comp (TSigma A B).
Proof.
  intros IH; apply kan_comp_sigma_parts; intros C HC; apply IH; rewrite ty_size_sigma; lia.
Qed.

End Make.
