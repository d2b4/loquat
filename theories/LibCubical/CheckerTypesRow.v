(** The cases of the cubical rows' type checkers for the formation of
    types, generic over the types and the judgments: Π, Σ, path and
    Glue types, each decided well formed from the decisions about its
    parts under the hypotheses each part lives under. A module type
    [CheckerTypesJudgments] holds the row's types, judgments and the
    rules and inversions the deciders use, with the types of decisions
    ([formed], [checked], [forms], [checks]) as definitions, so that
    the deciders can take them apart; a functor [Make] over it defines
    the deciders, which compute. A rung's `RowCheckerTypes.v` gives the
    fields, and its `CheckerTypes.v` includes [Make] at that row.

    Source: Written here, for the shared cubical library; the
    definitions and proofs are those of C2's and C3's [CheckerTypes.v]
    (CartesianGlue, CartesianCircle), which follow C1c's
    [CheckerCases.v] (CartesianPiSigma) for the rules of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §§2.4–2.11; the case
    of Glue types is C2's. The module type and functor follow the reuse
    pilot (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** C1a's dimensions, cofibrations and their shift, the row's types,
    terms and judgments, its types of decisions, and the rules and
    inversions the deciders use. *)
Module Type CheckerTypesJudgments.
  Parameter Inline dim cof : Type.
  Parameter Inline d0 d1 : dim.
  Parameter Inline cshift_ctx : list cof -> list cof.
  Parameter Inline ty tm : Type.
  Parameter Inline TPi TSigma equiv : ty -> ty -> ty.
  Parameter Inline TPath : ty -> tm -> tm -> ty.
  Parameter Inline TGlue : cof -> ty -> tm -> ty -> ty.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.

  (** ** The types of decisions, as the row's [CheckerCases.v] defines
      them *)
  Definition formed (phi : list cof) (Gamma : list ty) (A : ty) : Type :=
    {wf_ty phi Gamma A} + {~ wf_ty phi Gamma A}.
  Definition checked (phi : list cof) (Gamma : list ty) (t : tm) (A : ty) : Type :=
    {has_ty phi Gamma t A} + {~ has_ty phi Gamma t A}.
  Definition forms (phi : list cof) (A : ty) : Type :=
    forall Gamma, wf_ctx phi Gamma -> formed phi Gamma A.
  Definition checks (phi : list cof) (t : tm) : Type :=
    forall Gamma A, wf_ctx phi Gamma -> wf_ty phi Gamma A -> checked phi Gamma t A.

  (** ** The row's rules, inversions and laws *)
  Parameter Inline wf_pi_inv : forall phi Gamma A B,
    wf_ty phi Gamma (TPi A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.
  Parameter Inline wf_sigma_inv : forall phi Gamma A B,
    wf_ty phi Gamma (TSigma A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.
  Parameter Inline wf_path_inv : forall phi Gamma A a0 a1,
    wf_ty phi Gamma (TPath A a0 a1) ->
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) /\ has_ty phi Gamma a1 (ty_dsubst1 d1 A).
  Parameter Inline wf_glue_inv : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) ->
    wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\ has_ty (a :: phi) Gamma f (equiv T B).
  Parameter Inline C_cons : forall phi Gamma A,
    wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma).
  Parameter Inline W_pi : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> wf_ty phi Gamma (TPi A B).
  Parameter Inline W_sigma : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> wf_ty phi Gamma (TSigma A B).
  Parameter Inline W_path : forall phi Gamma A a0 a1,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) -> has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
    wf_ty phi Gamma (TPath A a0 a1).
  Parameter Inline W_glue : forall phi Gamma a T f B,
    wf_ty phi Gamma B -> wf_ty (a :: phi) Gamma T -> has_ty (a :: phi) Gamma f (equiv T B) ->
    wf_ty phi Gamma (TGlue a T f B).
  Parameter Inline wf_ctx_dshift_cofs : forall phi Gamma,
    wf_ctx phi Gamma -> wf_ctx (cshift_ctx phi) (dshift_ctx Gamma).
  Parameter Inline wf_ty_dsubst1 : forall phi Gamma A r,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> wf_ty phi Gamma (ty_dsubst1 r A).
  Parameter Inline wf_ctx_cof_weaken : forall phi a Delta,
    wf_ctx phi Delta -> wf_ctx (a :: phi) Delta.
  Parameter Inline wf_ty_cof_cons : forall phi a Gamma A,
    wf_ty phi Gamma A -> wf_ty (a :: phi) Gamma A.
  Parameter Inline ty_eq_wf_ty : forall phi Gamma A B,
    ty_eq phi Gamma A B -> wf_ty phi Gamma A /\ wf_ty phi Gamma B.
  Parameter Inline TE_refl : forall phi Gamma A, wf_ty phi Gamma A -> ty_eq phi Gamma A A.
  Parameter Inline equiv_eq : forall phi Gamma T T' B B',
    wf_ty phi Gamma T -> wf_ty phi Gamma B -> ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' ->
    ty_eq phi Gamma (equiv T B) (equiv T' B').
End CheckerTypesJudgments.

Module Make (Import R : CheckerTypesJudgments).

(** * Types *)

Definition form_pi phi A B : forms phi A -> forms phi B -> forms phi (TPi A B).
Proof.
  intros fA fB Gamma HG.
  destruct (fA _ HG) as [HA | N]; [| right; intros H; exact (N (proj1 (wf_pi_inv _ _ _ _ H)))].
  destruct (fB _ (C_cons _ _ _ HG HA)) as [HB | N]; [left; now apply W_pi |].
  right; intros H; exact (N (proj2 (wf_pi_inv _ _ _ _ H))).
Defined. (* computes: a decider, run by reduction *)

Definition form_sigma phi A B : forms phi A -> forms phi B -> forms phi (TSigma A B).
Proof.
  intros fA fB Gamma HG.
  destruct (fA _ HG) as [HA | N];
    [| right; intros H; exact (N (proj1 (wf_sigma_inv _ _ _ _ H)))].
  destruct (fB _ (C_cons _ _ _ HG HA)) as [HB | N]; [left; now apply W_sigma |].
  right; intros H; exact (N (proj2 (wf_sigma_inv _ _ _ _ H))).
Defined. (* computes: a decider, run by reduction *)

Definition form_path phi A a0 a1 :
  forms (cshift_ctx phi) A -> checks phi a0 -> checks phi a1 -> forms phi (TPath A a0 a1).
Proof.
  intros fA c0 c1 Gamma HG.
  destruct (fA _ (wf_ctx_dshift_cofs _ _ HG)) as [HA | N];
    [| right; intros H; exact (N (proj1 (wf_path_inv _ _ _ _ _ H)))].
  destruct (c0 _ (ty_dsubst1 d0 A) HG (wf_ty_dsubst1 _ _ _ _ HA))
    as [H0 | N]; [| right; intros H; exact (N (proj1 (proj2 (wf_path_inv _ _ _ _ _ H))))].
  destruct (c1 _ (ty_dsubst1 d1 A) HG (wf_ty_dsubst1 _ _ _ _ HA))
    as [H1 | N]; [left; now apply W_path |].
  right; intros H; exact (N (proj2 (proj2 (wf_path_inv _ _ _ _ _ H)))).
Defined. (* computes: a decider, run by reduction *)

Lemma wf_equiv phi Gamma T B :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> wf_ty phi Gamma (equiv T B).
Proof.
  intros HT HB.
  exact (proj1 (ty_eq_wf_ty _ _ _ _ (equiv_eq _ _ _ _ _ _ HT HB (TE_refl _ _ _ HT)
    (TE_refl _ _ _ HB)))).
Qed.

Definition form_glue phi a T f B :
  forms phi B -> forms (a :: phi) T -> checks (a :: phi) f -> forms phi (TGlue a T f B).
Proof.
  intros fB fT cf Gamma HG; pose proof (wf_ctx_cof_weaken _ a _ HG) as HG'.
  destruct (fB _ HG) as [HB | N];
    [| right; intros H; exact (N (proj1 (wf_glue_inv _ _ _ _ _ _ H)))].
  destruct (fT _ HG') as [HT | N];
    [| right; intros H; exact (N (proj1 (proj2 (wf_glue_inv _ _ _ _ _ _ H))))].
  destruct (cf _ (equiv T B) HG' (wf_equiv _ _ _ _ HT (wf_ty_cof_cons _ _ _ _ HB)))
    as [Hf | N]; [left; now apply W_glue |].
  right; intros H; exact (N (proj2 (proj2 (wf_glue_inv _ _ _ _ _ _ H)))).
Defined. (* computes: a decider, run by reduction *)

End Make.
