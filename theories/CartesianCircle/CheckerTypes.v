(** The cases of C3's type checker for the formation of types: Π, Σ,
    path and Glue types, each decided well formed from the decisions
    about its parts under the hypotheses each part lives under. Part
    (d8b) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's [CheckerTypes.v]
    (CartesianGlue), unchanged but for its header and imports, which
    is written here, following C1c's [CheckerCases.v]
    (CartesianPiSigma), for the rules of [Typing.v], which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version,
    §§2.4–2.11; the case of Glue types is new, its equivalence checked
    at the type of equivalences under its cofibration.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.CheckerCases, CartesianCircle.EquivTyping,
    CartesianCircle.TypeDecision, CartesianCircle.Plain, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export CheckerCases.
From Loquat.CartesianCircle Require Import EquivTyping TypeDecision Plain.
Import ListNotations.

(** * Types *)

Definition form_pi phi A B : plain_ty A -> forms phi A -> forms phi B -> forms phi (TPi A B).
Proof.
  intros PA fA fB Gamma HG PG.
  destruct (fA _ HG PG) as [HA | N];
    [| right; intros H; exact (N (proj1 (wf_pi_inv _ _ _ _ H)))].
  destruct (fB _ (C_cons _ _ _ HG HA) (plain_ctx_cons _ _ PA PG)) as [HB | N];
    [left; now apply W_pi |].
  right; intros H; exact (N (proj2 (wf_pi_inv _ _ _ _ H))).
Defined. (* computes: a decider, run by reduction *)

Definition form_sigma phi A B :
  plain_ty A -> forms phi A -> forms phi B -> forms phi (TSigma A B).
Proof.
  intros PA fA fB Gamma HG PG.
  destruct (fA _ HG PG) as [HA | N];
    [| right; intros H; exact (N (proj1 (wf_sigma_inv _ _ _ _ H)))].
  destruct (fB _ (C_cons _ _ _ HG HA) (plain_ctx_cons _ _ PA PG)) as [HB | N];
    [left; now apply W_sigma |].
  right; intros H; exact (N (proj2 (wf_sigma_inv _ _ _ _ H))).
Defined. (* computes: a decider, run by reduction *)

Definition form_path phi A a0 a1 :
  plain_ty A -> forms (cshift_ctx phi) A -> checks phi a0 -> checks phi a1 ->
  forms phi (TPath A a0 a1).
Proof.
  intros PA fA c0 c1 Gamma HG PG.
  destruct (fA _ (wf_ctx_dshift _ _ HG) (plain_ctx_dshift _ PG)) as [HA | N];
    [| right; intros H; exact (N (proj1 (wf_path_inv _ _ _ _ _ H)))].
  destruct (c0 _ (ty_dsubst1 d0 A) HG PG (wf_ty_dsubst1 _ _ _ _ HA) (plain_ty_dsubst _ _ PA))
    as [H0 | N]; [| right; intros H; exact (N (proj1 (proj2 (wf_path_inv _ _ _ _ _ H))))].
  destruct (c1 _ (ty_dsubst1 d1 A) HG PG (wf_ty_dsubst1 _ _ _ _ HA) (plain_ty_dsubst _ _ PA))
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
  plain_ty T -> plain_ty B -> forms phi B -> forms (a :: phi) T -> checks (a :: phi) f ->
  forms phi (TGlue a T f B).
Proof.
  intros PT PB fB fT cf Gamma HG PG; pose proof (wf_ctx_cof_weaken _ a _ HG) as HG'.
  destruct (fB _ HG PG) as [HB | N];
    [| right; intros H; exact (N (proj1 (wf_glue_inv _ _ _ _ _ _ H)))].
  destruct (fT _ HG' PG) as [HT | N];
    [| right; intros H; exact (N (proj1 (proj2 (wf_glue_inv _ _ _ _ _ _ H))))].
  destruct (cf _ (equiv T B) HG' PG (wf_equiv _ _ _ _ HT (wf_ty_cof_cons _ _ _ _ HB))
    (plain_equiv _ _ PT PB)) as [Hf | N]; [left; now apply W_glue |].
  right; intros H; exact (N (proj2 (proj2 (wf_glue_inv _ _ _ _ _ _ H)))).
Defined. (* computes: a decider, run by reduction *)
