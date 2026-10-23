(** The Kan predicate of C3's completeness model at every line valid at
    every substitution of dimensions ([ckv], NbeKanValid.v), by
    induction on the size of the line: C1c's NbeKanLineAll.v, whose
    cases at Π, Σ and path types C2 reads at the right side's head
    under the hypotheses, with the case at Glue types of
    NbeKanLineGlueAll.v, whose parts are read at every substitution of
    dimensions, which keeps their size, and the case at the circle of
    NbeKanS1.v, which, as bool's, holds against every right side.

    Source: Written here, following C2's NbeKanLineAll.v (CartesianGlue),
    with the circle's case; C2's file follows C1c's NbeKanLineAll.v
    (CartesianPiSigma), for the Glue types of Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.11 (pp. 448–449), read in the completeness
    model of NbePer.v at judgment level (NbeSemJudg.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanLineGlueAll, CartesianCircle.NbeKanLinePi,
    CartesianCircle.NormalForms, CartesianCircle.NbeSemForm,
    CartesianCircle.NbeKanValidDsubst, CartesianCircle.NbeKanS1, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianCircle Require NormalForms.
From Loquat.CartesianCircle Require Export NbeKanLineGlueAll NbeKanLinePi.
From Loquat.CartesianCircle Require Import NbeSemForm NbeKanValidDsubst NbeKanS1.
Import ListNotations.

(** * The right side by its head under the hypotheses *)

(** A line is Kan against a right side where it is against the right
    side's head under the hypotheses. *)
Lemma ckan_line_head_r phi Gamma A A' : ckan_line phi Gamma A (ty_head_at phi A') ->
  ckan_line phi Gamma A A'.
Proof.
  intros K delta tau rho tau' rho' G G' Hs Ht.
  apply (ckan_at_head_eq _ (ty_subst tau' (ty_head_at phi A')) _ _ _ _ G G');
    [symmetry; apply ty_head_line_at, Hs | exact (K _ _ _ _ _ G G' Hs Ht)].
Qed.

(** * The case at the circle *)

Lemma ckan_line_s1 phi Gamma A' : ckan_line phi Gamma TS1 A'.
Proof. intros delta tau rho tau' rho' G G' _ _; exact (ckan_s1 _ _ _ _ G G'). Qed.

(** * The predicate at every valid line *)

Theorem ckan_line_ckv A : forall phi Gamma A', ckv phi Gamma A A' -> ckan_line phi Gamma A A'.
Proof.
  induction A as [A IH] using NormalForms.ty_size_ind; intros phi Gamma A' HA.
  destruct A as [| A B | A B | A a0 a1 | a T f B |]; [apply ckan_line_bool | | | | | apply ckan_line_s1].
  4: { apply (ckan_line_glue _ _ _ _ _ _ _ HA); intros zeta psi Delta X' H;
         (apply IH; [rewrite NormalForms.ty_size_dsubst; simpl; lia | exact H]). }
  all: apply ckan_line_head_r; destruct HA as (_ & K); cbn [ckv] in K;
    destruct (ty_head_at phi A') as [| A1 B1 | A1 B1 | A1 a0' a1' | ? ? ? ? |]; try contradiction.
  1, 2: destruct K as (KA & KB); pose proof (ckv_eq _ _ _ _ KA) as EA; pose proof (ckv_eq _ _ _ _ KB) as EB;
    pose proof (csem_ty_wf_l _ _ _ _ EB) as HB;
    pose proof (csem_ty_wf_r _ _ _ _ (csem_ty_ctx_conv _ _ _ _ _ _ EA EB)) as HB'.
  - apply ckan_line_pi; [| apply IH; [simpl; lia | exact KB] | exact HB | exact HB'].
    apply IH; [simpl; rewrite NormalForms.ty_size_dsubst; lia | apply ckv_dsubst, KA].
  - apply ckan_line_sigma; [apply IH; [simpl; lia | exact KA] | | apply IH; [simpl; lia | exact KB]
      | exact HB | exact HB'].
    apply IH; [simpl; rewrite NormalForms.ty_size_dsubst; lia | apply ckv_dsubst, KA].
  - apply ckan_line_path, IH; [simpl; rewrite NormalForms.ty_size_dsubst; lia | apply ckv_dsubst, K].
Qed.
