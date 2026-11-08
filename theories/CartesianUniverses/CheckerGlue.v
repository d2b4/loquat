(** The case of Glue types in C4's checker on closures: their
    formation. A Glue type is formed when its base is, its fiber is
    under the hypotheses with its cofibration added, and its
    equivalence is checked there against the equivalences of the fiber
    and the base, at the same contexts of closures (CheckerShift.v's
    [ctx_of_le]). Part (e3d3d3a) of C4's Dec (docs/plans/c4-dec.md);
    [glue] and [unglue], which read a type's head as a Glue type, are
    parts (e3d3d3b) to (e3d3d3d).

    Source: Written here, following C3's CheckerTypes.v
    (CartesianCircle), its [form_glue], at contexts of closures as
    CheckerCodes.v's [infer_cglue_by].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import Presupposition CheckerSyn CheckerCases CheckerBool
  CheckerShift CheckerCodes.
Import ListNotations.

(** * Formation *)

(** A Glue type is formed from its base, its fiber under its
    cofibration, and its equivalence checked there. *)
Definition form_glue phi a T f B : forms phi B -> forms (a :: phi) T -> checks (a :: phi) f ->
  forms phi (TGlue a T f B).
Proof.
  intros fB fT cf D Ex; pose proof (cof_le_tl phi a) as Le.
  pose (L := fun Gamma (HG : ctx_of phi D Gamma) => ctx_of_le _ _ _ _ Le HG).
  assert (Ex' : exists Gamma, ctx_of (a :: phi) D Gamma) by (destruct Ex as (Gamma & HG); exact (ex_intro _ _ (L _ HG))).
  destruct (fB _ Ex) as [HB | N]; [| right; intros Gamma HG W; exact (N _ HG (proj1 (wf_glue_inv _ _ _ _ _ _ W)))].
  destruct (fT _ Ex') as [HT | N];
    [| right; intros Gamma HG W; exact (N _ (L _ HG) (proj1 (proj2 (wf_glue_inv _ _ _ _ _ _ W))))].
  pose (WB := fun Gamma (HG : ctx_of phi D Gamma) => wf_ty_cof_cons _ a _ _ (HB _ HG)).
  pose (WE := fun Gamma (HG : ctx_of phi D Gamma) => proj1 (ty_eq_wf_ty _ _ _ _
    (equiv_eq _ _ _ _ _ _ (HT _ (L _ HG)) (WB _ HG) (TE_refl _ _ _ (HT _ (L _ HG))) (TE_refl _ _ _ (WB _ HG))))).
  assert (Ex2 : exists Gamma A', ctx_of (a :: phi) D Gamma /\ ty_of (a :: phi) Gamma (syn_clo D (equiv T B)) A')
    by (destruct Ex as (Gamma & HG); exact (ex_intro _ _ (ex_intro _ _ (conj (L _ HG) (ty_of_syn _ _ _ _ (L _ HG) (WE _ HG)))))).
  destruct (cf _ _ Ex2) as [Hf | Nf]; [left | right]; intros Gamma HG.
  - exact (W_glue _ _ _ _ _ _ (HB _ HG) (HT _ (L _ HG)) (Hf _ _ (L _ HG) (ty_of_syn _ _ _ _ (L _ HG) (WE _ HG)))).
  - intros W; exact (Nf _ _ (L _ HG) (ty_of_syn _ _ _ _ (L _ HG) (WE _ HG)) (proj2 (proj2 (wf_glue_inv _ _ _ _ _ _ W)))).
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** A Glue type whose equivalence is [cU 1 1], which has no type, is
    not formed at the empty context of closures under no hypotheses. *)
Example form_glue_nil Ex : if form_glue [] ctop TBool (cU 1 1) TBool (form_bool _) (form_bool _)
  (chk_of_inf _ _ (infer_cU _ 1 1)) [] Ex then False else True.
Proof. exact I. Qed.
