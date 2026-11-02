(** Stability of the judgments of C2-Plain under the substitution of
    terms for term variables: a judgment made in [Γ] holds of its image
    under any substitution that sends each variable of [Γ] to a term of
    the image of its type in a well-formed [Δ]. The paper's [J[a/x]] is
    an instance. Part (q1) of the experiment "Soundness of (a′) on
    C2-Plain" (docs/experiments/plainness-soundness.md).

    Source: Written here, following C2's Substitution.v (CartesianGlue)
    for the rules the fragment keeps, which follows the admissible
    substitution of terms of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.6, p. 441. The fragment has no binder of a
    dimension, and the equivalences' open terms add a binder of a term
    of any type to [if]'s binder of [bool], as in Stability.v.

    System: CartesianGlue_Plain. Layer: syntactic metatheory.
    Dependencies: CartesianGlue_Plain.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue_Plain Require Export Stability.
Import ListNotations.

(** [subst_ok φ τ Γ Δ]: [τ] sends each variable of [Γ] to a term of
    [Δ] of the image of its type. *)
Definition subst_ok (phi : list cof) (tau : nat -> tm) (Gamma Delta : list ty)
  : Prop :=
  forall n A, in_ctx Gamma n A -> has_ty phi Delta (tau n) (ty_subst tau A).

Lemma subst_ok_in phi tau Gamma Delta n A :
  subst_ok phi tau Gamma Delta -> in_ctx Gamma n A ->
  has_ty phi Delta (tau n) (ty_subst tau A).
Proof. intros H; apply H. Qed.

Lemma subst_ok_up phi tau Gamma Delta B :
  subst_ok phi tau Gamma Delta -> wf_ctx phi (ty_subst tau B :: Delta) ->
  subst_ok phi (up tau) (B :: Gamma) (ty_subst tau B :: Delta).
Proof.
  intros H HD n A Hn; inversion Hn; subst; rewrite ty_subst_up_shift.
  - apply T_var; [exact HD | apply in_here].
  - unfold up; simpl; apply has_ty_weaken; [now apply H | exact HD].
Qed.

Lemma subst_ok_up_bool phi tau Gamma Delta :
  subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
  subst_ok phi (up tau) (TBool :: Gamma) (TBool :: Delta).
Proof.
  intros H HD; apply (subst_ok_up _ _ _ _ TBool H), wf_ctx_cons_bool, HD.
Qed.

Lemma subst_ok_cof phi a tau Gamma Delta :
  subst_ok phi tau Gamma Delta -> subst_ok (a :: phi) tau Gamma Delta.
Proof. intros H n A Hn; apply has_ty_cof_weaken, H, Hn. Qed.

#[local] Hint Resolve subst_ok_in subst_ok_up subst_ok_up_bool subst_ok_cof
  wf_ctx_cons_bool wf_ctx_cof_weaken C_cons wf_glue_inv_T wf_glue_inv_B : subst.

#[local] Hint Rewrite ty_subst_subst1 tm_subst_subst1 ty_subst_up_shift
  tm_subst_up_shift : snorm.

Ltac snorm := repeat progress (cbn [ty_subst tm_subst qeqv] in *;
  autorewrite with snorm in *).

(** Instantiate every induction hypothesis at [τ] and [Δ], and under
    the binder of [bool] of [if] at [up τ]; keep it whole, as [kept] of
    Stability.v, for the binders of the equivalences. *)
Ltac sprep tau Delta :=
  repeat match goal with
  | IH : forall (s : nat -> tm) (D : list ty), _ |- _ =>
      let T := type of IH in
      generalize (IH tau Delta) (IH (up tau) (TBool :: Delta));
      change (kept T) in IH
  end; intros; unfold kept in *; snorm.

Theorem judg_subst :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> forall tau Delta,
     subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
     wf_ty phi Delta (ty_subst tau A)) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> forall tau Delta,
     subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
     has_ty phi Delta (tm_subst tau t) (ty_subst tau A)) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> forall tau Delta,
     subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
     ty_eq phi Delta (ty_subst tau A) (ty_subst tau B)) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall tau Delta,
     subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
     tm_eq phi Delta (tm_subst tau t) (tm_subst tau u) (ty_subst tau A)).
Proof.
  apply judg_mut; intros; try exact I; sprep tau Delta; [> eapply W_bool
  | eapply W_glue | idtac | eapply T_true | eapply T_false
  | eapply T_if | eapply T_glue | eapply T_unglue | eapply T_abort
  | eapply T_split | eapply T_conv | eapply TE_refl | eapply TE_sym
  | eapply TE_trans | eapply TE_glue | eapply TE_glue_face
  | eapply TE_absurd | eapply TE_split | eapply E_refl | eapply E_sym
  | eapply E_trans | eapply E_conv | eapply E_if | eapply E_split
  | eapply E_glue | eapply E_unglue | eapply E_if_true | eapply E_if_false
  | eapply E_glue_face | eapply E_unglue_face | eapply E_unglue_beta
  | eapply E_glue_eta | eapply E_absurd | eapply E_split_l
  | eapply E_split_r | eapply E_split_eta ];
    snorm; eauto 7 with subst.
  (* the equivalences' open terms, under their binders at [up τ] *)
  all: rewrite <- ty_subst_up_shift; match goal with
    IH : forall (s : nat -> tm) (D : list ty), _ |- _ => apply IH end;
    eauto 8 with subst.
Qed.

(** * Substitution of one term *)

Lemma subst_ok_one phi Gamma u B :
  wf_ctx phi Gamma -> has_ty phi Gamma u B ->
  subst_ok phi (scons u var) (B :: Gamma) Gamma.
Proof.
  intros HG Hu n A Hn; inversion Hn; subst; simpl;
    rewrite ty_subst_ren, (ty_subst_ext _ _ var), ty_subst_id by reflexivity;
    [exact Hu | now apply T_var].
Qed.

Corollary wf_ty_subst1 phi Gamma C u B :
  wf_ctx phi Gamma -> wf_ty phi (B :: Gamma) C -> has_ty phi Gamma u B ->
  wf_ty phi Gamma (ty_subst1 u C).
Proof.
  intros HG HC Hu.
  exact (proj1 (proj2 judg_subst) _ _ _ HC _ _ (subst_ok_one _ _ _ _ HG Hu) HG).
Qed.

Corollary has_ty_subst1 phi Gamma t A u B :
  wf_ctx phi Gamma -> has_ty phi (B :: Gamma) t A -> has_ty phi Gamma u B ->
  has_ty phi Gamma (tm_subst1 u t) (ty_subst1 u A).
Proof.
  intros HG Ht Hu.
  exact (proj1 (proj2 (proj2 judg_subst)) _ _ _ _ Ht _ _
    (subst_ok_one _ _ _ _ HG Hu) HG).
Qed.

Corollary tm_eq_subst1 phi Gamma t t' A u B :
  wf_ctx phi Gamma -> tm_eq phi (B :: Gamma) t t' A -> has_ty phi Gamma u B ->
  tm_eq phi Gamma (tm_subst1 u t) (tm_subst1 u t') (ty_subst1 u A).
Proof.
  intros HG Ht Hu.
  exact (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _ Ht _ _
    (subst_ok_one _ _ _ _ HG Hu) HG).
Qed.
