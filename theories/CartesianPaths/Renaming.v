(** Stability of the judgments of C1b under the renaming of term
    variables: a judgment made in [Γ] holds of its renaming in any
    well-formed [Δ] into which the renaming maps [Γ]. Weakening and
    exchange of term variables are instances.

    Source: Written here, following the admissible weakening and
    exchange of term variables of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.6, p. 441.

    System: CartesianPaths. Layer: syntactic metatheory.
    Dependencies: CartesianPaths.CofStability, CartesianPaths.DimStability,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export CofStability DimStability.
Import ListNotations.

(** [ren_ok ξ Γ Δ]: [ξ] maps each variable of [Γ] to one of [Δ] of the
    renamed type. *)
Definition ren_ok (xi : nat -> nat) (Gamma Delta : list ty) : Prop :=
  forall n A, in_ctx Gamma n A -> in_ctx Delta (xi n) (ty_ren xi A).

Lemma ren_ok_in xi Gamma Delta n A :
  ren_ok xi Gamma Delta -> in_ctx Gamma n A -> in_ctx Delta (xi n) (ty_ren xi A).
Proof. intros H; apply H. Qed.

Lemma ren_ok_up xi Gamma Delta B :
  ren_ok xi Gamma Delta -> ren_ok (up_ren xi) (B :: Gamma) (ty_ren xi B :: Delta).
Proof.
  assert (E : forall C, ty_ren (up_ren xi) (ty_ren S C) = ty_ren S (ty_ren xi C))
    by (intros C; rewrite !ty_ren_comp; now apply ty_ren_ext).
  intros H n A Hn; inversion Hn; subst; simpl; rewrite E; constructor; auto.
Qed.

Lemma ren_ok_up_bool xi Gamma Delta :
  ren_ok xi Gamma Delta -> ren_ok (up_ren xi) (TBool :: Gamma) (TBool :: Delta).
Proof. apply (ren_ok_up xi Gamma Delta TBool). Qed.

Lemma ren_ok_dshift xi Gamma Delta :
  ren_ok xi Gamma Delta -> ren_ok xi (dshift_ctx Gamma) (dshift_ctx Delta).
Proof.
  intros H n B Hn; apply in_ctx_dshift_inv in Hn; destruct Hn as [A [HA ->]].
  rewrite ty_ren_dshift; apply (in_ctx_dsubst dshift), H, HA.
Qed.

Lemma wf_ctx_cons_bool phi Delta : wf_ctx phi Delta -> wf_ctx phi (TBool :: Delta).
Proof. intros H; apply C_cons; [exact H | now apply W_bool]. Qed.

Lemma wf_ctx_cof_weaken phi a Delta : wf_ctx phi Delta -> wf_ctx (a :: phi) Delta.
Proof.
  intros H; apply (proj1 judg_cof_le _ _ H).
  apply cof_le_incl; intros x Hx; now right.
Qed.

#[local] Hint Resolve ren_ok_in ren_ok_up_bool ren_ok_dshift wf_ctx_cons_bool
  wf_ctx_cof_weaken wf_ctx_dshift : ren.

#[local] Hint Rewrite ty_ren_subst1 ty_ren_dsubst1 tm_ren_dsubst1 ty_ren_dshift
  tm_ren_dshift tm_ren_com_path : rnorm.

Ltac rnorm := repeat progress (cbn [ty_ren tm_ren] in *;
  autorewrite with rnorm in *).

(** Instantiate every induction hypothesis at [ξ] and [Δ], under a
    binder of a term at [up_ren ξ], and under a binder of a dimension at
    the weakened [Δ]. *)
Ltac rprep xi Delta :=
  repeat match goal with
  | IH : forall (x : nat -> nat) (D : list ty), _ |- _ =>
      generalize (IH xi Delta) (IH (up_ren xi) (TBool :: Delta))
        (IH xi (dshift_ctx Delta)); clear IH
  end; intros; rnorm.

Theorem judg_ren :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
     wf_ty phi Delta (ty_ren xi A)) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
     has_ty phi Delta (tm_ren xi t) (ty_ren xi A)) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
     ty_eq phi Delta (ty_ren xi A) (ty_ren xi B)) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
     tm_eq phi Delta (tm_ren xi t) (tm_ren xi u) (ty_ren xi A)).
Proof.
  apply judg_mut; intros; try exact I; rprep xi Delta; [> eapply W_bool
  | eapply W_path | eapply T_var | eapply T_true | eapply T_false
  | eapply T_if | eapply T_plam | eapply T_papp | eapply T_com
  | eapply T_abort | eapply T_split | eapply T_conv | eapply TE_refl
  | eapply TE_sym | eapply TE_trans | eapply TE_path | eapply TE_absurd
  | eapply TE_split | eapply E_refl | eapply E_sym | eapply E_trans
  | eapply E_conv | eapply E_if | eapply E_plam | eapply E_papp
  | eapply E_com | eapply E_split | eapply E_if_true | eapply E_if_false
  | eapply E_path_beta | eapply E_path_eta | eapply E_papp0
  | eapply E_papp1 | eapply E_com_refl | eapply E_com_tube
  | eapply E_com_true | eapply E_com_false | eapply E_com_path
  | eapply E_absurd | eapply E_split_l | eapply E_split_r
  | eapply E_split_eta ]; rnorm; eauto with ren.
Qed.

(** * Weakening by a term variable *)

Lemma ren_ok_shift Gamma B : ren_ok S Gamma (B :: Gamma).
Proof. intros n A H; now constructor. Qed.

Corollary wf_ty_weaken phi Gamma A B :
  wf_ty phi Gamma A -> wf_ctx phi (B :: Gamma) ->
  wf_ty phi (B :: Gamma) (ty_ren S A).
Proof.
  intros H HB; exact (proj1 (proj2 judg_ren) _ _ _ H _ _ (ren_ok_shift _ _) HB).
Qed.

Corollary has_ty_weaken phi Gamma t A B :
  has_ty phi Gamma t A -> wf_ctx phi (B :: Gamma) ->
  has_ty phi (B :: Gamma) (tm_ren S t) (ty_ren S A).
Proof.
  intros H HB.
  exact (proj1 (proj2 (proj2 judg_ren)) _ _ _ _ H _ _ (ren_ok_shift _ _) HB).
Qed.
