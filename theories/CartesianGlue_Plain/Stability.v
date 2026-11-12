(** Stability of the judgments of C2-Plain: under a stronger context of
    cofibrations, with cut of an entailed cofibration; under the
    substitution of dimension terms for dimension variables; and under
    renamings of term variables, with weakening.

    Source: Written here, following C2's CofStability.v, DimStability.v
    and Renaming.v (CartesianGlue) for the rules the fragment keeps,
    which follow the admissible structural rules of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, MSCS 31, 2021, published version,
    §2.3 (the dimension context, p. 436), §2.4 (weakening and cut of
    cofibrations, p. 439) and §2.6 (renaming and weakening of terms,
    p. 441). The equivalences' open terms add a binder of a term
    of any type to C2's binder of [bool] in [if].

    System: CartesianGlue_Plain. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Export Stability.
From Loquat.CartesianGlue_Plain Require Export Typing.
Import ListNotations.

(** * Cofibrations *)

#[local] Hint Resolve cof_le_cons cof_le_shift entails_le : cofle.

Theorem judg_cof_le :
  (forall phi Gamma, wf_ctx phi Gamma ->
     forall psi, cof_le psi phi -> wf_ctx psi Gamma) /\
  (forall phi Gamma A, wf_ty phi Gamma A ->
     forall psi, cof_le psi phi -> wf_ty psi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A ->
     forall psi, cof_le psi phi -> has_ty psi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B ->
     forall psi, cof_le psi phi -> ty_eq psi Gamma A B) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A ->
     forall psi, cof_le psi phi -> tm_eq psi Gamma t u A).
Proof.
  apply judg_mut; intros; [> eapply C_nil | eapply C_cons | eapply W_bool
  | eapply W_glue | eapply T_var | eapply T_true | eapply T_false
  | eapply T_if | eapply T_glue | eapply T_unglue | eapply T_abort
  | eapply T_split | eapply T_conv | eapply TE_refl | eapply TE_sym
  | eapply TE_trans | eapply TE_glue | eapply TE_glue_face
  | eapply TE_absurd | eapply TE_split | eapply E_refl | eapply E_sym
  | eapply E_trans | eapply E_conv | eapply E_if | eapply E_split
  | eapply E_glue | eapply E_unglue | eapply E_if_true | eapply E_if_false
  | eapply E_glue_face | eapply E_unglue_face | eapply E_unglue_beta
  | eapply E_glue_eta | eapply E_absurd | eapply E_split_l
  | eapply E_split_r | eapply E_split_eta ]; eauto with cofle.
Qed.

Corollary wf_ctx_cof_weaken phi a Gamma : wf_ctx phi Gamma -> wf_ctx (a :: phi) Gamma.
Proof. intros H; apply (proj1 judg_cof_le _ _ H), cof_le_tl. Qed.

Corollary has_ty_cof_weaken phi a Gamma t A :
  has_ty phi Gamma t A -> has_ty (a :: phi) Gamma t A.
Proof. intros H; apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H), cof_le_tl. Qed.

(** Cut: a cofibration that the context entails can be dropped. *)
Corollary has_ty_cof_cut phi a Gamma t A :
  entails phi a -> has_ty (a :: phi) Gamma t A -> has_ty phi Gamma t A.
Proof.
  intros Ha H; apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H).
  intros c [<- | Hc]; [exact Ha | now apply E_hyp].
Qed.

(** Entailment between two single cofibrations is transitive. *)
Lemma entails_trans1 a b c : entails [a] b -> entails [b] c -> entails [a] c.
Proof. intros Hab Hbc; apply (entails_cut_all _ _ Hbc); intros x [<- | []]; exact Hab. Qed.

(** A judgment moved to a cofibration entailing the one it is under. *)
Lemma has_ty_cof_move c c' Gamma t A :
  entails [c'] c -> has_ty [c] Gamma t A -> has_ty [c'] Gamma t A.
Proof.
  intros Hc H; apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H).
  intros x [<- | []]; exact Hc.
Qed.

Lemma wf_ty_cof_move c c' Gamma A :
  entails [c'] c -> wf_ty [c] Gamma A -> wf_ty [c'] Gamma A.
Proof.
  intros Hc H; apply (proj1 (proj2 judg_cof_le) _ _ _ H).
  intros x [<- | []]; exact Hc.
Qed.

(** * Dimensions *)

#[local] Hint Rewrite ty_dsubst_subst1 tm_dsubst_subst1 ty_dsubst_ren
  tm_dsubst_ren cshift_ctx_dsubst dshift_ctx_dsubst : dnorm.

Ltac dnorm := repeat progress (cbn [map ty_dsubst tm_dsubst qeqv] in *;
  autorewrite with dnorm in *).

(** Instantiate every hypothesis at [σ]: no rule of the fragment binds
    a dimension. *)
Ltac dprep sigma :=
  repeat match goal with
  | IH : forall s : nat -> dim, _ |- _ => generalize (IH sigma); clear IH
  | H : entails _ _ |- _ => generalize (entails_subst _ _ H sigma); clear H
  end; intros; dnorm.

Theorem judg_dsubst :
  (forall phi Gamma, wf_ctx phi Gamma -> forall sigma,
     wf_ctx (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> forall sigma,
     wf_ty (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
       (ty_dsubst sigma A)) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
     has_ty (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
       (tm_dsubst sigma t) (ty_dsubst sigma A)) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> forall sigma,
     ty_eq (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
       (ty_dsubst sigma A) (ty_dsubst sigma B)) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall sigma,
     tm_eq (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
       (tm_dsubst sigma t) (tm_dsubst sigma u) (ty_dsubst sigma A)).
Proof.
  apply judg_mut; intros; dprep sigma; [> eapply C_nil | eapply C_cons
  | eapply W_bool | eapply W_glue | eapply T_var | eapply T_true
  | eapply T_false | eapply T_if | eapply T_glue | eapply T_unglue
  | eapply T_abort | eapply T_split | eapply T_conv | eapply TE_refl
  | eapply TE_sym | eapply TE_trans | eapply TE_glue | eapply TE_glue_face
  | eapply TE_absurd | eapply TE_split | eapply E_refl | eapply E_sym
  | eapply E_trans | eapply E_conv | eapply E_if | eapply E_split
  | eapply E_glue | eapply E_unglue | eapply E_if_true | eapply E_if_false
  | eapply E_glue_face | eapply E_unglue_face | eapply E_unglue_beta
  | eapply E_glue_eta | eapply E_absurd | eapply E_split_l
  | eapply E_split_r | eapply E_split_eta ];
    dnorm; eauto using in_ctx_dsubst.
Qed.

Corollary has_ty_dsubst sigma phi Gamma t A :
  has_ty phi Gamma t A ->
  has_ty (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
    (tm_dsubst sigma t) (ty_dsubst sigma A).
Proof. intros H; exact (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H sigma). Qed.

Corollary tm_eq_dsubst sigma phi Gamma t u A :
  tm_eq phi Gamma t u A ->
  tm_eq (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
    (tm_dsubst sigma t) (tm_dsubst sigma u) (ty_dsubst sigma A).
Proof. intros H; exact (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H sigma). Qed.

(** * Renaming *)

Lemma ty_ren_up_shift xi A : ty_ren (up_ren xi) (ty_ren S A) = ty_ren S (ty_ren xi A).
Proof. rewrite !ty_ren_comp; now apply ty_ren_ext. Qed.

Lemma ren_ok_up xi Gamma Delta B :
  ren_ok xi Gamma Delta -> ren_ok (up_ren xi) (B :: Gamma) (ty_ren xi B :: Delta).
Proof.
  intros H n A Hn; inversion Hn; subst; simpl; rewrite ty_ren_up_shift;
    constructor; auto.
Qed.

Lemma ren_ok_up_bool xi Gamma Delta :
  ren_ok xi Gamma Delta -> ren_ok (up_ren xi) (TBool :: Gamma) (TBool :: Delta).
Proof. apply (ren_ok_up xi Gamma Delta TBool). Qed.

Lemma wf_ctx_cons_bool phi Delta : wf_ctx phi Delta -> wf_ctx phi (TBool :: Delta).
Proof. intros H; apply C_cons; [exact H | now apply W_bool]. Qed.

(** The parts of a Glue type, by inversion. *)
Lemma wf_glue_inv_T phi Gamma a T e B :
  wf_ty phi Gamma (TGlue a T e B) -> wf_ty (a :: phi) Gamma T.
Proof. intros H; now inversion H. Qed.

Lemma wf_glue_inv_B phi Gamma a T e B :
  wf_ty phi Gamma (TGlue a T e B) -> wf_ty phi Gamma B.
Proof. intros H; now inversion H. Qed.

#[local] Hint Resolve ren_ok_in ren_ok_up ren_ok_up_bool wf_ctx_cons_bool
  wf_ctx_cof_weaken C_cons wf_glue_inv_T wf_glue_inv_B : ren.

#[local] Hint Rewrite ty_ren_subst1 tm_ren_subst1 : rnorm.

Ltac rnorm := repeat progress (cbn [ty_ren tm_ren qeqv] in *;
  autorewrite with rnorm in *).

(** A hypothesis kept whole beside its instances, for a binder of a
    term of any type, which [eauto] instantiates. *)
Definition kept (P : Prop) : Prop := P.

(** Instantiate every induction hypothesis at [ξ] and [Δ], and under
    the binder of [bool] of [if] at [up_ren ξ]; keep it whole for the
    binders of the equivalences, whose types [eauto] meets once
    [ty_ren_up_shift] has turned them back. *)
Ltac rprep xi Delta :=
  repeat match goal with
  | IH : forall (x : nat -> nat) (D : list ty), _ |- _ =>
      let T := type of IH in
      generalize (IH xi Delta) (IH (up_ren xi) (TBool :: Delta));
      change (kept T) in IH
  end; intros; unfold kept in *; rnorm.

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
  | eapply W_glue | eapply T_var | eapply T_true | eapply T_false
  | eapply T_if | eapply T_glue | eapply T_unglue | eapply T_abort
  | eapply T_split | eapply T_conv | eapply TE_refl | eapply TE_sym
  | eapply TE_trans | eapply TE_glue | eapply TE_glue_face
  | eapply TE_absurd | eapply TE_split | eapply E_refl | eapply E_sym
  | eapply E_trans | eapply E_conv | eapply E_if | eapply E_split
  | eapply E_glue | eapply E_unglue | eapply E_if_true | eapply E_if_false
  | eapply E_glue_face | eapply E_unglue_face | eapply E_unglue_beta
  | eapply E_glue_eta | eapply E_absurd | eapply E_split_l
  | eapply E_split_r | eapply E_split_eta ];
    rnorm; try match goal with
      |- context [ty_ren S (ty_ren ?x ?A)] => rewrite <- (ty_ren_up_shift x A)
      end; eauto 7 with ren.
  (* [unglue]'s [T], known only once [eauto] has met the Glue type *)
  rewrite <- ty_ren_up_shift; eauto 7 with ren.
Qed.

Corollary has_ty_ren phi Gamma Delta xi t A :
  ren_ok xi Gamma Delta -> wf_ctx phi Delta -> has_ty phi Gamma t A ->
  has_ty phi Delta (tm_ren xi t) (ty_ren xi A).
Proof. intros Hxi HD H; exact (proj1 (proj2 (proj2 judg_ren)) _ _ _ _ H _ _ Hxi HD). Qed.

Corollary tm_eq_ren phi Gamma Delta xi t u A :
  ren_ok xi Gamma Delta -> wf_ctx phi Delta -> tm_eq phi Gamma t u A ->
  tm_eq phi Delta (tm_ren xi t) (tm_ren xi u) (ty_ren xi A).
Proof.
  intros Hxi HD H; exact (proj2 (proj2 (proj2 (proj2 judg_ren))) _ _ _ _ _ H _ _ Hxi HD).
Qed.

Corollary has_ty_weaken phi Gamma t A B :
  has_ty phi Gamma t A -> wf_ctx phi (B :: Gamma) ->
  has_ty phi (B :: Gamma) (tm_ren S t) (ty_ren S A).
Proof. intros H HB; exact (has_ty_ren _ _ _ _ _ _ (ren_ok_shift _ _) HB H). Qed.
