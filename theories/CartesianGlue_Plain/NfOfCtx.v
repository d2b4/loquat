(** Conversion of the context of C2-Plain's normal forms as a relation
    (NfOf.v): a derivation in one context is one in any well-formed
    context giving each variable its type. A system's entries live at
    the unifiers of its faces, so a system moves to a context that
    gives each variable its type only there ([faces_sub]); in
    particular, the open terms of a normal Glue type's equivalence move
    to a context whose last type is equal to theirs only at the faces
    ([nfsys_of_binder]). Uniqueness (NfOfUnique.v) needs it at two Glue
    types with one normal form, whose partial types are equal only
    where their cofibration holds. Part (r2) of the experiment
    "Uniqueness of (a′)'s normal forms on C2-Plain"
    (docs/experiments/plainness-uniqueness.md).

    Source: Written here, following C2's NfOfCtx.v (CartesianGlue) for
    the fragment, by the substitution lemma of C2-Plain's judgments
    (Substitution.v) at the identity substitution of variables.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NfOfRen,
    CartesianGlue_Plain.Substitution, CartesianInterval.Faces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianGlue_Plain Require Export NfOfRen.
From Loquat.CartesianGlue_Plain Require Import Substitution.
Import ListNotations.

(** * Conversion of the context *)

(** [ctx_sub Γ Γ']: each variable of [Γ] has its type in [Γ']. *)
Definition ctx_sub (Gamma Gamma' : list ty) : Prop :=
  wf_ctx [] Gamma' /\ subst_ok [] var Gamma Gamma'.

Section Transport.

Variables (Gamma Gamma' : list ty).
Hypothesis (H : ctx_sub Gamma Gamma').

Lemma ctx_sub_wf_ty A : wf_ty [] Gamma A -> wf_ty [] Gamma' A.
Proof.
  intros HA; pose proof (proj1 (proj2 judg_subst) _ _ _ HA _ _ (proj2 H) (proj1 H)) as HA'.
  now rewrite ty_subst_id in HA'.
Qed.

Lemma ctx_sub_has_ty t A : has_ty [] Gamma t A -> has_ty [] Gamma' t A.
Proof.
  intros Ht; pose proof (proj1 (proj2 (proj2 judg_subst)) _ _ _ _ Ht _ _ (proj2 H) (proj1 H))
    as Ht'.
  now rewrite tm_subst_id, ty_subst_id in Ht'.
Qed.

Lemma ctx_sub_ty_eq A B : ty_eq [] Gamma A B -> ty_eq [] Gamma' A B.
Proof.
  intros E; pose proof (proj1 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ E _ _ (proj2 H)
    (proj1 H)) as E'.
  now rewrite !ty_subst_id in E'.
Qed.

Lemma ctx_sub_tm_eq t u A : tm_eq [] Gamma t u A -> tm_eq [] Gamma' t u A.
Proof.
  intros E; pose proof (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _ E _ _ (proj2 H)
    (proj1 H)) as E'.
  now rewrite !tm_subst_id, ty_subst_id in E'.
Qed.

Lemma ctx_sub_cons A : wf_ty [] Gamma' A -> ctx_sub (A :: Gamma) (A :: Gamma').
Proof.
  intros HA; pose proof (C_cons _ _ _ (proj1 H) HA) as HG; split; [exact HG |].
  intros n B Hn; rewrite ty_subst_id; inversion Hn as [? ? | ? B' ? m Hm]; subst.
  - apply T_var; [exact HG | apply in_here].
  - pose proof (proj2 H m B' Hm) as Hv; rewrite ty_subst_id in Hv.
    exact (has_ty_weaken _ _ _ _ _ Hv HG).
Qed.

Lemma ctx_sub_dctx sigma : ctx_sub (dctx sigma Gamma) (dctx sigma Gamma').
Proof.
  split; [exact (wf_ctx_dsubst0 _ _ (proj1 H)) |].
  intros n B Hn; rewrite ty_subst_id; apply in_ctx_dsubst_inv in Hn as (A & HA & ->).
  pose proof (proj2 H n A HA) as Hv; rewrite ty_subst_id in Hv.
  exact (has_ty_dsubst sigma _ _ _ _ Hv).
Qed.

End Transport.

(** At the faces of a system, each variable has its type in [Γ']. *)
Definition faces_sub (es : list eqn) (Gamma Gamma' : list ty) : Prop :=
  forall e, In e es -> proper e = true ->
  ctx_sub (dctx (face_mgu e) Gamma) (dctx (face_mgu e) Gamma').

Lemma faces_sub_ctx es Gamma Gamma' : ctx_sub Gamma Gamma' -> faces_sub es Gamma Gamma'.
Proof. intros H e _ _; exact (ctx_sub_dctx _ _ H _). Qed.

Lemma faces_sub_tail e es Gamma Gamma' :
  faces_sub (e :: es) Gamma Gamma' -> faces_sub es Gamma Gamma'.
Proof. intros H e0 H0; exact (H e0 (or_intror H0)). Qed.

(** A type of [Γ] at every face, added to both contexts. *)
Lemma faces_sub_cons es Gamma Gamma' A :
  ctx_sub Gamma Gamma' ->
  (forall e, In e es -> proper e = true ->
     wf_ty [] (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) A)) ->
  faces_sub es (A :: Gamma) (A :: Gamma').
Proof.
  intros H HA e He Hp; cbn [map]; apply ctx_sub_cons; [exact (ctx_sub_dctx _ _ H _) |].
  exact (ctx_sub_wf_ty _ _ (ctx_sub_dctx _ _ H _) _ (HA e He Hp)).
Qed.

Theorem nf_of_ctx_all :
  (forall Gamma u e A, ne_of Gamma u e A ->
     forall Gamma', ctx_sub Gamma Gamma' -> ne_of Gamma' u e A) /\
  (forall Gamma A u t, nf_of Gamma A u t ->
     forall Gamma', ctx_sub Gamma Gamma' -> nf_of Gamma' A u t) /\
  (forall Gamma C C', nfty_of Gamma C C' ->
     forall Gamma', ctx_sub Gamma Gamma' -> nfty_of Gamma' C C') /\
  (forall Gamma T u es s, nfsys_of Gamma T u es s ->
     forall Gamma', faces_sub es Gamma Gamma' -> nfsys_of Gamma' T u es s) /\
  (forall Gamma T es S, nftysys_of Gamma T es S ->
     forall Gamma', faces_sub es Gamma Gamma' -> nftysys_of Gamma' T es S).
Proof.
  apply nf_of_all_mut; intros;
    try (econstructor; solve [eauto using ctx_sub_has_ty, ctx_sub_tm_eq, ctx_sub_ty_eq,
      ctx_sub_wf_ty, faces_sub_ctx, faces_sub_tail]).
  - (* no_if *)
    apply no_if; [apply H, ctx_sub_cons; [exact H3 | apply W_bool, (proj1 H3)] | auto ..].
  - (* nt_bool *)
    apply nt_bool, (proj1 H).
  - (* nt_glue *)
    rename H3 into HG', e0 into Hesc; destruct (wf_glue_inv _ _ _ _ _ _ _ w) as (HB & HT & _ & _).
    apply nt_glue; [exact (ctx_sub_wf_ty _ _ HG' _ w) | assumption .. | | | |].
    + exact (H _ (faces_sub_ctx _ _ _ HG')).
    + apply H0, faces_sub_cons; [exact HG' |].
      intros e1 He Hp; exact (wf_ty_face _ _ _ _ _ Hesc He Hp HT).
    + apply H1, faces_sub_cons; [exact HG' |].
      intros e1 _ _; exact (wf_ty_dsubst0 _ _ _ HB).
    + exact (H2 _ HG').
  - (* ns_cons *)
    apply ns_cons; [exact e0 | apply H, (H1 e (or_introl eq_refl) e0) |].
    exact (H0 _ (faces_sub_tail _ _ _ _ H1)).
  - (* nts_cons *)
    apply nts_cons; [exact e0 | apply H, (H1 e (or_introl eq_refl) e0) |].
    exact (H0 _ (faces_sub_tail _ _ _ _ H1)).
Qed.

Corollary nf_of_ctx Gamma Gamma' A u t :
  ctx_sub Gamma Gamma' -> nf_of Gamma A u t -> nf_of Gamma' A u t.
Proof. intros H Hn; exact (proj1 (proj2 nf_of_ctx_all) _ _ _ _ Hn _ H). Qed.

Corollary nfty_of_ctx Gamma Gamma' C C' :
  ctx_sub Gamma Gamma' -> nfty_of Gamma C C' -> nfty_of Gamma' C C'.
Proof. intros H Hn; exact (proj1 (proj2 (proj2 nf_of_ctx_all)) _ _ _ Hn _ H). Qed.

(** A system under a binder whose type is converted at its faces. *)
Corollary nfsys_of_binder Gamma A A' T u es s :
  (forall e, In e es -> proper e = true ->
     ty_eq [] (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) A')
       (ty_dsubst (face_mgu e) A)) ->
  nfsys_of (A :: Gamma) T u es s -> nfsys_of (A' :: Gamma) T u es s.
Proof.
  intros HE Hn; apply (proj1 (proj2 (proj2 (proj2 nf_of_ctx_all))) _ _ _ _ _ Hn).
  intros e He Hp; pose proof (HE e He Hp) as E; cbn [map].
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as HA'.
  split; [exact (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HA') HA') |].
  exact (subst_ok_conv _ _ _ _ (wf_ty_wf_ctx _ _ _ HA') HA' E).
Qed.

(** * Examples *)

(** [true]'s normal form, moved from the empty context to one with a
    variable of [bool]. *)
Example nf_of_true_ctx : nf_of [TBool] TBool ttrue ttrue.
Proof.
  apply (nf_of_ctx [] [TBool] _ _ _); [| exact nf_of_true].
  split; [apply wf_ctx_cons_bool, C_nil | intros n B Hn; inversion Hn].
Qed.
