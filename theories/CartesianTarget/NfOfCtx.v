(** Normal forms of C5's terms (NfOf.v) under a conversion of their
    context: a derivation in a context carries over to a context whose
    types are equal to its own, with a clause's reading of its type's
    parts by NfOfNbe.v's [nbety_ctx]. So a binder's type converts.
    Part (n5b) of C5's Norm (docs/plans/c5-norm.md).

    Each clause is transported by applying it again ([ctx_auto]): its
    induction hypotheses at the context extended by the binders of the
    premise, a dimension's binder or a clause's unifier ([ctx_crel]),
    with each binder's type well formed from the premises
    ([ctx_wf]), where C4's file states each case with a binder by hand.

    Source: Written here, following C4's NfOfCtx.v (CartesianUniverses),
    with the cases of C5's new types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NfOfNbe.
From Loquat.CartesianTarget Require Import Presupposition.
Import ListNotations.

(** * Transport of judgments *)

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

Lemma ctx_sub_dshift : ctx_sub (dshift_ctx Gamma) (dshift_ctx Gamma').
Proof.
  split; [exact (wf_ctx_dshift _ _ (proj1 H)) |].
  intros n B Hn; rewrite ty_subst_id; apply in_ctx_dshift_inv in Hn as (A & HA & ->).
  pose proof (proj2 H n A HA) as Hv; rewrite ty_subst_id in Hv.
  exact (has_ty_dshift _ _ _ _ Hv).
Qed.

Lemma ctx_sub_dctx sigma : ctx_sub (dctx sigma Gamma) (dctx sigma Gamma').
Proof.
  split; [exact (wf_ctx_dsubst _ _ (proj1 H)) |].
  intros n B Hn; rewrite ty_subst_id; apply in_ctx_dsubst_inv in Hn as (A & HA & ->).
  pose proof (proj2 H n A HA) as Hv; rewrite ty_subst_id in Hv.
  exact (has_ty_dsubst _ _ _ _ Hv).
Qed.

End Transport.

Lemma ctx_sub_binder Gamma A A' :
  wf_ctx [] Gamma -> wf_ty [] Gamma A' -> ty_eq [] Gamma A' A -> ctx_sub (A :: Gamma) (A' :: Gamma).
Proof.
  intros HG HA' E; split; [exact (C_cons _ _ _ HG HA') |].
  exact (subst_ok_conv _ _ _ _ HG HA' E).
Qed.

(** A conversion of context: judgments transport along it, and readings
    of types. *)
Definition ctx_rel (Gamma Gamma' : list ty) : Prop := ctx_sub Gamma Gamma' /\ ctx_same Gamma Gamma'.

Lemma ctx_rel_wf_ty Gamma Gamma' A : ctx_rel Gamma Gamma' -> wf_ty [] Gamma A -> wf_ty [] Gamma' A.
Proof. intros H; exact (ctx_sub_wf_ty _ _ (proj1 H) A). Qed.

Lemma ctx_rel_has_ty Gamma Gamma' t A : ctx_rel Gamma Gamma' ->
  has_ty [] Gamma t A -> has_ty [] Gamma' t A.
Proof. intros H; exact (ctx_sub_has_ty _ _ (proj1 H) t A). Qed.

Lemma ctx_rel_ty_eq Gamma Gamma' A B : ctx_rel Gamma Gamma' ->
  ty_eq [] Gamma A B -> ty_eq [] Gamma' A B.
Proof. intros H; exact (ctx_sub_ty_eq _ _ (proj1 H) A B). Qed.

Lemma ctx_rel_tm_eq Gamma Gamma' t u A : ctx_rel Gamma Gamma' ->
  tm_eq [] Gamma t u A -> tm_eq [] Gamma' t u A.
Proof. intros H; exact (ctx_sub_tm_eq _ _ (proj1 H) t u A). Qed.

(** Under a cofibration hypothesis, for the pair of an identity
    type. *)
Lemma ctx_rel_tm_eq_cof Gamma Gamma' c t u A : ctx_rel Gamma Gamma' ->
  tm_eq [c] Gamma t u A -> tm_eq [c] Gamma' t u A.
Proof.
  intros H E.
  assert (Hs : subst_ok [c] var Gamma Gamma').
  { intros n B Hn; apply has_ty_cof_weaken, (proj2 (proj1 H) n B Hn). }
  pose proof (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _ E _ _ Hs
    (wf_ctx_cof_weaken _ c _ (proj1 (proj1 H)))) as E'.
  now rewrite !tm_subst_id, ty_subst_id in E'.
Qed.

Lemma ctx_rel_cons Gamma Gamma' A : ctx_rel Gamma Gamma' -> wf_ty [] Gamma A ->
  ctx_rel (A :: Gamma) (A :: Gamma').
Proof.
  intros H HA; split.
  - exact (ctx_sub_cons _ _ (proj1 H) A (ctx_rel_wf_ty _ _ _ H HA)).
  - exact (cs_cons _ _ _ _ (proj2 H) (TE_refl _ _ _ HA)).
Qed.

Lemma ctx_rel_dshift Gamma Gamma' : ctx_rel Gamma Gamma' ->
  ctx_rel (dshift_ctx Gamma) (dshift_ctx Gamma').
Proof. intros H; exact (Logic.conj (ctx_sub_dshift _ _ (proj1 H)) (ctx_same_dctx _ _ _ (proj2 H))). Qed.

Lemma ctx_rel_dctx sigma Gamma Gamma' : ctx_rel Gamma Gamma' ->
  ctx_rel (dctx sigma Gamma) (dctx sigma Gamma').
Proof. intros H; exact (Logic.conj (ctx_sub_dctx _ _ (proj1 H) sigma) (ctx_same_dctx _ _ _ (proj2 H))). Qed.

Lemma ctx_rel_binder Gamma A A' : wf_ctx [] Gamma -> wf_ty [] Gamma A' -> ty_eq [] Gamma A' A ->
  ctx_rel (A :: Gamma) (A' :: Gamma).
Proof.
  intros HG HA' E; split; [exact (ctx_sub_binder _ _ _ HG HA' E) |].
  exact (cs_cons _ _ _ _ (ctx_same_refl _ HG) (TE_sym _ _ _ _ E)).
Qed.

Lemma ctx_rel_nbety Gamma Gamma' A N : ctx_rel Gamma Gamma' -> wf_ty [] Gamma A ->
  nbety Gamma A N -> nbety Gamma' A N.
Proof. intros H; exact (nbety_ctx _ _ _ _ (proj2 H)). Qed.

(** * Transport of the relations *)

Lemma wf_ctx_cons_ty Gamma A : wf_ctx [] (A :: Gamma) -> wf_ty [] Gamma A.
Proof. intros H; now inversion H. Qed.

(** The type of a binder is well formed, from a judgment in the
    context it extends or from the typing of a term. *)
Ltac ctx_wf :=
  first
  [ assumption
  | match goal with
    | H : nfty_of ?G ?A _ |- wf_ty [] ?G ?A => exact (nfty_of_wf _ _ _ H)
    | H : ne_of ?G _ _ ?A |- wf_ty [] ?G ?A => exact (has_ty_wf_ty _ _ _ _ (ne_of_typed _ _ _ _ H))
    | H : nf_of ?G ?A _ _ |- wf_ty [] ?G ?A => exact (has_ty_wf_ty _ _ _ _ (nf_of_typed _ _ _ _ H))
    | H : has_ty [] ?G _ ?A |- wf_ty [] ?G ?A => exact (has_ty_wf_ty _ _ _ _ H)
    | H : tm_eq [] ?G _ _ ?A |- wf_ty [] ?G ?A =>
        exact (has_ty_wf_ty _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ H)))
    | H : nf_of ?G (TU ?l) ?a _ |- wf_ty [] ?G (TEl ?a) =>
        exact (W_El _ _ l _ (nf_of_typed _ _ _ _ H))
    | H : nfty_of (?A :: ?G) _ _ |- wf_ty [] ?G ?A =>
        exact (wf_ctx_cons_ty _ _ (wf_ty_wf_ctx _ _ _ (nfty_of_wf _ _ _ H)))
    | H : nf_of (?A :: ?G) _ _ _ |- wf_ty [] ?G ?A =>
        exact (wf_ctx_cons_ty _ _ (has_ty_wf_ctx _ _ _ _ (nf_of_typed _ _ _ _ H)))
    | H : ne_of ?G _ _ _ |- wf_ty [] ?G _ =>
        constructor; exact (has_ty_wf_ctx _ _ _ _ (ne_of_typed _ _ _ _ H))
    | H : has_ty [] ?G _ _ |- wf_ty [] ?G _ => constructor; exact (has_ty_wf_ctx _ _ _ _ H)
    end ].

(** A relation of contexts built from [HG] by binders and dimension
    substitutions. *)
Ltac ctx_crel :=
  first
  [ assumption
  | apply ctx_rel_cons; [ctx_crel | ctx_wf]
  | apply ctx_rel_dshift; ctx_crel
  | apply ctx_rel_dctx; ctx_crel ].

Ltac ctx_auto :=
  first
  [ eassumption
  | match goal with
    | HG : ctx_rel ?G ?G' |- nbety ?G' _ _ =>
        apply (ctx_rel_nbety _ _ _ _ HG); [ctx_wf | eassumption]
    | HG : ctx_rel ?G ?G' |- has_ty [] ?G' _ _ => apply (ctx_rel_has_ty _ _ _ _ HG); eassumption
    | HG : ctx_rel ?G ?G' |- tm_eq [] ?G' _ _ _ => apply (ctx_rel_tm_eq _ _ _ _ _ HG); eassumption
    | HG : ctx_rel ?G ?G' |- tm_eq [_] ?G' _ _ _ =>
        apply (ctx_rel_tm_eq_cof _ _ _ _ _ _ HG); eassumption
    | HG : ctx_rel ?G ?G' |- ty_eq [] ?G' _ _ => apply (ctx_rel_ty_eq _ _ _ _ HG); eassumption
    | HG : ctx_rel ?G ?G' |- wf_ty [] ?G' _ => apply (ctx_rel_wf_ty _ _ _ HG); eassumption
    | HG : ctx_rel ?G ?G' |- wf_ctx [] ?G' => exact (proj1 (proj1 HG))
    | IH : forall G0, ctx_rel _ G0 -> _ |- _ => solve [eapply IH; ctx_crel]
    end ].

Theorem nf_of_ctx_all :
  (forall Gamma u e A, ne_of Gamma u e A ->
     forall Gamma', ctx_rel Gamma Gamma' -> ne_of Gamma' u e A) /\
  (forall Gamma A u t, nf_of Gamma A u t ->
     forall Gamma', ctx_rel Gamma Gamma' -> nf_of Gamma' A u t) /\
  (forall Gamma C C', nfty_of Gamma C C' ->
     forall Gamma', ctx_rel Gamma Gamma' -> nfty_of Gamma' C C') /\
  (forall Gamma c T f B Cs T' f' B', nfglue_of Gamma c T f B Cs T' f' B' ->
     forall Gamma', ctx_rel Gamma Gamma' -> nfglue_of Gamma' c T f B Cs T' f' B') /\
  (forall Gamma T u Cs s, nfsys_of Gamma T u Cs s ->
     forall Gamma', ctx_rel Gamma Gamma' -> nfsys_of Gamma' T u Cs s) /\
  (forall Gamma T Cs S', nftysys_of Gamma T Cs S' ->
     forall Gamma', ctx_rel Gamma Gamma' -> nftysys_of Gamma' T Cs S').
Proof.
  apply nf_of_all_mut; intros.
  all: solve [econstructor; ctx_auto].
Qed.


(** A binder's type converted. *)
Corollary nf_of_binder Gamma A A' B u t :
  wf_ty [] Gamma A' -> ty_eq [] Gamma A' A ->
  nf_of (A :: Gamma) B u t -> nf_of (A' :: Gamma) B u t.
Proof.
  intros HA' E H; apply (proj1 (proj2 nf_of_ctx_all) _ _ _ _ H).
  exact (ctx_rel_binder _ _ _ (wf_ty_wf_ctx _ _ _ HA') HA' E).
Qed.

Corollary nfty_of_binder Gamma A A' B B' :
  wf_ty [] Gamma A' -> ty_eq [] Gamma A' A ->
  nfty_of (A :: Gamma) B B' -> nfty_of (A' :: Gamma) B B'.
Proof.
  intros HA' E H; apply (proj1 (proj2 (proj2 nf_of_ctx_all)) _ _ _ H).
  exact (ctx_rel_binder _ _ _ (wf_ty_wf_ctx _ _ _ HA') HA' E).
Qed.
