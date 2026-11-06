(** Normal forms of C4's terms (NfOf.v) under a conversion of their
    context: a derivation in a context carries over to a context whose
    types are equal to its own, with its reading of a Π, Σ, path or Glue
    type by NfOfNbe.v's [nbety_ctx]. So a binder's type converts.
    Part (n4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's NfOfCtx.v (CartesianCircle),
    with the cases of NfOf.v that C3 lacks.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NfOfNbe, CartesianUniverses.Typing,
    CartesianUniverses.Substitution, CartesianUniverses.ContextLaws,
    CartesianUniverses.DimStability, CartesianUniverses.SyntaxLaws,
    CartesianUniverses.Presupposition,
    CartesianUniverses.TypingInversion, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NfOfNbe.
From Loquat.CartesianUniverses Require Import Typing Substitution ContextLaws DimStability
  SyntaxLaws Presupposition TypingInversion.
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

Lemma ctx_rel_cons Gamma Gamma' A : ctx_rel Gamma Gamma' -> wf_ty [] Gamma A ->
  ctx_rel (A :: Gamma) (A :: Gamma').
Proof.
  intros H HA; split.
  - exact (ctx_sub_cons _ _ (proj1 H) A (ctx_rel_wf_ty _ _ _ H HA)).
  - exact (cs_cons _ _ _ _ (proj2 H) (TE_refl _ _ _ HA)).
Qed.

Lemma ctx_rel_dshift Gamma Gamma' : ctx_rel Gamma Gamma' ->
  ctx_rel (dshift_ctx Gamma) (dshift_ctx Gamma').
Proof. intros H; exact (conj (ctx_sub_dshift _ _ (proj1 H)) (ctx_same_dctx _ _ _ (proj2 H))). Qed.

Lemma ctx_rel_dctx sigma Gamma Gamma' : ctx_rel Gamma Gamma' ->
  ctx_rel (dctx sigma Gamma) (dctx sigma Gamma').
Proof. intros H; exact (conj (ctx_sub_dctx _ _ (proj1 H) sigma) (ctx_same_dctx _ _ _ (proj2 H))). Qed.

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

Theorem nf_of_ctx_all :
  (forall Gamma u e A, ne_of Gamma u e A ->
     forall Gamma', ctx_rel Gamma Gamma' -> ne_of Gamma' u e A) /\
  (forall Gamma A u t, nf_of Gamma A u t ->
     forall Gamma', ctx_rel Gamma Gamma' -> nf_of Gamma' A u t) /\
  (forall Gamma C C', nfty_of Gamma C C' ->
     forall Gamma', ctx_rel Gamma Gamma' -> nfty_of Gamma' C C') /\
  (forall Gamma c T f B es T' f' B', nfglue_of Gamma c T f B es T' f' B' ->
     forall Gamma', ctx_rel Gamma Gamma' -> nfglue_of Gamma' c T f B es T' f' B') /\
  (forall Gamma T u k th es s, nfsys_of Gamma T u k th es s ->
     forall Gamma', ctx_rel Gamma Gamma' -> nfsys_of Gamma' T u k th es s) /\
  (forall Gamma T es S', nftysys_of Gamma T es S' ->
     forall Gamma', ctx_rel Gamma Gamma' -> nftysys_of Gamma' T es S').
Proof.
  apply nf_of_all_mut.
  all: try solve [intros; econstructor; eauto using ctx_rel_has_ty, ctx_rel_tm_eq, ctx_rel_ty_eq,
    ctx_rel_dshift, ctx_rel_dctx, ctx_rel_wf_ty].
  - intros Gamma u e v t A B NA NB Hu IHu HA IHA HB IHB Hn Hv IHv G' HG.
    apply (no_app _ _ _ _ _ A B NA NB); auto.
    + apply IHB, ctx_rel_cons; [exact HG | exact (nfty_of_wf _ _ _ HA)].
    + exact (ctx_rel_nbety _ _ _ _ HG (has_ty_wf_ty _ _ _ _ (ne_of_typed _ _ _ _ Hu)) Hn).
  - intros Gamma u e A B NA NB Hu IHu HA IHA HB IHB Hn G' HG.
    apply (no_fst _ _ _ _ B NA NB); auto.
    + apply IHB, ctx_rel_cons; [exact HG | exact (nfty_of_wf _ _ _ HA)].
    + exact (ctx_rel_nbety _ _ _ _ HG (has_ty_wf_ty _ _ _ _ (ne_of_typed _ _ _ _ Hu)) Hn).
  - intros Gamma u e A B NA NB Hu IHu HA IHA HB IHB Hn G' HG.
    apply (no_snd _ _ _ A B NA NB); auto.
    + apply IHB, ctx_rel_cons; [exact HG | exact (nfty_of_wf _ _ _ HA)].
    + exact (ctx_rel_nbety _ _ _ _ HG (has_ty_wf_ty _ _ _ _ (ne_of_typed _ _ _ _ Hu)) Hn).
  - intros Gamma u e A a0 a1 i NA t0 t1 Hu IHu HA IHA Hn G' HG.
    apply (no_papp _ _ _ A a0 a1 _ NA t0 t1); auto using ctx_rel_dshift.
    exact (ctx_rel_nbety _ _ _ _ HG (has_ty_wf_ty _ _ _ _ (ne_of_typed _ _ _ _ Hu)) Hn).
  - intros Gamma C C' u e v1 t1 v2 t2 HC IHC Hu IHu H1 IH1 H2 IH2 G' HG.
    apply no_if; auto.
    apply IHC, ctx_rel_cons; [exact HG | apply W_bool, (has_ty_wf_ctx _ _ _ _ (ne_of_typed _ _ _ _ Hu))].
  - intros Gamma C C' b tb l tl u e Hs HC IHC Hu IHu Hb IHb Hl IHl G' HG.
    apply no_s1ind; auto using ctx_rel_dshift.
    + exact (ctx_rel_has_ty _ _ _ _ HG Hs).
    + apply IHC, ctx_rel_cons; [exact HG | apply W_s1, (has_ty_wf_ctx _ _ _ _ Hs)].
  - intros Gamma c T f B u e a es T' f' B' Hu IHu Hg IHg Hn Hca Hac G' HG.
    apply (no_unglue _ _ T _ _ _ _ _ es T' f' B'); auto.
    exact (ctx_rel_nbety _ _ _ _ HG (has_ty_wf_ty _ _ _ _ (ne_of_typed _ _ _ _ Hu)) Hn).
  - intros Gamma A B u t NA NB Hu HA IHA HB IHB Hn Ht IHt G' HG.
    apply (nf_lam _ _ _ _ _ NA NB); auto.
    + exact (ctx_rel_has_ty _ _ _ _ HG Hu).
    + apply IHB, ctx_rel_cons; [exact HG | exact (nfty_of_wf _ _ _ HA)].
    + exact (ctx_rel_nbety _ _ _ _ HG (has_ty_wf_ty _ _ _ _ Hu) Hn).
    + apply IHt, ctx_rel_cons; [exact HG | exact (nfty_of_wf _ _ _ HA)].
  - intros Gamma A B u t1 t2 NA NB Hu HA IHA HB IHB Hn H1 IH1 H2 IH2 G' HG.
    apply (nf_pair _ _ _ _ _ _ NA NB); auto.
    + exact (ctx_rel_has_ty _ _ _ _ HG Hu).
    + apply IHB, ctx_rel_cons; [exact HG | exact (nfty_of_wf _ _ _ HA)].
    + exact (ctx_rel_nbety _ _ _ _ HG (has_ty_wf_ty _ _ _ _ Hu) Hn).
  - intros Gamma A a0 a1 u t NA t0 t1 Hu HA IHA Hn Ht IHt G' HG.
    apply (nf_plam _ _ _ _ _ _ NA t0 t1); auto using ctx_rel_dshift.
    + exact (ctx_rel_has_ty _ _ _ _ HG Hu).
    + exact (ctx_rel_nbety _ _ _ _ HG (has_ty_wf_ty _ _ _ _ Hu) Hn).
  - intros Gamma c T f B u es s b T' f' B' Hu Hg IHg Hn Hs IHs Hb IHb G' HG.
    apply (nf_glue _ _ _ _ _ _ _ _ _ T' f' B'); auto.
    + exact (ctx_rel_has_ty _ _ _ _ HG Hu).
    + exact (ctx_rel_nbety _ _ _ _ HG (has_ty_wf_ty _ _ _ _ Hu) Hn).
  - intros Gamma l u a b a' b' Eu Ha IHa Hb IHb G' HG.
    apply (nf_cpi _ _ _ a b); auto.
    + exact (ctx_rel_tm_eq _ _ _ _ _ HG Eu).
    + apply IHb, ctx_rel_cons; [exact HG | apply (W_El _ _ l), (nf_of_typed _ _ _ _ Ha)].
  - intros Gamma l u a b a' b' Eu Ha IHa Hb IHb G' HG.
    apply (nf_csigma _ _ _ a b); auto.
    + exact (ctx_rel_tm_eq _ _ _ _ _ HG Eu).
    + apply IHb, ctx_rel_cons; [exact HG | apply (W_El _ _ l), (nf_of_typed _ _ _ _ Ha)].
  - intros Gamma HG0 G' HG; apply nt_bool, (proj1 (proj1 HG)).
  - intros Gamma HG0 G' HG; apply nt_s1, (proj1 (proj1 HG)).
  - intros Gamma l HG0 G' HG; apply nt_U, (proj1 (proj1 HG)).
  - intros Gamma A A' B B' HA IHA HB IHB G' HG; apply nt_pi; auto.
    apply IHB, ctx_rel_cons; [exact HG | exact (nfty_of_wf _ _ _ HA)].
  - intros Gamma A A' B B' HA IHA HB IHB G' HG; apply nt_sigma; auto.
    apply IHB, ctx_rel_cons; [exact HG | exact (nfty_of_wf _ _ _ HA)].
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
