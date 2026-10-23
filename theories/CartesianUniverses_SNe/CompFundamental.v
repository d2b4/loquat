(** The fundamental lemma of C4-SNe's computability predicates: a
    well-formed type is computable, and a well-typed term is computable
    at its type, under every dimension substitution. The predicates are
    stated at the normal type, which forgets a path type's syntactic
    line, so the lemma carries the lines too: [deep] holds of a type and
    of the line of each path type within it. A type's lines are carried
    by recursion on its syntax and moved along type equality by the
    induction.

    Source: Written here, for the soundness of the normalization
    function of Evaluation.v, part (u4d1b2) of the experiment
    "Injectivity under a cubical universe" (docs/system-map.md,
    "Experiments"), following the [fundamental] lemma of
    CartesianPaths_SNe (C1b-SNe, Normalization.v). Departure: the
    statement at a type also holds of the lines of its path types.

    System: CartesianUniverses_SNe. Layer: semantic metatheory.
    Dependencies: CartesianUniverses_SNe.CompEnv, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export CompEnv.
Import ListNotations.

(** * Under every dimension substitution *)

Definition FT (Gamma : list ty) (A : ty) : Prop :=
  forall sigma, sty (dctx sigma Gamma) (ty_dsubst sigma A).

Definition FM (Gamma : list ty) (t : tm) (A : ty) : Prop :=
  forall sigma, stm (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A).

(** A type and the lines of its path types. *)
Fixpoint deep (Gamma : list ty) (A : ty) : Prop :=
  FT Gamma A /\
  match A with
  | TPath A' _ _ => deep (dshift_ctx Gamma) A'
  | _ => True
  end.

Lemma deep_FT Gamma A : deep Gamma A -> FT Gamma A.
Proof. destruct A; apply proj1. Qed.

Lemma FT_dsubst tau Gamma A : FT Gamma A -> FT (dctx tau Gamma) (ty_dsubst tau A).
Proof. intros H sigma; rewrite dctx_comp, ty_dsubst_comp; apply H. Qed.

Lemma FM_dsubst tau Gamma t A :
  FM Gamma t A -> FM (dctx tau Gamma) (tm_dsubst tau t) (ty_dsubst tau A).
Proof. intros H sigma; rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp; apply H. Qed.

Lemma deep_dsubst A : forall Gamma tau, deep Gamma A -> deep (dctx tau Gamma) (ty_dsubst tau A).
Proof.
  induction A as [| | | A IH a0 a1 | | | |]; intros Gamma tau [HF HA];
    (split; [exact (FT_dsubst tau _ _ HF) |]); try exact I.
  cbn [ty_dsubst]; rewrite <- dctx_dup; now apply IH.
Qed.

Lemma FT_line r Gamma A : FT (dshift_ctx Gamma) A -> FT Gamma (ty_dsubst1 r A).
Proof.
  intros H; pose proof (FT_dsubst (dscons r dvar) _ _ H) as H'.
  now rewrite dctx_dscons_dshift, dctx_id in H'.
Qed.

Lemma FM_line r Gamma t A :
  FM (dshift_ctx Gamma) t A -> FM Gamma (tm_dsubst1 r t) (ty_dsubst1 r A).
Proof.
  intros H; pose proof (FM_dsubst (dscons r dvar) _ _ _ H) as H'.
  now rewrite dctx_dscons_dshift, dctx_id in H'.
Qed.

Lemma deep_line r Gamma A : deep (dshift_ctx Gamma) A -> deep Gamma (ty_dsubst1 r A).
Proof.
  intros H; pose proof (deep_dsubst _ _ (dscons r dvar) H) as H'.
  now rewrite dctx_dscons_dshift, dctx_id in H'.
Qed.

(** * Weakening *)

Lemma sty_weaken Gamma A B : sty Gamma A -> sty (B :: Gamma) (ty_ren S A).
Proof.
  intros H xi Delta Hr HD n; rewrite ty_ren_comp.
  apply compty_ext with (evalty A (env Gamma (fun k => xi (S k))) dvar).
  - intros s; apply rteq_sym,
      (evalty_ren _ S (env (B :: Gamma) xi) dvar (env_ext _ _) s s (seq_refl _)).
  - apply H; [exact (renv_tail _ _ _ _ Hr) | exact HD].
Qed.

Lemma FT_weaken Gamma A B : FT Gamma A -> FT (B :: Gamma) (ty_ren S A).
Proof. intros H sigma; cbn [map]; rewrite ty_dsubst_ren; apply sty_weaken, H. Qed.

Lemma deep_weaken A : forall Gamma B, deep Gamma A -> deep (B :: Gamma) (ty_ren S A).
Proof.
  induction A as [| | | A IH a0 a1 | | | |]; intros Gamma B [HF HA];
    (split; [exact (FT_weaken _ _ B HF) |]); try exact I.
  change (deep (ty_dshift B :: dshift_ctx Gamma) (ty_ren S A)); now apply IH.
Qed.

(** * The rules, under every dimension substitution *)

Lemma FT_conv Gamma A B : ty_eq Gamma A B -> FT Gamma A -> FT Gamma B.
Proof. intros E H sigma; eapply sty_conv; [apply ty_eq_dsubst, E | apply H]. Qed.

Lemma FM_conv Gamma t A B : ty_eq Gamma A B -> FM Gamma t A -> FM Gamma t B.
Proof. intros E H sigma; eapply stm_conv; [apply ty_eq_dsubst, E | apply H]. Qed.

Lemma FM_tm_eq Gamma t u A : FT Gamma A -> FM Gamma t A -> tm_eq Gamma t u A -> FM Gamma u A.
Proof. intros HA H E sigma; eapply stm_tm_eq; [apply HA | apply H | apply tm_eq_dsubst, E]. Qed.

Lemma FT_bool Gamma : FT Gamma TBool.
Proof. intros sigma; apply sty_bool. Qed.

Lemma FT_U Gamma : FT Gamma (TU 0).
Proof. intros sigma; apply sty_U. Qed.

Lemma FT_El Gamma a : FM Gamma a (TU 0) -> FT Gamma (TEl a).
Proof. intros H sigma; apply sty_El, H. Qed.

Lemma FT_path Gamma A a0 a1 :
  FT (dshift_ctx Gamma) A -> FM Gamma a0 (ty_dsubst1 d0 A) -> FM Gamma a1 (ty_dsubst1 d1 A) ->
  FT Gamma (TPath A a0 a1).
Proof.
  intros HA H0 H1 sigma; cbn [ty_dsubst]; apply sty_path.
  - rewrite <- dctx_dup; apply HA.
  - pose proof (H0 sigma) as H; rewrite ty_dsubst_dsubst1 in H; exact H.
  - pose proof (H1 sigma) as H; rewrite ty_dsubst_dsubst1 in H; exact H.
Qed.

(** * The fundamental lemma *)

Theorem fundamental :
  (forall Gamma, wf_ctx Gamma -> forall n A, in_ctx Gamma n A -> deep Gamma A) /\
  (forall Gamma A, wf_ty Gamma A -> deep Gamma A) /\
  (forall Gamma t A, has_ty Gamma t A -> deep Gamma A /\ FM Gamma t A) /\
  (forall Gamma A B, ty_eq Gamma A B -> (deep Gamma A <-> deep Gamma B)) /\
  (forall Gamma t u A, tm_eq Gamma t u A -> True).
Proof.
  apply judg_mut; intros; try exact I.
  - (* C_nil *) inversion H.
  - (* C_cons *) inversion H1; subst; apply deep_weaken; eauto.
  - (* W_bool *) split; [apply FT_bool | exact I].
  - (* W_path *) split; [apply FT_path; [apply deep_FT | apply H0 | apply H1] |]; assumption.
  - (* W_U *) split; [apply FT_U | exact I].
  - (* W_El *) split; [apply FT_El, H | exact I].
  - (* T_var *)
    split; [eauto |]; intros sigma; cbn [tm_dsubst]; apply stm_var;
      [now apply wf_ctx_dsubst | now apply in_ctx_dsubst | apply deep_FT; eauto].
  - (* T_true *) split; [split; [apply FT_bool | exact I] | intros sigma; apply stm_true].
  - (* T_false *) split; [split; [apply FT_bool | exact I] | intros sigma; apply stm_false].
  - (* T_if *)
    split; [assumption |]; intros sigma; cbn [tm_dsubst]; rewrite ty_dsubst_ren.
    pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ h) as HG.
    apply stm_if; [now apply wf_ctx_dsubst | now apply wf_ty_dsubst
      | exact (has_ty_dsubst sigma _ _ _ h) | now apply has_ty_dsubst | now apply has_ty_dsubst
      | apply deep_FT, H | apply H0 | apply H1 | apply H2].
  - (* T_plam *)
    destruct H as [HA Ht].
    assert (HF : FT Gamma (TPath A a0 a1)).
    { apply FT_path; [now apply deep_FT |
        eapply FM_tm_eq; [apply FT_line, deep_FT, HA | apply FM_line, Ht | assumption] ..]. }
    split; [split; assumption |]; intros sigma; cbn [tm_dsubst ty_dsubst]; apply stm_plam.
    + rewrite <- dctx_dup; apply deep_FT, HA.
    + rewrite <- dctx_dup; apply Ht.
    + exact (has_ty_dsubst sigma _ _ _ (T_plam _ _ _ _ _ h t0 t1)).
  - (* T_papp *)
    destruct H as [[_ HA] Ht]; split; [now apply deep_line |].
    intros sigma; rewrite ty_dsubst_dsubst1; cbn [tm_dsubst].
    apply (stm_papp _ _ (tm_dsubst sigma a0) (tm_dsubst sigma a1));
      [rewrite <- dctx_dup; apply deep_FT, HA | apply Ht].
  - (* T_cbool *) split; [split; [apply FT_U | exact I] | intros sigma; apply stm_cbool].
  - (* T_cpath *)
    split; [split; [apply FT_U | exact I] |]; intros sigma; cbn [tm_dsubst]; apply stm_cpath.
    + rewrite <- dctx_dup; apply H.
    + pose proof (proj2 H0 sigma) as H'; cbn [ty_dsubst] in H';
        rewrite tm_dsubst_dsubst1 in H'; exact H'.
    + pose proof (proj2 H1 sigma) as H'; cbn [ty_dsubst] in H';
        rewrite tm_dsubst_dsubst1 in H'; exact H'.
  - (* T_conv *) split; [apply H0, H | eapply FM_conv; [eassumption | apply H]].
  - (* TE_refl *) reflexivity.
  - (* TE_sym *) symmetry; assumption.
  - (* TE_trans *) etransitivity; eassumption.
  - (* TE_path *)
    assert (E : ty_eq Gamma (TPath A a0 a1) (TPath A' a0' a1')) by now apply TE_path.
    cbn [deep]; split; intros [HF HA]; split.
    + eapply FT_conv; eassumption.
    + now apply H.
    + eapply FT_conv; [apply TE_sym |]; eassumption.
    + now apply H.
  - (* TE_El *)
    assert (E : ty_eq Gamma (TEl a) (TEl a')) by now apply TE_El.
    cbn [deep]; split; intros [HF _]; (split; [| exact I]);
      [| apply TE_sym in E]; eapply FT_conv; eassumption.
  - (* TE_El_bool *)
    assert (E : ty_eq Gamma (TEl (cbool 0)) TBool) by now apply TE_El_bool.
    cbn [deep]; split; intros [HF _]; (split; [| exact I]);
      [| apply TE_sym in E]; eapply FT_conv; eassumption.
  - (* TE_El_path *)
    assert (E : ty_eq Gamma (TEl (cpath a a0 a1)) (TPath (TEl a) a0 a1))
      by now apply TE_El_path.
    cbn [deep]; split; intros [HF _].
    + split; [eapply FT_conv; eassumption |].
      split; [apply FT_El, H | exact I].
    + split; [| exact I]; eapply FT_conv; [apply TE_sym |]; eassumption.
Qed.

Corollary has_ty_stm Gamma t A : has_ty Gamma t A -> stm Gamma t A.
Proof.
  intros H; pose proof (proj2 (proj1 (proj2 (proj2 fundamental)) _ _ _ H) dvar) as H'.
  now rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in H'.
Qed.

Corollary wf_ty_sty Gamma A : wf_ty Gamma A -> sty Gamma A.
Proof.
  intros H; pose proof (deep_FT _ _ (proj1 (proj2 fundamental) _ _ H) dvar) as H'.
  now rewrite dctx_id, ty_dsubst_id in H'.
Qed.
