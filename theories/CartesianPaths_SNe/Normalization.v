(** Normalization for C1b-SNe: every well-typed term is judgmentally
    equal to a normal form, and every well-formed type to a normal
    type, by the fundamental lemma of the computability predicates.

    Source: Written here, following Sterling and Angiuli, Normalization
    for Cubical Type Theory, LICS 2021, arXiv 2101.11479v2, §V,
    Theorems 41 and 42 (p. 12), for the fragment, with a variable
    reflected as a neutral whose locus of instability is empty, as in
    Construction 39 (p. 12); and Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.3 (p. 17), for the shape of
    the argument. The fundamental lemma needs no substitution of terms:
    no judgment of the fragment binds a term variable, so a variable of
    the context is computable by reflection, and a binder of a
    dimension is handled by the predicates' quantification over
    substitutions of dimensions.
    An [if] whose scrutinee is neutral at some stages and [true] or
    [false] at others is reflected as in Reflection.v: at each stage it
    is computable or equal to a neutral form.
    The statement is that a judgmentally equal normal form exists, not
    Theorem 41's normalization function; uniqueness of normal forms,
    which with it would give Theorem 42's completeness and decision of
    equality, is not proved.

    System: CartesianPaths_SNe. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths_SNe Require Export Reflection.
Import ListNotations.

(** * The eliminator of booleans *)

Lemma computable_if Gamma C u v1 v2 :
  compty Gamma C -> computable Gamma TBool u ->
  computable Gamma C v1 -> computable Gamma C v2 ->
  computable Gamma C (tif (ty_ren S C) u v1 v2).
Proof.
  intros HC Hu H1 H2.
  pose proof (compty_wf _ _ HC) as HCw.
  pose proof (computable_typed _ _ _ Hu) as Hu'.
  pose proof (computable_typed _ _ _ H1) as H1'.
  pose proof (computable_typed _ _ _ H2) as H2'.
  apply reflect; [exact HC | now apply T_if |]; intros rho.
  cbn [tm_dsubst]; rewrite ty_dsubst_ren.
  pose proof (wf_ty_dsubst rho _ _ HCw) as HCr.
  pose proof (has_ty_dsubst rho _ _ _ H1') as H1r.
  pose proof (has_ty_dsubst rho _ _ _ H2') as H2r.
  assert (Hif : has_ty (dctx rho Gamma)
                  (tif (ty_ren S (ty_dsubst rho C)) (tm_dsubst rho u)
                     (tm_dsubst rho v1) (tm_dsubst rho v2)) (ty_dsubst rho C))
    by (apply T_if; [exact HCr | exact (has_ty_dsubst rho _ _ _ Hu') | exact H1r | exact H2r]).
  destruct Hu as [_ Hu]; destruct (Hu rho) as (w & Hw & Huw).
  inversion Hw as [| | n Hn |]; subst.
  - left; apply computable_tm_eq with (tm_dsubst rho v1);
      [now apply computable_dsubst | | exact Hif].
    apply E_sym, E_trans with (tif (ty_ren S (ty_dsubst rho C)) ttrue
                                 (tm_dsubst rho v1) (tm_dsubst rho v2)).
    + apply E_if; [now apply TE_refl | exact Huw | now apply E_refl ..].
    + now apply E_if_true.
  - left; apply computable_tm_eq with (tm_dsubst rho v2);
      [now apply computable_dsubst | | exact Hif].
    apply E_sym, E_trans with (tif (ty_ren S (ty_dsubst rho C)) tfalse
                                 (tm_dsubst rho v1) (tm_dsubst rho v2)).
    + apply E_if; [now apply TE_refl | exact Huw | now apply E_refl ..].
    + now apply E_if_false.
  - right.
    destruct (reify_ty _ _ (compty_dsubst rho _ _ HC)) as (N & HN & HCN).
    destruct (reify _ _ _ (computable_dsubst rho _ _ _ H1)) as (n1 & Hn1 & Hv1).
    destruct (reify _ _ _ (computable_dsubst rho _ _ _ H2)) as (n2 & Hn2 & Hv2).
    exists (tif (ty_ren S N) w n1 n2); split.
    + constructor; [exact HN | exact Hn | ..];
        rewrite <- (ty_eq_shape_of _ _ _ HCN); assumption.
    + now apply E_if.
Qed.

(** * The fundamental lemma *)

(** Every type of the context is computable. *)
Definition ctx_comp (Gamma : list ty) : Prop :=
  forall n A, in_ctx Gamma n A -> compty Gamma A.

Theorem fundamental :
  (forall Gamma, wf_ctx Gamma -> ctx_comp Gamma) /\
  (forall Gamma A, wf_ty Gamma A -> compty Gamma A) /\
  (forall Gamma t A, has_ty Gamma t A -> computable Gamma A t) /\
  (forall Gamma A B, ty_eq Gamma A B -> True) /\
  (forall Gamma t u A, tm_eq Gamma t u A -> True).
Proof.
  apply judg_mut; intros; try exact I.
  - (* C_nil *) intros n A H; inversion H.
  - (* C_cons *)
    rename w into HG, w0 into HA, H into IHG, H0 into IHA.
    assert (HAG : wf_ctx (A :: Gamma)) by now apply C_cons.
    intros n B Hn; inversion Hn; subst.
    + now apply compty_weaken.
    + apply compty_weaken; [exact HAG | eapply IHG; eassumption].
  - (* W_bool *) exact w.
  - (* W_path *)
    rewrite compty_path; repeat split; [now apply W_path | | assumption ..].
    intros rho r; rewrite <- (dctx_dscons_dshift r rho Gamma).
    now apply compty_dsubst.
  - (* T_var *) apply reflect_var; [eapply H; eassumption | now apply T_var].
  - (* T_true *)
    split; [now apply T_true |]; intros rho; exists ttrue; split; [constructor |].
    apply E_refl, T_true, wf_ctx_dsubst, w.
  - (* T_false *)
    split; [now apply T_false |]; intros rho; exists tfalse; split; [constructor |].
    apply E_refl, T_false, wf_ctx_dsubst, w.
  - (* T_if *) now apply computable_if.
  - (* T_plam *)
    rename h into Ht, H into IHt.
    rewrite computable_path; split; [now apply T_plam |]; intros rho r.
    pose proof (computable_dsubst (dscons r rho) _ _ _ IHt) as Hr.
    rewrite dctx_dscons_dshift in Hr.
    apply computable_tm_eq with (tm_dsubst (dscons r rho) t); [exact Hr | |].
    + cbn [tm_dsubst]; rewrite <- ty_dsubst1_dup, <- tm_dsubst1_dup.
      apply E_sym; eapply E_path_beta.
      exact (has_ty_dsubst rho _ _ _ (T_plam _ _ _ _ _ Ht t0 t1)).
    + cbn [tm_dsubst]; rewrite <- ty_dsubst1_dup; eapply T_papp.
      exact (has_ty_dsubst rho _ _ _ (T_plam _ _ _ _ _ Ht t0 t1)).
  - (* T_papp *)
    rewrite computable_path in H; destruct H as [_ H]; specialize (H dvar r).
    now rewrite dctx_id, tm_dsubst_id in H.
  - (* T_conv *) eapply computable_conv; eassumption.
Qed.

Corollary has_ty_computable Gamma t A : has_ty Gamma t A -> computable Gamma A t.
Proof. apply fundamental. Qed.

Corollary wf_ty_compty Gamma A : wf_ty Gamma A -> compty Gamma A.
Proof. apply fundamental. Qed.

(** * Normalization *)

Theorem normalization Gamma t A :
  has_ty Gamma t A -> exists v, nf (shape_of A) v /\ tm_eq Gamma t v A.
Proof. intros H; apply reify, has_ty_computable, H. Qed.

Theorem normalization_ty Gamma A :
  wf_ty Gamma A -> exists N, nfty N /\ ty_eq Gamma A N.
Proof. intros H; apply reify_ty, wf_ty_compty, H. Qed.

(** * Examples *)

(** [if p x then true else false], for [p] a path from [true] to
    [false] and [x] a dimension variable, has a normal form, although
    it is [true] at [x = 0] and [false] at [x = 1]. *)
Example normalization_example :
  exists v, nf SBool v /\
    tm_eq ctx_p (tif (ty_ren S TBool) (papp (var 0) (dvar 0)) ttrue tfalse) v TBool.
Proof.
  apply (normalization _ _ TBool), T_if;
    [apply W_bool, wf_ctx_p | exact papp_var_typed
    | apply T_true, wf_ctx_p | apply T_false, wf_ctx_p].
Qed.
