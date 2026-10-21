(** The rule of [if] in the semantic judgments of C1b's gluing relation
    (GluingSemantic.v). Evaluation reads [if] stage by stage on its
    scrutinee's value: at [true] or [false] it is the branch, which the
    term equals there by the rules of computation of [if]; at a neutral
    it reflects, at the motive read at the scrutinee, an [if] of the
    readbacks of the motive and the branches, which the term equals by
    congruence, through the reification of glued types and terms.

    Source: Written here, toward Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §7.5
    (Theorem 7.4, the fundamental theorem, p. 36, whose proof the paper
    leaves to its Agda development), with the case analysis of
    OpenIf.v. Departure from OpenIf.v: the scrutinee's value, not a
    normal form chosen at each stage, decides the case, and a neutral
    case reflects the readback of the motive, which need not be typed,
    so reflection here takes a term equal to a typed one
    (GluingReflection.v's [rglue_reflect_eq]).

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.GluingSemantic, CartesianPaths.Gluing,
    CartesianPaths.GluingReflection, CartesianPaths.NbeFundamental,
    CartesianPaths.Functionality, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Import Gluing GluingReflection GluingSemantic
  NbeFundamental Functionality.
Import ListNotations.

(** The image of an instance of [if]'s motive at a glued substitution. *)
Lemma ty_if_inst tau delta c C :
  ty_subst tau (ty_dsubst delta (ty_subst1 c C))
  = ty_subst1 (tm_subst tau (tm_dsubst delta c)) (ty_subst (up tau) (ty_dsubst delta C)).
Proof. now rewrite ty_dsubst_subst1, ty_subst_subst1. Qed.

Lemma ty_subst1_up u tau C : ty_subst1 u (ty_subst (up tau) C) = ty_subst (scons u tau) C.
Proof.
  unfold ty_subst1; rewrite ty_subst_comp; apply ty_subst_ext; intros [|n]; cbn; [reflexivity |].
  rewrite tm_subst_ren; apply tm_subst_id.
Qed.

(** [rif] on a normal form: a branch, or the neutral case. *)
Lemma rif_cases c a1 a2 neu :
  (c = ttrue /\ rif (RNf c) a1 a2 neu = a1) \/ (c = tfalse /\ rif (RNf c) a1 a2 neu = a2) \/
  rif (RNf c) a1 a2 neu = neu c.
Proof. destruct c; simpl; auto. Qed.

Lemma glued_T_if phi Gamma C u v1 v2 :
  wf_ty phi (TBool :: Gamma) C -> has_ty phi Gamma u TBool ->
  has_ty phi Gamma v1 (ty_subst1 ttrue C) -> has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
  glued_wf_ty phi (TBool :: Gamma) C -> glued_has_ty phi Gamma u TBool ->
  glued_has_ty phi Gamma v1 (ty_subst1 ttrue C) ->
  glued_has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
  glued_has_ty phi Gamma (tif C u v1 v2) (ty_subst1 u C).
Proof.
  intros HC Hu Hv1 Hv2 GC Gu G1 G2 Delta tau rho delta Hg.
  pose proof Hg as (Hs & HD & Hn & _); pose proof Hn as [[He _] _].
  pose proof (glue_env_has_ty _ _ _ _ _ _ Hg _ _ (T_if _ _ _ _ _ _ HC Hu Hv1 Hv2)) as Hif.
  pose proof (glue_env_wf_ty _ _ _ _ _ _ (glue_env_motive _ _ _ _ _ _ Hg) _ HC) as HC'.
  pose proof (Gu _ _ _ _ Hg) as Gu'; cbn [ty_dsubst ty_subst shape_of] in Gu'.
  pose proof (proj1 ((proj1 (proj2 (proj2 nbe_fundamental))) _ _ _ _ Hu) _ _ Hn) as Su.
  pose proof (GC _ _ _ _ (glue_env_motive _ _ _ _ _ _ Hg)) as GM.
  pose proof (GC _ _ _ _ (glue_env_scrutinee _ _ _ _ _ _ _ _ Hg
    (nbe_env_scrutinee _ _ _ _ _ Hn Su) Gu')) as GT.
  pose proof (G1 _ _ _ _ Hg) as G1'; pose proof (G2 _ _ _ _ Hg) as G2'.
  unfold ty_subst1 in G1' at 1, G2' at 1; rewrite shape_of_subst in G1', G2'.
  rewrite ty_if_inst in Hif, G1', G2'; cbn [tm_subst tm_dsubst] in Hif, G1', G2'.
  replace (shape_of (ty_subst1 u C)) with (shape_of C)
    by (unfold ty_subst1; now rewrite shape_of_subst).
  rewrite ty_if_inst; rewrite <- ty_subst1_up in GT.
  set (C' := ty_subst (up tau) (ty_dsubst delta C)) in *.
  set (u' := tm_subst tau (tm_dsubst delta u)) in *.
  set (v1' := tm_subst tau (tm_dsubst delta v1)) in *.
  set (v2' := tm_subst tau (tm_dsubst delta v2)) in *.
  apply glue_of_rglue; [exact Hif |]; intros k.
  (* The judgments at stage [k]. *)
  pose proof (wf_ctx_dsubst k _ HD) as HDk.
  pose proof (wf_ty_dsubst k _ _ HC') as HCk; cbn [map ty_dsubst] in HCk.
  pose proof (has_ty_dsubst k _ _ _ Hif) as Hifk.
  rewrite ty_dsubst_subst1 in Hifk; cbn [tm_dsubst] in Hifk.
  pose proof (glue_dsubst k _ _ _ _ _ (eval_ext _ _ _ _ _ He (seq_refl _)) G1') as G1k.
  pose proof (glue_dsubst k _ _ _ _ _ (eval_ext _ _ _ _ _ He (seq_refl _)) G2') as G2k.
  rewrite ty_dsubst_subst1 in G1k, G2k; cbn [tm_dsubst] in G1k, G2k.
  pose proof (glue_typed _ _ _ _ _ G1k) as H1k; pose proof (glue_typed _ _ _ _ _ G2k) as H2k.
  pose proof (proj2 Gu' k) as Huk.
  pose proof (has_ty_dsubst k _ _ _ (glue_typed _ _ _ _ _ Gu')) as Hu'k.
  cbn [tm_dsubst eval]; rewrite ty_dsubst_subst1.
  (* A branch, where the scrutinee equals a constant [c]. *)
  assert (Hbranch : forall c v w,
    tm_eq [] (dctx k Delta) (tm_dsubst k u') c TBool ->
    rglue (shape_of C) (dctx k Delta) (ty_subst1 c (ty_dsubst k C')) v w ->
    tm_eq [] (dctx k Delta) (tif (ty_dsubst k C') c (tm_dsubst k v1') (tm_dsubst k v2'))
      v (ty_subst1 c (ty_dsubst k C')) ->
    rglue (shape_of C) (dctx k Delta) (ty_subst1 (tm_dsubst k u') (ty_dsubst k C'))
      (tif (ty_dsubst k C') (tm_dsubst k u') (tm_dsubst k v1') (tm_dsubst k v2')) w).
  { intros c v w Huc Hv Hred.
    pose proof (ty_eq_subst1 _ _ _ _ _ _ HDk HCk Hu'k Huc) as Hty.
    apply rglue_tm_eq with v; [exact (rglue_conv _ _ _ _ _ _ Hv (TE_sym _ _ _ _ Hty)) | |
      exact Hifk].
    apply E_sym, E_trans with (tif (ty_dsubst k C') c (tm_dsubst k v1') (tm_dsubst k v2')).
    - apply E_if; [now apply TE_refl | exact Huc | apply E_refl, H1k | apply E_refl, H2k].
    - apply E_conv with (ty_subst1 c (ty_dsubst k C')); [exact Hred | apply TE_sym, Hty]. }
  pose proof (proj1 Su k (Fundamental.sat_comp _ _ _ Hs)) as Tk; cbn in Tk.
  destruct (eval u rho delta k) as [c | f] eqn:Eb; [| destruct Tk].
  cbn [rnf] in Huk.
  destruct (rif_cases c (eval v1 rho delta k) (eval v2 rho delta k)
    (fun e => rreflect (evalty C (econs (eval u rho delta) rho) delta k)
      (tif (readback_ty (shape_of C)
              (tshift k (evalty C (econs vvar0 (fun n => vren S (rho n))) delta)))
         e (readback (shape_of C) (vshift k (eval v1 rho delta)))
         (readback (shape_of C) (vshift k (eval v2 rho delta))))))
    as [[-> ->] | [[-> ->] | ->]].
  - apply (Hbranch ttrue (tm_dsubst k v1')); [exact Huk | |].
    + pose proof (rglue_of_glue _ _ _ _ _ (eval_ext _ _ _ _ _ He (seq_refl _)) G1' k) as R.
      rewrite ty_dsubst_subst1 in R; exact R.
    + apply E_if_true, T_if; [exact HCk | apply T_true, HDk | exact H1k | exact H2k].
  - apply (Hbranch tfalse (tm_dsubst k v2')); [exact Huk | |].
    + pose proof (rglue_of_glue _ _ _ _ _ (eval_ext _ _ _ _ _ He (seq_refl _)) G2' k) as R.
      rewrite ty_dsubst_subst1 in R; exact R.
    + apply E_if_false, T_if; [exact HCk | apply T_false, HDk | exact H1k | exact H2k].
  - apply rglue_reflect_eq; [| exact Hifk |].
    + pose proof (proj2 GT k) as R; rewrite ty_dsubst_subst1 in R; exact R.
    + pose proof (glue_ty_reify _ _ _ _ (glue_ty_dsubst k _ _ _ _ GM)) as HM.
      cbn [map ty_dsubst] in HM.
      apply E_if; [exact HM | exact Huk | exact (glue_reify _ _ _ _ _ G1k)
        | exact (glue_reify _ _ _ _ _ G2k)].
Qed.
