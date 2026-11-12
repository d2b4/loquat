(** The Kan predicate of C1c's completeness model at every line valid at
    judgment level ([ckan_line], NbeKanLine.v): a pair of types valid at
    every substitution of dimensions, with their components ([ckv]), is
    Kan as a line. The proof is by induction on the size of the line,
    from the cases at [bool], at path types and at Σ (NbeKanLine.v) and
    at Π (NbeKanLinePi.v); the cases at path types, Π and Σ ask the
    predicate at a line whose dimensions are substituted, of the same
    size, so this file shows first that [ckv] is closed under
    substitutions of dimensions. The family on the right of Π and Σ is
    valid in the context extended by the right domain by context
    conversion (NbeSemForm.v's [csem_ty_ctx_conv]).

    Source: Written here, following C1c's OpenKan.v, whose Kan property
    of every type ([kan_comp]) is proved by induction on the type, after
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Theorem 4.19 (p. 23), read in the completeness model of NbePer.v at
    judgment level (NbeSemJudg.v). The predicate (NbeKan.v) relates two
    compositions at the target, and a composition to its tube's end
    where its cofibration holds: the theorem's (2) and (3), and the
    first conclusion of its (1), read in the completeness model, from
    any [r] to any [r'] where the theorem's go from [i0] to [i1]. It
    also relates a composition along a trivial direction to its base,
    which the theorem does not state, and it does not state the second
    conclusion of (1), the composition forced equal to its reduct.

    System: CartesianPiSigma. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Stability.
From Loquat.CartesianPiSigma Require Model.
From Loquat.CartesianPiSigma Require Export NbeKanLinePi.
From Loquat.CartesianPiSigma Require Import NbeSemForm ContextLaws.
Import ListNotations.

(** * Validity under substitutions of dimensions *)

(** A valid pair is valid after any substitution of dimensions. *)
Lemma ckv_dsubst A : forall zeta phi Gamma A', ckv phi Gamma A A' ->
  ckv (map (csubst zeta) phi) (map (ty_dsubst zeta) Gamma) (ty_dsubst zeta A) (ty_dsubst zeta A').
Proof.
  assert (Hd : forall zeta phi Gamma A A',
    (forall z, csem_ty_eq (map (csubst z) phi) (dctx z Gamma) (ty_dsubst z A) (ty_dsubst z A')) ->
    forall z, csem_ty_eq (map (csubst z) (map (csubst zeta) phi)) (dctx z (dctx zeta Gamma))
      (ty_dsubst z (ty_dsubst zeta A)) (ty_dsubst z (ty_dsubst zeta A'))).
  { intros zeta phi Gamma A0 A0' H z.
    rewrite dctx_comp, !ty_dsubst_comp, map_map, (map_ext _ _ (csubst_comp z zeta)); apply H. }
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1]; intros zeta phi Gamma A' (H & K);
    (split; [exact (Hd _ _ _ _ _ H) |]); destruct A'; simpl in K |- *; try contradiction; try exact I.
  1, 2: split; [apply IHA, K | apply (IHB _ _ (A :: Gamma)), K].
  rewrite Stability.cshift_ctx_dsubst, dshift_ctx_dsubst; apply IHA, K.
Qed.

(** A valid pair is a pair of equal types. *)
Lemma ckv_eq phi Gamma A A' : ckv phi Gamma A A' -> csem_ty_eq phi Gamma A A'.
Proof.
  intros HK.
  assert (H : forall z, csem_ty_eq (map (csubst z) phi) (dctx z Gamma) (ty_dsubst z A) (ty_dsubst z A'))
    by (destruct A; exact (proj1 HK)).
  specialize (H dvar); rewrite dctx_id, !ty_dsubst_id, map_csubst_id in H; exact H.
Qed.

(** * The predicate at every valid line *)

Theorem ckan_line_ckv A : forall phi Gamma A', ckv phi Gamma A A' -> ckan_line phi Gamma A A'.
Proof.
  induction A as [A IH] using Model.ty_size_ind; intros phi Gamma A' HA.
  destruct A as [| A B | A B | A a0 a1]; [apply ckan_line_bool | | |];
    destruct A'; destruct HA as (_ & K); simpl in K; try contradiction.
  1, 2: destruct K as (KA & KB); pose proof (ckv_eq _ _ _ _ KA) as EA; pose proof (ckv_eq _ _ _ _ KB) as EB;
    pose proof (csem_ty_wf_l _ _ _ _ EB) as HB;
    pose proof (csem_ty_wf_r _ _ _ _ (csem_ty_ctx_conv _ _ _ _ _ _ EA EB)) as HB'.
  - apply ckan_line_pi; [| apply IH; [simpl; lia | exact KB] | exact HB | exact HB'].
    apply IH; [simpl; rewrite Model.ty_size_dsubst; lia | apply ckv_dsubst, KA].
  - apply ckan_line_sigma; [apply IH; [simpl; lia | exact KA] | | apply IH; [simpl; lia | exact KB]
      | exact HB | exact HB'].
    apply IH; [simpl; rewrite Model.ty_size_dsubst; lia | apply ckv_dsubst, KA].
  - apply ckan_line_path, IH; [simpl; rewrite Model.ty_size_dsubst; lia | apply ckv_dsubst, K].
Qed.
