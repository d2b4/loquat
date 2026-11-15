(** Reflexivity and the singleton's pair at a variable in C5's
    completeness model: [trefl] at a term typed at every substitution
    of dimensions is typed at the identity type from the term to itself
    ([csem_trefl]), so the pair of the variable and its reflexivity,
    the element at which [idJ] takes its base case, is typed at the
    singleton over the variable ([csem_pair_refl_var]); and the
    singleton over the variable is a type between equal types
    ([csem_sing_var_eq]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemId.v ([csem_idpair])
    and NbeSemPathLam.v ([csem_plam]) for reflexivity, and
    NbeSemGuardSigma.v ([csem_singleton_fam], [csem_wf_singleton]) for
    the singleton. C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import Typing NbeSemGuardSigma NbeSemPathLam NbeSemId NbeSemSigma
  NbeSemEquiv.

(** * Reflexivity and the singleton's pair at a variable *)

(** Reflexivity at a term typed at every substitution of dimensions. *)
Lemma csem_trefl phi Gamma A a :
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a) (ty_dsubst zeta A)) ->
  csem_has_ty phi Gamma (trefl a) (TId A a a).
Proof.
  intros H; pose proof (H dvar) as H0.
  rewrite (map_ext _ (fun z => z) csubst_id), map_id, (map_ext _ (fun z => z) ty_dsubst_id), map_id, tm_dsubst_id,
    ty_dsubst_id in H0.
  assert (Hp : csem_has_ty phi Gamma (plam (tm_dshift a)) (TPath (ty_dshift A) a a))
    by (apply csem_plam; [exact (H dshift) | rewrite tm_dsubst1_shift, ty_dsubst1_shift; exact H0 ..]).
  pose proof (csem_ty_wf_l _ _ _ _ (proj1 H0)) as HA.
  unfold trefl; apply csem_idpair; [exact (csem_wf_id _ _ _ _ _ HA H0 H0)
    | split; apply CartesianInterval_Conj.Entailment.E_refl | exact Hp | exact (csem_tm_le _ _ _ _ _ _ (cof_le_tl _ _) Hp)].
Qed.

(** The pair of the variable and its reflexivity, the element of the
    singleton type at which [idJ] takes its base case. *)
Lemma csem_pair_refl_var phi Gamma A :
  (forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A)) ->
  csem_has_ty phi (A :: Gamma) (pair (var 0) (trefl (var 0))) (singleton (ty_ren S A) (var 0)).
Proof.
  intros HA.
  assert (Hv : forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta (A :: Gamma)) (tm_dsubst zeta (var 0))
                 (ty_dsubst zeta (ty_ren S A))).
  { intros zeta; cbn [dctx map tm_dsubst]; rewrite ty_dsubst_ren.
    apply csem_var; [exact (csem_ctx_cons _ _ _ (proj1 (HA zeta)) (HA zeta)) | apply in_here]. }
  pose proof (csem_trefl _ _ _ _ Hv) as Hr.
  pose proof (Hv dvar) as H0.
  rewrite (map_ext _ (fun z => z) csubst_id), map_id, (map_ext _ (fun z => z) ty_dsubst_id), map_id, ty_dsubst_id
    in H0; cbn [tm_dsubst] in H0.
  pose proof (csem_ty_wf_l _ _ _ _ (proj1 H0)) as HA1.
  unfold singleton; apply csem_pair; [exact HA1 | exact (csem_singleton_fam _ _ _ _ HA1 H0) | exact H0 |].
  unfold ty_subst1; cbn [ty_subst tm_subst tm_ren scons].
  fold (ty_subst1 (var 0) (ty_ren S (ty_ren S A))); rewrite ty_subst1_shift; exact Hr.
Qed.

(** The singleton over the variable, between equal types. *)
Lemma csem_sing_var_eq phi Gamma A A' : csem_ty_eq phi Gamma A A' ->
  csem_ty_eq phi (A :: Gamma) (singleton (ty_ren S A) (var 0)) (singleton (ty_ren S A') (var 0)).
Proof.
  intros HAA; pose proof (csem_ty_wf_l _ _ _ _ HAA) as HA.
  pose proof (csem_ty_wk _ _ _ _ _ HA HAA) as H1. pose proof (csem_ty_wf_l _ _ _ _ H1) as H1l.
  pose proof (csem_ty_wk _ _ _ _ _ H1l H1) as H2.
  assert (G2 : csem_ctx phi (ty_ren S A :: A :: Gamma)) by exact (csem_ctx_cons _ _ _ (proj1 H1l) H1l).
  unfold singleton; apply csem_ty_sigma; [exact H1 |]; cbn [tm_ren].
  apply csem_ty_id; [exact H2 | apply csem_var; [exact G2 | apply in_here]
                    | apply csem_var; [exact G2 | constructor; apply in_here]].
Qed.

(** * Examples *)

(** Reflexivity at [true], in the empty context. *)
Example csem_trefl_true : csem_has_ty nil nil (trefl ttrue) (TId TBool ttrue ttrue).
Proof. apply csem_trefl; intros zeta; apply csem_true; exact I. Qed.
