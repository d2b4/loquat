(** The congruence of [s1ind] in C3's completeness model
    ([csem_s1ind]): related motives, valid and Kan at every substitution
    of dimensions, related branches and scrutinees give related
    [s1ind]s, given the boundary of the left branch at [loop]. It is
    NbeS1indVarRule.v's [s1var_rule] at the substitution [s1bsub]
    sending the variable to the scrutinee and the branches to the path
    abstraction of the branch at [loop] and the branch at [base], under
    which [s1var] is the [s1ind] whose branch at [loop] is a redex,
    related to that of the branch by NbeS1indBeta.v. The path
    abstractions are related at the path type of [s1var]'s context by
    NbeSemPathLam.v, their endpoints the branch at [base] by the
    boundary, at the motive at [loop] at an endpoint, which is the
    motive at [base].

    Source: Written here, after C3's NbeSemIf.v, whose [csem_if] it
    restates for [s1ind]; the rule [E_s1ind] of C3's Typing.v, after
    Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indVarRule, CartesianCircle.NbeS1indBeta,
    CartesianCircle.NbeSemPathLam, CartesianCircle.NbeSemS1,
    CartesianCircle.NbeSemPi, CartesianCircle.NbeValidSubst,
    CartesianCircle.NbeSemEquiv, CartesianCircle.SubstLaws,
    CartesianInterval.Entailment.

    License: MIT. *)

From Loquat.CartesianInterval Require Entailment.
From Loquat.CartesianCircle Require Export NbeS1indVarRule NbeS1indBeta.
From Loquat.CartesianCircle Require Import NbeSemPathLam NbeSemS1 NbeSemPi NbeValidSubst NbeSemEquiv
  SubstLaws.

(** * The substitution *)

(** The variable to the scrutinee, the branch at [loop] to its path
    abstraction, the branch at [base] to itself, the rest to [τ]. *)
Definition s1bsub (tau : nat -> tm) (b l x : tm) : nat -> tm :=
  scons (tm_subst tau x) (scons (plam (tm_subst (dlift tau) l)) (scons (tm_subst tau b) tau)).

(** Under it, [s1var] is the [s1ind] whose branch at [loop] is a
    redex, at the motive's instance at the scrutinee. *)
Lemma s1bsub_var tau b l x C : tm_subst (s1bsub tau b l x) (s1var C) =
  s1ind (ty_subst (up tau) C) (tm_subst tau b) (papp (tm_dshift (plam (tm_subst (dlift tau) l))) (dvar 0))
    (tm_subst tau x).
Proof.
  unfold s1var; cbn [tm_subst]; f_equal.
  rewrite ty_subst_ren; apply ty_subst_ext; intros [| k]; reflexivity.
Qed.

Lemma s1bsub_ty tau b l x C :
  ty_subst (scons (s1bsub tau b l x 0) (s1bsub tau b l x)) (ty_ren (up_ren (fun k => 3 + k)) C) =
  ty_subst tau (ty_subst1 x C).
Proof.
  rewrite ty_subst_subst1, ty_subst1_up, ty_subst_ren; apply ty_subst_ext; intros [| k]; reflexivity.
Qed.

(** The path type of [s1var]'s context is that of the branch's path
    abstraction. *)
Lemma s1bsub_path_ty tau b C :
  ty_subst (scons (tm_subst tau b) tau) (TPath (s1vline C) (var 0) (var 0)) =
  ty_subst tau (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b).
Proof.
  cbn [ty_subst tm_subst]; f_equal.
  rewrite s1vline_subst; unfold ty_subst1; rewrite !ty_subst_comp; apply ty_subst_ext; intros [| k]; reflexivity.
Qed.

(** * The congruence *)

(** The branch at [loop] at an endpoint is the branch at [base], at the
    motive at [loop] there. *)
Lemma s1b_end phi Gamma C b l e : csem_wf_ty phi (TS1 :: Gamma) C -> e = d0 \/ e = d1 ->
  csem_tm_eq phi Gamma (tm_dsubst1 e l) b (ty_subst1 tbase C) ->
  csem_tm_eq phi Gamma (tm_dsubst1 e l) b (ty_dsubst1 e (ty_subst1 (tloop (dvar 0)) (ty_dshift C))).
Proof.
  intros HC He H; apply (csem_tm_conv _ _ _ _ _ _ H).
  unfold ty_dsubst1 at 1; rewrite ty_dsubst_subst1; fold (ty_dsubst1 e (ty_dshift C)).
  rewrite ty_dsubst1_shift; cbn [tm_dsubst1 tm_dsubst dsubst dscons].
  apply (csem_ty_subst1_eq _ _ _ _ _ _ _ HC), csem_tm_sym, csem_loop_end; [exact (proj1 (proj1 H)) |].
  destruct He as [-> | ->]; [apply Entailment.E_or_l, Entailment.E_refl | apply Entailment.E_or_r, Entailment.E_refl].
Qed.

(** [E_s1ind]. *)
Theorem csem_s1ind phi Gamma C C' b b' l l' x x' :
  csv phi (TS1 :: Gamma) C C' -> ckanv phi (TS1 :: Gamma) C C' ->
  csem_tm_eq phi Gamma b b' (ty_subst1 tbase C) ->
  csem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) l l' (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  csem_tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) ->
  csem_tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) ->
  csem_tm_eq phi Gamma x x' TS1 ->
  csem_tm_eq phi Gamma (s1ind C b l x) (s1ind C' b' l' x') (ty_subst1 x C).
Proof.
  intros HK KK Hb Hl Hl0 Hl1 Hx.
  pose proof (csem_ty_wf_l _ _ _ _ (csv_id _ _ _ _ HK)) as HC.
  assert (Hp : csem_tm_eq phi Gamma (plam l) (plam l') (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b)).
  { apply csem_plam_cong; [| exact Hl].
    apply csem_plam; [exact (csem_tm_trans _ _ _ _ _ _ Hl (csem_tm_sym _ _ _ _ _ Hl)) | |];
      (apply s1b_end; [exact HC | | assumption]); [left | right]; reflexivity. }
  split; [exact (csem_wf_subst1 _ _ _ _ _ HC (csem_tm_trans _ _ _ _ _ _ Hx (csem_tm_sym _ _ _ _ _ Hx))) |].
  intros delta tau rho tau' rho' Hs G G' E.
  assert (Es : csub_per (s1vctx C Gamma) delta (s1bsub tau b l x) rho (s1bsub tau' b' l' x') rho').
  { split; [split; [split; [exact E | exact (proj2 Hb _ _ _ _ _ Hs G G' E)] |] |].
    - change (cper (ty_subst (scons (tm_subst tau b) tau) (TPath (s1vline C) (var 0) (var 0))) rho delta
        (ceval (tm_subst tau (plam l)) rho delta) (ceval (tm_subst tau' (plam l')) rho' delta)).
      rewrite s1bsub_path_ty; exact (proj2 Hp _ _ _ _ _ Hs G G' E).
    - exact (proj2 Hx _ _ _ _ _ Hs G G' E). }
  pose proof (s1var_rule _ _ _ _ HK KK _ _ _ _ _ Hs G G' Es) as P.
  rewrite s1bsub_ty, !s1bsub_var in P; cbn [tm_subst].
  apply cper_l_s1ind_beta; [exact G | exact G |]; apply cper_r_s1ind_beta; [exact G | exact G' | exact P].
Qed.
