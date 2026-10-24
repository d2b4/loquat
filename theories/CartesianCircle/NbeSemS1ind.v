(** The semantic rules of [s1ind] in C3's completeness model
    (NbeSemJudg.v states the judgments): the computation rule at
    [base]. At [base] the scrutinee reads [base] at a fuel uniform in
    the stage, so [s1ind] reads its branch at [base] and is cofinal
    with it ([ccof_s1ind_base]).

    Source: Written here, after C3's NbeSemIf.v, whose computation
    rules of [if] it restates for [s1ind] at [base], with the rule
    [E_s1ind_base] of C3's Typing.v, after Sterling and Angiuli, arXiv
    2101.11479v2, Fig. 11 (p. 21), where [ind_S1] at [base] is its
    branch there.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeNeS1ind, CartesianCircle.NbeSemJudg, Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianCircle Require Export NbeNeS1ind NbeSemJudg.

(** * The computation rule at [base] *)

(** At [base] the fuel is uniform in the stage, so [s1ind] is cofinal
    with its branch at [base]. *)
Lemma ccof_s1ind_base C b l rho delta : cereg rho ->
  ccof (ceval (s1ind C b l tbase) rho delta) (ceval b rho delta).
Proof.
  intros G; destruct (creg_eval b _ delta G) as (_ & R).
  assert (E : forall n sigma, ceval (s1ind C b l tbase) rho delta (S (S n)) sigma
                = eval (S n) b (cat rho (S (S n))) delta (dcomp dvar sigma))
    by (intros n sigma; reflexivity).
  split; intros m; exists (S (S m)); intros sigma.
  - eapply rle_trans; [apply (cmono_eval _ _ _ (cenv_mono_reg _ G) m (S (S m))); lia |].
    rewrite E; eapply rle_trans; [apply (eval_le (S m) (S (S m))); [lia | apply env_le_refl] |].
    apply (proj1 (rrel_req _ _ (R (S (S m)) _ _ (dcomp_id_l sigma)))).
  - rewrite E; eapply rle_trans; [apply (proj2 (rrel_req _ _ (R m _ _ (dcomp_id_l sigma)))) |].
    apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** [E_s1ind_base]: [s1ind] at [base] is its branch at [base]. *)
Theorem csem_s1ind_base phi Gamma C b l :
  csem_has_ty phi Gamma (s1ind C b l tbase) (ty_subst1 tbase C) ->
  csem_tm_eq phi Gamma (s1ind C b l tbase) b (ty_subst1 tbase C).
Proof.
  intros (HA & H); split; [exact HA |]; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (H _ _ _ _ _ Hs G G' E) as H1; revert H1; cbn [tm_subst]; intros H1.
  refine (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') _ H1).
  apply ccof_s1ind_base, G'.
Qed.
