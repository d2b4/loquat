(** The rules of C1b's cofibrations in the semantic judgments of its
    gluing relation (GluingSemantic.v): [abort] under absurd
    hypotheses, which no glued substitution satisfies, and a split by a
    disjunction. Evaluation reads a split at each stage by its first
    cofibration (Evaluation.v); at a glued substitution, whose stage
    satisfies one side, the split equals that side's branch, which is
    glued to its value, and the split's value reads alike at every
    later stage, by the equation of the branches where both sides hold
    in NbE's model.

    Source: Written here, toward Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §7.5
    (Theorem 7.4, the fundamental theorem, p. 36, whose proof the paper
    leaves to its Agda development), with the case analysis of
    NbeSemCof.v. The paper has no cofibrations.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.GluingSemantic, CartesianPaths.Gluing,
    CartesianPaths.NbeFundamental, CartesianPaths.KanSystems, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Import Gluing GluingSemantic NbeFundamental KanSystems.
Import ListNotations.

Lemma glued_T_abort phi Gamma A : entails phi cbot -> glued_has_ty phi Gamma abort A.
Proof. intros H Delta tau rho delta (Hs & _); destruct (sat_absurd _ _ Hs H). Qed.

Lemma glued_T_split phi Gamma A a t b u :
  entails phi (cor a b) -> wf_ty phi Gamma A ->
  has_ty (a :: phi) Gamma t A -> has_ty (b :: phi) Gamma u A ->
  tm_eq (b :: a :: phi) Gamma t u A ->
  glued_has_ty (a :: phi) Gamma t A -> glued_has_ty (b :: phi) Gamma u A ->
  glued_has_ty phi Gamma (tsplit a t b u) A.
Proof.
  intros Hab HA Ht Hu Htu Gt Gu Delta tau rho delta Hg.
  pose proof (T_split _ _ _ _ _ _ _ Hab HA Ht Hu Htu) as Hsp.
  destruct Hg as (Hs & HD & Hn & H).
  assert (Hsp' : forall c, has_ty (c :: phi) Gamma (tsplit a t b u) A)
    by (intros c; apply (has_ty_incl _ _ _ _ _ Hsp), incl_tl, incl_refl).
  destruct (split_stage _ _ _ _ Hs Hab) as [[_ Ha] | [_ Hb]].
  - (* [a] holds at the stage: the first branch. *)
    assert (Hg : glue_env (a :: phi) Gamma Delta tau rho delta)
      by (split; [exact Ha | split; [exact HD | split; [apply nbe_env_cof, Hn | exact H]]]).
    pose proof (glue_env_tm_eq _ _ _ _ _ _ Hg _ _ _
      (E_split_l _ _ _ _ _ _ _ (Hsp' a) ltac:(apply E_hyp; now left))) as E.
    eapply glue_req.
    + apply (glue_tm_eq _ _ _ _ _ _ (Gt _ _ _ _ Hg) (E_sym _ _ _ _ _ E)).
      exact (glue_env_has_ty _ _ _ _ _ _ Hg _ _ (Hsp' a)).
    + intros sigma; apply req_sym.
      exact (eval_split_l (a :: phi) _ _ _ _ _ _ _ (Fundamental.sat_comp _ _ _ Ha)
        ltac:(apply E_hyp; now left)).
  - (* Otherwise [b] holds there: the second branch, which the first
       equals at the later stages where [a] holds. *)
    assert (Hg : glue_env (b :: phi) Gamma Delta tau rho delta)
      by (split; [exact Hb | split; [exact HD | split; [apply nbe_env_cof, Hn | exact H]]]).
    pose proof (glue_env_tm_eq _ _ _ _ _ _ Hg _ _ _
      (E_split_r _ _ _ _ _ _ _ (Hsp' b) ltac:(apply E_hyp; now left))) as E.
    pose proof (proj2 (proj2 ((proj2 (proj2 (proj2 (proj2 nbe_fundamental)))) _ _ _ _ _ Htu
      _ _ (nbe_env_cof _ _ _ _ _ (nbe_env_cof _ _ _ _ _ Hn))))) as Hv.
    eapply glue_req.
    + apply (glue_tm_eq _ _ _ _ _ _ (Gu _ _ _ _ Hg) (E_sym _ _ _ _ _ E)).
      exact (glue_env_has_ty _ _ _ _ _ _ Hg _ _ (Hsp' b)).
    + intros sigma; apply req_sym.
      apply (eval_split_r (b :: phi));
        [exact (Fundamental.sat_comp _ _ _ Hb) | apply E_hyp; now left |].
      intros Hs'; apply Hv; intros c Hc; apply Hs'; simpl in Hc |- *; tauto.
Qed.
