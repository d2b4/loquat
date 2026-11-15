(** The rules of cofibrations in the semantic judgments of C5's gluing
    family (GluingSemantic.v): [abort], which no glued substitution reaches,
    since its stage satisfies hypotheses that entail no [0 = 1], and the
    split on a disjunction, whose instance at a stage equals the branch
    whose cofibration the stage decides, and whose value is related to that
    branch's. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingCof.v
    (CartesianUniverses), whose header gives the sources. Departure: a
    stage's satisfaction of C1a-Conj's cofibrations (NbeSat.v)
    ([csat_absurd], [csat_split_stage]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingSemantic.
From Loquat.CartesianTarget Require Import GluingGlueAt Presupposition.
Import ListNotations.

Lemma gsem_tm_cof a phi Gamma t A : wf_ctx phi Gamma -> gsem_tm phi Gamma t A -> gsem_tm (a :: phi) Gamma t A.
Proof.
  intros HG I Delta tau rho delta (Hs & _ & H).
  exact (I _ _ _ _ (Logic.conj (fun c Hc => Hs c (or_intror Hc)) (Logic.conj HG H))).
Qed.

Lemma gsem_T_abort phi Gamma A : entails phi cbot -> gsem_tm phi Gamma abort A.
Proof. intros H Delta tau rho delta (Hs & _); destruct (csat_absurd _ _ Hs H). Qed.

(** The branch decided at a stage. *)
Lemma gsem_split_branch phi Gamma A a t b u s w :
  has_ty phi Gamma (tsplit a t b u) A -> gsem_ty phi Gamma A -> gsem_tm (w :: phi) Gamma s A ->
  tm_eq (w :: phi) Gamma (tsplit a t b u) s A ->
  forall Delta tau rho delta, genv phi Gamma Delta tau rho delta -> decide [] (csubst delta w) = true ->
  exists l T, gl l A rho delta Delta T (tm_subst tau (tm_dsubst delta (tsplit a t b u))) (ceval (tsplit a t b u) rho delta).
Proof.
  intros Hsp IA Gs Esp Delta tau rho delta Hg Hd; pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (genv_cof _ _ _ _ _ _ _ Hg Hd) as Hg'.
  destruct (gsem_tm_inst _ _ _ _ (gsem_ty_cof w _ _ _ (has_ty_wf_ctx _ _ _ _ Hsp) IA) Gs _ _ _ _ Hg') as (l & G).
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Hsp)) Hg) as (k & C).
  pose proof (cper_sym _ _ _ _ _ Gr (genv_tm_eq_cper _ _ _ _ _ _ _ _ _ Esp Hg')) as P.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C P G) as G1.
  pose proof (genv_tm_eq _ _ _ _ _ _ Hg' _ _ _ Esp) as Ei.
  exists (max l k), (ty_subst tau (ty_dsubst delta A)).
  exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gr G1 (tm_eq_ty_refl _ _ _ _ Ei) (E_sym _ _ _ _ _ Ei)).
Qed.

Theorem gsem_T_split phi Gamma A a t b u :
  has_ty phi Gamma (tsplit a t b u) A -> entails phi (cor a b) -> gsem_ty phi Gamma A ->
  gsem_tm (a :: phi) Gamma t A -> gsem_tm (b :: phi) Gamma u A ->
  gsem_tm phi Gamma (tsplit a t b u) A.
Proof.
  intros Hsp Hab IA Gt Gu Delta tau rho delta Hg; pose proof Hg as (Hs & _).
  destruct (decide [] (csubst delta a)) eqn:Ea.
  - exact (gsem_split_branch _ _ _ _ _ _ _ _ _ Hsp IA Gt
      (E_split_l _ _ _ _ _ _ _ (has_ty_cof_weaken _ a _ _ _ Hsp) (entails_head _ _)) _ _ _ _ Hg Ea).
  - assert (Eb : decide [] (csubst delta b) = true).
    { destruct (csat_split_stage _ _ _ _ Hs Hab) as [[E _] | [_ Hc]]; [congruence |].
      exact (CartesianInterval_Conj.Decision.decide_complete _ _
        (sat_entails_nil _ _ (Hc b (or_introl eq_refl)))). }
    exact (gsem_split_branch _ _ _ _ _ _ _ _ _ Hsp IA Gu
      (E_split_r _ _ _ _ _ _ _ (has_ty_cof_weaken _ b _ _ _ Hsp) (entails_head _ _)) _ _ _ _ Hg Eb).
Qed.

(** * Examples *)

(** A split over booleans on a cofibration and its negation's face. *)
Example gsem_split_bool phi Gamma a b : wf_ctx phi Gamma -> entails phi (cor a b) ->
  tm_eq (b :: a :: phi) Gamma ttrue ttrue TBool ->
  gsem_tm phi Gamma (tsplit a ttrue b ttrue) TBool.
Proof.
  intros HG Hab E; pose proof (W_bool _ _ HG) as WB.
  apply gsem_T_split; [| exact Hab | apply gsem_W_bool | apply gsem_T_true | apply gsem_T_true].
  apply T_split; [exact Hab | exact WB | | | exact E].
  - apply T_true, wf_ctx_cof_weaken, HG.
  - apply T_true, wf_ctx_cof_weaken, HG.
Qed.
