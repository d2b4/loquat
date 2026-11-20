(** The evaluator's invariant on written terms at every fuel, for
    C5's consistency (part (w2) of docs/plans/c5-cons.md): the steps of
    [eval], [readback] and [readback_code] from [ws_at n]
    (ConsistencyWrStmt.v), so [ws_at n] at every [n] ([ws_at_all]); the
    environment of a context is written ([ewr_env]), so every term that
    [norm] writes has the shape [wr] of ConsistencyWritten.v
    ([wr_norm]).

    Source: Written here, following C5's Evaluation.v, whose mutual
    block it follows clause by clause.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import Evaluation ConsistencyWritten ConsistencyWrReadings ConsistencyWrStuck ConsistencyWrStmt ConsistencyWrCom.

(** * The steps of eval and readback *)
Section Step.
Variable n : nat.
Hypothesis IH : ws_at n.

Lemma ws_eval_S : ws_eval (S n).
Proof.
  pose proof IH as IH'; wr_ih IH'.
  assert (He : forall t rho delta, ewr rho -> forall s, rwr (eval n t rho delta s)) by exact Hev.
  intros t rho delta hr s; cbn [eval].
  destruct t; try (exact (hr _ _)); try (exact (He _ _ _ hr _));
    try match goal with |- rwr (match ?A with _ => _ end _) => destruct A end;
    repeat match goal with |- rwr ((if ?b then _ else _) _) => destruct b
                         | |- rwr (if ?b then _ else _) => destruct b end;
    try (exact (He _ _ _ hr _)); try (exact (He _ _ _ (ewr_venv _ _ (ewr_venv _ _ hr)) _));
    try (exact (vwr_code _ _ _ hr _)).
  all: first [ exact (vwr_true s) | exact (vwr_false s) | exact (vwr_star s) | exact (vwr_dummy s)
              | exact (vwr_base s) | exact (vwr_zero s) | apply rwr_loop | apply rwr_lift | apply rwr_succ
              | apply Hif | apply Hap | apply Hfs | apply Hsn | apply Hpa | apply rwr_stuck | apply rwr_stuck_nat
              | apply rwr_stuck_empty | apply Hcel | apply Hcs | apply Hci | apply Hua | apply Hs1 | apply Hnr
              | apply Hsr | apply Her | apply Hj | split | idtac ];
    repeat first [ assumption | apply ewr_venv | apply vwr_shift | apply Hev | apply Hfs | intros ? ].

Qed.

Lemma ws_readback_S : ws_readback (S n).
Proof.
  pose proof IH as IH'; wr_ih IH'.
  intros A rho delta v t hr hv; cbn [readback]; pose proof (hv dvar) as hv0.
  destruct A; try (intros E; exact (wrs_wr _ (rnfo_wrs _ _ hv0 E)));
    try match goal with |- context [eval n ?c rho delta dvar] => pose proof (Hev c rho delta hr dvar) as hc end;
    repeat match goal with |- (match ?x with _ => _ end) = Some _ -> _ => destruct x eqn:?
                         | |- (if ?b then _ else _) = Some _ -> _ => destruct b eqn:? end;
    try discriminate;
    try (intros E; exact (wrs_wr _ (rnfo_wrs _ _ hv0 E)));
    try (apply Hrb; assumption); try (apply Hrc; assumption);
    try (intros [=<-]; first [ apply wr_other; [intros [] | intros ? [=]] | exact (wrs_wr _ hv0)
                             | exact (proj1 hv0) | exact (wr_pushlift _ (wrs_wr _ hv0)) ]).
Qed.

Lemma ws_readback_code_S : ws_readback_code (S n).
Proof.
  pose proof IH as IH'; wr_ih IH'.
  intros l A rho delta t hr; cbn [readback_code].
  destruct A;
    repeat match goal with |- (match ?x with _ => _ end) = Some _ -> _ => destruct x eqn:?
                         | |- (if ?b then _ else _) = Some _ -> _ => destruct b eqn:? end;
    try discriminate; try (apply Hrc; assumption);
    try (intros [=<-]; apply wr_other; [intros [] | intros ? [=]]).
  apply Hrb; [exact hr | exact (Hev _ _ _ hr)].
Qed.
End Step.

(** * At every fuel *)

Theorem ws_at_all n : ws_at n.
Proof.
  induction n as [| n IH]; [exact ws_at_0 |].
  repeat split.
  all: first [ exact (ws_eval_S n IH) | exact (ws_readback_S n IH) | exact (ws_readback_code_S n IH)
             | exact (ws_com_el_S n IH) | exact (ws_com_sum_S n IH) | exact (ws_com_id_S n IH)
             | exact (ws_natrec_S n IH) | exact (ws_emptyrec_S n IH) | exact (ws_sumrec_S n IH)
             | exact (ws_idJ_S n IH) | exact (ws_unglue_at_S n IH) | exact (ws_app_S n IH)
             | exact (ws_papp_S n IH) | exact (ws_if_S n IH) | exact (ws_s1ind_S n IH)
             | exact (ws_reflect_S n IH) | exact (ws_fst_S n IH) | exact (ws_snd_S n IH)
             | exact (ws_unglue_S n IH) ].
Qed.


(** * The output of normalization *)

Lemma ewr_env n Gamma xi : ewr (env n Gamma xi).
Proof.
  revert xi; induction Gamma as [| A Gamma IHG]; intros xi; cbn [env]; [intros k s; constructor |].
  apply ewr_econs; [| apply IHG]; intros s; unfold vreflect.
  pose proof (ws_at_all n) as H; wr_ih H.
  apply Hrf; [apply ewr_venv, IHG | constructor | exact I].
Qed.

(** Every term that normalization writes has the shape [wr]. *)
Theorem wr_norm n Gamma A t u : norm n Gamma A t = Some u -> wr u.
Proof.
  unfold norm; pose proof (ws_at_all n) as H; wr_ih H; intros E.
  exact (Hrb _ _ _ _ _ (ewr_env _ _ _) (Hev _ _ _ (ewr_env _ _ _)) E).
Qed.
