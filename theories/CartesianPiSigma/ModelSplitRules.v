(** The soundness in the model of [ModelValid.v] of C1c's rules for
    systems and for the false cofibration: the congruence of a split,
    its reduction to either branch, its η-rule, and the rules that hold
    under the false cofibration.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4: the rules for systems, which the
    proof of Theorem 4.3 (p. 29) derives from their local analogues in
    Lemma 4.14 (p. 21), and Lemma 4.15 (p. 21), whose cover of no faces
    gives the rules under the false cofibration; with C1c's rules of
    [Typing.v]. C1c's split has two branches where the paper's systems
    have any number. Departure: a cofibration under a valuation
    into the points 0 and 1 holds or fails, so each rule is checked by
    cases on it, where Huber restricts along the faces of the cover.

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export ModelKanRules.
Import ListNotations.

(** * Systems and the false cofibration *)

Lemma tm_cl_split rho s a t b u :
  tm_cl rho s (tsplit a t b u)
  = tsplit (csubst (dval rho) a) (tm_cl rho s t) (csubst (dval rho) b) (tm_cl rho s u).
Proof. reflexivity. Qed.

Lemma sem_split phi Gamma A a a' t t' b b' u u' :
  (forall rho, scof phi rho -> sat (dval rho) a \/ sat (dval rho) b) ->
  (forall rho, scof phi rho ->
     (sat dvar (csubst (dval rho) a) <-> sat dvar (csubst (dval rho) a'))) ->
  (forall rho, scof phi rho ->
     (sat dvar (csubst (dval rho) b) <-> sat dvar (csubst (dval rho) b'))) ->
  vtm (a :: phi) Gamma t t' A -> vtm (b :: phi) Gamma u u' A ->
  vtm phi Gamma (tsplit a t b u) (tsplit a' t' b' u') A.
Proof.
  intros Hab Ha Hb Ht Hu rho s s' Hs He; rewrite !tm_cl_split.
  destruct (sat_dec dvar (csubst (dval rho) a)) as [X | X].
  - eapply sty_expand_l; [apply whs1, WH_split_l, X |].
    eapply sty_expand_r; [apply whs1, WH_split_l, (Ha _ Hs), X |].
    apply Ht; [apply scof_cons; [apply sat_dval_closed, X | exact Hs] | exact He].
  - assert (Y : sat dvar (csubst (dval rho) b)).
    { apply sat_dval_closed; destruct (Hab _ Hs) as [Z | Z]; [| exact Z].
      contradiction X; apply sat_dval_closed, Z. }
    eapply sty_expand_l; [apply whs1, WH_split_r; [exact X | exact Y] |].
    eapply sty_expand_r; [apply whs1, WH_split_r; [rewrite <- (Ha _ Hs); exact X
                                                  | apply (Hb _ Hs), Y] |].
    apply Hu; [apply scof_cons; [apply sat_dval_closed, Y | exact Hs] | exact He].
Qed.

Lemma sem_split_l phi Gamma A a t b u :
  vtm phi Gamma (tsplit a t b u) (tsplit a t b u) A -> entails phi a ->
  vtm phi Gamma (tsplit a t b u) t A.
Proof.
  intros H Ha; apply vtm_red_r; [exact H |]; intros rho s Hs.
  rewrite tm_cl_split; apply whs1, WH_split_l, sat_dval_closed, (scof_entails _ _ _ Ha Hs).
Qed.

Lemma sem_split_r phi Gamma A a t b u :
  vctx phi Gamma -> vty phi Gamma A A ->
  vtm (b :: a :: phi) Gamma t u A -> vtm (b :: phi) Gamma u u A ->
  entails phi b -> vtm phi Gamma (tsplit a t b u) u A.
Proof.
  intros HG HA Hag Hu Hb rho s s' Hs He; rewrite tm_cl_split.
  assert (Y := scof_entails _ _ _ Hb Hs); assert (Hs' := scof_cons _ _ _ Y Hs).
  destruct (sat_dec dvar (csubst (dval rho) a)) as [X | X].
  - eapply sty_expand_l; [apply whs1, WH_split_l, X |].
    apply Hag; [apply scof_cons; [exact Y | apply scof_cons; [apply sat_dval_closed, X | exact Hs]]
               | exact He].
  - eapply sty_expand_l; [apply whs1, WH_split_r; [exact X | apply sat_dval_closed, Y] |].
    exact (Hu _ _ _ Hs' He).
Qed.

Lemma sem_split_eta phi Gamma A a t b :
  vtm phi Gamma t t A -> entails phi (cor a b) -> vtm phi Gamma t (tsplit a t b t) A.
Proof.
  intros H Hab rho s s' Hs He; rewrite tm_cl_split.
  assert (Z := scof_entails _ _ _ Hab Hs).
  destruct (sat_dec dvar (csubst (dval rho) a)) as [X | X].
  - eapply sty_expand_r; [apply whs1, WH_split_l, X | exact (H _ _ _ Hs He)].
  - eapply sty_expand_r; [apply whs1, WH_split_r; [exact X |] | exact (H _ _ _ Hs He)].
    apply sat_dval_closed; destruct Z as [Z | Z]; [| exact Z].
    contradiction X; apply sat_dval_closed, Z.
Qed.

(** Under the false cofibration every judgment holds. *)
Lemma vtm_absurd phi Gamma t u A : entails phi cbot -> vtm phi Gamma t u A.
Proof. intros H rho s s' Hs; contradiction (scof_cbot _ _ H Hs). Qed.

Lemma vty_absurd phi Gamma A B : entails phi cbot -> vty phi Gamma A B.
Proof. intros H rho s s' Hs; contradiction (scof_cbot _ _ H Hs). Qed.

(** A type equation holding under each of two covering cofibrations. *)
Lemma vty_split phi Gamma A B a b :
  entails phi (cor a b) -> vty (a :: phi) Gamma A B -> vty (b :: phi) Gamma A B ->
  vty phi Gamma A B.
Proof.
  intros Hab Ha Hb rho s s' Hs He.
  destruct (scof_entails _ _ _ Hab Hs) as [X | X];
    [apply Ha | apply Hb]; try exact He; apply scof_cons; assumption.
Qed.
