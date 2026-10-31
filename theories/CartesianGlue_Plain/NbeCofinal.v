(** The relations of C2-Plain's completeness model (NbePer.v) respect
    the cofinal equivalence of computations (Computations.v): at regular
    environments cofinally equivalent, [cper] relates computations
    cofinally equivalent to related ones, and [cteq] holds alike.

    Source: Written here, following C2's NbeCofinalGlue.v and
    NbeCofinal.v (CartesianGlue) for the fragment, with the clauses that
    relate the open terms of two equivalences, moved as C2's clause of
    their functions; and C2's NbeBoolLaws.v for [cbool_cnf]. Why: a
    computation found by evaluation may need more fuel than one built
    from its parts, as C2's [unglue] where the cofibration holds.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbePerExt, CartesianInterval.Decision,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianGlue_Plain Require Export NbePerExt.
Import ListNotations.

(** * Cofinal equivalence *)

Definition ccof (c d : comp) : Prop := cle c d /\ cle d c.
Definition cenv_cof (rho rho' : cenv) : Prop := cenv_le rho rho' /\ cenv_le rho' rho.

Lemma ccof_refl c : ccof c c.
Proof. split; apply cle_refl. Qed.

Lemma ccof_sym c d : ccof c d -> ccof d c.
Proof. intros []; split; assumption. Qed.

Lemma ccof_trans c d e : ccof c d -> ccof d e -> ccof c e.
Proof. intros [] []; split; eapply cle_trans; eassumption. Qed.

Lemma cenv_cof_sym rho rho' : cenv_cof rho rho' -> cenv_cof rho' rho.
Proof. intros []; split; assumption. Qed.

Lemma cenv_cof_refl rho : cenv_cof rho rho.
Proof. split; apply cenv_le_refl. Qed.

Lemma ccof_shift tau c d : ccof c d -> ccof (comp_shift tau c) (comp_shift tau d).
Proof. intros []; split; apply cle_shift; assumption. Qed.

Lemma ccof_ren xi c d : ccof c d -> ccof (cren xi c) (cren xi d).
Proof. intros []; split; apply cle_ren; assumption. Qed.

Lemma cenv_cof_shift tau rho rho' :
  cenv_cof rho rho' -> cenv_cof (cenv_shift tau rho) (cenv_shift tau rho').
Proof. intros []; split; apply cenv_le_shift; assumption. Qed.

Lemma cenv_cof_ren xi rho rho' :
  cenv_cof rho rho' -> cenv_cof (cenv_ren xi rho) (cenv_ren xi rho').
Proof. intros []; split; apply cenv_le_ren; assumption. Qed.

Lemma cenv_cof_ccons x x' rho rho' : creg x -> creg x' -> cereg rho -> cereg rho' ->
  ccof x x' -> cenv_cof rho rho' -> cenv_cof (ccons x rho) (ccons x' rho').
Proof.
  intros (Mx & _) (Mx' & _) G G' [] []; split; apply cenv_le_ccons; try assumption;
    apply cenv_mono_reg; assumption.
Qed.

Lemma ccof_eval t rho rho' delta : cereg rho -> cereg rho' -> cenv_cof rho rho' ->
  ccof (ceval t rho delta) (ceval t rho' delta).
Proof.
  intros G G' []; split; apply cle_eval; try assumption; apply cenv_mono_reg; assumption.
Qed.

Lemma ccof_unglue a e rho rho' delta c c' : cereg rho -> cereg rho' -> cenv_cof rho rho' ->
  creg c -> creg c' -> ccof c c' -> ccof (cunglue a e rho delta c) (cunglue a e rho' delta c').
Proof.
  intros G G' [] (Mc & _) (Mc' & _) []; split; apply cle_unglue; try assumption;
    apply cenv_mono_reg; assumption.
Qed.

Lemma ccof_apply f rho rho' delta x x' : cereg rho -> cereg rho' -> cenv_cof rho rho' ->
  creg x -> creg x' -> ccof x x' -> ccof (capply f rho delta x) (capply f rho' delta x').
Proof.
  intros G G' E Rx Rx' H; apply ccof_eval; cregs; apply cenv_cof_ccons; assumption.
Qed.

(** * Normal forms at [bool] *)

Lemma cnf_cle c d sigma t : cmono d -> cle c d -> cnf c sigma t -> cnf d sigma t.
Proof.
  intros Hd H (m & Hc). destruct (H m) as (m1 & H1). exists m1; intros m' Hm.
  apply (rnfo_le (c m sigma)); [apply (cle_up d m1 m' (c m) Hd H1 Hm) | apply Hc; lia].
Qed.

Lemma rnfs_le a b : rle a b -> rnfs b -> rnfs a.
Proof.
  intros H [-> | (t & ->)]; destruct a; simpl in H; try contradiction; try discriminate;
    first [left; reflexivity | right; eexists; reflexivity].
Qed.

(** Computations that read the same normal forms behave alike at
    [bool], when both read only normal forms. *)
Lemma cbool_cnf c d : (forall sigma t, cnf c sigma t -> cnf d sigma t) ->
  (forall sigma t, cnf d sigma t -> cnf c sigma t) -> (forall m sigma, rnfs (d m sigma)) ->
  cbool c -> cbool d.
Proof.
  intros H1 H2 B (_ & S); split; [exact B |].
  intros sigma s t Ht H; apply H1, S, H2, H; exact Ht.
Qed.

(** * The relations respect cofinal equivalence *)

Definition cper_cle_at (A : ty) : Prop := forall rho rho' delta c c' d d',
  cereg rho -> cereg rho' -> cenv_cof rho rho' -> ccof c d -> ccof c' d' -> creg d -> creg d' ->
  cper A rho delta c c' -> cper A rho' delta d d'.

Definition cteq_cle_at (A : ty) : Prop := forall A' rho1 rho1' delta1 rho2 rho2' delta2,
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  cenv_cof rho1 rho1' -> cenv_cof rho2 rho2' ->
  cteq A rho1 delta1 A' rho2 delta2 -> cteq A rho1' delta1 A' rho2' delta2.

Lemma cper_cle_iff A rho rho' delta c c' d d' : cper_cle_at A ->
  cereg rho -> cereg rho' -> cenv_cof rho rho' -> ccof c d -> ccof c' d' ->
  creg c -> creg c' -> creg d -> creg d' ->
  cper A rho delta c c' <-> cper A rho' delta d d'.
Proof.
  intros P G G' E Hc Hc' Rc Rc' Rd Rd'; split; apply P; try assumption;
    first [apply cenv_cof_sym | apply ccof_sym]; assumption.
Qed.

Section Glue.

Variables (a : cof) (T : ty) (e : tm) (B : ty).
Hypotheses (PT : cper_cle_at T) (QT : cteq_cle_at T) (PB : cper_cle_at B) (QB : cteq_cle_at B).

Lemma ctper_cle rho rho' delta c c' : cereg rho -> cereg rho' -> cenv_cof rho rho' ->
  creg c -> creg c' -> ctper a T rho delta c c' <-> ctper a T rho' delta c c'.
Proof.
  intros G G' E Rc Rc'; unfold ctper; split; intros H s Hs;
    refine (proj1 (cper_cle_iff _ _ _ _ _ _ _ _ PT _ _ _ _ _ _ _ _ _) (H s Hs));
    cregs; first [apply ccof_refl | apply cenv_cof_shift; first [exact E | apply cenv_cof_sym, E]].
Qed.

Lemma ich_glue_cle a' e' rho1 rho1' delta1 rho2 rho2' delta2 :
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  cenv_cof rho1 rho1' -> cenv_cof rho2 rho2' ->
  ich (cper B rho1 delta1) (ctper a T rho1 delta1) (cung a e rho1 delta1)
    (cung a' e' rho2 delta2) ->
  ich (cper B rho1' delta1) (ctper a T rho1' delta1) (cung a e rho1' delta1)
    (cung a' e' rho2' delta2).
Proof.
  intros G1 G1' G2 G2' E1 E2; apply (ich_along ccof).
  - intros x y x' y' Hx Hy Rx Ry Rx' Ry'; apply cper_cle_iff; assumption.
  - intros c c' Rc Rc'; apply ctper_cle; assumption.
  - intros c Rc; unfold cung; split; [apply ccof_unglue; [..| apply ccof_refl]; assumption |].
    split; cregs.
  - intros c Rc; unfold cung; split; [apply ccof_unglue; [..| apply ccof_refl]; assumption |].
    split; cregs.
Qed.

Lemma gteq_cle a' T' e' B' rho1 rho1' delta1 rho2 rho2' delta2 :
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  cenv_cof rho1 rho1' -> cenv_cof rho2 rho2' ->
  gteq a T e B rho1 delta1 a' T' e' B' rho2 delta2 ->
  gteq a T e B rho1' delta1 a' T' e' B' rho2' delta2.
Proof.
  intros G1 G1' G2 G2' E1 E2 (Q & D & B0 & Bs & Ts & Tss & BTx & F & Gi & I & Is).
  assert (Sx : forall xi sigma, cereg (cenv_at xi sigma rho1) /\ cereg (cenv_at xi sigma rho1') /\
             cereg (cenv_at xi sigma rho2) /\ cereg (cenv_at xi sigma rho2') /\
             cenv_cof (cenv_at xi sigma rho1) (cenv_at xi sigma rho1') /\
             cenv_cof (cenv_at xi sigma rho2) (cenv_at xi sigma rho2'))
    by (intros xi sigma; unfold cenv_at; split; [cregs | split; [cregs | split; [cregs |
          split; [cregs | split; apply cenv_cof_ren, cenv_cof_shift; assumption]]]]).
  split; [exact Q | split; [exact D |]].
  split; [exact (QB _ _ _ _ _ _ _ G1 G1' G2 G2' E1 E2 B0) |].
  split; [intros sigma; exact (QB _ _ _ _ _ _ _ (cereg_shift _ _ G1) (cereg_shift _ _ G1')
    (cereg_shift _ _ G2) (cereg_shift _ _ G2') (cenv_cof_shift _ _ _ E1)
    (cenv_cof_shift _ _ _ E2) (Bs sigma)) |].
  split; [intros sigma Hs; exact (QT _ _ _ _ _ _ _ (cereg_shift _ _ G1) (cereg_shift _ _ G1')
    (cereg_shift _ _ G2) (cereg_shift _ _ G2') (cenv_cof_shift _ _ _ E1)
    (cenv_cof_shift _ _ _ E2) (Ts sigma Hs)) |].
  split; [intros sigma s Hs; exact (QT _ _ _ _ _ _ _
    (cereg_shift _ _ (cereg_shift _ _ G1)) (cereg_shift _ _ (cereg_shift _ _ G1'))
    (cereg_shift _ _ (cereg_shift _ _ G2)) (cereg_shift _ _ (cereg_shift _ _ G2'))
    (cenv_cof_shift _ _ _ (cenv_cof_shift _ _ _ E1)) (cenv_cof_shift _ _ _ (cenv_cof_shift _ _ _ E2))
    (Tss sigma s Hs)) |].
  split; [intros xi sigma Hs; destruct (Sx xi sigma) as (R1 & R1' & R2 & R2' & X1 & X2);
    destruct (BTx xi sigma Hs) as (Bx & Tx);
    exact (conj (QB _ _ _ _ _ _ _ R1 R1' R2 R2' X1 X2 Bx) (QT _ _ _ _ _ _ _ R1 R1' R2 R2' X1 X2 Tx)) |].
  split; [| split; [| split]].
  - intros xi sigma Hs x x' Hx.
    destruct (Sx xi sigma) as (R1 & R1' & R2 & R2' & X1 & X2).
    destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
    apply (cper_cle_iff _ _ _ _ _ _ _ _ PT R1 R1' X1 (ccof_refl x) (ccof_refl x') Rx Rx' Rx Rx')
      in Hx.
    refine (proj1 (cper_cle_iff _ _ _ _ _ _ _ _ PB R1 R1' X1 _ _ _ _ _ _) (F xi sigma Hs x x' Hx));
      unfold capply; cregs; apply ccof_apply; first [assumption | apply ccof_refl].
  - intros xi sigma Hs y y' Hy.
    destruct (Sx xi sigma) as (R1 & R1' & R2 & R2' & X1 & X2).
    destruct (cper_reg _ _ _ _ _ Hy) as (Ry & Ry').
    apply (cper_cle_iff _ _ _ _ _ _ _ _ PB R1 R1' X1 (ccof_refl y) (ccof_refl y') Ry Ry' Ry Ry')
      in Hy.
    refine (proj1 (cper_cle_iff _ _ _ _ _ _ _ _ PT R1 R1' X1 _ _ _ _ _ _) (Gi xi sigma Hs y y' Hy));
      unfold capply; cregs; apply ccof_apply; first [assumption | apply ccof_refl].
  - exact (ich_glue_cle _ _ _ _ _ _ _ _ G1 G1' G2 G2' E1 E2 I).
  - intros sigma Hs.
    exact (ich_glue_cle _ _ _ _ _ _ _ _ (cereg_shift _ _ G1) (cereg_shift _ _ G1')
      (cereg_shift _ _ G2) (cereg_shift _ _ G2') (cenv_cof_shift _ _ _ E1)
      (cenv_cof_shift _ _ _ E2) (Is sigma Hs)).
Qed.

End Glue.

Theorem cper_cteq_cle A : cper_cle_at A /\ cteq_cle_at A.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T (PT & QT) e B (PB & QB)];
    split.
  all: try (intros ? ? ? ? ? ? ? _ _ _ _ _ _ _ (_ & _ & []); fail).
  all: try (intros A' rho1 rho1' delta1 rho2 rho2' delta2 _ _ _ _ _ _ H;
            simpl in H; destruct (ty_head A' delta2); contradiction H; fail).
  - intros rho rho' delta c c' d d' _ _ _ Hd Hd' Rd Rd' (Rc & Rc' & S & S' & H).
    assert (ES : forall x y, creg x -> creg y -> ccof x y -> cbool x -> cbool y).
    { intros x y Rx Ry (L1 & L2) Bx; apply (cbool_cnf x); [| | | exact Bx]; intros.
      - eapply cnf_cle; [apply Ry | exact L1 | assumption].
      - eapply cnf_cle; [apply Rx | exact L2 | assumption].
      - destruct (L2 m) as (m' & L); exact (rnfs_le _ _ (L sigma) (proj1 Bx m' sigma)). }
    split; [exact Rd | split; [exact Rd' |]].
    split; [exact (ES _ _ Rc Rd Hd S) | split; [exact (ES _ _ Rc' Rd' Hd' S') |]].
    intros sigma. destruct (H sigma) as (t & H1 & H2).
    exists t; split; [eapply cnf_cle; [apply Rd | apply Hd | exact H1]
      | eapply cnf_cle; [apply Rd' | apply Hd' | exact H2]].
  - intros A' rho1 rho1' delta1 rho2 rho2' delta2 _ _ _ _ _ _ H; exact H.
  - intros rho rho' delta c c' d d' G G' E Hd Hd' Rd Rd' (Rc & Rc' & H).
    split; [exact Rd | split; [exact Rd' |]]; cbn [cper] in H |- *.
    destruct (decide [] (csubst delta a)); [exact (PT _ _ _ _ _ _ _ G G' E Hd Hd' Rd Rd' H) |].
    destruct H as (H1 & H2); split.
    + refine (PB _ _ _ _ _ _ _ G G' E _ _ _ _ H1); cregs; apply ccof_unglue; assumption.
    + intros sigma Hs.
      exact (PT _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') (cenv_cof_shift _ _ _ E)
        (ccof_shift _ _ _ Hd) (ccof_shift _ _ _ Hd') (creg_shift _ _ Rd) (creg_shift _ _ Rd')
        (H2 sigma Hs)).
  - intros A' rho1 rho1' delta1 rho2 rho2' delta2 G1 G1' G2 G2' E1 E2 H.
    destruct (decide [] (csubst delta1 a)) eqn:E.
    + assert (H' : cteq T rho1 delta1 A' rho2 delta2)
        by (simpl in H; rewrite E in H; destruct (ty_head A' delta2); exact H).
      simpl; rewrite E.
      pose proof (QT _ _ _ _ _ _ _ G1 G1' G2 G2' E1 E2 H') as H''.
      destruct (ty_head A' delta2); exact H''.
    + destruct (cteq_glue_inv _ _ _ _ _ _ _ _ _ E H) as (a' & T' & e' & B' & Eh & E').
      apply cteq_head_r; rewrite Eh. apply cteq_head_r in H; rewrite Eh in H.
      apply cteq_glue_off; [exact E | exact E' |].
      apply cteq_glue_off in H; [| exact E | exact E'].
      exact (gteq_cle a T e B PT QT PB QB _ _ _ _ _ _ _ _ _ _ G1 G1' G2 G2' E1 E2 H).
Qed.

Corollary cper_cle A : cper_cle_at A.
Proof. apply cper_cteq_cle. Qed.

Corollary cteq_cle A : cteq_cle_at A.
Proof. apply cper_cteq_cle. Qed.
