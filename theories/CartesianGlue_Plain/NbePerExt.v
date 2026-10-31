(** The relations of C2-Plain's completeness model (NbePer.v) are
    extensional: at regular environments, [cper] and [cteq] respect
    environments and computations equal pointwise and stages equal
    pointwise.

    Source: Written here, following C2's NbePerExt.v (CartesianGlue),
    whose statements these are. Departure: C2 derives them from its
    similarity of readings (NbeSim.v), which its closures of Π types
    need; C2-Plain has no closures in its readings but the environments
    of reflected neutrals, which pointwise equality already compares,
    so both laws are proved here by induction on the type.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbePerLaws,
    CartesianGlue_Plain.NbeRegular, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianGlue_Plain Require Export NbePerLaws NbeRegular.
Import ListNotations.

(** Closes goals of regularity of environments and computations. *)
Ltac cregs :=
  repeat (match goal with |- ?g => has_evar g; fail 1 | _ => idtac end; first
    [ assumption
    | apply cereg_ren | apply cereg_shift | apply cereg_ccons
    | apply creg_ren | apply creg_shift | apply creg_unglue | apply creg_apply
    | apply creg_eval ]).

(** * Pointwise equal stages *)

Lemma ty_head_seq A delta delta' : seq delta delta' -> ty_head A delta = ty_head A delta'.
Proof.
  intros H; induction A; simpl; try reflexivity.
  rewrite (csubst_seq _ _ c H), IHA1; reflexivity.
Qed.

Lemma dec_seq a sigma delta delta' : seq delta delta' ->
  decide [] (csubst (dcomp sigma delta) a) = decide [] (csubst (dcomp sigma delta') a).
Proof. intros H; rewrite (csubst_seq _ _ a (dcomp_seq _ _ _ _ (seq_refl sigma) H)); reflexivity. Qed.

(** * Booleans *)

Lemma cnf_eq c d sigma t : comp_eq c d -> cnf c sigma t -> cnf d sigma t.
Proof. intros H; apply evnf_ext; intros n; apply rnfo_req, H. Qed.

Lemma cbool_eq c d : comp_eq c d -> cbool c -> cbool d.
Proof.
  intros H (N & S); split.
  - intros m sigma; pose proof (H m sigma) as R.
    destruct (N m sigma) as [E | (t & E)]; rewrite E in R;
      [left; exact (req_bot_inv _ R) | right; exists t; exact (req_nf_inv _ _ R)].
  - intros sigma s t Ht Hn; apply (cnf_eq c); [exact H |]; apply S; [exact Ht |].
    apply (cnf_eq d); [apply comp_eq_sym, H | exact Hn].
Qed.

(** * Interchange along an equivalence of computations *)

(** [ich] moves to relations and maps that agree along [Q], pointwise
    equality here and the cofinal equivalence in NbeCofinal.v. *)
Lemma ich_along (Q R R' P P' : comp -> comp -> Prop) U U' V V' :
  (forall x y x' y', Q x x' -> Q y y' -> creg x -> creg y -> creg x' -> creg y' ->
     R x y <-> R' x' y') ->
  (forall c c', creg c -> creg c' -> P c c' <-> P' c c') ->
  (forall c, creg c -> Q (U c) (U' c) /\ creg (U c) /\ creg (U' c)) ->
  (forall c, creg c -> Q (V c) (V' c) /\ creg (V c) /\ creg (V' c)) ->
  ich R P U V -> ich R' P' U' V'.
Proof.
  intros HR HP HU HV (I1 & I2).
  split; intros c c' Rc Rc' E Hp;
    destruct (HU c Rc) as (Uc & RU & RU'), (HU c' Rc') as (Uc' & RU2 & RU2'),
      (HV c Rc) as (Vc & RV & RV'), (HV c' Rc') as (Vc' & RV2 & RV2');
    apply (HR _ _ _ _ Uc Vc' RU RV2 RU' RV2'); apply (proj2 (HP _ _ Rc Rc')) in Hp.
  - apply I1; [assumption .. | apply (HR _ _ _ _ Uc Uc' RU RU2 RU' RU2'), E | exact Hp].
  - apply I2; [assumption .. | apply (HR _ _ _ _ Vc Vc' RV RV2 RV' RV2'), E | exact Hp].
Qed.

(** * Extensionality *)

Definition cper_ext_at (A : ty) : Prop := forall rho rho' delta delta' c c' d d',
  cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  comp_eq c d -> comp_eq c' d' -> creg d -> creg d' ->
  cper A rho delta c c' -> cper A rho' delta' d d'.

Definition cteq_ext_at (A : ty) : Prop :=
  forall A' rho1 rho1' delta1 delta1' rho2 rho2' delta2 delta2',
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  ceenv rho1 rho1' -> seq delta1 delta1' -> ceenv rho2 rho2' -> seq delta2 delta2' ->
  cteq A rho1 delta1 A' rho2 delta2 -> cteq A rho1' delta1' A' rho2' delta2'.

(** [cper] both ways along pointwise equality. *)
Lemma cper_ext_iff A rho rho' delta delta' c c' d d' : cper_ext_at A ->
  cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  comp_eq c d -> comp_eq c' d' -> creg c -> creg c' -> creg d -> creg d' ->
  cper A rho delta c c' <-> cper A rho' delta' d d'.
Proof.
  intros P Gr Gr' Hr Hd Hc Hc' Rc Rc' Rd Rd'; split; apply P; try assumption;
    first [apply ceenv_sym | apply seq_sym | apply comp_eq_sym]; assumption.
Qed.

Section Glue.

Variables (a : cof) (T : ty) (e : tm) (B : ty).
Hypotheses (PT : cper_ext_at T) (QT : cteq_ext_at T) (PB : cper_ext_at B) (QB : cteq_ext_at B).

Lemma ctper_ext rho rho' delta delta' c c' : cereg rho -> cereg rho' -> ceenv rho rho' ->
  seq delta delta' -> creg c -> creg c' ->
  ctper a T rho delta c c' <-> ctper a T rho' delta' c c'.
Proof.
  intros Gr Gr' Hr Hd Rc Rc'; unfold ctper; split; intros H s Hs;
    [rewrite <- (dec_seq _ _ _ _ Hd) in Hs | rewrite (dec_seq _ _ _ _ Hd) in Hs];
    refine (proj1 (cper_ext_iff _ _ _ _ _ _ _ _ _ PT _ _ _ _ _ _ _ _ _ _) (H s Hs));
    cregs; first [apply comp_eq_refl | apply ceenv_shift, ceenv_sym, Hr | apply ceenv_shift, Hr
                  | apply dcomp_seq; [apply seq_refl | first [exact Hd | apply seq_sym, Hd]]].
Qed.

Lemma ich_glue_ext a' e' rho1 rho1' delta1 delta1' rho2 rho2' delta2 delta2' :
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  ceenv rho1 rho1' -> seq delta1 delta1' -> ceenv rho2 rho2' -> seq delta2 delta2' ->
  ich (cper B rho1 delta1) (ctper a T rho1 delta1) (cung a e rho1 delta1)
    (cung a' e' rho2 delta2) ->
  ich (cper B rho1' delta1') (ctper a T rho1' delta1') (cung a e rho1' delta1')
    (cung a' e' rho2' delta2').
Proof.
  intros G1 G1' G2 G2' E1 S1 E2 S2; apply (ich_along comp_eq).
  - intros x y x' y' Hx Hy Rx Ry Rx' Ry'; apply cper_ext_iff; assumption.
  - intros c c' Rc Rc'; apply ctper_ext; assumption.
  - intros c Rc; unfold cung; split; [apply comp_eq_unglue; [exact E1 | exact S1 | apply comp_eq_refl] |].
    split; cregs.
  - intros c Rc; unfold cung; split; [apply comp_eq_unglue; [exact E2 | exact S2 | apply comp_eq_refl] |].
    split; cregs.
Qed.

Lemma gteq_ext a' T' e' B' rho1 rho1' delta1 delta1' rho2 rho2' delta2 delta2' :
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  ceenv rho1 rho1' -> seq delta1 delta1' -> ceenv rho2 rho2' -> seq delta2 delta2' ->
  gteq a T e B rho1 delta1 a' T' e' B' rho2 delta2 ->
  gteq a T e B rho1' delta1' a' T' e' B' rho2' delta2'.
Proof.
  intros G1 G1' G2 G2' E1 S1 E2 S2 (Q & D & B0 & Bs & Ts & Tss & BTx & F & Gi & I & Is).
  assert (Ss1 : forall sigma, seq (dcomp sigma delta1) (dcomp sigma delta1'))
    by (intros sigma; apply dcomp_seq; [apply seq_refl | exact S1]).
  assert (Ss2 : forall sigma, seq (dcomp sigma delta2) (dcomp sigma delta2'))
    by (intros sigma; apply dcomp_seq; [apply seq_refl | exact S2]).
  assert (Sx : forall xi sigma, cereg (cenv_at xi sigma rho1) /\ cereg (cenv_at xi sigma rho1') /\
             cereg (cenv_at xi sigma rho2) /\ cereg (cenv_at xi sigma rho2') /\
             ceenv (cenv_at xi sigma rho1) (cenv_at xi sigma rho1') /\
             ceenv (cenv_at xi sigma rho2) (cenv_at xi sigma rho2'))
    by (intros xi sigma; unfold cenv_at; split; [cregs | split; [cregs | split; [cregs |
          split; [cregs | split; apply ceenv_ren, ceenv_shift; assumption]]]]).
  split; [exact Q |].
  split; [intros sigma; rewrite <- (dec_seq _ _ _ _ S1), <- (dec_seq _ _ _ _ S2); apply D |].
  split; [exact (QB _ _ _ _ _ _ _ _ _ G1 G1' G2 G2' E1 S1 E2 S2 B0) |].
  split; [intros sigma; apply (QB _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G1) (cereg_shift _ _ G1')
    (cereg_shift _ _ G2) (cereg_shift _ _ G2') (ceenv_shift _ _ _ E1) (Ss1 sigma)
    (ceenv_shift _ _ _ E2) (Ss2 sigma) (Bs sigma)) |].
  split; [intros sigma Hs; rewrite <- (dec_seq _ _ _ _ S1) in Hs;
    apply (QT _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G1) (cereg_shift _ _ G1')
    (cereg_shift _ _ G2) (cereg_shift _ _ G2') (ceenv_shift _ _ _ E1) (Ss1 sigma)
    (ceenv_shift _ _ _ E2) (Ss2 sigma) (Ts sigma Hs)) |].
  split; [intros sigma s Hs; rewrite <- (dec_seq _ _ _ _ (Ss1 sigma)) in Hs;
    apply (QT _ _ _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_shift _ _ G1))
      (cereg_shift _ _ (cereg_shift _ _ G1')) (cereg_shift _ _ (cereg_shift _ _ G2))
      (cereg_shift _ _ (cereg_shift _ _ G2'))
      (ceenv_shift _ _ _ (ceenv_shift _ _ _ E1)) (dcomp_seq _ _ _ _ (seq_refl s) (Ss1 sigma))
      (ceenv_shift _ _ _ (ceenv_shift _ _ _ E2)) (dcomp_seq _ _ _ _ (seq_refl s) (Ss2 sigma))
      (Tss sigma s Hs)) |].
  split; [intros xi sigma Hs; rewrite <- (dec_seq _ _ _ _ S1) in Hs;
    destruct (Sx xi sigma) as (R1 & R1' & R2 & R2' & X1 & X2);
    destruct (BTx xi sigma Hs) as (Bx & Tx); split;
    [apply (QB _ _ _ _ _ _ _ _ _ R1 R1' R2 R2' X1 (Ss1 sigma) X2 (Ss2 sigma) Bx)
    | apply (QT _ _ _ _ _ _ _ _ _ R1 R1' R2 R2' X1 (Ss1 sigma) X2 (Ss2 sigma) Tx)] |].
  split; [| split; [| split]].
  - intros xi sigma Hs x x' Hx; rewrite <- (dec_seq _ _ _ _ S1) in Hs.
    destruct (Sx xi sigma) as (R1 & R1' & R2 & R2' & X1 & X2).
    destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
    apply (cper_ext_iff _ _ _ _ _ _ _ _ _ PT R1 R1' X1 (Ss1 sigma) (comp_eq_refl x)
      (comp_eq_refl x') Rx Rx' Rx Rx') in Hx.
    refine (proj1 (cper_ext_iff _ _ _ _ _ _ _ _ _ PB R1 R1' X1 (Ss1 sigma) _ _ _ _ _ _)
      (F xi sigma Hs x x' Hx)); unfold capply; cregs;
      apply comp_eq_eval; first [apply ceenv_ccons; [apply comp_eq_refl | assumption]
                                | apply Ss1 | apply Ss2].
  - intros xi sigma Hs y y' Hy; rewrite <- (dec_seq _ _ _ _ S1) in Hs.
    destruct (Sx xi sigma) as (R1 & R1' & R2 & R2' & X1 & X2).
    destruct (cper_reg _ _ _ _ _ Hy) as (Ry & Ry').
    apply (cper_ext_iff _ _ _ _ _ _ _ _ _ PB R1 R1' X1 (Ss1 sigma) (comp_eq_refl y)
      (comp_eq_refl y') Ry Ry' Ry Ry') in Hy.
    refine (proj1 (cper_ext_iff _ _ _ _ _ _ _ _ _ PT R1 R1' X1 (Ss1 sigma) _ _ _ _ _ _)
      (Gi xi sigma Hs y y' Hy)); unfold capply; cregs;
      apply comp_eq_eval; first [apply ceenv_ccons; [apply comp_eq_refl | assumption]
                                | apply Ss1 | apply Ss2].
  - exact (ich_glue_ext _ _ _ _ _ _ _ _ _ _ G1 G1' G2 G2' E1 S1 E2 S2 I).
  - intros sigma Hs; rewrite <- (dec_seq _ _ _ _ S1) in Hs.
    exact (ich_glue_ext _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G1) (cereg_shift _ _ G1')
      (cereg_shift _ _ G2) (cereg_shift _ _ G2') (ceenv_shift _ _ _ E1) (Ss1 sigma) (ceenv_shift _ _ _ E2) (Ss2 sigma) (Is sigma Hs)).
Qed.

End Glue.

Theorem cper_cteq_ext A : cper_ext_at A /\ cteq_ext_at A.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T (PT & QT) e B (PB & QB)];
    split.
  all: try (intros ? ? ? ? ? ? ? ? _ _ _ _ _ _ _ _ (_ & _ & []); fail).
  all: try (intros A' rho1 rho1' delta1 delta1' rho2 rho2' delta2 delta2' _ _ _ _ _ _ _ S2 H;
            simpl in H; destruct (ty_head A' delta2); contradiction H; fail).
  - intros rho rho' delta delta' c c' d d' _ _ _ _ Hc Hc' Rd Rd' (_ & _ & S & S' & H).
    split; [exact Rd | split; [exact Rd' |]].
    split; [exact (cbool_eq _ _ Hc S) | split; [exact (cbool_eq _ _ Hc' S') |]].
    intros sigma; destruct (H sigma) as (t & H1 & H2).
    exists t; split; [exact (cnf_eq _ _ _ _ Hc H1) | exact (cnf_eq _ _ _ _ Hc' H2)].
  - intros A' rho1 rho1' delta1 delta1' rho2 rho2' delta2 delta2' _ _ _ _ _ _ _ S2 H.
    simpl in H |- *; rewrite <- (ty_head_seq A' _ _ S2); exact H.
  - intros rho rho' delta delta' c c' d d' Gr Gr' Hr Hd Hc Hc' Rd Rd' H.
    destruct (cper_reg _ _ _ _ _ H) as (Rc & Rc').
    simpl in H |- *; rewrite <- (csubst_seq _ _ a Hd).
    destruct (decide [] (csubst delta a)) eqn:E.
    + split; [exact Rd | split; [exact Rd' |]]. exact (PT _ _ _ _ _ _ _ _ Gr Gr' Hr Hd Hc Hc' Rd Rd' (proj2 (proj2 H))).
    + destruct H as (_ & _ & HB & HT). split; [exact Rd | split; [exact Rd' |]]. split.
      * refine (PB _ _ _ _ _ _ _ _ Gr Gr' Hr Hd _ _ _ _ HB); cregs;
          apply comp_eq_unglue; assumption.
      * apply (proj1 (ctper_ext a T PT _ _ _ _ _ _ Gr Gr' Hr Hd Rd Rd')).
        intros s Hs; refine (PT _ _ _ _ _ _ _ _ _ _ (ceenv_refl _) (seq_refl _) _ _ _ _ (HT s Hs));
          first [apply comp_eq_shift; assumption | cregs].
  - intros A' rho1 rho1' delta1 delta1' rho2 rho2' delta2 delta2' G1 G1' G2 G2' E1 S1 E2 S2 H.
    destruct (decide [] (csubst delta1 a)) eqn:E.
    + assert (H' : cteq T rho1 delta1 A' rho2 delta2)
        by (simpl in H; rewrite E in H; destruct (ty_head A' delta2); exact H).
      simpl; rewrite <- (csubst_seq _ _ a S1), E.
      pose proof (QT _ _ _ _ _ _ _ _ _ G1 G1' G2 G2' E1 S1 E2 S2 H') as H''.
      destruct (ty_head A' delta2'); exact H''.
    + destruct (cteq_glue_inv _ _ _ _ _ _ _ _ _ E H) as (a' & T' & e' & B' & Eh & E').
      assert (E1' : decide [] (csubst delta1' a) = false) by (rewrite <- (csubst_seq _ _ a S1); exact E).
      assert (Eh' : ty_head A' delta2' = TGlue a' T' e' B') by (rewrite <- (ty_head_seq A' _ _ S2); exact Eh).
      assert (E2' : decide [] (csubst delta2' a') = false) by exact (ty_head_off _ _ _ _ _ _ Eh').
      apply cteq_head_r; rewrite Eh'. apply cteq_head_r in H; rewrite Eh in H.
      apply cteq_glue_off; [exact E1' | exact E2' |].
      apply cteq_glue_off in H; [| exact E | exact (ty_head_off _ _ _ _ _ _ Eh)].
      exact (gteq_ext a T e B PT QT PB QB _ _ _ _ _ _ _ _ _ _ _ _ G1 G1' G2 G2' E1 S1 E2 S2 H).
Qed.

Corollary cper_ext A : cper_ext_at A.
Proof. apply cper_cteq_ext. Qed.

Corollary cteq_ext A : cteq_ext_at A.
Proof. apply cper_cteq_ext. Qed.
