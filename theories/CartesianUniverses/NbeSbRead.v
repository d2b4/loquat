(** The readings of computations of C4's completeness model related up
    to a substitution of terms (NbeSbClo.v): they read the same neutral
    codes and normal forms, codes at the same stages with related
    closures, and neutrals with related closures; their codes are at
    their heads together; and the relation at [bool] holds of
    computations related to related ones. C4's Norm, part (n3d8h3c4b)
    (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeSimNe.v and NbeSimS1.v, with
    a fuel chosen on each side; one proof serves a code's closure and a
    neutral's ([cclo_sb_read]), where NbeSimNe.v has two.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSbClo, CartesianUniverses.Fuel,
    CartesianInterval.StageDecisions, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision StageDecisions.
From Loquat.CartesianUniverses Require Export NbeSbClo.
From Loquat.CartesianUniverses Require Import Fuel.
Import ListNotations.

(** * The orders at their grades *)

(** A smaller grade asks less of a closure's environment. *)
Lemma rsub_anti g g' b : g' <= g -> forall a, rsub g a b -> rsub g' a b.
Proof.
  intros L; induction b as [t | A rho IH delta e | t rho IH delta | b1 IH1 b2 IH2 | f IH | b IH | r r' c t IHt u IHu | A rho IH delta |];
    intros [t0 | A0 rho0 delta0 e0 | t0 rho0 delta0 | a1 a2 | f0 | a0 | r0 r0' c0 t1 u1 | A0 rho0 delta0 |] H;
    cbn in H |- *; try easy.
  - destruct H as (-> & sg & tau & EA & Sd & R); split; [reflexivity |].
    exists sg, tau; split; [exact EA | split; [exact Sd |]].
    intros k j s Hj; apply IH, R; lia.
  - destruct H as (sg & tau & EA & Sd & R); exists sg, tau; split; [exact EA | split; [exact Sd |]].
    intros k j s Hj; apply IH, R; lia.
  - destruct H; split; [apply IH1 | apply IH2]; assumption.
  - intros r; apply IH, H.
  - apply IH, H.
  - destruct H as (-> & -> & -> & Ht & Hu); repeat split; intros s; [apply IHt, Ht | apply IHu, Hu].
  - destruct H as (sg & tau & EA & Sd & R); exists sg, tau; split; [exact EA | split; [exact Sd |]].
    intros k j s Hj; apply IH, R; lia.
Qed.

(** * Readings of closures *)

(** A neutral's reading, for [Some e], and a code's, for [None]. *)
Definition rkind (o : option tm) (A : ty) (rho : nat -> val) (delta : stage) : rd :=
  match o with Some e => RNe A rho delta e | None => RCode A rho delta end.

Definition rkind_env (o : option tm) : rd -> nat -> val :=
  match o with Some _ => rd_env | None => rd_cenv end.

(** The environment of those readings of [c] at the stage [σ], fuel by
    fuel: [cne_env] and [ccode_env]. *)
Definition ckind_env (o : option tm) (c : comp) (sigma : stage) : cenv :=
  fun k m => rkind_env o (c m sigma) k.

Lemma rkind_env_at o A rho delta k : rkind_env o (rkind o A rho delta) k = rho k.
Proof. destruct o; reflexivity. Qed.

Lemma rkind_env_bot o k s : rkind_env o RBot k s = RBot.
Proof. destruct o; reflexivity. Qed.

Lemma rkind_env_rle o a b k x : rle a b -> rle (rkind_env o a k x) (rkind_env o b k x).
Proof. destruct o; [apply rd_env_rle | apply rd_cenv_rle]. Qed.

Lemma cereg_kind o c sigma : creg c -> cereg (ckind_env o c sigma).
Proof. destruct o; [apply cereg_cne | apply cereg_code]. Qed.

Lemma rle_kind_inv o A rho delta b : rle (rkind o A rho delta) b ->
  exists rho' delta', b = rkind o A rho' delta' /\ seq delta delta'.
Proof. destruct o; [apply rle_ne_inv | apply rle_code_inv]. Qed.

Lemma rsub_kind_inv g o A rho delta b : rsub g (rkind o A rho delta) b ->
  exists A' rho' delta' sg tau, b = rkind o A' rho' delta' /\
    A = ty_subst sg (ty_dsubst tau A') /\ env_sub g sg rho delta rho' /\ seq (dcomp delta tau) delta'.
Proof. destruct o; [apply rsub_ne_inv | apply rsub_code_inv]. Qed.

Lemma rsup_kind_inv g o A' rho' delta' b : rsup g (rkind o A' rho' delta') b ->
  exists A rho delta sg tau, b = rkind o A rho delta /\
    A = ty_subst sg (ty_dsubst tau A') /\ env_sup g sg rho delta rho' /\ seq (dcomp delta tau) delta'.
Proof. destruct o; [apply rsup_ne_inv | apply rsup_code_inv]. Qed.

(** Below a reading, a regular computation reads nothing or the same
    type at a pointwise equal stage. *)
Lemma rle_kind_below o a A rho delta : rle a (rkind o A rho delta) ->
  a = RBot \/ exists rho' delta', a = rkind o A rho' delta' /\ seq delta' delta.
Proof.
  destruct a as [| A0 rho0 delta0 e0 | | | | | | A0 rho0 delta0 |], o; cbn; try contradiction; auto;
    intros H; right; try discriminate; try contradiction.
  - destruct H as (-> & Hd & -> & _); exists rho0, delta0; split; [reflexivity | exact Hd].
  - destruct H as (-> & Hd & _); exists rho0, delta0; split; [reflexivity | exact Hd].
Qed.

(** Two readings of a monotone computation at one stage agree. *)
Lemma kind_agree o c sigma m1 m2 A1 r1 d1 A2 r2 d2 : cmono c ->
  c m1 sigma = rkind o A1 r1 d1 -> c m2 sigma = rkind o A2 r2 d2 -> A1 = A2 /\ seq d1 d2.
Proof.
  intros M E1 E2; destruct (le_ge_dec m1 m2) as [L | L]; pose proof (M _ _ L sigma) as Q;
    rewrite E1, E2 in Q; destruct (rle_kind_inv _ _ _ _ _ Q) as (r3 & d3 & E3 & S3);
    destruct o; injection E3; intros; subst; split; auto using seq_sym.
Qed.

Lemma seq_sb_move d1 d tau d2 d' : seq d1 d -> seq (dcomp d1 tau) d2 -> seq d2 d' -> seq (dcomp d tau) d'.
Proof.
  intros S1 S2 S3; apply (seq_trans _ (dcomp d1 tau)); [| exact (seq_trans _ _ _ S2 S3)].
  apply dcomp_seq; [apply seq_sym, S1 | apply seq_refl].
Qed.

(** Readings of the same kind by related computations at one stage give
    related closures, with the environments of those readings. *)
Lemma cclo_sb_read o c d sigma m0 r0 A delta m1 r1 A' delta' : csb c d ->
  c m0 sigma = rkind o A r0 delta -> d m1 sigma = rkind o A' r1 delta' ->
  cclo_sb A (ckind_env o c sigma) delta A' (ckind_env o d sigma) delta'.
Proof.
  intros Hb R0 R1; pose proof Hb as (Cc & Cd & H & H'); pose proof (proj1 Cc) as Mc;
    pose proof (proj1 Cd) as Md.
  split; [apply cereg_kind, Cc | split; [apply cereg_kind, Cd | split]]; intros m.
  - (* [c] at a fuel from its reading on. *)
    pose proof (Mc m0 (m + m0) ltac:(lia) sigma) as Q; rewrite R0 in Q.
    destruct (rle_kind_inv _ _ _ _ _ Q) as (r2 & d2 & E2 & S2).
    destruct (H (m + m0)) as (m' & K); specialize (K sigma); rewrite E2 in K.
    destruct (rsub_kind_inv _ _ _ _ _ _ K) as (A3 & r3 & d3 & sg & tau & E3 & EA & K2 & S3).
    destruct (kind_agree _ _ _ _ _ _ _ _ _ _ _ Md E3 R1) as (<- & S4).
    exists sg, tau, m'; split; [exact EA | split; [exact (seq_sb_move _ _ _ _ _ (seq_sym _ _ S2) S3 S4) |]].
    intros k j s Hj; unfold cat at 2, ckind_env; rewrite E3, rkind_env_at.
    apply (rsub_anti (m + m0)); [lia |].
    apply (rsub_le_l _ _ _ (eval j (sg k) r2 d2 s)); [| apply K2; lia].
    apply (proj1 (fuel_mono j j (le_n _))); [| exact S2].
    intros i x; change (rle (rkind_env o (c m sigma) i x) (r2 i x)).
    rewrite <- (rkind_env_at o A r2 d2 i), <- E2; apply rkind_env_rle, Mc; lia.
  - (* The substitution from the reading of [d], and the environment
       from its reading at this fuel, if any. *)
    destruct (H' m1) as (m2 & K1); specialize (K1 sigma); rewrite R1 in K1.
    destruct (rsup_kind_inv _ _ _ _ _ _ K1) as (A3 & r3 & d3 & sg1 & tau1 & E3 & EA1 & _ & S3).
    destruct (kind_agree _ _ _ _ _ _ _ _ _ _ _ Mc E3 R0) as (<- & S4).
    assert (B : d m sigma = RBot \/ exists r d2, d m sigma = rkind o A' r d2 /\ seq d2 delta').
    { destruct (le_ge_dec m m1) as [L | L]; pose proof (Md _ _ L sigma) as Q; rewrite R1 in Q.
      - exact (rle_kind_below _ _ _ _ _ Q).
      - destruct (rle_kind_inv _ _ _ _ _ Q) as (r & d2 & E & S2); right; exists r, d2; auto using seq_sym. }
    destruct B as [E0 | (r & d2 & E0 & S2)].
    + exists sg1, tau1, m2; split; [exact EA1 | split; [exact (seq_sb_move _ _ _ _ _ S4 S3 (seq_refl _)) |]].
      intros k s; change (rsup m (rkind_env o (d m sigma) k s)
        (eval (S m) (sg1 k) (cat (ckind_env o c sigma) m2) delta s)).
      rewrite E0, rkind_env_bot; apply rsup_bot.
    + destruct (H' m) as (m3 & K); specialize (K sigma); rewrite E0 in K.
      destruct (rsup_kind_inv _ _ _ _ _ _ K) as (A4 & r4 & d4 & sg & tau & E4 & EA & K2 & S5).
      destruct (kind_agree _ _ _ _ _ _ _ _ _ _ _ Mc E4 R0) as (<- & S6).
      exists sg, tau, m3; split; [exact EA | split; [exact (seq_sb_move _ _ _ _ _ S6 S5 S2) |]].
      intros k s; change (rsup m (rkind_env o (d m sigma) k s)
        (eval (S m) (sg k) (cat (ckind_env o c sigma) m3) delta s)).
      rewrite E0, rkind_env_at; apply (rsup_le_r _ _ (eval (S m) (sg k) r4 d4 s)); [apply K2 |].
      apply (proj1 (fuel_mono (S m) (S m) (le_n _))); [| exact S6].
      intros i x; change (rle (r4 i x) (rkind_env o (c m3 sigma) i x)).
      rewrite E4, rkind_env_at; apply rle_refl.
Qed.

Lemma cclo_sb_code c d sigma A delta A' delta' : csb c d ->
  ccode c sigma A delta -> ccode d sigma A' delta' ->
  cclo_sb A (ccode_env c sigma) delta A' (ccode_env d sigma) delta'.
Proof. intros H (m0 & r0 & R0) (m1 & r1 & R1); exact (cclo_sb_read None _ _ _ _ _ _ _ _ _ _ _ H R0 R1). Qed.

(** The neutral reading of the other side, with related closures. *)
Lemma cclo_sb_cne c d sigma m A rho delta e : csb c d -> c m sigma = RNe A rho delta e ->
  exists m' A' rho' delta', d m' sigma = RNe A' rho' delta' e /\
    cclo_sb A (cne_env c sigma) delta A' (cne_env d sigma) delta'.
Proof.
  intros H E; pose proof H as (_ & _ & K & _); destruct (K m) as (m' & K'); specialize (K' sigma); rewrite E in K'.
  destruct (rsub_ne_inv _ _ _ _ _ _ K') as (A' & r' & d' & _ & _ & E' & _).
  exists m', A', r', d'; split; [exact E' | exact (cclo_sb_read (Some e) _ _ _ _ _ _ _ _ _ _ _ H E E')].
Qed.

Lemma cclo_sb_cne_r c d sigma m A' rho' delta' e : csb c d -> d m sigma = RNe A' rho' delta' e ->
  exists m' A rho delta, c m' sigma = RNe A rho delta e /\
    cclo_sb A (cne_env c sigma) delta A' (cne_env d sigma) delta'.
Proof.
  intros H E; pose proof H as (_ & _ & _ & K); destruct (K m) as (m' & K'); specialize (K' sigma); rewrite E in K'.
  destruct (rsup_ne_inv _ _ _ _ _ _ K') as (A & r & d1 & _ & _ & E' & _).
  exists m', A, r, d1; split; [exact E' | exact (cclo_sb_read (Some e) _ _ _ _ _ _ _ _ _ _ _ H E' E)].
Qed.

(** * Neutral codes, codes and their heads *)

Lemma csb_ccne c d sigma e : csb c d -> ccne c sigma e <-> ccne d sigma e.
Proof.
  intros (_ & _ & H & H'); split; intros (m & E).
  - destruct (H m) as (m' & K); specialize (K sigma); rewrite E in K; exists m'.
    destruct (d m' sigma); cbn in K; try contradiction; subst; reflexivity.
  - destruct (H' m) as (m' & K); specialize (K sigma); rewrite E in K; exists m'.
    destruct (c m' sigma); cbn in K; try contradiction; subst; reflexivity.
Qed.

(** Codes, on either side, with a decoding substituted from the other. *)
Lemma csb_ccode c d sigma A delta : csb c d -> ccode c sigma A delta ->
  exists A' delta' sg tau, ccode d sigma A' delta' /\ A = ty_subst sg (ty_dsubst tau A') /\
    seq (dcomp delta tau) delta'.
Proof.
  intros (_ & _ & H & _) (m & r & E); destruct (H m) as (m' & K); specialize (K sigma); rewrite E in K.
  destruct (rsub_code_inv _ _ _ _ _ K) as (A' & r' & d' & sg & tau & E' & EA & _ & Sd).
  exists A', d', sg, tau; split; [exists m', r'; exact E' | auto].
Qed.

Lemma csb_ccode_r c d sigma A' delta' : csb c d -> ccode d sigma A' delta' ->
  exists A delta sg tau, ccode c sigma A delta /\ A = ty_subst sg (ty_dsubst tau A') /\
    seq (dcomp delta tau) delta'.
Proof.
  intros (_ & _ & _ & H) (m & r & E); destruct (H m) as (m' & K); specialize (K sigma); rewrite E in K.
  destruct (rsup_code_inv _ _ _ _ _ K) as (A & r' & d1 & sg & tau & E' & EA & _ & Sd).
  exists A, d1, sg, tau; split; [exists m', r'; exact E' | auto].
Qed.

Lemma chead_sb sg tau A d d' : seq (dcomp d tau) d' ->
  chead (ty_subst sg (ty_dsubst tau A)) d <-> chead A d'.
Proof.
  intros Sd; destruct A; cbn [ty_dsubst ty_subst chead]; try tauto.
  rewrite (decide_sim _ _ _ _ Sd); tauto.
Qed.

Lemma cheads_sb c d : csb c d -> cheads d -> cheads c.
Proof.
  intros Q H sigma A1 d1 Hc; destruct (csb_ccode _ _ _ _ _ Q Hc) as (A2 & d2 & sg & tau & Hd & -> & Sd).
  apply (proj2 (chead_sb _ _ _ _ _ Sd)), (H _ _ _ Hd).
Qed.

Lemma cheads_sb_r c d : csb c d -> cheads c -> cheads d.
Proof.
  intros Q H sigma A2 d2 Hd; destruct (csb_ccode_r _ _ _ _ _ Q Hd) as (A1 & d1 & sg & tau & Hc & EA & Sd).
  apply (proj1 (chead_sb sg tau _ _ _ Sd)); rewrite <- EA; exact (H _ _ _ Hc).
Qed.

(** A closure is at its head when a related one is. *)
Lemma lhead_sb A rho delta A' rho' delta' :
  cclo_sb A rho delta A' rho' delta' -> lhead A rho delta <-> lhead A' rho' delta'.
Proof.
  intros H; pose proof (cclo_sb_head _ _ _ _ _ _ H) as Hh.
  destruct A, A'; simpl in Hh; try contradiction; cbn [lhead]; try tauto.
  - rewrite (proj1 (cclo_sb_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ H)); reflexivity.
  - pose proof (cclo_sb_el _ _ _ _ _ _ H) as E; split; intros Hl A1 d1 Hc.
    + destruct (csb_ccode_r _ _ _ _ _ E Hc) as (A2 & d2 & _ & _ & Hc2 & _); exact (Hl _ _ Hc2).
    + destruct (csb_ccode _ _ _ _ _ E Hc) as (A2 & d2 & _ & _ & Hc2 & _); exact (Hl _ _ Hc2).
Qed.

(** * Normal forms and [bool] *)

Lemma csb_cnf c d sigma t : csb c d -> cnf c sigma t <-> cnf d sigma t.
Proof.
  intros (Cc & Cd & H & H'); split; intros (m & Hm).
  - destruct (H m) as (m' & K); exists m'; intros m1 L.
    apply (rnfo_le _ _ _ (proj1 Cd _ _ L sigma)), (rnfo_sub _ _ _ _ (K sigma)), Hm; lia.
  - destruct (H' m) as (m' & K); exists m'; intros m1 L.
    apply (rnfo_le _ _ _ (proj1 Cc _ _ L sigma)), (rnfo_sup _ _ _ _ (K sigma)), Hm; lia.
Qed.

Lemma rnfs_sub g a b : rsub g a b -> rnfs b -> rnfs a.
Proof.
  intros H [-> | (t & ->)]; destruct a; cbn in H; try contradiction; try (left; reflexivity).
  right; eexists; reflexivity.
Qed.

Lemma rnfs_sup g a b : rsup g a b -> rnfs b -> rnfs a.
Proof.
  intros H [-> | (t & ->)]; destruct a; cbn in H; try contradiction; try (left; reflexivity).
  right; eexists; reflexivity.
Qed.

Lemma cboolean_sb c d : csb c d -> cboolean c <-> cboolean d.
Proof.
  intros Q; pose proof (fun sigma t => csb_cnf c d sigma t Q) as E; pose proof Q as (_ & _ & H & H').
  split; intros (Hn & Hs); split.
  - intros m sigma; destruct (H' m) as (m' & K); exact (rnfs_sup _ _ _ (K sigma) (Hn m' sigma)).
  - intros sigma s t Ht Hc; apply E, Hs, E, Hc; exact Ht.
  - intros m sigma; destruct (H m) as (m' & K); exact (rnfs_sub _ _ _ (K sigma) (Hn m' sigma)).
  - intros sigma s t Ht Hc; apply E, Hs, E, Hc; exact Ht.
Qed.

Lemma bool_rel_sb c c' d d' : csb c d -> csb c' d' -> bool_rel c c' <-> bool_rel d d'.
Proof.
  intros H H'; pose proof H as (Cc & Cd & _); pose proof H' as (Cc' & Cd' & _);
    pose proof (cboolean_sb _ _ H) as Eb; pose proof (cboolean_sb _ _ H') as Eb'.
  split; intros (_ & _ & Bc & Bc' & K); (split; [assumption | split; [assumption |]]);
    (split; [apply Eb; exact Bc | split; [apply Eb'; exact Bc' |]]); intros sigma;
    destruct (K sigma) as (t & Ht & Ht'); exists t;
    (split; [apply (csb_cnf _ _ _ _ H), Ht | apply (csb_cnf _ _ _ _ H'), Ht']).
Qed.

(** * Examples *)

(** A computation reads a neutral code exactly when a regular one
    related to it does, here itself. *)
Example csb_ccne_refl c sigma e : creg c -> ccne c sigma e -> ccne c sigma e.
Proof. intros C H; exact (proj1 (csb_ccne c c sigma e (csb_refl c C)) H). Qed.
