(** The codes, neutral codes and reflected neutrals that similar
    computations of C4 read (NbeSimClo.v): a neutral code is read on
    both sides, a code on one side has a code of a similar decoding on
    the other, and the closures of the decodings, and those of
    reflected neutrals, are similar, with the readings' environments;
    and a closure is at its head ([lhead]) when a similar one is. C4's
    Norm, part (n3d6b1) (docs/plans/c4-norm.md).

    Source: Written here, following C3's NbeSimNe.v (CartesianCircle),
    whose [cclo_sim_cne] it restates. Departure: codes, which C3 does
    not have, are read as neutrals are, so the closures of their
    decodings are similar up to pointwise equal stages, as those of
    reflected neutrals are.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.CartesianUniverses Require Export NbeSimClo.
From Loquat.CartesianUniverses Require Import NbeRegularRead.

(** * Readings of similar computations *)

Lemma rsim_nf_inv_r a t : rsim a (RNf t) -> a = RNf t.
Proof. destruct a; simpl; try discriminate; try contradiction; intros E; congruence. Qed.

Lemma rsim_bot_inv a : rsim a RBot -> a = RBot.
Proof. destruct a; simpl; try discriminate; try contradiction; reflexivity. Qed.

Lemma rsim_ne_inv_r a A' rho' delta' e :
  rsim a (RNe A' rho' delta' e) ->
  exists A rho delta xi tau, a = RNe A rho delta e /\
    A = ty_ren xi (ty_dsubst tau A') /\ env_sim xi rho rho' /\ seq (dcomp delta tau) delta'.
Proof.
  destruct a as [| A rho delta e0 | | | | | | |]; simpl; try discriminate; try contradiction.
  intros (-> & xi & tau & HA & Hd & Hr); exists A, rho, delta, xi, tau; auto.
Qed.

Lemma rsim_code_inv_r a A' rho' delta' :
  rsim a (RCode A' rho' delta') ->
  exists A rho delta xi tau, a = RCode A rho delta /\
    A = ty_ren xi (ty_dsubst tau A') /\ env_sim xi rho rho' /\ seq (dcomp delta tau) delta'.
Proof.
  destruct a as [| | | | | | | A rho delta |]; simpl; try discriminate; try contradiction.
  intros (xi & tau & HA & Hd & Hr); exists A, rho, delta, xi, tau; auto.
Qed.

(** Neutral codes, on either side. *)
Lemma ccne_sim c d sigma e : csim c d -> ccne c sigma e <-> ccne d sigma e.
Proof.
  intros H; split; intros (m & E); exists m; pose proof (H m sigma) as T; rewrite E in T;
    [exact T | exact (rsim_nf_inv_r _ _ T)].
Qed.

(** Codes, on either side, with similar decodings. *)
Lemma ccode_sim c d sigma A delta : csim c d -> ccode c sigma A delta ->
  exists A' delta' xi tau, ccode d sigma A' delta' /\ A = ty_ren xi (ty_dsubst tau A') /\
    seq (dcomp delta tau) delta'.
Proof.
  intros H (m & rho & E); pose proof (H m sigma) as T; rewrite E in T.
  destruct (rsim_code_inv _ _ _ _ T) as (A' & rho' & delta' & xi & tau & E' & EA & _ & S).
  exists A', delta', xi, tau; split; [exists m, rho'; exact E' | split; assumption].
Qed.

Lemma ccode_sim_r c d sigma A' delta' : csim c d -> ccode d sigma A' delta' ->
  exists A delta xi tau, ccode c sigma A delta /\ A = ty_ren xi (ty_dsubst tau A') /\
    seq (dcomp delta tau) delta'.
Proof.
  intros H (m & rho' & E); pose proof (H m sigma) as T; rewrite E in T.
  destruct (rsim_code_inv_r _ _ _ _ T) as (A & rho & delta & xi & tau & E' & EA & _ & S).
  exists A, delta, xi, tau; split; [exists m, rho; exact E' | split; assumption].
Qed.

(** Every code at its head, along similar computations
    (NbePer.v's [cheads]). *)
Lemma cheads_sim c d : csim c d -> cheads d -> cheads c.
Proof.
  intros Q H sigma A1 d1 Hc; destruct (ccode_sim _ _ _ _ _ Q Hc) as (A2 & d2 & xi & tau & Hd & -> & S).
  exact (proj2 (chead_sim _ _ _ _ _ S) (H _ _ _ Hd)).
Qed.

Lemma cheads_sim_r c d : csim c d -> cheads c -> cheads d.
Proof.
  intros Q H sigma A2 d2 Hd; destruct (ccode_sim_r _ _ _ _ _ Q Hd) as (A1 & d1 & xi & tau & Hc & EA & S).
  apply (proj1 (chead_sim xi tau _ _ _ S)); rewrite <- EA; exact (H _ _ _ Hc).
Qed.

(** A neutral reading of a regular computation and the similar reading
    of a similar regular computation give similar closures, with the
    neutrals' environments. *)
Lemma cclo_sim_cne c d sigma m A rho delta e A' rho' delta' e' :
  creg c -> creg d -> csim c d ->
  c m sigma = RNe A rho delta e -> d m sigma = RNe A' rho' delta' e' ->
  cclo_sim A (cne_env c sigma) delta A' (cne_env d sigma) delta'.
Proof.
  intros (Mc & _) (Md & _) H Hc Hd.
  pose proof (H m sigma) as T; rewrite Hc, Hd in T.
  destruct (rsim_ne_inv _ _ _ _ _ T) as (A1 & rho1 & delta1 & xi & tau & E1 & EA & _ & Sd).
  injection E1 as <- _ <- _.
  intros m'; destruct (le_ge_dec m m') as [L | L].
  - pose proof (Mc _ _ L sigma) as Lc; pose proof (Md _ _ L sigma) as Ld.
    rewrite Hc in Lc; rewrite Hd in Ld.
    destruct (rle_ne_inv _ _ _ _ _ Lc) as (rho2 & delta2 & Ec & Dc).
    destruct (rle_ne_inv _ _ _ _ _ Ld) as (rho3 & delta3 & Ed & Dd).
    pose proof (H m' sigma) as T'; rewrite Ec, Ed in T'.
    destruct T' as (_ & z & tau' & EA' & Sd' & R').
    exists z, tau'; split; [exact EA' | split].
    + intros i; rewrite (Dd i); rewrite <- (Sd' i); unfold dcomp.
      apply dsubst_ext; intros n; apply Dc.
    + intros k s; unfold cat, cne_env; rewrite Ec, Ed; apply R'.
  - pose proof (Md _ _ L sigma) as Ld; rewrite Hd in Ld.
    destruct (d m' sigma) as [t | A3 rho3 delta3 e3 | | | | | | |] eqn:Ed; simpl in Ld;
      try discriminate; try contradiction.
    + destruct Ld as (<- & Dd & _ & _).
      pose proof (H m' sigma) as T'; rewrite Ed in T'.
      destruct (rsim_ne_inv_r _ _ _ _ _ T') as (A2 & rho2 & delta2 & z & tau' & Ec & EA' & R' & Sd').
      pose proof (Mc _ _ L sigma) as Lc; rewrite Ec, Hc in Lc.
      destruct Lc as (-> & Dc & _ & _).
      exists z, tau'; split; [exact EA' | split].
      * intros i; rewrite <- (Dd i); rewrite <- (Sd' i); unfold dcomp.
        apply dsubst_ext; intros n; symmetry; apply Dc.
      * intros k s; unfold cat, cne_env; rewrite Ec, Ed; apply R'.
    + pose proof (H m' sigma) as T'; rewrite Ed in T'; apply rsim_bot_inv in T'.
      exists xi, tau; split; [exact EA | split; [exact Sd |]].
      intros k s; unfold cat, cne_env; rewrite T', Ed; reflexivity.
Qed.

(** The same of codes: a code read by a regular computation and a code
    read by a similar regular computation at the same stage give
    similar closures of their decodings, with the codes'
    environments. *)
Lemma cclo_sim_code c d sigma A delta A' delta' :
  creg c -> creg d -> csim c d -> ccode c sigma A delta -> ccode d sigma A' delta' ->
  cclo_sim A (ccode_env c sigma) delta A' (ccode_env d sigma) delta'.
Proof.
  intros (Mc & _) (Md & _) H (m & rho & Hc) (m0 & rho' & Hd0).
  (* [d] reads its code at the fuel of [c]'s, up to the stage. *)
  assert (Hd : exists rho1 delta1, d m sigma = RCode A' rho1 delta1 /\ seq delta1 delta').
  { pose proof (H m sigma) as T; rewrite Hc in T.
    destruct (rsim_code_inv _ _ _ _ T) as (A2 & rho2 & delta2 & _ & _ & E2 & _).
    exists rho2, delta2; rewrite E2.
    destruct (le_ge_dec m m0) as [L | L]; pose proof (Md _ _ L sigma) as Q;
      rewrite E2, Hd0 in Q; destruct (rle_code_inv _ _ _ _ Q) as (rho3 & delta3 & E3 & S3);
      injection E3 as -> _ ->.
    - split; [reflexivity | exact S3].
    - split; [reflexivity | apply seq_sym, S3]. }
  clear rho' Hd0; destruct Hd as (rho' & delta1 & Hd & S1).
  pose proof (H m sigma) as T; rewrite Hc, Hd in T.
  destruct T as (xi & tau & EA & Sd & _).
  intros m'; destruct (le_ge_dec m m') as [L | L].
  - pose proof (Mc _ _ L sigma) as Lc; pose proof (Md _ _ L sigma) as Ld.
    rewrite Hc in Lc; rewrite Hd in Ld.
    destruct (rle_code_inv _ _ _ _ Lc) as (rho2 & delta2 & Ec & Dc).
    destruct (rle_code_inv _ _ _ _ Ld) as (rho3 & delta3 & Ed & Dd).
    pose proof (H m' sigma) as T'; rewrite Ec, Ed in T'.
    destruct T' as (z & tau' & EA' & Sd' & R').
    exists z, tau'; split; [exact EA' | split].
    + intros i; rewrite <- (S1 i), (Dd i), <- (Sd' i); unfold dcomp.
      apply dsubst_ext; intros n; apply Dc.
    + intros k s; unfold cat, ccode_env; rewrite Ec, Ed; apply R'.
  - pose proof (Md _ _ L sigma) as Ld; rewrite Hd in Ld.
    destruct (d m' sigma) as [| | | | | | | A3 rho3 delta3 |] eqn:Ed; simpl in Ld;
      try discriminate; try contradiction.
    + destruct Ld as (<- & Dd & _).
      pose proof (H m' sigma) as T'; rewrite Ed in T'.
      destruct (rsim_code_inv_r _ _ _ _ T') as (A2 & rho2 & delta2 & z & tau' & Ec & EA' & R' & Sd').
      pose proof (Mc _ _ L sigma) as Lc; rewrite Ec, Hc in Lc.
      destruct Lc as (-> & Dc & _).
      exists z, tau'; split; [exact EA' | split].
      * intros i; rewrite <- (S1 i), <- (Dd i), <- (Sd' i); unfold dcomp.
        apply dsubst_ext; intros n; symmetry; apply Dc.
      * intros k s; unfold cat, ccode_env; rewrite Ec, Ed; apply R'.
    + pose proof (H m' sigma) as T'; rewrite Ed in T'; apply rsim_bot_inv in T'.
      exists xi, tau; split; [exact EA | split; [intros i; rewrite <- (S1 i); apply Sd |]].
      intros k s; unfold cat, ccode_env; rewrite T', Ed; reflexivity.
Qed.

(** A closure is at its head when a similar one is. *)
Lemma lhead_sim A rho delta A' rho' delta' :
  cclo_sim A rho delta A' rho' delta' -> lhead A rho delta <-> lhead A' rho' delta'.
Proof.
  intros H; pose proof (cclo_sim_head _ _ _ _ _ _ H) as Hh.
  destruct A, A'; simpl in Hh; try contradiction; cbn [lhead]; try tauto.
  - rewrite (proj1 (cclo_sim_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ H)); reflexivity.
  - pose proof (cclo_sim_el _ _ _ _ _ _ H) as E; split; intros Hl A1 d1 Hc.
    + destruct (ccode_sim_r _ _ _ _ _ E Hc) as (A2 & d2 & _ & _ & Hc2 & _); exact (Hl _ _ Hc2).
    + destruct (ccode_sim _ _ _ _ _ E Hc) as (A2 & d2 & _ & _ & Hc2 & _); exact (Hl _ _ Hc2).
Qed.

(** * Examples *)

(** A computation reads a neutral code exactly when a similar one does. *)
Example ccne_sim_refl c sigma e : ccne c sigma e -> ccne c sigma e.
Proof. intros H; exact (proj1 (ccne_sim c c sigma e (csim_refl c)) H). Qed.
