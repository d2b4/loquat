(** The closures of neutral readings of similar computations in C3's
    completeness model, toward the invariance of NbeSim.v: a neutral
    reading of a regular computation and the similar reading of a
    similar regular computation give similar closures (NbeSimClo.v),
    with the neutrals' environments, at every fuel.

    Source: Written here, following C2's NbeSimNe.v (CartesianGlue),
    unchanged but for the circle's stuck composition among the
    readings, and through it C1c's NbeSimClo.v (CartesianPiSigma), its
    section on neutral readings, with the readings of Glue types; split from NbeSimClo.v for the line
    guideline.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeSimClo, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.CartesianCircle Require Export NbeSimClo.

(** * Neutral readings of similar computations *)

Lemma rsim_ne_inv_r a A' rho' delta' e :
  rsim a (RNe A' rho' delta' e) ->
  exists A rho delta xi tau, a = RNe A rho delta e /\
    A = ty_ren xi (ty_dsubst tau A') /\ env_sim xi rho rho' /\ seq (dcomp delta tau) delta'.
Proof.
  destruct a as [| A rho delta e0 | | | | | |]; simpl; try discriminate; try contradiction.
  intros (-> & xi & tau & HA & Hd & Hr); exists A, rho, delta, xi, tau; auto.
Qed.

Lemma rsim_bot_inv a : rsim a RBot -> a = RBot.
Proof. destruct a; simpl; try discriminate; try contradiction; reflexivity. Qed.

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
    destruct (c m' sigma) as [| A2 rho2 delta2 e2 | | | | | |] eqn:Ec; try contradiction.
    destruct (d m' sigma) as [| A3 rho3 delta3 e3 | | | | | |] eqn:Ed; try contradiction.
    destruct Lc as (<- & Dc & _ & _); destruct Ld as (<- & Dd & _ & _).
    pose proof (H m' sigma) as T'; rewrite Ec, Ed in T'.
    destruct T' as (_ & z & tau' & EA' & Sd' & R').
    exists z, tau'; split; [exact EA' | split].
    + intros i; rewrite (Dd i); rewrite <- (Sd' i); unfold dcomp.
      apply dsubst_ext; intros n; apply Dc.
    + intros k s; unfold cat, cne_env; rewrite Ec, Ed; apply R'.
  - pose proof (Md _ _ L sigma) as Ld; rewrite Hd in Ld.
    destruct (d m' sigma) as [t | A3 rho3 delta3 e3 | | | | | |] eqn:Ed; simpl in Ld;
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
