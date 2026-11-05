(** C4's completeness model under similarity (NbePer.v, NbeSimDir.v): a
    derivation of [teq_] moves, with the same relation, to closures
    similar to its own in either direction, and that relation holds of
    regular computations similar in either direction to related ones,
    given that the relations at the universes below the level are
    regular and do the same: NbePerMove.v's [teq_move] at the laws of
    NbeSimDir.v. Part (n3d6b2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's NbeSim.v and NbeSimGlue.v
    (CartesianCircle), whose [cper_cteq_sim] proves the same of [cper]
    and [cteq] by induction on the type, as an equivalence. Departures:
    here the proof is by induction on [teq_] (NbePerMove.v), as
    [teq_cof] (NbePerCof.v), with the direction of similarity as an
    index (NbeSimDir.v) in place of the two sides of an equivalence; and
    the derivations at codes move to the decodings of the similar codes
    that the similar computations read.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerMove, CartesianUniverses.NbeSimDir,
    Stdlib.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export NbePerMove NbeSimDir.

(** A relation respects similarity when it holds of regular
    computations similar, in either direction, to related ones. *)
Definition csimx (R : crel) : Prop := dresp dsim R.

Lemma csimx_releq R R' : releq R R' -> csimx R' -> csimx R.
Proof. apply dresp_releq. Qed.

Lemma csimx_iff R b c c' d d' : csimx R -> creg c -> creg c' -> creg d -> creg d' ->
  dsim b d c -> dsim b d' c' -> R c c' <-> R d d'.
Proof. apply (dresp_iff dsim dsim_flip). Qed.

Lemma dsim_refl_reg b c : creg c -> dsim b c c.
Proof. intros _; apply dsim_refl. Qed.

Lemma dclo_refl_reg b A rho delta : cereg rho -> dclo b A rho delta A rho delta.
Proof. intros _; apply dclo_refl. Qed.

Lemma dclo_ccons_reg b A x y rho delta : cereg rho -> dsim b x y ->
  dclo b A (ccons x rho) delta A (ccons y rho) delta.
Proof. intros _; apply dclo_ccons. Qed.

Lemma dcnf b c d sigma t : dsim b c d -> cnf c sigma t <-> cnf d sigma t.
Proof. destruct b; intros H; [| symmetry]; apply cnf_sim, H. Qed.

(** The neutral reading of the other side, at the same fuel. *)
Lemma dclo_cne_some b c d sigma m A rho delta e :
  creg c -> creg d -> dsim b c d -> c m sigma = RNe A rho delta e ->
  exists m' A' rho' delta', d m' sigma = RNe A' rho' delta' e /\
    dclo b A (cne_env c sigma) delta A' (cne_env d sigma) delta'.
Proof. intros Cc Cd H E; exists m; exact (dclo_cne _ _ _ _ _ _ _ _ _ Cc Cd H E). Qed.

(** Codes of the other side, in the direction that a hypothesis gives. *)
Lemma dcode_r b c d sigma A delta : dsim b c d -> ccode c sigma A delta ->
  exists A' delta', ccode d sigma A' delta'.
Proof. exact (dm_code_r dsim dsim_flip dcode b c d sigma A delta). Qed.

Lemma dcread b c d sigma : dsim b c d -> cread d sigma -> cread c sigma.
Proof. exact (dm_cread dsim dccne dcode b c d sigma). Qed.

Section Sim.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_sim : forall j, j < l -> csimx (U j).

Theorem teq_sim A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  (forall b X rX dX X' rX' dX', cereg rX -> cereg rX' ->
     dclo b X rX dX A rho delta -> dclo b X' rX' dX' A' rho' delta' ->
     teq_ l U X rX dX X' rX' dX' R) /\ csimx R.
Proof.
  exact (teq_move dsim dclo dsim_refl_reg dsim_flip dsim_shift dsim_ren dsim_capp dsim_fst dsim_snd
    dsim_snd_at dsim_papp dclo_refl_reg dclo_kripke dclo_shift dclo_ren dclo_head dclo_pi_dom dclo_pi_cod
    dclo_sigma_fst dclo_sigma_snd dclo_path_line dclo_path_ends dclo_glue_T dclo_glue_B dclo_glue_dec
    dclo_unglue dclo_glue_f dclo_glue_equiv dclo_el dclo_reflect dclo_ccons_reg dccne dcnf dcode dclo_code
    cheads_dsim dclo_cne_some dlhead bool_rel_dsim s1_rel_dsim l U U_creg U_sim A rho delta A' rho' delta' R).
Qed.

End Sim.
