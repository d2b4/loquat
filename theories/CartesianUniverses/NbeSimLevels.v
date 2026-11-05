(** C4's completeness model under similarity at every level
    (NbePerSim.v): the relation at a universe respects similarity in
    either direction, so the relations at the universes of every level
    do, and a derivation of [teq] moves to similar closures. Part
    (n3d6b2) of C4's Norm (docs/plans/c4-norm.md).
    Part (n3d8e2) adds [unat] at similar computations ([unat_sim]),
    and part (n3d8g7c4a2b1c2b2) its clause at a neutral code, through
    closures under environments holding similar computations
    ([dclo_one]); part (n3d8g7c5b2b2a) adds the Kan clause of
    NbeKanClause.v at similar computations ([ukan_sim]), and part
    (n3d8h1b) the clause at the decodings ([ukel_sim]).

    Source: Written here, following C3's NbeSim.v (CartesianCircle),
    whose universe-free [cper] needs no such induction; the induction on
    the level follows [uels_cof] (NbeCofLevels.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerSim, CartesianUniverses.NbePerLaws,
    CartesianUniverses.SyntaxLaws, CartesianUniverses.ContextLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import NbePerLaws SyntaxLaws ContextLaws.
From Loquat.CartesianUniverses Require Export NbePerSim.

(** * The universe *)

Section Univ.

Variable l : nat.

Hypothesis U_sim : forall j, j < l -> csimx (uels l j).

Let U_creg : forall j, j < l -> forall c c', uels l j c c' -> creg c /\ creg c' :=
  fun j _ => uels_creg l j.

(** Codes related at a universe stay related at similar computations,
    which read similar codes, with their decodings moved by
    [teq_sim]. *)
Lemma univ_rel_sim : csimx (univ_rel (teq l)).
Proof.
  intros b c c' d d' (Cc & Cc' & H) Ed Ed' Rd Rd'; split; [exact Rd | split; [exact Rd' |]]; intros xi sigma.
  destruct (H xi sigma) as [(e & He & He') | (A & d1 & A' & d1' & R & Hc & Hc' & D)].
  - left; exists e; split; [apply (dccne _ _ _ _ _ Ed), He | apply (dccne _ _ _ _ _ Ed'), He'].
  - destruct (dcode _ _ _ _ _ _ Ed Hc) as (A2 & d2 & Hd).
    destruct (dcode _ _ _ _ _ _ Ed' Hc') as (A2' & d2' & Hd').
    right; exists A2, d2, A2', d2', R; split; [exact Hd | split; [exact Hd' |]].
    apply (proj1 (teq_sim l (uels l) U_creg U_sim _ _ _ _ _ _ _ D
                    (cereg_ren xi _ (cereg_code _ sigma Cc)) (cereg_ren xi _ (cereg_code _ sigma Cc'))) b);
      [apply cereg_ren, cereg_code, Rd | apply cereg_ren, cereg_code, Rd' | |];
      apply dclo_ren, dclo_code; assumption.
Qed.

(** Similar computations read back alike at a universe. *)
Lemma urb_sim j c d t : csim c d -> urb j c t <-> urb j d t.
Proof.
  intros H; split; intros (m & E); exists m;
    [rewrite <- (readback_sim _ _ _ _ _ _ (H m)) | rewrite (readback_sim _ _ _ _ _ _ (H m))]; exact E.
Qed.

Lemma urb_dsim j b c d t : dsim b d c -> urb j c t -> urb j d t.
Proof. destruct b; simpl; intros H; [apply (proj2 (urb_sim _ _ _ _ H)) | apply (proj1 (urb_sim _ _ _ _ H))]. Qed.

(** The codes of a computation persist and are natural at a similar
    one, which reads similar codes, with their decodings moved by
    [teq_sim]. *)
(** Closures under environments holding only similar computations are
    similar. *)
Lemma dclo_one b A c d : dsim b c d -> dclo b A (fun _ => c) dvar A (fun _ => d) dvar.
Proof.
  destruct b; intros H m; exists (fun k => k), dvar;
    (split; [rewrite ty_dsubst_id, ty_ren_id; reflexivity | split; [intros i; reflexivity | intros k; apply H]]).
Qed.

Lemma unat_sim b c d : creg c -> creg d -> dsim b d c -> unat (teq l) c -> unat (teq l) d.
Proof.
  intros Cc Cd Ed (P & N & Q); split; [| split].
  - intros sigma B1 e1 K s; destruct (dcode_r _ _ _ _ _ _ Ed K) as (A1 & d1 & H1).
    exact (dcread _ _ _ _ Ed (P _ _ _ H1 s)).
  - intros xi sigma s B1 e1 B2 e2 K1 K2.
    destruct (dcode_r _ _ _ _ _ _ Ed K1) as (A1 & d1 & H1).
    destruct (dcode_r _ _ _ _ _ _ Ed K2) as (A2 & d2 & H2).
    destruct (N xi _ _ _ _ _ _ H1 H2) as (R & D); exists R.
    apply (proj1 (teq_sim l (uels l) U_creg U_sim _ _ _ _ _ _ _ D ltac:(reg) ltac:(reg)) b);
      [reg | reg | apply dclo_ren, (dclo_code _ _ _ _ _ _ _ _ Cd Cc Ed K2 H2)
      | apply dclo_kripke, (dclo_code _ _ _ _ _ _ _ _ Cd Cc Ed K1 H1)].
  - intros xi sigma s B1 e1 y K1 Ky; destruct (dcode_r _ _ _ _ _ _ Ed K1) as (A1 & d1 & H1).
    destruct (P _ _ _ H1 s) as [(A2 & d2 & H2) | (x & Hx)];
      [destruct (dcode _ _ _ _ _ _ Ed H2) as (A3 & d3 & K3); destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cd) Ky K3) |].
    destruct (Q xi _ _ _ _ _ H1 Hx) as (R & D); exists R.
    apply (proj1 (teq_sim l (uels l) U_creg U_sim _ _ _ _ _ _ _ D
                    (fun _ => creg_ren _ _ (creg_shift _ _ Cc)) ltac:(reg)) b);
      [exact (fun _ => creg_ren _ _ (creg_shift _ _ Cd)) | reg
      | apply dclo_one, dsim_ren, dsim_shift, Ed
      | apply dclo_kripke, (dclo_code _ _ _ _ _ _ _ _ Cd Cc Ed K1 H1)].
Qed.

(** The Kan clause of a computation holds at a similar one, in either
    direction. *)
Lemma ukan_sim E b c d : dsim b d c -> ukan E c -> ukan E d.
Proof.
  intros Ed; apply ukan_csame; intros xi s.
  destruct b; [apply csame_sym |]; apply csame_sim; exact (dsim_ren _ _ _ _ (dsim_shift _ _ _ _ Ed)).
Qed.

(** The clause at the decodings of a regular computation holds at a
    similar one, in either direction, which reads codes at the same
    stages, with similar closures. *)
Lemma ucl_sim E b c d : creg c -> creg d -> dsim b d c -> ucl E c -> ucl E d.
Proof.
  intros Cc Cd Ed K A1 d1 H A rho delta S; destruct b.
  - destruct (ccode_sim _ _ _ _ _ Ed H) as (A2 & d2 & xi & tau & H2 & _ & _).
    apply (K _ _ H2), (clsame_trans _ _ _ _ _ _ _ _ _ (clsame_sym _ _ _ _ _ _ (clsame_sim _ _ _ _ _ _
      (cereg_code _ _ Cd) (cereg_code _ _ Cc) (cclo_sim_code _ _ _ _ _ _ _ Cd Cc Ed H H2))) S).
  - destruct (ccode_sim_r _ _ _ _ _ Ed H) as (A2 & d2 & xi & tau & H2 & _ & _).
    apply (K _ _ H2), (clsame_trans _ _ _ _ _ _ _ _ _ (clsame_sim _ _ _ _ _ _
      (cereg_code _ _ Cc) (cereg_code _ _ Cd) (cclo_sim_code _ _ _ _ _ _ _ Cc Cd Ed H2 H)) S).
Qed.

Lemma ukel_sim E b c d : creg c -> creg d -> dsim b d c -> ukel E c -> ukel E d.
Proof.
  intros Cc Cd Ed K xi s; apply (ucl_sim _ b _ _ (creg_ren _ _ (creg_shift _ _ Cc))
    (creg_ren _ _ (creg_shift _ _ Cd)) (dsim_ren _ _ _ _ (dsim_shift _ _ _ _ Ed)) (K xi s)).
Qed.

(** Codes that read back alike as well, and whose codes persist and are
    natural. *)
Lemma urel_sim : csimx (urel l (teq l)).
Proof.
  intros b c c' d d' (H & B & Nc & Nc' & K) Ed Ed' Rd Rd'; split; [exact (univ_rel_sim _ _ _ _ _ H Ed Ed' Rd Rd') |].
  split; [| split; [exact (unat_sim _ _ _ (proj1 H) Rd Ed Nc) | split; [exact (unat_sim _ _ _ (proj1 (proj2 H)) Rd' Ed' Nc') |]]].
  2:{ intros S; split; [exact (ukan_sim _ _ _ _ Ed (proj1 (K S))) | exact (ukan_sim _ _ _ _ Ed' (proj2 (K S)))]. }
  intros xi sigma; destruct (B xi sigma) as (t & Ht & Ht'); exists t; split;
    [exact (urb_dsim _ _ _ _ _ (dsim_ren _ _ _ _ (dsim_shift _ _ _ _ Ed)) Ht)
    | exact (urb_dsim _ _ _ _ _ (dsim_ren _ _ _ _ (dsim_shift _ _ _ _ Ed')) Ht')].
Qed.

End Univ.

(** * At every level *)

Theorem uels_sim l j : j < l -> csimx (uels l j).
Proof.
  revert j; induction l as [| l IH]; intros j Hj; [lia |].
  cbn [uels]; destruct (Nat.eqb_spec j l) as [-> | Hne].
  - apply urel_sim; intros i Hi; apply IH, Hi.
  - apply IH; lia.
Qed.

Corollary teq_sim_lvl l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  (forall b X rX dX X' rX' dX', cereg rX -> cereg rX' ->
     dclo b X rX dX A rho delta -> dclo b X' rX' dX' A' rho' delta' ->
     teq l X rX dX X' rX' dX' R) /\ csimx R.
Proof. apply teq_sim; [intros j _; apply uels_creg | intros j Hj; apply (uels_sim l j Hj)]. Qed.

(** * Examples *)

(** The codes of the types of the level [0] are related to similar
    codes. *)
Example univ_rel_0_sim : csimx (univ_rel (teq 0)).
Proof. apply univ_rel_sim; intros j Hj; lia. Qed.
