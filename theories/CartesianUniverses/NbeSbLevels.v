(** C4's completeness model along computations related up to a
    substitution of terms (NbePerSb.v) at every level: the relation at a
    universe respects [csb] in either direction, so the relations at the
    universes of every level do, and a derivation of [teq] moves to
    closures related by [cclo_sb]. Part (n3d8h3c4d) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeSimLevels.v, with the
    readback clauses of [eval_sub] and [eval_sup] in place of
    [readback_sim].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerSb, CartesianUniverses.NbePerLaws,
    CartesianUniverses.Fuel, CartesianUniverses.SyntaxLaws,
    CartesianUniverses.ContextLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import NbePerLaws Fuel SyntaxLaws ContextLaws.
From Loquat.CartesianUniverses Require Export NbePerSb.

(** * Readings *)

Lemma dsb_cread b c d sigma : dsb b c d -> cread d sigma -> cread c sigma.
Proof.
  intros H [(A & e & K) | (x & K)]; [left; apply (dsb_code _ _ _ _ _ _ H K) | right].
  exists x; apply (proj2 (dsb_ccne _ _ _ _ _ H)), K.
Qed.

(** Closures related in a direction are related by [clsame]. *)
Lemma dcb_clsame b A rho delta A' rho' delta' :
  dcb b A rho delta A' rho' delta' -> clsame A rho delta A' rho' delta'.
Proof. destruct b; intros H; [apply clsame_sb, H | apply clsame_sym, clsame_sb, H]. Qed.

(** Closures under environments holding only related computations are
    related. *)
Lemma dcb_one b A c d : dsb b c d -> dcb b A (fun _ => c) dvar A (fun _ => d) dvar.
Proof.
  assert (K : forall c0 d0, csb c0 d0 -> cclo_sb A (fun _ => c0) dvar A (fun _ => d0) dvar).
  { intros c0 d0 H; pose proof H as (C0 & D0 & _); split; [intros _; exact C0 | split; [intros _; exact D0 | split]];
      intros m; exists var, dvar.
    - destruct (csb_sub _ _ m H) as (m1 & H1); exists m1.
      split; [symmetry; apply ty_subst_id_dvar | split; [apply dcomp_id_r |]].
      apply env_sub_vars; intros k; apply H1; lia.
    - destruct (csb_sup _ _ m H) as (m1 & H1); exists m1.
      split; [symmetry; apply ty_subst_id_dvar | split; [apply dcomp_id_r |]].
      apply env_sup_vars; intros k; apply H1; lia. }
  destruct b; apply K.
Qed.

(** Related computations read back alike at a universe: at the fuels
    [eval_sub] and [eval_sup] give, moved up by monotonicity. *)
Lemma urb_sb j c d t : csb c d -> urb j c t <-> urb j d t.
Proof.
  intros Hc; pose proof Hc as (Cc & Cd & _); split; intros (m & E).
  - destruct (csb_sub _ _ m Hc) as (m1 & H1).
    destruct (eval_sub m m (le_n _)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hrb & _).
    pose proof (Hrb (TU j) var dvar (fun _ => vbot) (fun _ => vbot) dvar dvar (c m) (d (m + m1)) t
                  (fun _ _ _ _ => eq_refl) (env_sub_id _ _ _) (dcomp_id_r _) (proj2 Cc m)
                  (H1 (m + m1) ltac:(lia)) E) as K.
    exists (m + m1); revert K; apply readback_le; [lia | intros k; apply vle_refl | apply seq_refl | apply vle_refl].
  - destruct (csb_sup _ _ m Hc) as (m1 & H1).
    destruct (eval_sup m m) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hrb & _).
    pose proof (Hrb (TU j) var dvar (fun _ => vbot) (fun _ => vbot) dvar dvar (d m) (c (m + S m + m1)) t
                  (fun _ _ _ _ => eq_refl) (fun _ _ => rsup_refl _ _) (dcomp_id_r _) (proj2 Cc _)
                  (H1 (m + S m + m1) ltac:(lia)) E) as K.
    exists (m + S m + m1); revert K; apply readback_le; [lia | intros k; apply vle_refl | apply seq_refl | apply vle_refl].
Qed.

Lemma urb_dsb j b c d t : dsb b d c -> urb j c t -> urb j d t.
Proof. destruct b; simpl; intros H; [apply (proj2 (urb_sb _ _ _ _ H)) | apply (proj1 (urb_sb _ _ _ _ H))]. Qed.

(** * The universe *)

Section Univ.

Variable l : nat.

Hypothesis U_sb : forall j, j < l -> csbx (uels l j).

Let U_creg : forall j, j < l -> forall c c', uels l j c c' -> creg c /\ creg c' :=
  fun j _ => uels_creg l j.

(** Codes related at a universe stay related at related computations,
    which read related codes, with their decodings moved by [teq_sb]. *)
Lemma univ_rel_sb : csbx (univ_rel (teq l)).
Proof.
  intros b c c' d d' (Cc & Cc' & H) Ed Ed' Rd Rd'; split; [exact Rd | split; [exact Rd' |]]; intros xi sigma.
  destruct (H xi sigma) as [(e & He & He') | (A & d1 & A' & d1' & R & Hc & Hc' & D)].
  - left; exists e; split; [apply (proj2 (dsb_ccne _ _ _ _ _ Ed)), He | apply (proj2 (dsb_ccne _ _ _ _ _ Ed')), He'].
  - destruct (dsb_code _ _ _ _ _ _ Ed Hc) as (A2 & d2 & Hd).
    destruct (dsb_code _ _ _ _ _ _ Ed' Hc') as (A2' & d2' & Hd').
    right; exists A2, d2, A2', d2', R; split; [exact Hd | split; [exact Hd' |]].
    apply (proj1 (teq_sb l (uels l) U_creg U_sb _ _ _ _ _ _ _ D
                    (cereg_ren xi _ (cereg_code _ sigma Cc)) (cereg_ren xi _ (cereg_code _ sigma Cc'))) b);
      [apply cereg_ren, cereg_code, Rd | apply cereg_ren, cereg_code, Rd' | |];
      apply dcb_ren, dcb_code; assumption.
Qed.

(** The codes of a computation persist and are natural at a related
    one, which reads related codes, with their decodings moved by
    [teq_sb]. *)
Lemma unat_sb b c d : creg c -> creg d -> dsb b d c -> unat (teq l) c -> unat (teq l) d.
Proof.
  intros Cc Cd Ed (P & N & Q & Hh).
  pose proof (dsb_flip _ _ _ Ed) as Ec.
  split; [| split; [| split; [| exact (cheads_dsb _ _ _ Ed Hh)]]].
  - intros sigma B1 e1 K s; destruct (dsb_code _ _ _ _ _ _ Ec K) as (A1 & d1 & H1).
    exact (dsb_cread _ _ _ _ Ed (P _ _ _ H1 s)).
  - intros xi sigma s B1 e1 B2 e2 K1 K2.
    destruct (dsb_code _ _ _ _ _ _ Ec K1) as (A1 & d1 & H1).
    destruct (dsb_code _ _ _ _ _ _ Ec K2) as (A2 & d2 & H2).
    destruct (N xi _ _ _ _ _ _ H1 H2) as (R & D); exists R.
    apply (proj1 (teq_sb l (uels l) U_creg U_sb _ _ _ _ _ _ _ D ltac:(reg) ltac:(reg)) b);
      [reg | reg | apply dcb_ren, (dcb_code _ _ _ _ _ _ _ _ Cd Cc Ed K2 H2)
      | apply dcb_kripke, (dcb_code _ _ _ _ _ _ _ _ Cd Cc Ed K1 H1)].
  - intros xi sigma s B1 e1 y K1 Ky; destruct (dsb_code _ _ _ _ _ _ Ec K1) as (A1 & d1 & H1).
    destruct (P _ _ _ H1 s) as [(A2 & d2 & H2) | (x & Hx)];
      [destruct (dsb_code _ _ _ _ _ _ Ed H2) as (A3 & d3 & K3); destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cd) Ky K3) |].
    destruct (Q xi _ _ _ _ _ H1 Hx) as (R & D); exists R.
    apply (proj1 (teq_sb l (uels l) U_creg U_sb _ _ _ _ _ _ _ D
                    (fun _ => creg_ren _ _ (creg_shift _ _ Cc)) ltac:(reg)) b);
      [exact (fun _ => creg_ren _ _ (creg_shift _ _ Cd)) | reg
      | apply dcb_one, dsb_ren, dsb_shift, Ed
      | apply dcb_kripke, (dcb_code _ _ _ _ _ _ _ _ Cd Cc Ed K1 H1)].
Qed.

(** The clause at the decodings of a regular computation holds at a
    related one, in either direction, which reads codes at the same
    stages, with related closures. *)
Lemma ucl_sb E b c d : creg c -> creg d -> dsb b d c -> ucl E c -> ucl E d.
Proof.
  intros Cc Cd Ed K A1 d1 H A rho delta S.
  destruct (dsb_code _ _ _ _ _ _ (dsb_flip _ _ _ Ed) H) as (A2 & d2 & H2).
  apply (K _ _ H2), (clsame_trans _ _ _ _ _ _ _ _ _
    (clsame_sym _ _ _ _ _ _ (dcb_clsame _ _ _ _ _ _ _ (dcb_code _ _ _ _ _ _ _ _ Cd Cc Ed H H2))) S).
Qed.

Lemma ukel_sb E b c d : creg c -> creg d -> dsb b d c -> ukel E c -> ukel E d.
Proof.
  intros Cc Cd Ed K xi s; apply (ucl_sb _ b _ _ (creg_ren _ _ (creg_shift _ _ Cc))
    (creg_ren _ _ (creg_shift _ _ Cd)) (dsb_ren _ _ _ _ (dsb_shift _ _ _ _ Ed)) (K xi s)).
Qed.

(** Codes that read back alike as well, and whose codes persist and are
    natural. *)
Lemma urel_sb : csbx (urel l (teq l)).
Proof.
  intros b c c' d d' (H & B & Nc & Nc' & K) Ed Ed' Rd Rd'; split; [exact (univ_rel_sb _ _ _ _ _ H Ed Ed' Rd Rd') |].
  split; [| split; [exact (unat_sb _ _ _ (proj1 H) Rd Ed Nc) | split; [exact (unat_sb _ _ _ (proj1 (proj2 H)) Rd' Ed' Nc') |]]].
  2:{ split; [exact (ukel_sb _ _ _ _ (proj1 H) Rd Ed (proj1 K)) | exact (ukel_sb _ _ _ _ (proj1 (proj2 H)) Rd' Ed' (proj2 K))]. }
  intros xi sigma; destruct (B xi sigma) as (t & Ht & Ht'); exists t; split;
    [exact (urb_dsb _ _ _ _ _ (dsb_ren _ _ _ _ (dsb_shift _ _ _ _ Ed)) Ht)
    | exact (urb_dsb _ _ _ _ _ (dsb_ren _ _ _ _ (dsb_shift _ _ _ _ Ed')) Ht')].
Qed.

End Univ.

(** * At every level *)

Theorem uels_sb l j : j < l -> csbx (uels l j).
Proof.
  revert j; induction l as [| l IH]; intros j Hj; [lia |].
  cbn [uels]; destruct (Nat.eqb_spec j l) as [-> | Hne].
  - apply urel_sb; intros i Hi; apply IH, Hi.
  - apply IH; lia.
Qed.

Corollary teq_sb_lvl l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  (forall b X rX dX X' rX' dX', cereg rX -> cereg rX' ->
     dcb b X rX dX A rho delta -> dcb b X' rX' dX' A' rho' delta' ->
     teq l X rX dX X' rX' dX' R) /\ csbx R.
Proof. apply teq_sb; [intros j _; apply uels_creg | intros j Hj; apply (uels_sb l j Hj)]. Qed.

(** * Examples *)

(** The codes of the types of the level [0] are related to related
    codes. *)
Example univ_rel_0_sb : csbx (univ_rel (teq 0)).
Proof. apply univ_rel_sb; intros j Hj; lia. Qed.
