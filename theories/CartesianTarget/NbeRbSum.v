(** Readback, eventual definedness and type readback in C5's
    completeness model at sums. At the identity stage, related
    computations are the same injection with related payloads, which
    read back to the injection of the payload's readback, or the same
    neutral, which reads back to itself; their readings there are
    defined, and a sum reads back from its parts' type readbacks. A part
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeRbSigma.v
    (CartesianUniverses), its readback at [Σ], whose header gives the
    sources. Departure: C4 has no sums. Readback at a sum reads the
    head at the identity stage, so the part's readback is taken at the
    closures under the identity renaming and stage, where the motive
    gives it.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianTarget Require Import NbeShiftLaws NbeRegularRead.
From Loquat.CartesianTarget Require Export NbeReflectSum.

(** * Injections and neutrals at the identity stage *)

(** The injection for a part of a sum. *)
Definition sinj (b : bool) : tm -> tm := spart b tinl tinr.

(** [c] reads, at the identity stage, the injection into a part. *)
Definition cpart (b : bool) (c : comp) : Prop := spart b (cinl c) (cinr c).

Lemma cpart_ext b c d : comp_eq c d -> cpart b c -> cpart b d.
Proof. destruct b; [apply cinl_ext | apply cinr_ext]. Qed.

(** A regular computation equals its shift by the identity stage under
    the identity renaming. *)
Lemma comp_eq_ren_id_dvar c : creg c -> comp_eq (cren (fun n => n) (comp_shift dvar c)) c.
Proof.
  intros Rc m s; eapply req_trans; [apply rd_ren_id |].
  apply rrel_req, (proj2 Rc), dcomp_id_r.
Qed.

(** * Readback of injections and neutrals *)

(** An injection reads back to the injection of its payload's
    readback. *)
Lemma readback_sum n A B rho delta v : readback (S n) (TSum A B) rho delta v =
  match v dvar with
  | RInl _ => match readback n A rho delta (vout v) with Some t => Some (tinl t) | None => None end
  | RInr _ => match readback n B rho delta (vout v) with Some t => Some (tinr t) | None => None end
  | RNe _ _ _ e => Some e
  | RBot => None
  | _ => Some abort
  end.
Proof. reflexivity. Qed.

Lemma crb_part b A B rho delta c t : cenv_mono rho -> creg c -> cpart b c ->
  crb (spart b A B) rho delta (cout c) t -> crb (TSum A B) rho delta c (sinj b t).
Proof.
  intros Mr Rc Hb (m1 & E1).
  pose proof (proj1 Rc) as Mc.
  assert (Mo : cmono (cout c)) by exact (proj1 (creg_out _ Rc)).
  destruct b; destruct Hb as (m0 & H0); set (k := Nat.max m0 m1);
    exists (S k); rewrite readback_sum;
    assert (E2 : readback k (spart _ A B) (cat rho (S k)) delta (vout (c (S k))) = Some t)
      by exact (readback_le m1 k _ (cat rho m1) (cat rho (S k)) delta delta _ _ _ ltac:(lia)
                  ltac:(intros j; apply Mr; lia) (seq_refl _) (Mo m1 (S k) ltac:(lia)) E1).
  - pose proof (is_rinl_le rle_order _ _ (Mc m0 (S k) ltac:(lia) dvar) H0) as H1.
    destruct (c (S k) dvar) eqn:Ec; try discriminate H1; simpl in E2; rewrite E2; reflexivity.
  - pose proof (is_rinr_le rle_order _ _ (Mc m0 (S k) ltac:(lia) dvar) H0) as H1.
    destruct (c (S k) dvar) eqn:Ec; try discriminate H1; simpl in E2; rewrite E2; reflexivity.
Qed.

(** A computation that reads a neutral at the identity stage reads back
    to it. *)
Lemma crb_neut A B rho delta c e : creg c -> cneut c e -> crb (TSum A B) rho delta c e.
Proof.
  intros Rc (m & A1 & rho1 & delta1 & H); exists (S m); simpl.
  pose proof (proj1 Rc m (S m) ltac:(lia) dvar) as L; rewrite H in L.
  destruct (rle_ne_inv _ _ _ _ _ L) as (rho2 & delta2 & -> & _); reflexivity.
Qed.

(** * Readback, definedness and type readback at sums *)

Section Sum.

Variables (RA RB : (nat -> nat) -> stage -> crel) (R : crel) (P : comp -> comp -> Prop).

Hypothesis HR : releq R (fun c c' => creg c /\ creg c' /\
  (forall xi sigma, sum_at (RA xi sigma) (RB xi sigma)
     (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\ P c c').

Lemma crb_sum A B rho delta A' B' rho' delta' : cereg rho -> cereg rho' ->
  crb_at A (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta)
    A' (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta') (RA (fun n => n) dvar) ->
  crb_at B (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta)
    B' (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta') (RB (fun n => n) dvar) ->
  crb_at (TSum A B) rho delta (TSum A' B') rho' delta' R.
Proof.
  intros Gr Gr' BA BB c c' Hc; apply HR in Hc as (Rc & Rc' & Hs & _).
  pose proof (comp_eq_ren_id_dvar _ Rc) as Ec. pose proof (comp_eq_ren_id_dvar _ Rc') as Ec'.
  assert (Hp : forall b X X' t, cpart b (cren (fun n => n) (comp_shift dvar c)) ->
            cpart b (cren (fun n => n) (comp_shift dvar c')) ->
            crb X (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta)
              (cout (cren (fun n => n) (comp_shift dvar c))) t ->
            crb X' (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta')
              (cout (cren (fun n => n) (comp_shift dvar c'))) t ->
            X = spart b A B -> X' = spart b A' B' ->
            exists u, crb (TSum A B) rho delta c u /\ crb (TSum A' B') rho' delta' c' u).
  { intros b X X' t L L' Ht Ht' -> ->; exists (sinj b t); split.
    - apply crb_part; [exact (cereg_mono _ Gr) | exact Rc | exact (cpart_ext _ _ _ Ec L) |].
      exact (crb_move _ _ _ _ _ _ _ _ (ceenv_ren_id_shift _ Gr) (dcomp_id_l _) (comp_eq_out _ _ Ec) Ht).
    - apply crb_part; [exact (cereg_mono _ Gr') | exact Rc' | exact (cpart_ext _ _ _ Ec' L') |].
      exact (crb_move _ _ _ _ _ _ _ _ (ceenv_ren_id_shift _ Gr') (dcomp_id_l _) (comp_eq_out _ _ Ec') Ht'). }
  destruct (Hs (fun n => n) dvar) as (_ & _ & [(L & L' & H) | [(L & L' & H) | (e & N & N')]]).
  - destruct (BA _ _ H) as (t & Ht & Ht'); exact (Hp true _ _ t L L' Ht Ht' eq_refl eq_refl).
  - destruct (BB _ _ H) as (t & Ht & Ht'); exact (Hp false _ _ t L L' Ht Ht' eq_refl eq_refl).
  - apply cneut_sum_cneut in N, N'.
    exists e; split; apply crb_neut; first [assumption | eapply cneut_ext; eassumption].
Qed.

Lemma cdef_sum : cdef_at R.
Proof.
  intros c c' Hc sigma; apply HR in Hc as (Rc & _ & Hs & _).
  pose proof (fun m => proj2 Rc m sigma (dcomp dvar sigma) (seq_sym _ _ (dcomp_id_l sigma))) as Q.
  destruct (Hs (fun n => n) sigma) as (_ & _ & [((m & L) & _) | [((m & L) & _) | (e & (m & A1 & B1 & rho1 & delta1 & L) & _)]]);
    exists m; intros E; specialize (Q m); rewrite E in Q; simpl in Q;
    unfold cren, comp_shift, vren, vshift in L; rewrite Q in L; discriminate L.
Qed.

End Sum.

(** A sum reads back from its parts' type readbacks. *)
Lemma crbty_sum_of A B rho delta TA TB : cenv_mono rho -> crbty A rho delta TA -> crbty B rho delta TB ->
  crbty (TSum A B) rho delta (TSum TA TB).
Proof.
  intros Mr (kA & EA) (kB & EB); exists (S (Nat.max kA kB)); simpl.
  rewrite (readback_ty_le kA (Nat.max kA kB) A (cat rho kA) (cat rho (S (Nat.max kA kB))) delta delta TA
             ltac:(lia) ltac:(intros k; apply Mr; lia) (seq_refl _) EA).
  rewrite (readback_ty_le kB (Nat.max kA kB) B (cat rho kB) (cat rho (S (Nat.max kA kB))) delta delta TB
             ltac:(lia) ltac:(intros k; apply Mr; lia) (seq_refl _) EB).
  reflexivity.
Qed.

Lemma crbty_sum A B rho delta A' B' rho' delta' : cereg rho -> cereg rho' ->
  crbty_at A (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta)
    A' (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta') ->
  crbty_at B (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta)
    B' (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta') ->
  crbty_at (TSum A B) rho delta (TSum A' B') rho' delta'.
Proof.
  intros Gr Gr' (TA & HA & HA') (TB & HB & HB').
  pose proof (ceenv_ren_id_shift _ Gr) as E. pose proof (ceenv_ren_id_shift _ Gr') as E'.
  exists (TSum TA TB); split; apply crbty_sum_of; first [apply cereg_mono; assumption | idtac].
  - exact (crbty_ext _ _ _ _ _ _ E (dcomp_id_l _) HA).
  - exact (crbty_ext _ _ _ _ _ _ E (dcomp_id_l _) HB).
  - exact (crbty_ext _ _ _ _ _ _ E' (dcomp_id_l _) HA').
  - exact (crbty_ext _ _ _ _ _ _ E' (dcomp_id_l _) HB').
Qed.

(** * Examples *)

(** With one unit of fuel, an injection does not read back: reading
    back its payload takes another. *)
Example readback_sum_one A B rho delta a : readback 1 (TSum A B) rho delta (fun _ => RInl a) = None.
Proof. reflexivity. Qed.
