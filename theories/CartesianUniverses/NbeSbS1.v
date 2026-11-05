(** The relation at the circle of C4's completeness model (NbePerS1.v)
    along computations related up to a substitution of terms
    (NbeSbClo.v): they read the same canonical forms and stuck
    compositions, with related tubes and bases, so [s1per] and [s1_rel]
    hold of computations related to related ones. C4's Norm, part
    (n3d8h3c4b) (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeSimS1.v, whose proofs of
    coherence and of [s1per] are restated for [csb].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSbRead, CartesianUniverses.NbeCofS1,
    Stdlib.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export NbeSbRead.
From Loquat.CartesianUniverses Require Import NbeCofS1.

(** * Readings at the circle *)

Lemma crnf_sb c d t : csb c d -> crnf c t <-> crnf d t.
Proof.
  intros (Cc & Cd & H & H'); split; intros (m0 & E).
  - destruct (H m0) as (m' & K); pose proof (K dvar) as K0; rewrite (E m0 (le_n _)) in K0.
    exists m'; intros m L; pose proof (proj1 Cd _ _ L dvar) as Q.
    destruct (d m' dvar); cbn in K0; try contradiction; subst; exact Q.
  - destruct (H' m0) as (m' & K); pose proof (K dvar) as K0; rewrite (E m0 (le_n _)) in K0.
    exists m'; intros m L; pose proof (proj1 Cc _ _ L dvar) as Q.
    destruct (c m' dvar); cbn in K0; try contradiction; subst; exact Q.
Qed.

Lemma chcom_sb c d r r' a : csb c d -> chcom c r r' a <-> chcom d r r' a.
Proof.
  intros (Cc & Cd & H & H'); split; intros (m0 & E).
  - destruct (E m0 (le_n _)) as (t & u & E0); destruct (H m0) as (m' & K); pose proof (K dvar) as K0;
      rewrite E0 in K0; exists m'; intros m L; pose proof (proj1 Cd _ _ L dvar) as Q.
    destruct (d m' dvar); cbn in K0; try contradiction; destruct K0 as (<- & <- & <- & _).
    destruct (rle_hcom_inv _ _ _ _ _ _ Q) as (t1 & u1 & E1 & _); eauto.
  - destruct (E m0 (le_n _)) as (t & u & E0); destruct (H' m0) as (m' & K); pose proof (K dvar) as K0;
      rewrite E0 in K0; exists m'; intros m L; pose proof (proj1 Cc _ _ L dvar) as Q.
    destruct (c m' dvar); cbn in K0; try contradiction; destruct K0 as (<- & <- & <- & _).
    destruct (rle_hcom_inv _ _ _ _ _ _ Q) as (t1 & u1 & E1 & _); eauto.
Qed.

(** The tube and the base of a regular computation are regular. *)
Lemma creg_tube_base c : creg c -> creg (chtube c) /\ creg (chbase c).
Proof.
  intros (M & R); destruct (cmono_tube_base _ M) as (Mt & Mb); split; (split; [assumption |]);
    intros m s s' Hs; pose proof (R m dvar dvar (seq_refl _)) as Q; cbv [chtube chbase];
    destruct (c m dvar); cbn in Q; try reflexivity; destruct Q as (_ & _ & _ & Qt & Qb);
    [apply Qt | apply Qb]; exact Hs.
Qed.

(** The tubes and the bases of related computations are related. *)
Lemma rsub_tube_base g a b : rsub g a b ->
  (forall s, rsub g (match a with RHcom _ _ _ t _ => t s | _ => RBot end)
                    (match b with RHcom _ _ _ t _ => t s | _ => RBot end)) /\
  (forall s, rsub g (match a with RHcom _ _ _ _ u => u s | _ => RBot end)
                    (match b with RHcom _ _ _ _ u => u s | _ => RBot end)).
Proof.
  intros H; destruct a, b; cbn in H; try contradiction;
    first [destruct H as (_ & _ & _ & Ht & Hu); split; assumption | split; intros ?; apply rsub_bot].
Qed.

Lemma rsup_tube_base g a b : rsup g a b ->
  (forall s, rsup g (match a with RHcom _ _ _ t _ => t s | _ => RBot end)
                    (match b with RHcom _ _ _ t _ => t s | _ => RBot end)) /\
  (forall s, rsup g (match a with RHcom _ _ _ _ u => u s | _ => RBot end)
                    (match b with RHcom _ _ _ _ u => u s | _ => RBot end)).
Proof.
  intros H; destruct a, b; cbn in H; try contradiction;
    first [destruct H as (_ & _ & _ & Ht & Hu); split; assumption | split; intros ?; apply rsup_bot].
Qed.

Lemma csb_tube_base c d : csb c d -> csb (chtube c) (chtube d) /\ csb (chbase c) (chbase d).
Proof.
  intros (Cc & Cd & H & H'); destruct (creg_tube_base _ Cc) as (Tc & Bc), (creg_tube_base _ Cd) as (Td & Bd);
    split; (split; [assumption | split; [assumption | split]]); intros m.
  - destruct (H m) as (m' & K); exists m'; exact (proj1 (rsub_tube_base _ _ _ (K dvar))).
  - destruct (H' m) as (m' & K); exists m'; exact (proj1 (rsup_tube_base _ _ _ (K dvar))).
  - destruct (H m) as (m' & K); exists m'; exact (proj2 (rsub_tube_base _ _ _ (K dvar))).
  - destruct (H' m) as (m' & K); exists m'; exact (proj2 (rsup_tube_base _ _ _ (K dvar))).
Qed.

(** * Coherence of related computations *)

Lemma cs1stab_sb c d t : csb c d -> cs1stab c t <-> cs1stab d t.
Proof.
  intros H; split; intros S Ht s; pose proof (crnf_sb _ _ (s1act s t) (csb_shift s _ _ H)) as E;
    [apply E | apply E]; exact (S Ht s).
Qed.

Lemma s1stuck_sb c d r r' a : csb c d -> s1stuck c r r' a <-> s1stuck d r r' a.
Proof.
  intros H; split; intros U s E N; destruct (U s E N) as (a1 & C & Ha); exists a1;
    (split; [| exact Ha]); pose proof (chcom_sb _ _ (dsubst s r) (dsubst s r') a1 (csb_shift s _ _ H)) as F;
    [apply F | apply F]; exact C.
Qed.

(** The pairs that the coherence of related computations relates are
    related. *)
Lemma s1coh_sb c d r r' a : csb c d ->
  forall e e', s1coh d r r' a e e' ->
  exists f f', s1coh c r r' a f f' /\ csb f e /\ csb f' e'.
Proof.
  intros H e e' K; pose proof (fun s => csb_shift s _ _ H) as Hs;
    pose proof (fun s => csb_tube_base _ _ (Hs s)) as Ht;
    pose proof (csb_tube_base _ _ H) as (T & B).
  destruct K as [s E | s E Ha | s s' x E Ha Ha' | s s' E Ha].
  - eexists _, _; split; [apply (s1coh_diag _ _ _ _ s E) | split; [apply Hs | apply csb_shift, B]].
  - eexists _, _; split; [apply (s1coh_tube _ _ _ _ s E Ha) | split; [apply Hs | apply csb_shift, T]].
  - eexists _, _; split; [apply (s1coh_htube _ _ _ _ s s' x E Ha Ha') |].
    split; [apply csb_shift, (Ht s) | apply csb_shift, T].
  - eexists _, _; split; [apply (s1coh_hbase _ _ _ _ s s' E Ha) |].
    split; [apply csb_shift, (Ht s) | apply csb_shift, B].
Qed.

Lemma s1coh_sb_l c d r r' a : csb c d ->
  forall e e', s1coh c r r' a e e' ->
  exists f f', s1coh d r r' a f f' /\ csb e f /\ csb e' f'.
Proof.
  intros H e e' K; pose proof (fun s => csb_shift s _ _ H) as Hs;
    pose proof (fun s => csb_tube_base _ _ (Hs s)) as Ht;
    pose proof (csb_tube_base _ _ H) as (T & B).
  destruct K as [s E | s E Ha | s s' x E Ha Ha' | s s' E Ha].
  - eexists _, _; split; [apply (s1coh_diag _ _ _ _ s E) | split; [apply Hs | apply csb_shift, B]].
  - eexists _, _; split; [apply (s1coh_tube _ _ _ _ s E Ha) | split; [apply Hs | apply csb_shift, T]].
  - eexists _, _; split; [apply (s1coh_htube _ _ _ _ s s' x E Ha Ha') |].
    split; [apply csb_shift, (Ht s) | apply csb_shift, T].
  - eexists _, _; split; [apply (s1coh_hbase _ _ _ _ s s' E Ha) |].
    split; [apply csb_shift, (Ht s) | apply csb_shift, B].
Qed.

(** * The circle's inductive relation *)

Lemma s1per_sb_r c c' : s1per c c' -> forall d d', csb c d -> csb c' d' -> s1per d d'.
Proof.
  induction 1 as [c c' t Hc Hc' S S' | c c' r r' a a' Hc Hc' Ha _ IHt _ IHb _ IHl _ IHr
    _ IHk Uc _ IHk' Uc']; intros d d' Hd Hd'.
  - apply (s1per_nf _ _ t); [apply (crnf_sb c) | apply (crnf_sb c') | apply (cs1stab_sb c)
      | apply (cs1stab_sb c')]; assumption.
  - destruct (csb_tube_base _ _ Hd) as (Tt & Tb), (csb_tube_base _ _ Hd') as (Tt' & Tb').
    apply (s1per_hcom _ _ r r' a a'); [apply (chcom_sb c) | apply (chcom_sb c') | | | | | | | | |];
      try (intros; eauto using csb_shift; fail);
      [| apply (s1stuck_sb c); assumption | | apply (s1stuck_sb c'); assumption];
      intros e e' K; [destruct (s1coh_sb _ _ _ _ _ Hd _ _ K) as (f & f' & K1 & F & F')
                     | destruct (s1coh_sb _ _ _ _ _ Hd' _ _ K) as (f & f' & K1 & F & F')];
      [exact (IHk _ _ K1 _ _ F F') | exact (IHk' _ _ K1 _ _ F F')].
Qed.

Lemma s1per_sb_l d d' : s1per d d' -> forall c c', csb c d -> csb c' d' -> s1per c c'.
Proof.
  induction 1 as [d d' t Hd Hd' S S' | d d' r r' a a' Hd Hd' Ha _ IHt _ IHb _ IHl _ IHr
    _ IHk Ud _ IHk' Ud']; intros c c' Hc Hc'.
  - apply (s1per_nf _ _ t); [apply (crnf_sb _ d) | apply (crnf_sb _ d') | apply (cs1stab_sb _ d)
      | apply (cs1stab_sb _ d')]; assumption.
  - destruct (csb_tube_base _ _ Hc) as (Tt & Tb), (csb_tube_base _ _ Hc') as (Tt' & Tb').
    apply (s1per_hcom _ _ r r' a a'); [apply (chcom_sb _ d) | apply (chcom_sb _ d') | | | | | | | | |];
      try (intros; eauto using csb_shift; fail);
      [| apply (s1stuck_sb _ d); assumption | | apply (s1stuck_sb _ d'); assumption];
      intros e e' K; [destruct (s1coh_sb_l _ _ _ _ _ Hc _ _ K) as (f & f' & K1 & F & F')
                     | destruct (s1coh_sb_l _ _ _ _ _ Hc' _ _ K) as (f & f' & K1 & F & F')];
      [exact (IHk _ _ K1 _ _ F F') | exact (IHk' _ _ K1 _ _ F F')].
Qed.

(** * The relation at the circle *)

Lemma s1_rel_sb c c' d d' : csb c d -> csb c' d' -> s1_rel c c' <-> s1_rel d d'.
Proof.
  intros H H'; pose proof H as (Cc & Cd & _); pose proof H' as (Cc' & Cd' & _).
  split; intros (_ & _ & K); (split; [assumption | split; [assumption |]]); intros sigma.
  - exact (s1per_sb_r _ _ (K sigma) _ _ (csb_shift _ _ _ H) (csb_shift _ _ _ H')).
  - exact (s1per_sb_l _ _ (K sigma) _ _ (csb_shift _ _ _ H) (csb_shift _ _ _ H')).
Qed.

(** * Examples *)

(** [base] at every fuel is related to itself along [csb]. *)
Example s1per_base_sb : s1per (fun _ => vbase) (fun _ => vbase) ->
  creg (fun _ => vbase) -> s1per (fun _ => vbase) (fun _ => vbase).
Proof. intros H C; exact (s1per_sb_r _ _ H _ _ (csb_refl _ C) (csb_refl _ C)). Qed.
