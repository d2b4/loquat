(** The statements of NbeGlue.v at [bool]: reflection, gluing,
    readback and eventual definedness. A computation related at [bool]
    reads only normal forms and is stable (NbePer.v), so reflection
    asks its neutrals to be neither [true] nor [false]: at a stage
    where both sides read a neutral, nothing is known of later stages.

    Source: Written here, following C2's NbeGlueBool.v (CartesianGlue),
    unchanged but for its imports, with the two laws of C2's
    NbeBoolLaws.v it uses. C2's file follows Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München, §4.5 (p. 47), whose candidate space at base
    types relates neutrals and values reified alike; here at each
    stage, and from that stage on for [true] and [false].

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbeGlue, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianGlue_Plain Require Export NbeGlue.

(** * At [bool] *)

Lemma rnfs_rrel a b : rrel a b -> rnfs b -> rnfs a.
Proof.
  intros H [-> | (t & ->)]; destruct a; simpl in H; try contradiction; try discriminate;
    first [left; reflexivity | right; eexists; reflexivity].
Qed.

(** A computation that reads only normal forms, at each stage those of
    one that behaves as a boolean, behaves as one. *)
Lemma cbool_same c d : (forall sigma, exists t, cnf c sigma t /\ cnf d sigma t) ->
  (forall m sigma, rnfs (c m sigma)) -> cbool d -> cbool c.
Proof.
  intros H B (_ & S); split; [exact B |]; intros sigma s t Ht Hc.
  destruct (H sigma) as (t1 & H1 & H1'). rewrite <- (cnf_unique _ _ _ _ Hc H1) in H1'.
  destruct (H (dcomp s sigma)) as (t2 & H2 & H2').
  rewrite (cnf_unique _ _ _ _ (S _ s _ Ht H1') H2'); exact H2.
Qed.

Lemma cnf_below c d sigma sigma' t : cmono c ->
  (forall m, exists m', rle (d m sigma') (c m' sigma)) -> cnf d sigma' t -> cnf c sigma t.
Proof.
  intros Hc H (m & Hm). destruct (H m) as (m' & Hl).
  apply (cnf_mono _ _ m' _ Hc), (rnfo_le _ _ _ Hl), Hm, le_n.
Qed.

Lemma cnf_unshift c sigma t : creg c -> cnf (comp_shift sigma c) dvar t -> cnf c sigma t.
Proof.
  intros (_ & Hc) (m & Hm); exists m; intros m' Hl.
  rewrite <- (Hm m' Hl); symmetry; apply rnfo_rrel, Hc, dcomp_id_l.
Qed.

Lemma cstable_unshift c sigma s t : creg c -> cstable (comp_shift sigma c) ->
  t = ttrue \/ t = tfalse -> cnf c sigma t -> cnf c (dcomp s sigma) t.
Proof.
  intros R S Ht H.
  pose proof (S dvar s t Ht (cnf_seq _ _ _ _ R (seq_sym _ _ (dcomp_id_l sigma)) H)) as H'.
  exact (cnf_seq _ _ _ _ R (dcomp_seq _ _ _ _ (dcomp_id_r s) (seq_refl sigma)) H').
Qed.

Lemma cneu_bool rho delta c sigma e : cmono c -> cneu TBool rho delta c sigma e -> cnf c sigma e.
Proof.
  intros Hc (A1 & rho1 & delta1 & _ & T & _ & H).
  destruct (H 0) as (m & Hm); rewrite rreflect_head, (cteq_bool_head _ _ _ _ _ T) in Hm;
    simpl in Hm.
  apply (cnf_mono _ _ m _ Hc); rewrite Hm; reflexivity.
Qed.

(** A computation that reads a neutral at [bool] reads normal forms. *)
Lemma cneu_rnfs rho delta c sigma e : cneu TBool rho delta c sigma e ->
  forall m, rnfs (c m sigma).
Proof.
  intros (A1 & rho1 & delta1 & _ & T & (H & _)) m.
  destruct (H m) as (m' & L); rewrite rreflect_head, (cteq_bool_head _ _ _ _ _ T) in L;
    apply (rnfs_le _ _ L); right; eexists; reflexivity.
Qed.

Lemma rnfs_unshift c sigma : creg c -> (forall m s, rnfs (comp_shift sigma c m s)) ->
  forall m, rnfs (c m sigma).
Proof.
  intros (_ & Rc) B m.
  exact (rnfs_rrel _ _ (Rc m _ _ (seq_sym _ _ (dcomp_id_l sigma))) (B m dvar)).
Qed.

Lemma crefl_bool : crefl_at TBool.
Proof.
  intros rho delta c c' _ _ Rc Rc' H.
  assert (P : forall sigma, (forall m, rnfs (c m sigma)) /\ (forall m, rnfs (c' m sigma)) /\
    exists t, cnf c sigma t /\ cnf c' sigma t /\
    (t = ttrue \/ t = tfalse -> cstable (comp_shift sigma c) /\ cstable (comp_shift sigma c'))).
  { intros sigma; destruct (H sigma) as [(e & Ne & N & N') | (_ & _ & S & S' & P)].
    - split; [exact (cneu_rnfs _ _ _ _ _ N) | split; [exact (cneu_rnfs _ _ _ _ _ N') |]].
      exists e; split; [eapply cneu_bool; eauto; apply Rc |].
      split; [eapply cneu_bool; eauto; apply Rc' | intros He; contradiction].
    - split; [exact (rnfs_unshift _ _ Rc (proj1 S)) |].
      split; [exact (rnfs_unshift _ _ Rc' (proj1 S')) |].
      destruct (P dvar) as (t & Ht & Ht').
      exists t; split; [apply cnf_unshift; assumption |].
      split; [apply cnf_unshift; assumption | intros _; exact (conj (proj2 S) (proj2 S'))]. }
  split; [exact Rc | split; [exact Rc' |]].
  split; [split | split; [split |]].
  - intros m sigma; apply (P sigma).
  - intros sigma s t Ht Hc; destruct (P sigma) as (_ & _ & t' & H1 & _ & H3).
    rewrite <- (cnf_unique _ _ _ _ Hc H1) in H3.
    exact (cstable_unshift _ _ _ _ Rc (proj1 (H3 Ht)) Ht Hc).
  - intros m sigma; apply (P sigma).
  - intros sigma s t Ht Hc; destruct (P sigma) as (_ & _ & t' & _ & H2 & H3).
    rewrite <- (cnf_unique _ _ _ _ Hc H2) in H3.
    exact (cstable_unshift _ _ _ _ Rc' (proj2 (H3 Ht)) Ht Hc).
  - intros sigma; destruct (P sigma) as (_ & _ & t & H1 & H2 & _); exists t; split; assumption.
Qed.

Lemma cglue_bool : cglue_at TBool.
Proof.
  intros rho delta c d _ _ Rc Hd H.
  destruct Hd as (Rd & _ & Sd & _ & _).
  assert (Q : forall sigma, exists t, cnf c sigma t /\ cnf d sigma t).
  { intros sigma; destruct (H sigma) as (x & (Rx & _ & _ & _ & Px) & Ax).
    destruct (Px dvar) as (t & Hx & Hd').
    exists t; split; [| apply cnf_unshift; [exact Rd | exact Hd']].
    destruct Ax as [(_ & Ax) | (e & N & Nx)].
    - exact (cnf_below _ _ _ _ _ (proj1 Rc) Ax Hx).
    - rewrite (cnf_unique _ _ _ _ Hx (cneu_bool _ _ _ _ _ (proj1 Rx) Nx)).
      exact (cneu_bool _ _ _ _ _ (proj1 Rc) N). }
  assert (B : forall m sigma, rnfs (c m sigma)).
  { intros m sigma; destruct (H sigma) as (x & (_ & _ & Bx & _ & _) & Ax).
    destruct Ax as [(L & _) | (e & N & _)].
    - destruct (L m) as (m' & L'); exact (rnfs_le _ _ L' (proj1 Bx m' dvar)).
    - exact (cneu_rnfs _ _ _ _ _ N m). }
  split; [exact Rc | split; [exact Rd |]].
  split; [exact (cbool_same _ _ Q B Sd) | split; [exact Sd | exact Q]].
Qed.

Lemma crb_bool : crb_at TBool.
Proof.
  intros rho delta A' rho' delta' c c' _ G' T (_ & Rc' & _ & _ & P).
  destruct (P dvar) as (t & (m & Hm) & (m' & Hm')).
  exists t; split; [exists (S m) | apply (crb_head _ _ _ _ _ G' Rc');
    rewrite (cteq_bool_head _ _ _ _ _ T); exists (S m')]; simpl; [apply Hm | apply Hm']; lia.
Qed.

Lemma cdef_bool : cdef_at TBool.
Proof.
  intros rho delta c c' _ _ (_ & _ & _ & _ & P) sigma.
  destruct (P sigma) as (t & (m & Hm) & _). exists m; intros E.
  specialize (Hm m (le_n m)); rewrite E in Hm; discriminate.
Qed.
