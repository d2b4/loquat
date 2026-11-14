(** The readings of C5's computations under pointwise equality [comp_eq]:
    normal forms, neutral codes and codes, and the relations at [bool],
    the circle, the natural numbers, the empty type and the unit type.
    A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeExtReadings.v
    (CartesianUniverses); the relations at the new types are new.


    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import ReadingLaws.
From Loquat.CartesianTarget Require Export NbeRegular.

(** * Readings *)

Lemma cnf_ext c d sigma t : comp_eq c d -> cnf c sigma t -> cnf d sigma t.
Proof.
  intros E (m & H); exists m; intros m' Hm.
  rewrite <- (rnfo_req _ _ (E m' sigma)); apply H, Hm.
Qed.

Lemma ccne_ext c d sigma e : comp_eq c d -> ccne c sigma e -> ccne d sigma e.
Proof. intros E (m & H); exists m; apply req_nf_inv; rewrite <- H; apply E. Qed.

Lemma ccode_ext c d sigma A delta : comp_eq c d -> ccode c sigma A delta ->
  exists delta', ccode d sigma A delta' /\ seq delta delta'.
Proof.
  intros E (m & rho & H); pose proof (E m sigma) as Q; rewrite H in Q.
  destruct (req_code_inv _ _ _ _ Q) as (rho' & delta' & Hd & _ & Hs).
  exists delta'; split; [exists m, rho'; exact Hd | exact Hs].
Qed.

(** Every code at its head, along equal computations (NbePer.v's
    [cheads]). *)
Lemma cheads_ext c d : comp_eq c d -> cheads d -> cheads c.
Proof.
  intros Q H sigma A1 d1 Hc; destruct (ccode_ext _ _ _ _ _ Q Hc) as (d2 & Hd & S).
  exact (chead_seq _ _ _ (seq_sym _ _ S) (H _ _ _ Hd)).
Qed.

Lemma creadc_ext c d sigma : comp_eq c d -> creadc c sigma -> creadc d sigma.
Proof.
  intros E [(B & b & Hb) | (x & Hx)]; [left | right; exists x; exact (ccne_ext _ _ _ _ E Hx)].
  destruct (ccode_ext _ _ _ _ _ E Hb) as (b' & Hb' & _); exists B, b'; exact Hb'.
Qed.

Lemma ccodes_ext c d : comp_eq c d -> ccodes c -> ccodes d.
Proof.
  intros E [(A & e & H) H']; split.
  - destruct (ccode_ext _ _ _ _ _ E H) as (e' & H2 & _); exists A, e'; exact H2.
  - intros sigma; destruct (H' sigma) as [(B & b & Hb) | (x & Hx)];
      [left | right; exists x; exact (ccne_ext _ _ _ _ E Hx)].
    destruct (ccode_ext _ _ _ _ _ E Hb) as (b' & Hb' & _); exists B, b'; exact Hb'.
Qed.

Lemma rnfs_ext a b : req a b -> rnfs a -> rnfs b.
Proof.
  intros Q [-> | (t & ->)]; [left; apply req_bot_inv, Q | right; exists t; apply req_nf_inv, Q].
Qed.

Lemma cboolean_ext c d : comp_eq c d -> cboolean c -> cboolean d.
Proof.
  intros E (Hn & Hs); split.
  - intros m sigma; apply (rnfs_ext _ _ (E m sigma)), Hn.
  - intros sigma s t Ht H; apply (cnf_ext c), Hs, (cnf_ext d c); [exact E | exact Ht | apply comp_eq_sym, E | exact H].
Qed.

(** * The relation at [bool] *)

Lemma bool_rel_ext c c' d d' : bool_rel c c' -> comp_eq c d -> comp_eq c' d' ->
  creg d -> creg d' -> bool_rel d d'.
Proof.
  intros (_ & _ & Bc & Bc' & H) E E' Rd Rd'.
  split; [exact Rd | split; [exact Rd' | split; [apply (cboolean_ext c), Bc; exact E |
    split; [apply (cboolean_ext c'), Bc'; exact E' |]]]].
  intros sigma; destruct (H sigma) as (t & Ht & Ht').
  exists t; split; [apply (cnf_ext c); assumption | apply (cnf_ext c'); assumption].
Qed.

(** * The natural numbers, the empty type and the unit type *)

Lemma cnumeric_ext c d : comp_eq c d -> cnumeric c -> cnumeric d.
Proof.
  intros E (Hn & Hs & W); split; [| split].
  - intros m sigma; apply (rnfs_ext _ _ (E m sigma)), Hn.
  - intros sigma s t H.
    destruct (Hs sigma s t (cnf_ext _ _ _ _ (comp_eq_sym _ _ E) H)) as (t' & Ht' & Q).
    exists t'; split; [exact (cnf_ext _ _ _ _ E Ht') | exact Q].
  - apply (nwf_incl _ _ W); intros sigma t H; exact (cnf_ext _ _ _ _ (comp_eq_sym _ _ E) H).
Qed.

Lemma nat_rel_ext c c' d d' : nat_rel c c' -> comp_eq c d -> comp_eq c' d' ->
  creg d -> creg d' -> nat_rel d d'.
Proof.
  intros (_ & _ & Nc & Nc' & H) E E' Rd Rd'.
  split; [exact Rd | split; [exact Rd' | split; [apply (cnumeric_ext c), Nc; exact E |
    split; [apply (cnumeric_ext c'), Nc'; exact E' |]]]].
  intros sigma; destruct (H sigma) as (t & Ht & Ht').
  exists t; split; [apply (cnf_ext c); assumption | apply (cnf_ext c'); assumption].
Qed.

Lemma empty_rel_ext c c' d d' : empty_rel c c' -> comp_eq c d -> comp_eq c' d' ->
  creg d -> creg d' -> empty_rel d d'.
Proof.
  intros (_ & _ & Nc & Nc' & H) E E' Rd Rd'.
  split; [exact Rd | split; [exact Rd' | split; [intros m sigma; apply (rnfs_ext _ _ (E m sigma)), Nc |
    split; [intros m sigma; apply (rnfs_ext _ _ (E' m sigma)), Nc' |]]]].
  intros sigma; destruct (H sigma) as (t & Ht & Ht').
  exists t; split; [apply (cnf_ext c); assumption | apply (cnf_ext c'); assumption].
Qed.

Lemma unit_rel_ext c c' d d' : unit_rel c c' -> comp_eq c d -> comp_eq c' d' ->
  creg d -> creg d' -> unit_rel d d'.
Proof.
  intros (_ & _ & H) E E' Rd Rd'; split; [exact Rd | split; [exact Rd' |]].
  intros sigma; destruct (H sigma) as [Ht Ht'].
  split; [apply (cnf_ext c); assumption | apply (cnf_ext c'); assumption].
Qed.

(** * The circle *)

Lemma crnf_ext c d t : comp_eq c d -> crnf c t -> crnf d t.
Proof. intros E (m0 & H); exists m0; intros m Hm; apply req_nf_inv; rewrite <- (H m Hm); apply E. Qed.

Lemma chcom_ext c d r r' a : comp_eq c d -> chcom c r r' a -> chcom d r r' a.
Proof.
  intros E (m0 & H); exists m0; intros m Hm; destruct (H m Hm) as (t & u & Hc).
  pose proof (E m dvar) as Q; rewrite Hc in Q.
  destruct (req_hcom_inv _ _ _ _ _ _ Q) as (t' & u' & Hd & _); exists t', u'; exact Hd.
Qed.

Lemma chtube_ext c d : comp_eq c d -> comp_eq (chtube c) (chtube d).
Proof.
  intros E m s; unfold chtube; pose proof (E m dvar) as [Q1 Q2].
  destruct (c m dvar), (d m dvar); simpl in Q1, Q2; try contradiction; try discriminate;
    try apply req_refl.
  destruct Q1 as (_ & _ & _ & T1 & _), Q2 as (_ & _ & _ & T2 & _); split; [apply T1 | apply T2].
Qed.

Lemma chbase_ext c d : comp_eq c d -> comp_eq (chbase c) (chbase d).
Proof.
  intros E m s; unfold chbase; pose proof (E m dvar) as [Q1 Q2].
  destruct (c m dvar), (d m dvar); simpl in Q1, Q2; try contradiction; try discriminate;
    try apply req_refl.
  destruct Q1 as (_ & _ & _ & _ & U1), Q2 as (_ & _ & _ & _ & U2); split; [apply U1 | apply U2].
Qed.

Lemma cs1stab_ext c d t : comp_eq c d -> cs1stab c t -> cs1stab d t.
Proof. intros E H Ht s; apply (crnf_ext (comp_shift s c)); [apply comp_eq_shift, E | apply H, Ht]. Qed.

Lemma s1stuck_ext c d r r' a : comp_eq c d -> s1stuck c r r' a -> s1stuck d r r' a.
Proof.
  intros E H s Hr Ha; destruct (H s Hr Ha) as (a1 & Hc & Hs).
  exists a1; split; [apply (chcom_ext (comp_shift s c)); [apply comp_eq_shift, E | exact Hc] | exact Hs].
Qed.

(** A pair that [s1coh] relates at a computation equal to [c] is equal
    to one that it relates at [c]. *)
Lemma s1coh_ext c d r r' a e e' : comp_eq c d -> s1coh d r r' a e e' ->
  exists f f', s1coh c r r' a f f' /\ comp_eq f e /\ comp_eq f' e'.
Proof.
  intros E H; destruct H as [s Hs | s Hs Ha | s s' x Hs Ha Ha' | s s' Hs Ha].
  - exists (comp_shift s c), (comp_shift s (chbase c)); split; [exact (s1coh_diag c r r' a s Hs) |].
    split; apply comp_eq_shift; [exact E | apply chbase_ext, E].
  - exists (comp_shift s c), (comp_shift (dscons (dsubst s r') s) (chtube c)).
    split; [exact (s1coh_tube c r r' a s Hs Ha) |].
    split; apply comp_eq_shift; [exact E | apply chtube_ext, E].
  - exists (comp_shift (dscons x s') (chtube (comp_shift s c))),
      (comp_shift (dscons x (dcomp s' s)) (chtube c)).
    split; [exact (s1coh_htube c r r' a s s' x Hs Ha Ha') |].
    split; apply comp_eq_shift, chtube_ext; [apply comp_eq_shift |]; exact E.
  - exists (comp_shift s' (chbase (comp_shift s c))), (comp_shift (dcomp s' s) (chbase c)).
    split; [exact (s1coh_hbase c r r' a s s' Hs Ha) |].
    split; apply comp_eq_shift, chbase_ext; [apply comp_eq_shift |]; exact E.
Qed.

Lemma s1per_ext c c' : s1per c c' -> forall d d', comp_eq c d -> comp_eq c' d' -> s1per d d'.
Proof.
  induction 1 as [c c' t Hc Hc' Sc Sc' | c c' r r' a a' Hc Hc' Ha Ht IHt Hb IHb Htb IHtb Htb' IHtb'
                  Hcoh IHcoh Hst Hcoh' IHcoh' Hst'];
    intros d d' E E'.
  - apply (s1per_nf _ _ t); [apply (crnf_ext c) | apply (crnf_ext c') | apply (cs1stab_ext c) |
      apply (cs1stab_ext c')]; assumption.
  - apply (s1per_hcom _ _ r r' a a'); [apply (chcom_ext c); assumption | apply (chcom_ext c'); assumption |
      exact Ha | | | | | | | |].
    + intros sigma x Hs; apply (IHt sigma x Hs); apply comp_eq_shift, chtube_ext; assumption.
    + intros sigma; apply (IHb sigma); apply comp_eq_shift, chbase_ext; assumption.
    + intros sigma Hs; apply (IHtb sigma Hs); apply comp_eq_shift; [apply chtube_ext | apply chbase_ext];
        exact E.
    + intros sigma Hs; apply (IHtb' sigma Hs); apply comp_eq_shift; [apply chtube_ext | apply chbase_ext];
        exact E'.
    + intros e e' He; destruct (s1coh_ext _ _ _ _ _ _ _ E He) as (f & f' & Hf & F & F').
      exact (IHcoh _ _ Hf _ _ F F').
    + apply (s1stuck_ext c); assumption.
    + intros e e' He; destruct (s1coh_ext _ _ _ _ _ _ _ E' He) as (f & f' & Hf & F & F').
      exact (IHcoh' _ _ Hf _ _ F F').
    + apply (s1stuck_ext c'); assumption.
Qed.

Lemma s1_rel_ext c c' d d' : s1_rel c c' -> comp_eq c d -> comp_eq c' d' ->
  creg d -> creg d' -> s1_rel d d'.
Proof.
  intros (_ & _ & H) E E' Rd Rd'; split; [exact Rd | split; [exact Rd' |]].
  intros sigma; apply (s1per_ext _ _ (H sigma)); apply comp_eq_shift; assumption.
Qed.

(** * Reflection and closures at their head *)

Lemma creflect_ext A rho rho' delta delta' e : ceenv rho rho' -> seq delta delta' ->
  comp_eq (creflect A rho delta e) (creflect A rho' delta' e).
Proof.
  intros H Hd m sigma; apply req_reflect; [intros k s; apply H | apply dcomp_seq; [apply seq_refl | exact Hd]].
Qed.

Lemma lhead_ext A rho delta rho' delta' : ceenv rho rho' -> seq delta delta' ->
  lhead A rho delta -> lhead A rho' delta'.
Proof.
  intros H Hd; destruct A; cbn [lhead]; try tauto.
  - rewrite (csubst_ext _ _ c Hd); tauto.
  - intros Hl A1 d1 Hc.
    destruct (ccode_ext _ _ _ _ _ (comp_eq_eval t _ _ _ _ (ceenv_sym _ _ H) (seq_sym _ _ Hd)) Hc)
      as (d2 & Hc2 & _).
    exact (Hl _ _ Hc2).
Qed.

(** * Examples *)

(** A computation equal to one related to itself at [bool], and
    regular, is related to it at [bool]. *)
Example bool_rel_ext_refl c d : bool_rel c c -> comp_eq c d -> creg d -> bool_rel c d.
Proof.
  intros H E Rd; pose proof H as (Rc & _).
  exact (bool_rel_ext _ _ _ _ H (comp_eq_refl c) E Rc Rd).
Qed.
