(** Reflection and gluing at [nat], the empty type and unit in C5's
    completeness model, two statements of NbeReflect.v at each type and
    its relation. Reflection reads a neutral at [nat] or the empty type
    as a normal form, as at [bool], and at unit as [tstar]; NbeStatNat.v
    has the other statements. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeReflectBool.v
    (CartesianUniverses), its statements at [bool], whose header gives
    the sources. Departure: C4 has none of these types. At [nat] the
    relation asks, in place of [bool]'s stability, that a later stage
    read a numeral of the same shape ([cnumeric]); a neutral has no
    numeral's head, so it constrains nothing there ([nsame_nterm]). At
    the empty type it asks no stability, and at unit only [tstar] at
    every stage.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeShiftLaws.
From Loquat.CartesianTarget Require Export NbeReflectBool.

(** * Readings at [nat] *)

(** A neutral has no numeral's head, so any term has its shape. *)
Lemma nsame_nterm e t : nterm e -> nsame e t.
Proof.
  intros (Ne & _); destruct e; simpl; try exact I; exfalso; apply Ne;
    [do 2 right; left; reflexivity | do 4 right; eexists; reflexivity].
Qed.

Lemma cnumeric_unshift c sigma s t : creg c -> cnumeric (comp_shift sigma c) ->
  cnf c sigma t -> exists t', cnf c (dcomp s sigma) t' /\ nsame t t'.
Proof.
  intros R (_ & S & _) H.
  destruct (S dvar s t (cnf_seq _ _ _ _ R (seq_sym _ _ (dcomp_id_l sigma)) H)) as (t' & H' & E).
  exists t'; split; [exact (cnf_seq _ _ _ _ R (dcomp_seq _ _ _ _ (dcomp_id_r s) (seq_refl sigma)) H') | exact E].
Qed.

(** A computation that reads only normal forms, at each stage those of
    one that behaves as a natural number, behaves as one. *)
Lemma cnumeric_same c d : (forall sigma, exists t, cnf c sigma t /\ cnf d sigma t) ->
  (forall m sigma, rnfs (c m sigma)) -> cnumeric d -> cnumeric c.
Proof.
  intros H B (_ & S & W); split; [exact B | split].
  - intros sigma s t Hc.
    destruct (H sigma) as (t1 & H1 & H1'); rewrite <- (cnf_unique _ _ _ _ Hc H1) in H1'.
    destruct (S _ s _ H1') as (t' & Hd & E).
    destruct (H (dcomp s sigma)) as (t2 & H2 & H2').
    exists t'; split; [rewrite (cnf_unique _ _ _ _ Hd H2'); exact H2 | exact E].
  - apply (nwf_incl _ _ W); intros sigma t Hc.
    destruct (H sigma) as (t1 & H1 & H1'); rewrite (cnf_unique _ _ _ _ Hc H1); exact H1'.
Qed.

(** Readings that settle at every stage, and that are related at each
    stage to a computation behaving as a natural number or that read a
    neutral there, behave as a natural number. *)
Lemma cnumeric_of c : creg c -> (forall m sigma, rnfs (c m sigma)) ->
  (forall sigma, exists t, cnf c sigma t) ->
  (forall sigma, (exists e, nterm e /\ cnf c sigma e) \/ cnumeric (comp_shift sigma c)) ->
  cnumeric c.
Proof.
  intros R B D H; split; [exact B | split].
  - intros sigma s t Hc; destruct (H sigma) as [(e & Ne & He) | N].
    + rewrite (cnf_unique _ _ _ _ Hc He); destruct (D (dcomp s sigma)) as (t' & Ht').
      exists t'; split; [exact Ht' | apply nsame_nterm, Ne].
    + exact (cnumeric_unshift _ _ _ _ R N Hc).
  - constructor; intros sigma t Hc; destruct (H sigma) as [(e & Ne & He) | (_ & _ & W)].
    + rewrite <- (cnf_unique _ _ _ _ Hc He) in Ne.
      destruct (nsame_nterm _ tzero Ne) as (u & E & _); discriminate.
    + apply (nwf_incl _ _ (nwf_inv _ W dvar t (cnf_seq _ _ _ _ R (seq_sym _ _ (dcomp_id_l sigma)) Hc))).
      intros s u Hu; exact (cnf_seq _ _ _ _ R (dcomp_seq _ _ _ _ (seq_sym _ _ (dcomp_id_r s)) (seq_refl sigma)) Hu).
Qed.

Section Nat.

Variables (l : nat) (U : nat -> crel).

(** A closure equal to [nat], the empty type or unit at its head is the
    same type, and the relation is the type's. *)
Lemma teq_nat_head rho delta A1 rho1 delta1 R :
  teq_ l U TNat rho delta A1 rho1 delta1 R -> lhead A1 rho1 delta1 -> A1 = TNat /\ releq R nat_rel.
Proof.
  intros H Hl; inversion H; subst.
  - split; [reflexivity | assumption].
  - unfold lhead in Hl; congruence.
  - destruct (proj1 H1) as (A2 & delta2 & Hc); destruct (Hl _ _ Hc).
Qed.

Lemma teq_empty_head rho delta A1 rho1 delta1 R :
  teq_ l U TEmpty rho delta A1 rho1 delta1 R -> lhead A1 rho1 delta1 -> A1 = TEmpty /\ releq R empty_rel.
Proof.
  intros H Hl; inversion H; subst.
  - split; [reflexivity | assumption].
  - unfold lhead in Hl; congruence.
  - destruct (proj1 H1) as (A2 & delta2 & Hc); destruct (Hl _ _ Hc).
Qed.

Lemma teq_unit_head rho delta A1 rho1 delta1 R :
  teq_ l U TUnit rho delta A1 rho1 delta1 R -> lhead A1 rho1 delta1 -> A1 = TUnit /\ releq R unit_rel.
Proof.
  intros H Hl; inversion H; subst.
  - split; [reflexivity | assumption].
  - unfold lhead in Hl; congruence.
  - destruct (proj1 H1) as (A2 & delta2 & Hc); destruct (Hl _ _ Hc).
Qed.

(** A computation that reads a neutral at [nat] or the empty type reads
    it as a normal form, and reads only normal forms; at unit it reads
    [tstar]. *)
Lemma cneu_nf A rho delta c sigma e : cmono c -> (A = TNat \/ A = TEmpty) ->
  cneu l U A rho delta c sigma e -> cnf c sigma e /\ forall m, rnfs (c m sigma).
Proof.
  intros Mc HA N; assert (Hl : lhead A rho delta) by (destruct HA as [-> | ->]; exact I).
  destruct (cneu_head l U _ _ _ _ _ _ Hl N) as (A1 & rho1 & delta1 & R1 & _ & Hh & D & L1 & L2).
  assert (E1 : A1 = A) by (destruct HA as [-> | ->];
    [exact (proj1 (teq_nat_head _ _ _ _ _ _ D Hh)) | exact (proj1 (teq_empty_head _ _ _ _ _ _ D Hh))]).
  subst A1; split.
  - destruct (L2 1) as (m & Hm); destruct HA as [-> | ->]; simpl in Hm;
      destruct (c m sigma) eqn:E; simpl in Hm; try contradiction; try discriminate;
      injection Hm as ->; exists m; intros m' L; apply (rnfo_le (c m sigma)); [apply Mc, L | rewrite E; reflexivity |
                                                                             apply Mc, L | rewrite E; reflexivity].
  - intros m; destruct (L1 m) as (m' & Hm); apply (rnfs_le (reflect m' A (cat rho1 m') delta1 e)); [exact Hm |].
    destruct m'; [left | right; destruct HA as [-> | ->]; eexists]; reflexivity.
Qed.

Lemma cneu_unit rho delta c sigma e : cmono c -> cneu l U TUnit rho delta c sigma e -> cnf c sigma tstar.
Proof.
  intros Mc N; destruct (cneu_head l U _ _ _ _ _ _ (I : lhead TUnit rho delta) N)
    as (A1 & rho1 & delta1 & R1 & _ & Hh & D & _ & L2).
  destruct (teq_unit_head _ _ _ _ _ _ D Hh) as (-> & _).
  destruct (L2 1) as (m & Hm); simpl in Hm.
  destruct (c m sigma) eqn:E; simpl in Hm; try contradiction; try discriminate.
  injection Hm as <-; exists m; intros m' L; apply (rnfo_le (c m sigma)); [apply Mc, L | rewrite E; reflexivity].
Qed.

Lemma teq_nat_rel rho delta rho1 delta1 R :
  teq_ l U TNat rho delta TNat rho1 delta1 R -> releq R nat_rel.
Proof. intros H; exact (proj2 (teq_nat_head _ _ _ _ _ _ H I)). Qed.

Lemma teq_empty_rel rho delta rho1 delta1 R :
  teq_ l U TEmpty rho delta TEmpty rho1 delta1 R -> releq R empty_rel.
Proof. intros H; exact (proj2 (teq_empty_head _ _ _ _ _ _ H I)). Qed.

Lemma teq_unit_rel rho delta rho1 delta1 R :
  teq_ l U TUnit rho delta TUnit rho1 delta1 R -> releq R unit_rel.
Proof. intros H; exact (proj2 (teq_unit_head _ _ _ _ _ _ H I)). Qed.

(** * Reflection *)

Lemma crefl_nat rho delta R : releq R nat_rel -> crefl_at l U TNat rho delta R.
Proof.
  intros HR c c' Rc Rc' H; apply HR.
  assert (P : forall sigma, (forall m, rnfs (c m sigma)) /\ (forall m, rnfs (c' m sigma)) /\
    exists t, cnf c sigma t /\ cnf c' sigma t /\
    ((exists e, nterm e /\ cnf c sigma e /\ cnf c' sigma e) \/
     cnumeric (comp_shift sigma c) /\ cnumeric (comp_shift sigma c'))).
  { intros sigma; destruct (H sigma) as [(e & Ne & N & N') | (R' & D & HR')].
    - destruct (cneu_nf _ _ _ _ _ _ (proj1 Rc) (or_introl eq_refl) N) as (C & B),
        (cneu_nf _ _ _ _ _ _ (proj1 Rc') (or_introl eq_refl) N') as (C' & B').
      split; [exact B | split; [exact B' |]].
      exists e; split; [exact C | split; [exact C' | left; exists e; split; [exact Ne | split; assumption]]].
    - apply (teq_nat_rel _ _ _ _ _ D) in HR'; destruct HR' as (_ & _ & S & S' & Q).
      split; [exact (rnfs_unshift _ _ Rc (proj1 S)) |].
      split; [exact (rnfs_unshift _ _ Rc' (proj1 S')) |].
      destruct (Q dvar) as (t & Ht & Ht').
      exists t; split; [apply cnf_unshift; assumption |].
      split; [apply cnf_unshift; assumption | right; split; assumption]. }
  split; [exact Rc | split; [exact Rc' |]].
  split; [| split; [| intros sigma; destruct (P sigma) as (_ & _ & t & H1 & H2 & _); exists t; split; assumption]].
  - apply cnumeric_of; [exact Rc | intros m sigma; apply (P sigma)
      | intros sigma; destruct (P sigma) as (_ & _ & t & H1 & _); exists t; exact H1 |].
    intros sigma; destruct (P sigma) as (_ & _ & t & _ & _ & [(e & Ne & He & _) | (N & _)]);
      [left; exists e; split; assumption | right; exact N].
  - apply cnumeric_of; [exact Rc' | intros m sigma; apply (P sigma)
      | intros sigma; destruct (P sigma) as (_ & _ & t & _ & H2 & _); exists t; exact H2 |].
    intros sigma; destruct (P sigma) as (_ & _ & t & _ & _ & [(e & Ne & _ & He) | (_ & N)]);
      [left; exists e; split; assumption | right; exact N].
Qed.

Lemma crefl_empty rho delta R : releq R empty_rel -> crefl_at l U TEmpty rho delta R.
Proof.
  intros HR c c' Rc Rc' H; apply HR.
  assert (P : forall sigma, (forall m, rnfs (c m sigma)) /\ (forall m, rnfs (c' m sigma)) /\
    exists t, cnf c sigma t /\ cnf c' sigma t).
  { intros sigma; destruct (H sigma) as [(e & Ne & N & N') | (R' & D & HR')].
    - destruct (cneu_nf _ _ _ _ _ _ (proj1 Rc) (or_intror eq_refl) N) as (C & B),
        (cneu_nf _ _ _ _ _ _ (proj1 Rc') (or_intror eq_refl) N') as (C' & B').
      split; [exact B | split; [exact B' | exists e; split; assumption]].
    - apply (teq_empty_rel _ _ _ _ _ D) in HR'; destruct HR' as (_ & _ & S & S' & Q).
      split; [exact (rnfs_unshift _ _ Rc S) |].
      split; [exact (rnfs_unshift _ _ Rc' S') |].
      destruct (Q dvar) as (t & Ht & Ht').
      exists t; split; apply cnf_unshift; assumption. }
  split; [exact Rc | split; [exact Rc' |]].
  split; [intros m sigma; apply (P sigma) | split; [intros m sigma; apply (P sigma) | apply P]].
Qed.

Lemma crefl_unit rho delta R : releq R unit_rel -> crefl_at l U TUnit rho delta R.
Proof.
  intros HR c c' Rc Rc' H; apply HR.
  split; [exact Rc | split; [exact Rc' |]]; intros sigma.
  destruct (H sigma) as [(e & Ne & N & N') | (R' & D & HR')].
  - split; [exact (cneu_unit _ _ _ _ _ (proj1 Rc) N) | exact (cneu_unit _ _ _ _ _ (proj1 Rc') N')].
  - apply (teq_unit_rel _ _ _ _ _ D) in HR'; destruct HR' as (_ & _ & Q).
    destruct (Q dvar) as (Ht & Ht'); split; apply cnf_unshift; assumption.
Qed.

(** * Gluing *)

Lemma cglue_nat rho delta R : releq R nat_rel -> cglue_at l U TNat rho delta R.
Proof.
  intros HR c d Rc Hd H; apply HR; apply HR in Hd.
  destruct Hd as (Rd & _ & Sd & _ & _).
  assert (Q : forall sigma, exists t, cnf c sigma t /\ cnf d sigma t).
  { intros sigma; destruct (H sigma) as (x & R' & D & Hx & Ax).
    apply (teq_nat_rel _ _ _ _ _ D) in Hx; destruct Hx as (Rx & _ & _ & _ & Px).
    destruct (Px dvar) as (t & Ht & Hd').
    exists t; split; [| apply cnf_unshift; [exact Rd | exact Hd']].
    destruct Ax as [Ax | (e & N & Nx)].
    - exact (cnf_below _ _ _ _ _ (proj1 Rc) (proj2 Ax) Ht).
    - rewrite (cnf_unique _ _ _ _ Ht (proj1 (cneu_nf _ _ _ _ _ _ (proj1 Rx) (or_introl eq_refl) Nx))).
      exact (proj1 (cneu_nf _ _ _ _ _ _ (proj1 Rc) (or_introl eq_refl) N)). }
  assert (B : forall m sigma, rnfs (c m sigma)).
  { intros m sigma; destruct (H sigma) as (x & R' & D & Hx & Ax).
    apply (teq_nat_rel _ _ _ _ _ D) in Hx; destruct Hx as (_ & _ & Bx & _ & _).
    destruct Ax as [Ax | (e & N & _)].
    - destruct (proj1 Ax m) as (m' & L'); exact (rnfs_le _ _ L' (proj1 Bx m' dvar)).
    - exact (proj2 (cneu_nf _ _ _ _ _ _ (proj1 Rc) (or_introl eq_refl) N) m). }
  split; [exact Rc | split; [exact Rd |]].
  split; [exact (cnumeric_same _ _ Q B Sd) | split; [exact Sd | exact Q]].
Qed.

Lemma cglue_empty rho delta R : releq R empty_rel -> cglue_at l U TEmpty rho delta R.
Proof.
  intros HR c d Rc Hd H; apply HR; apply HR in Hd.
  destruct Hd as (Rd & _ & Bd & _ & _).
  assert (Q : forall sigma, exists t, cnf c sigma t /\ cnf d sigma t).
  { intros sigma; destruct (H sigma) as (x & R' & D & Hx & Ax).
    apply (teq_empty_rel _ _ _ _ _ D) in Hx; destruct Hx as (Rx & _ & _ & _ & Px).
    destruct (Px dvar) as (t & Ht & Hd').
    exists t; split; [| apply cnf_unshift; [exact Rd | exact Hd']].
    destruct Ax as [Ax | (e & N & Nx)].
    - exact (cnf_below _ _ _ _ _ (proj1 Rc) (proj2 Ax) Ht).
    - rewrite (cnf_unique _ _ _ _ Ht (proj1 (cneu_nf _ _ _ _ _ _ (proj1 Rx) (or_intror eq_refl) Nx))).
      exact (proj1 (cneu_nf _ _ _ _ _ _ (proj1 Rc) (or_intror eq_refl) N)). }
  assert (B : forall m sigma, rnfs (c m sigma)).
  { intros m sigma; destruct (H sigma) as (x & R' & D & Hx & Ax).
    apply (teq_empty_rel _ _ _ _ _ D) in Hx; destruct Hx as (_ & _ & Bx & _ & _).
    destruct Ax as [Ax | (e & N & _)].
    - destruct (proj1 Ax m) as (m' & L'); exact (rnfs_le _ _ L' (Bx m' dvar)).
    - exact (proj2 (cneu_nf _ _ _ _ _ _ (proj1 Rc) (or_intror eq_refl) N) m). }
  split; [exact Rc | split; [exact Rd | split; [exact B | split; [exact Bd | exact Q]]]].
Qed.

Lemma cglue_unit rho delta R : releq R unit_rel -> cglue_at l U TUnit rho delta R.
Proof.
  intros HR c d Rc Hd H; apply HR; apply HR in Hd.
  destruct Hd as (Rd & _ & Pd).
  split; [exact Rc | split; [exact Rd |]]; intros sigma; split; [| exact (proj1 (Pd sigma))].
  destruct (H sigma) as (x & R' & D & Hx & Ax).
  apply (teq_unit_rel _ _ _ _ _ D) in Hx; destruct Hx as (Rx & _ & Px).
  destruct Ax as [Ax | (e & N & _)].
  - exact (cnf_below _ _ _ _ _ (proj1 Rc) (proj2 Ax) (proj1 (Px dvar))).
  - exact (cneu_unit _ _ _ _ _ (proj1 Rc) N).
Qed.

End Nat.
