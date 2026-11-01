(** The statements of NbeReflect.v at [bool], C4's Norm, part
    (n3d7b3b1) (docs/plans/c4-norm.md): reflection, gluing, readback,
    eventual definedness and type readback at [bool] and its relation;
    and readback at a Glue type whose cofibration holds, and at a
    decoded [TEl t], from readback at the unfolded closure, which the
    cases at the right unfoldings of [teq_] use. A computation related
    at [bool] reads only normal forms and is stable (NbePer.v), so
    reflection asks its neutrals to be neither [true] nor [false]: at a
    stage where both sides read a neutral, nothing is known of later
    stages.

    Source: Written here, following C3's NbeGlueBool.v
    (CartesianCircle), whose statements are at the type [bool], and
    C3's [crb_head] (NbeGlue.v), readback at the head of a type.
    Departures:
    - The statements are at a closure and a relation equivalent to
      [bool_rel], and readback at two closures of [bool]; a closure
      equal to [bool] at its head is [bool] ([teq_bool_head]).
    - Readback at an unfolded closure is one fuel down, as reflection
      is (NbeReflect.v), and at [TEl t] under the environment of the
      code [t] reads ([crb_el]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeReflect,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeCofReadings,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import NbeShiftLaws NbeCofReadings.
From Loquat.CartesianUniverses Require Export NbeReflect.
Import ListNotations.

(** * Readback at an unfolded closure *)

(** Readback at a Glue type whose cofibration holds is readback at its
    [T], one fuel down. *)
Lemma crb_glue_on a T f B rho delta c t : cenv_mono rho -> cmono c -> decide [] (csubst delta a) = true ->
  crb T rho delta c t -> crb (TGlue a T f B) rho delta c t.
Proof.
  intros Hr Mc Ha (m & Hm); exists (S m); simpl; rewrite Ha.
  apply (readback_le m m _ (cat rho m) _ delta _ (c m));
    [lia | intros k; apply Hr; lia | apply seq_refl | apply Mc; lia | exact Hm].
Qed.

(** Readback at [TEl t], where [t] reads a code at the identity stage,
    is readback at the code's decoding under the environment of the
    codes [t] reads, one fuel down. *)
Lemma crb_el t0 rho delta A1 delta1 c t : cenv_mono rho -> cmono c ->
  ccode (ceval t0 rho delta) dvar A1 delta1 ->
  crb A1 (ccode_env (ceval t0 rho delta) dvar) delta1 c t -> crb (TEl t0) rho delta c t.
Proof.
  intros Hr Mv (m1 & rho1 & E1) (m & Hm); pose proof (cmono_eval t0 rho delta Hr) as Mc.
  exists (S (Nat.max m m1)); simpl.
  pose proof (Mc _ _ (Nat.le_max_r m m1) dvar) as L1; rewrite E1 in L1.
  destruct (rle_code_inv _ _ _ _ L1) as (rhoM & deltaM & EM & HdM).
  pose proof (eval_le (Nat.max m m1) (Nat.max m m1) t0 (cat rho (Nat.max m m1))
                (cat rho (S (Nat.max m m1))) delta dvar (le_n _)
                ltac:(intros k; apply Hr; lia)) as L2.
  change (eval (Nat.max m m1) t0 (cat rho (Nat.max m m1)) delta dvar)
    with (ceval t0 rho delta (Nat.max m m1) dvar) in L2.
  rewrite EM in L2; destruct (rle_code_inv _ _ _ _ L2) as (rhor & deltar & Er & Hdr).
  rewrite Er; apply (readback_le m (Nat.max m m1) _ (cat (ccode_env (ceval t0 rho delta) dvar) m) _ delta1 _ (c m));
    [lia | | intros i; rewrite <- Hdr, <- HdM; reflexivity | apply Mv; lia | exact Hm].
  intros k s; unfold cat, ccode_env.
  pose proof (rle_trans _ _ _ (Mc _ _ (Nat.le_max_l m m1) dvar) (eq_ind _ (fun b => rle b _) L2 _ (eq_sym EM)))
    as L3.
  rewrite Er in L3; exact (rd_cenv_rle _ _ k s L3).
Qed.

(** * Readings at [bool] *)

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

Lemma rnfs_rrel a b : rrel a b -> rnfs b -> rnfs a.
Proof.
  intros H [-> | (t & ->)]; destruct a; simpl in H; try contradiction; try discriminate;
    first [left; reflexivity | right; eexists; reflexivity].
Qed.

Lemma rnfs_unshift c sigma : creg c -> (forall m s, rnfs (comp_shift sigma c m s)) ->
  forall m, rnfs (c m sigma).
Proof.
  intros (_ & Rc) B m.
  exact (rnfs_rrel _ _ (Rc m _ _ (seq_sym _ _ (dcomp_id_l sigma))) (B m dvar)).
Qed.

Lemma cnf_below c d sigma sigma' t : cmono c ->
  (forall m, exists m', rle (d m sigma') (c m' sigma)) -> cnf d sigma' t -> cnf c sigma t.
Proof.
  intros Hc H (m & Hm); destruct (H m) as (m' & Hl).
  exists m'; intros m'' L; apply (rnfo_le (c m' sigma)); [apply Hc, L | apply (rnfo_le _ _ _ Hl), Hm, le_n].
Qed.

(** A computation that reads only normal forms, at each stage those of
    one that behaves as a boolean, behaves as one. *)
Lemma cbool_same c d : (forall sigma, exists t, cnf c sigma t /\ cnf d sigma t) ->
  (forall m sigma, rnfs (c m sigma)) -> cboolean d -> cboolean c.
Proof.
  intros H B (_ & S); split; [exact B |]; intros sigma s t Ht Hc.
  destruct (H sigma) as (t1 & H1 & H1'); rewrite <- (cnf_unique _ _ _ _ Hc H1) in H1'.
  destruct (H (dcomp s sigma)) as (t2 & H2 & H2').
  rewrite (cnf_unique _ _ _ _ (S _ s _ Ht H1') H2'); exact H2.
Qed.

Section Bool.

Variables (l : nat) (U : nat -> crel).

(** A closure equal to [bool] at its head is [bool], and the relation
    is [bool_rel]. *)
Lemma teq_bool_head rho delta A1 rho1 delta1 R :
  teq_ l U TBool rho delta A1 rho1 delta1 R -> lhead A1 rho1 delta1 -> A1 = TBool /\ releq R bool_rel.
Proof.
  intros H Hl; inversion H; subst.
  - split; [reflexivity | assumption].
  - unfold lhead in Hl; congruence.
  - destruct (H1 dvar) as (A2 & delta2 & Hc); destruct (Hl _ _ Hc).
Qed.

Lemma teq_bool_rel rho delta rho1 delta1 R :
  teq_ l U TBool rho delta TBool rho1 delta1 R -> releq R bool_rel.
Proof. intros H; exact (proj2 (teq_bool_head _ _ _ _ _ _ H I)). Qed.

(** A computation that reads a neutral at [bool] reads it as a normal
    form, and reads only normal forms. *)
Lemma cneu_bool rho delta c sigma e : cmono c -> cneu l U TBool rho delta c sigma e ->
  cnf c sigma e /\ forall m, rnfs (c m sigma).
Proof.
  intros Mc N; destruct (cneu_head l U _ _ _ _ _ _ (I : lhead TBool rho delta) N)
    as (A1 & rho1 & delta1 & R1 & _ & Hh & D & L1 & L2).
  destruct (teq_bool_head _ _ _ _ _ _ D Hh) as (-> & _); split.
  - destruct (L2 1) as (m & Hm); simpl in Hm.
    destruct (c m sigma) eqn:E; simpl in Hm; try contradiction; try discriminate.
    injection Hm as ->; exists m; intros m' L; apply (rnfo_le (c m sigma)); [apply Mc, L | rewrite E; reflexivity].
  - intros m; destruct (L1 m) as (m' & Hm); apply (rnfs_le (reflect m' TBool (cat rho1 m') delta1 e)); [exact Hm |].
    destruct m'; [left | right; eexists]; reflexivity.
Qed.

(** * The statements at [bool] *)

Lemma crefl_bool rho delta R : releq R bool_rel -> crefl_at l U TBool rho delta R.
Proof.
  intros HR c c' Rc Rc' H; apply HR.
  assert (P : forall sigma, (forall m, rnfs (c m sigma)) /\ (forall m, rnfs (c' m sigma)) /\
    exists t, cnf c sigma t /\ cnf c' sigma t /\
    (t = ttrue \/ t = tfalse -> cstable (comp_shift sigma c) /\ cstable (comp_shift sigma c'))).
  { intros sigma; destruct (H sigma) as [(e & Ne & N & N') | (R' & D & HR')].
    - destruct (cneu_bool _ _ _ _ _ (proj1 Rc) N) as (C & B), (cneu_bool _ _ _ _ _ (proj1 Rc') N') as (C' & B').
      split; [exact B | split; [exact B' |]].
      exists e; split; [exact C | split; [exact C' | intros He; destruct Ne as (Ne & _); contradiction]].
    - apply (teq_bool_rel _ _ _ _ _ D) in HR'; destruct HR' as (_ & _ & S & S' & P).
      split; [exact (rnfs_unshift _ _ Rc (proj1 S)) |].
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

Lemma cglue_bool rho delta R : releq R bool_rel -> cglue_at l U TBool rho delta R.
Proof.
  intros HR c d Rc Hd H; apply HR; apply HR in Hd.
  destruct Hd as (Rd & _ & Sd & _ & _).
  assert (Q : forall sigma, exists t, cnf c sigma t /\ cnf d sigma t).
  { intros sigma; destruct (H sigma) as (x & R' & D & Hx & Ax).
    apply (teq_bool_rel _ _ _ _ _ D) in Hx; destruct Hx as (Rx & _ & _ & _ & Px).
    destruct (Px dvar) as (t & Ht & Hd').
    exists t; split; [| apply cnf_unshift; [exact Rd | exact Hd']].
    destruct Ax as [Ax | (e & N & Nx)].
    - exact (cnf_below _ _ _ _ _ (proj1 Rc) (proj2 (cagree_rcof _ _ _ Rc Ax)) Ht).
    - rewrite (cnf_unique _ _ _ _ Ht (proj1 (cneu_bool _ _ _ _ _ (proj1 Rx) Nx))).
      exact (proj1 (cneu_bool _ _ _ _ _ (proj1 Rc) N)). }
  assert (B : forall m sigma, rnfs (c m sigma)).
  { intros m sigma; destruct (H sigma) as (x & R' & D & Hx & Ax).
    apply (teq_bool_rel _ _ _ _ _ D) in Hx; destruct Hx as (_ & _ & Bx & _ & _).
    destruct Ax as [Ax | (e & N & _)].
    - destruct (proj1 (cagree_rcof _ _ _ Rc Ax) m) as (m' & L');
        exact (rnfs_le _ _ L' (proj1 Bx m' dvar)).
    - exact (proj2 (cneu_bool _ _ _ _ _ (proj1 Rc) N) m). }
  split; [exact Rc | split; [exact Rd |]].
  split; [exact (cbool_same _ _ Q B Sd) | split; [exact Sd | exact Q]].
Qed.

End Bool.

Lemma crb_bool rho delta rho' delta' R : releq R bool_rel -> crb_at TBool rho delta TBool rho' delta' R.
Proof.
  intros HR c c' Hc; apply HR in Hc; destruct Hc as (_ & _ & _ & _ & P).
  destruct (P dvar) as (t & (m & Hm) & (m' & Hm')).
  exists t; split; [exists (S m) | exists (S m')]; simpl; [apply Hm | apply Hm']; lia.
Qed.

Lemma cdef_bool R : releq R bool_rel -> cdef_at R.
Proof.
  intros HR c c' Hc sigma; apply HR in Hc; destruct Hc as (_ & _ & _ & _ & P).
  destruct (P sigma) as (t & (m & Hm) & _); exists m; intros E.
  specialize (Hm m (le_n m)); rewrite E in Hm; discriminate.
Qed.

Lemma crbty_bool rho delta rho' delta' : crbty_at TBool rho delta TBool rho' delta'.
Proof. exists TBool; split; exists 1; reflexivity. Qed.

(** * Examples *)

(** A computation reading [true] at every stage reads back to [true]
    at a Glue type over [bool] on the true cofibration. *)
Example crb_glue_top_true rho delta f B : cenv_mono rho ->
  crb (TGlue ctop TBool f B) rho delta (fun _ _ => RNf ttrue) ttrue.
Proof.
  intros Hr; apply crb_glue_on; [exact Hr | intros m m' _ s; apply rle_refl | reflexivity |].
  exists 1; reflexivity.
Qed.
