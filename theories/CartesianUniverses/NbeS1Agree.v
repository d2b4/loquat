(** Laws of the circle's relation [s1per] (NbePerS1.v) and of
    agreement at one stage in C4's completeness model, toward the cases
    at the circle of C4's Norm, part (n3d7b3b2) (docs/plans/c4-norm.md):
    readings at pointwise equal stages, a neutral at the circle read as
    a normal form from some fuel on, and [cagree1], which relates a
    computation at a stage to another read at [dvar], with what it
    gives of normal forms and stuck compositions; [s1per] moves up the
    cofinal order on either side, and asks of the left side of a stuck
    composition what it asks of the right.

    Source: Written here, following C3's NbeS1Agree.v (CartesianCircle), whose
    [cs1] is C4's [s1per]. Departures: a closure equal to the circle at
    its head is the circle ([teq_s1_head]), where C3 reads it off
    [cteq] at the closure's head; [crnf_ext] (NbeExtReadings.v) stands
    for C3's [crnf_comp_eq].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeReflect,
    CartesianUniverses.NbeCofS1, CartesianUniverses.NbeExtReadings,
    CartesianUniverses.NbeS1Laws, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianUniverses Require Import NbeCofS1 NbeExtReadings NbeS1Laws.
From Loquat.CartesianUniverses Require Export NbeReflect.

(** * Readings at pointwise equal stages *)

Lemma creg_rle c m sigma sigma' : creg c -> seq sigma sigma' -> rle (c m sigma) (c m sigma').
Proof. intros (_ & R) Hs; exact (proj1 (rrel_req _ _ (R m sigma sigma' Hs))). Qed.

Lemma creg_nf c m sigma sigma' t : creg c -> seq sigma sigma' -> c m sigma = RNf t ->
  c m sigma' = RNf t.
Proof. intros R Hs E; pose proof (creg_rle c m _ _ R Hs) as L; rewrite E in L; exact L. Qed.

Lemma rle_bot_inv a : rle a RBot -> a = RBot.
Proof. destruct a; simpl; try discriminate; try contradiction; reflexivity. Qed.

(** * Neutrals at the circle *)

Section Neutral.

Variables (l : nat) (U : nat -> crel).

(** A closure equal to the circle at its head is the circle, and the
    relation is [s1_rel]. *)
Lemma teq_s1_head rho delta A1 rho1 delta1 R :
  teq_ l U TS1 rho delta A1 rho1 delta1 R -> lhead A1 rho1 delta1 -> A1 = TS1 /\ releq R s1_rel.
Proof.
  intros H Hl; inversion H; subst.
  - split; [reflexivity | assumption].
  - unfold lhead in Hl; congruence.
  - destruct (proj1 H1) as (A2 & delta2 & Hc); destruct (Hl _ _ Hc).
Qed.

Lemma teq_s1_rel rho delta rho1 delta1 R :
  teq_ l U TS1 rho delta TS1 rho1 delta1 R -> releq R s1_rel.
Proof. intros H; exact (proj2 (teq_s1_head _ _ _ _ _ _ H I)). Qed.

(** Reflection at the circle reads the neutral as a normal form, so a
    neutral reading at the circle is that normal form from some fuel
    on. *)
Lemma cneu_s1 rho delta c sigma e : cmono c -> cneu l U TS1 rho delta c sigma e ->
  exists m0, forall m, m0 <= m -> c m sigma = RNf e.
Proof.
  intros M N; destruct (cneu_head l U _ _ _ _ _ _ (I : lhead TS1 rho delta) N)
    as (A1 & rho1 & delta1 & R1 & _ & Hh & D & _ & L).
  destruct (teq_s1_head _ _ _ _ _ _ D Hh) as (-> & _).
  destruct (L 1) as (m0 & H); simpl in H.
  exists m0; intros m Hm; pose proof (M _ _ Hm sigma) as Mm; rewrite H in Mm.
  exact Mm.
Qed.

End Neutral.

Lemma crnf_shift c sigma e : creg c -> (exists m0, forall m, m0 <= m -> c m sigma = RNf e) ->
  crnf (comp_shift sigma c) e.
Proof.
  intros R (m0 & E); exists m0; intros m Hm.
  exact (creg_nf c m sigma _ e R (seq_sym _ _ (dcomp_id_l sigma)) (E m Hm)).
Qed.

Lemma s1per_crnf_r c c' t : s1per c c' -> crnf c t -> crnf c' t.
Proof.
  intros S; destruct S as [c c' t' Ht Ht' | c c' r r' a a' Hh]; intros C.
  - rewrite (crnf_unique _ _ _ C Ht); exact Ht'.
  - exfalso; exact (crnf_chcom _ _ _ _ _ C Hh).
Qed.

Lemma s1per_def c c' : s1per c c' -> exists m, c m dvar <> RBot.
Proof.
  intros S; destruct S as [c c' t (m & E) _ | c c' r r' a a' (m & E) _ _ _ _ _ _]; exists m.
  - rewrite (E m (le_n m)); discriminate.
  - destruct (E m (le_n m)) as (t & u & ->); discriminate.
Qed.

(** * Agreement at one stage *)

(** [c] agrees at the stage [s] with [x] read at [dvar]: their readings
    are cofinal, or both read one normal form from some fuel on. *)
Definition cagree1 (c : comp) (s : stage) (x : comp) : Prop :=
  rcof (fun m => c m s) (fun m => x m dvar) \/
  exists t, (exists m0, forall m, m0 <= m -> c m s = RNf t) /\ crnf x t.

Lemma cagree1_c0le c s x : creg c -> rcof (fun m => c m s) (fun m => x m dvar) ->
  c0le (comp_shift s c) x /\ c0le x (comp_shift s c).
Proof.
  intros R (L1 & L2); split; intros m.
  - destruct (L1 m) as (m' & V); exists m'; eapply rle_trans; [| exact V].
    exact (creg_rle c m _ _ R (dcomp_id_l s)).
  - destruct (L2 m) as (m' & V); exists m'; eapply rle_trans; [exact V |].
    exact (creg_rle c m' _ _ R (seq_sym _ _ (dcomp_id_l s))).
Qed.

Lemma cagree1_crnf c s x t : creg c -> cagree1 c s x -> crnf x t -> crnf (comp_shift s c) t.
Proof.
  intros R [A | (t' & E & Hx)] Hx0.
  - destruct (cagree1_c0le _ _ _ R A) as (_ & L).
    exact (crnf_cle x _ t (cmono_c0mono _ (proj1 (creg_shift s _ R))) L Hx0).
  - rewrite (crnf_unique _ _ _ Hx0 Hx); exact (crnf_shift _ _ _ R E).
Qed.

Lemma cagree1_chcom c s x r r' a : creg c -> cagree1 c s x -> chcom x r r' a ->
  chcom (comp_shift s c) r r' a /\
  cle1 (chtube x) (chtube (comp_shift s c)) /\ cle1 (chbase x) (chbase (comp_shift s c)).
Proof.
  intros R [A | (t & _ & Hx)] H; [| destruct (crnf_chcom _ _ _ _ _ Hx H)].
  destruct (cagree1_c0le _ _ _ R A) as (_ & L).
  split; [exact (chcom_cle x _ _ _ _ (cmono_c0mono _ (proj1 (creg_shift s _ R))) L H) |].
  split; intros m sigma; destruct (L m) as (m' & V); exists m';
    [exact (proj1 (vle_tube_base _ _ V) sigma) | exact (proj2 (vle_tube_base _ _ V) sigma)].
Qed.

(** [s1per] moves up the order on either side. *)
Lemma s1per_move_l x y c : s1per x y -> cmono c -> cmono y -> cle1 x c -> s1per c y.
Proof. intros S Mc My L; exact (s1per_cle0 _ _ S _ _ Mc My L (fun m sigma => ex_intro _ m (rle_refl _))). Qed.

Lemma s1per_move_r x y d : s1per x y -> cmono x -> cmono d -> cle1 y d -> s1per x d.
Proof. intros S Mx Md L; exact (s1per_cle0 _ _ S _ _ Mx Md (fun m sigma => ex_intro _ m (rle_refl _)) L). Qed.

(** What [s1per] asks of two stuck compositions: every premise of
    [s1per_hcom]. *)
Lemma s1per_hcom_inv2 x y r r' a a' : s1per x y -> chcom x r r' a -> chcom y r r' a' ->
  (forall sigma, Semantics.sat sigma a <-> Semantics.sat sigma a') /\
  (forall sigma z, Semantics.sat sigma a ->
     s1per (comp_shift (dscons z sigma) (chtube x)) (comp_shift (dscons z sigma) (chtube y))) /\
  (forall sigma, s1per (comp_shift sigma (chbase x)) (comp_shift sigma (chbase y))) /\
  (forall sigma, Semantics.sat sigma a ->
     s1per (comp_shift (dscons (dsubst sigma r) sigma) (chtube x)) (comp_shift sigma (chbase x))) /\
  (forall sigma, Semantics.sat sigma a' ->
     s1per (comp_shift (dscons (dsubst sigma r) sigma) (chtube y)) (comp_shift sigma (chbase y))) /\
  (forall d d', s1coh x r r' a d d' -> s1per d d') /\ s1stuck x r r' a /\
  (forall d d', s1coh y r r' a' d d' -> s1per d d') /\ s1stuck y r r' a'.
Proof.
  intros S Hx' Hy'; destruct S as [x y t Hx _ _ _ | x y r1 r1' a0 a1 Hx Hy Ha Ht Hb Hlx Hly K U K' U'];
    [destruct (crnf_chcom _ _ _ _ _ Hx Hx') |].
  destruct (chcom_unique _ _ _ _ _ _ _ Hx Hx') as (-> & -> & ->).
  destruct (chcom_unique _ _ _ _ _ _ _ Hy Hy') as (_ & _ & ->); tauto.
Qed.

(** What [s1per] asks of the left side of a stuck composition. *)
Lemma s1per_hcom_inv x y r r' a : s1per x y -> chcom y r r' a ->
  exists a0, chcom x r r' a0 /\ (forall sigma, Semantics.sat sigma a0 <-> Semantics.sat sigma a) /\
    (forall sigma z, Semantics.sat sigma a0 ->
       s1per (comp_shift (dscons z sigma) (chtube x)) (comp_shift (dscons z sigma) (chtube y))) /\
    (forall sigma, s1per (comp_shift sigma (chbase x)) (comp_shift sigma (chbase y))) /\
    (forall sigma, Semantics.sat sigma a0 ->
       s1per (comp_shift (dscons (dsubst sigma r) sigma) (chtube x)) (comp_shift sigma (chbase x))).
Proof.
  intros S H; destruct S as [x y t _ Hy _ _ | x y r1 r1' a0 a1 Hx Hy Ha Ht Hb Hl _ _ _ _ _];
    [destruct (crnf_chcom _ _ _ _ _ Hy H) |].
  destruct (chcom_unique _ _ _ _ _ _ _ Hy H) as (-> & -> & ->).
  exists a0; split; [exact Hx | split; [exact Ha | split; [exact Ht | split; [exact Hb | exact Hl]]]].
Qed.
