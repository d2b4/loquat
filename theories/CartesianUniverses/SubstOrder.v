(** An order of C4's readings up to a substitution of terms, graded by
    a fuel: [rsub g a b] holds when [a] is [b] with some readings
    undefined, except that a closure, a code or a reflected neutral of
    [a] may hold its term or type under a substitution of terms [sg],
    where [b]'s holds it under an environment above the values of
    [sg]'s terms at every fuel up to [g]; its reflexivity, its inclusion
    of FuelOrder.v's order and Similarity.v's similarity, and its
    composition with both. The order is graded because a closure's
    body evaluates its substitution's terms at every fuel it is applied
    at, so no single fuel of the environment's values bounds them. Part
    (n3d8h3c1) of C4's Norm (docs/plans/c4-norm.md), toward a family's
    instance on an arbitrary right side of the Kan predicate, which
    evaluation reaches under the substitution of the filler (the
    decision of 2026-11-05 on that instance).

    Source: Written here, following C3's SubstOrder.v (CartesianCircle)
    with a clause at the codes [RCode], related as closures are. C3's
    follows its Similarity.v and FuelOrder.v, and cites Abel,
    Normalization by Evaluation: Dependent Types and Impredicativity,
    habilitation thesis, LMU München, §3.5 (p. 26, footnote 8), on
    closures holding terms under a substitution.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.EvalSimilar, CartesianUniverses.Fuel,
    CartesianUniverses.SubstLaws, CartesianUniverses.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export EvalSimilar.
From Loquat.CartesianUniverses Require Import Fuel SubstLaws SyntaxLaws.

(** * The relation *)

(** [rsub g a b]: [a] is [b] with some readings [RBot], but that a
    closure [RLam t ρ δ] of [a] may hold [t] substituted of dimensions
    by [τ] and of terms by [up sg], where [b]'s closure holds [t] under
    an environment [ρ'] above the values of [sg]'s terms under [ρ] and
    [δ] at every fuel up to [g], and the stage [δ ∘ τ]; and so for the
    type of a reflected neutral and the decoding of a code, by [sg]. *)
Fixpoint rsub (g : nat) (a b : rd) {struct b} : Prop :=
  match a, b with
  | RBot, _ => True
  | RNf t, RNf t' => t = t'
  | RNe A rho delta e, RNe A' rho' delta' e' =>
      e = e' /\ exists sg tau, A = ty_subst sg (ty_dsubst tau A') /\
        seq (dcomp delta tau) delta' /\
        forall k j sigma, j <= g -> rsub g (eval j (sg k) rho delta sigma) (rho' k sigma)
  | RLam t rho delta, RLam t' rho' delta' =>
      exists sg tau, t = tm_subst (up sg) (tm_dsubst tau t') /\
        seq (dcomp delta tau) delta' /\
        forall k j sigma, j <= g -> rsub g (eval j (sg k) rho delta sigma) (rho' k sigma)
  | RPair a1 a2, RPair b1 b2 => rsub g a1 b1 /\ rsub g a2 b2
  | RPath f, RPath f' => forall r, rsub g (f r) (f' r)
  | RGlue a1, RGlue b1 => rsub g a1 b1
  | RHcom r r' c t u, RHcom r2 r2' c2 t2 u2 =>
      r = r2 /\ r' = r2' /\ c = c2 /\ (forall sigma, rsub g (t sigma) (t2 sigma)) /\
        forall sigma, rsub g (u sigma) (u2 sigma)
  | RCode A rho delta, RCode A' rho' delta' =>
      exists sg tau, A = ty_subst sg (ty_dsubst tau A') /\
        seq (dcomp delta tau) delta' /\
        forall k j sigma, j <= g -> rsub g (eval j (sg k) rho delta sigma) (rho' k sigma)
  | _, _ => False
  end.

Definition vsub (g : nat) (v v' : val) : Prop := forall sigma, rsub g (v sigma) (v' sigma).

(** [env_sub g sg ρ δ ρ']: the values of the terms of [sg] under [ρ]
    and [δ], at every fuel up to [g], are below [ρ']. *)
Definition env_sub (g : nat) (sg : nat -> tm) (rho : nat -> val) (delta : stage)
  (rho' : nat -> val) : Prop :=
  forall k j sigma, j <= g -> rsub g (eval j (sg k) rho delta sigma) (rho' k sigma).

Lemma rsub_bot g b : rsub g RBot b.
Proof. destruct b; exact I. Qed.

(** The value of a variable, at a fuel that reads it or none. *)
Lemma eval_var_cases j k rho delta sigma :
  eval j (var k) rho delta sigma = RBot \/ eval j (var k) rho delta sigma = rho k sigma.
Proof. destruct j; [left | right]; reflexivity. Qed.

(** * Reflexivity and the orders it includes *)

Lemma up_var : forall n, up var n = var n.
Proof. intros [| n]; reflexivity. Qed.

Lemma tm_subst_up_id t : tm_subst (up var) (tm_dsubst dvar t) = t.
Proof. rewrite tm_dsubst_id, (tm_subst_ext t _ var up_var); apply tm_subst_id. Qed.

Lemma ty_subst_id_dvar A : ty_subst var (ty_dsubst dvar A) = A.
Proof. rewrite ty_dsubst_id; apply ty_subst_id. Qed.

(** A renaming as the substitution of the variables it renames to. *)
Lemma tm_ren_as_subst xi t : tm_ren (up_ren xi) t = tm_subst (up (fun k => var (xi k))) t.
Proof.
  rewrite <- (tm_subst_id (tm_ren _ t)), tm_subst_ren; apply tm_subst_ext; intros [| n]; reflexivity.
Qed.

Lemma rsub_of_rle g b : forall a, rle a b -> rsub g a b.
Proof.
  induction b as [t | A rho IH delta e | t rho IH delta | b1 IH1 b2 IH2 | f IH | b IH | r r' c t IHt u IHu | A rho IH delta |];
    intros [t0 | A0 rho0 delta0 e0 | t0 rho0 delta0 | a1 a2 | f0 | a0 | r0 r0' c0 t1 u1 | A0 rho0 delta0 |] H;
    cbn in H |- *; try easy; try (injection H as ->; reflexivity).
  - destruct H as (-> & Hd & -> & Hr); split; [reflexivity |].
    exists var, dvar; split; [symmetry; apply ty_subst_id_dvar |].
    split; [intros i; rewrite <- Hd; apply dcomp_id_r |].
    intros k j sigma _; destruct (eval_var_cases j k rho0 delta0 sigma) as [-> | ->];
      [apply rsub_bot | apply IH, Hr].
  - destruct H as (-> & Hd & Hr); exists var, dvar; split; [symmetry; apply tm_subst_up_id |].
    split; [intros i; rewrite <- Hd; apply dcomp_id_r |].
    intros k j sigma _; destruct (eval_var_cases j k rho0 delta0 sigma) as [-> | ->];
      [apply rsub_bot | apply IH, Hr].
  - destruct H; split; [apply IH1 | apply IH2]; assumption.
  - intros r; apply IH, H.
  - apply IH, H.
  - destruct H as (-> & -> & -> & Ht & Hu); repeat split; intros s; [apply IHt, Ht | apply IHu, Hu].
  - destruct H as (-> & Hd & Hr); exists var, dvar; split; [symmetry; apply ty_subst_id_dvar |].
    split; [intros i; rewrite <- Hd; apply dcomp_id_r |].
    intros k j sigma _; destruct (eval_var_cases j k rho0 delta0 sigma) as [-> | ->];
      [apply rsub_bot | apply IH, Hr].
Qed.

Lemma rsub_refl g a : rsub g a a.
Proof. apply rsub_of_rle, rle_refl. Qed.

Lemma vsub_refl g v : vsub g v v.
Proof. intros sigma; apply rsub_refl. Qed.

Lemma rsub_of_rsim g b : forall a, rsim a b -> rsub g a b.
Proof.
  induction b as [t | A rho IH delta e | t rho IH delta | b1 IH1 b2 IH2 | f IH | b IH | r r' c t IHt u IHu | A rho IH delta |];
    intros [t0 | A0 rho0 delta0 e0 | t0 rho0 delta0 | a1 a2 | f0 | a0 | r0 r0' c0 t1 u1 | A0 rho0 delta0 |] H;
    cbn in H |- *; try easy; try (injection H as ->; reflexivity).
  - destruct H as (-> & xi & tau & -> & Hd & Hr); split; [reflexivity |].
    exists (fun k => var (xi k)), tau; split; [symmetry; apply ty_subst_var_ren |]; split; [exact Hd |].
    intros k j sigma _; destruct (eval_var_cases j (xi k) rho0 delta0 sigma) as [-> | ->];
      [apply rsub_bot | apply IH, Hr].
  - destruct H as (xi & tau & -> & Hd & Hr); exists (fun k => var (xi k)), tau.
    split; [apply tm_ren_as_subst |]; split; [exact Hd |].
    intros k j sigma _; destruct (eval_var_cases j (xi k) rho0 delta0 sigma) as [-> | ->];
      [apply rsub_bot | apply IH, Hr].
  - destruct H; split; [apply IH1 | apply IH2]; assumption.
  - intros r; apply IH, H.
  - apply IH, H.
  - destruct H as (-> & -> & -> & Ht & Hu); repeat split; intros s; [apply IHt, Ht | apply IHu, Hu].
  - destruct H as (xi & tau & -> & Hd & Hr).
    exists (fun k => var (xi k)), tau; split; [symmetry; apply ty_subst_var_ren |]; split; [exact Hd |].
    intros k j sigma _; destruct (eval_var_cases j (xi k) rho0 delta0 sigma) as [-> | ->];
      [apply rsub_bot | apply IH, Hr].
Qed.

(** * Composition with the order of the fuel and with similarity *)

Lemma rsub_le_l g c : forall a b, rle a b -> rsub g b c -> rsub g a c.
Proof.
  induction c as [t | A rho IH delta e | t rho IH delta | c1 IH1 c2 IH2 | f IH | c IH | r r' cc t IHt u IHu | A rho IH delta |];
    intros [t0 | A0 rho0 delta0 e0 | t0 rho0 delta0 | a1 a2 | f0 | a0 | r0 r0' c0 t1 u1 | A0 rho0 delta0 |]
      [t2 | A2 rho2 delta2 e2 | t2 rho2 delta2 | b1 b2 | f2 | b0 | r2 r2' cb t3 u3 | A2 rho2 delta2 |] Hab Hbc;
    cbn in Hab, Hbc |- *; try easy;
    try (repeat match goal with H : RNf _ = RNf _ |- _ => injection H as H end; subst; reflexivity).
  - destruct Hab as (-> & Hd & -> & Hr); destruct Hbc as (-> & sg & tau & -> & Hs & Hv).
    split; [reflexivity |]; exists sg, tau; split; [reflexivity | split].
    + intros i; rewrite <- (Hs i); unfold dcomp; apply dsubst_seq; exact Hd.
    + intros k j sigma Hj; apply (IH k sigma _ (eval j (sg k) rho2 delta2 sigma)); [| exact (Hv k j sigma Hj)].
      exact (proj1 (fuel_mono j j (le_n j)) _ _ _ _ _ Hr Hd sigma).
  - destruct Hab as (-> & Hd & Hr); destruct Hbc as (sg & tau & -> & Hs & Hv).
    exists sg, tau; split; [reflexivity | split].
    + intros i; rewrite <- (Hs i); unfold dcomp; apply dsubst_seq; exact Hd.
    + intros k j sigma Hj; apply (IH k sigma _ (eval j (sg k) rho2 delta2 sigma)); [| exact (Hv k j sigma Hj)].
      exact (proj1 (fuel_mono j j (le_n j)) _ _ _ _ _ Hr Hd sigma).
  - destruct Hab, Hbc; split; [eapply IH1 | eapply IH2]; eassumption.
  - intros r; eapply IH; [apply Hab | apply Hbc].
  - eapply IH; eassumption.
  - destruct Hab as (-> & -> & -> & Ht & Hu); destruct Hbc as (-> & -> & -> & Ht' & Hu').
    repeat split; intros s; [eapply IHt; [apply Ht | apply Ht'] | eapply IHu; [apply Hu | apply Hu']].
  - destruct Hab as (-> & Hd & Hr); destruct Hbc as (sg & tau & -> & Hs & Hv).
    exists sg, tau; split; [reflexivity | split].
    + intros i; rewrite <- (Hs i); unfold dcomp; apply dsubst_seq; exact Hd.
    + intros k j sigma Hj; apply (IH k sigma _ (eval j (sg k) rho2 delta2 sigma)); [| exact (Hv k j sigma Hj)].
      exact (proj1 (fuel_mono j j (le_n j)) _ _ _ _ _ Hr Hd sigma).
Qed.

Lemma rsub_le_r g c : forall a b, rsub g a b -> rle b c -> rsub g a c.
Proof.
  induction c as [t | A rho IH delta e | t rho IH delta | c1 IH1 c2 IH2 | f IH | c IH | r r' cc t IHt u IHu | A rho IH delta |];
    intros [t0 | A0 rho0 delta0 e0 | t0 rho0 delta0 | a1 a2 | f0 | a0 | r0 r0' c0 t1 u1 | A0 rho0 delta0 |]
      [t2 | A2 rho2 delta2 e2 | t2 rho2 delta2 | b1 b2 | f2 | b0 | r2 r2' cb t3 u3 | A2 rho2 delta2 |] Hab Hbc;
    cbn in Hab, Hbc |- *; try easy;
    try (repeat match goal with H : RNf _ = RNf _ |- _ => injection H as H end; subst; reflexivity).
  - destruct Hbc as (-> & Hd & -> & Hr); destruct Hab as (-> & sg & tau & -> & Hs & Hv).
    split; [reflexivity |]; exists sg, tau; split; [reflexivity | split].
    + intros i; rewrite <- Hd; apply Hs.
    + intros k j sigma Hj; exact (IH k sigma _ _ (Hv k j sigma Hj) (Hr k sigma)).
  - destruct Hbc as (-> & Hd & Hr); destruct Hab as (sg & tau & -> & Hs & Hv).
    exists sg, tau; split; [reflexivity | split].
    + intros i; rewrite <- Hd; apply Hs.
    + intros k j sigma Hj; exact (IH k sigma _ _ (Hv k j sigma Hj) (Hr k sigma)).
  - destruct Hab, Hbc; split; [eapply IH1 | eapply IH2]; eassumption.
  - intros r; eapply IH; [apply Hab | apply Hbc].
  - eapply IH; eassumption.
  - destruct Hbc as (-> & -> & -> & Ht & Hu); destruct Hab as (-> & -> & -> & Ht' & Hu').
    repeat split; intros s; [eapply IHt; [apply Ht' | apply Ht] | eapply IHu; [apply Hu' | apply Hu]].
  - destruct Hbc as (-> & Hd & Hr); destruct Hab as (sg & tau & -> & Hs & Hv).
    exists sg, tau; split; [reflexivity | split].
    + intros i; rewrite <- Hd; apply Hs.
    + intros k j sigma Hj; exact (IH k sigma _ _ (Hv k j sigma Hj) (Hr k sigma)).
Qed.

(** A closure similar to one holding a term under a substitution holds
    it under the substitution renamed and substituted of dimensions. *)
Lemma tm_ren_dsubst_up xi tau0 sg tau t :
  tm_ren (up_ren xi) (tm_dsubst tau0 (tm_subst (up sg) (tm_dsubst tau t)))
  = tm_subst (up (fun k => tm_ren xi (tm_dsubst tau0 (sg k)))) (tm_dsubst (dcomp tau0 tau) t).
Proof.
  rewrite tm_dsubst_subst, tm_dsubst_comp, tm_ren_subst; apply tm_subst_ext.
  intros [| n]; cbn [up scons]; [reflexivity |].
  rewrite tm_dsubst_ren, !tm_ren_comp; apply tm_ren_ext; reflexivity.
Qed.

Lemma ty_ren_dsubst_subst xi tau0 sg tau A :
  ty_ren xi (ty_dsubst tau0 (ty_subst sg (ty_dsubst tau A)))
  = ty_subst (fun k => tm_ren xi (tm_dsubst tau0 (sg k))) (ty_dsubst (dcomp tau0 tau) A).
Proof. rewrite ty_dsubst_subst, ty_dsubst_comp, ty_ren_subst; reflexivity. Qed.

Lemma seq_dcomp_trans delta0 delta1 delta tau0 tau :
  seq (dcomp delta0 tau0) delta1 -> seq (dcomp delta1 tau) delta ->
  seq (dcomp delta0 (dcomp tau0 tau)) delta.
Proof.
  intros H0 H i; rewrite <- (H i).
  change (dsubst delta0 (dsubst tau0 (tau i)) = dsubst delta1 (tau i)).
  rewrite <- dsubst_dcomp; apply dsubst_seq; exact H0.
Qed.

Lemma rsub_sim_l g c : forall a b, rsim a b -> rsub g b c -> rsub g a c.
Proof.
  induction c as [t | A rho IH delta e | t rho IH delta | c1 IH1 c2 IH2 | f IH | c IH | r r' cc t IHt u IHu | A rho IH delta |];
    intros [t0 | A0 rho0 delta0 e0 | t0 rho0 delta0 | a1 a2 | f0 | a0 | r0 r0' c0 t1 u1 | A0 rho0 delta0 |]
      [t2 | A2 rho2 delta2 e2 | t2 rho2 delta2 | b1 b2 | f2 | b0 | r2 r2' cb t3 u3 | A2 rho2 delta2 |] Hab Hbc;
    cbn in Hab, Hbc |- *; try easy;
    try (repeat match goal with H : RNf _ = RNf _ |- _ => injection H as H end; subst; reflexivity).
  - destruct Hab as (-> & xi & tau0 & -> & Hd & Hr); destruct Hbc as (-> & sg & tau & -> & Hs & Hv).
    split; [reflexivity |]; exists (fun k => tm_ren xi (tm_dsubst tau0 (sg k))), (dcomp tau0 tau).
    split; [apply ty_ren_dsubst_subst | split; [exact (seq_dcomp_trans _ _ _ _ _ Hd Hs) |]].
    intros k j sigma Hj; apply (IH k sigma _ (eval j (sg k) rho2 delta2 sigma)); [| exact (Hv k j sigma Hj)].
    exact (proj1 (eval_sim j) (sg k) xi tau0 _ _ _ _ Hr Hd sigma).
  - destruct Hab as (xi & tau0 & -> & Hd & Hr); destruct Hbc as (sg & tau & -> & Hs & Hv).
    exists (fun k => tm_ren xi (tm_dsubst tau0 (sg k))), (dcomp tau0 tau).
    split; [apply tm_ren_dsubst_up | split; [exact (seq_dcomp_trans _ _ _ _ _ Hd Hs) |]].
    intros k j sigma Hj; apply (IH k sigma _ (eval j (sg k) rho2 delta2 sigma)); [| exact (Hv k j sigma Hj)].
    exact (proj1 (eval_sim j) (sg k) xi tau0 _ _ _ _ Hr Hd sigma).
  - destruct Hab, Hbc; split; [eapply IH1 | eapply IH2]; eassumption.
  - intros r; eapply IH; [apply Hab | apply Hbc].
  - eapply IH; eassumption.
  - destruct Hab as (-> & -> & -> & Ht & Hu); destruct Hbc as (-> & -> & -> & Ht' & Hu').
    repeat split; intros s; [eapply IHt; [apply Ht | apply Ht'] | eapply IHu; [apply Hu | apply Hu']].
  - destruct Hab as (xi & tau0 & -> & Hd & Hr); destruct Hbc as (sg & tau & -> & Hs & Hv).
    exists (fun k => tm_ren xi (tm_dsubst tau0 (sg k))), (dcomp tau0 tau).
    split; [apply ty_ren_dsubst_subst | split; [exact (seq_dcomp_trans _ _ _ _ _ Hd Hs) |]].
    intros k j sigma Hj; apply (IH k sigma _ (eval j (sg k) rho2 delta2 sigma)); [| exact (Hv k j sigma Hj)].
    exact (proj1 (eval_sim j) (sg k) xi tau0 _ _ _ _ Hr Hd sigma).
Qed.

(** * Examples *)

(** A closure returning its environment's variable [1], under an
    environment holding [true] at [0], is above the closure returning
    [true], [true] substituted for the variable. *)
Example rsub_lam_true g rho delta :
  rsub g (RLam ttrue rho delta) (RLam (var 1) (econs vtrue rho) delta).
Proof.
  exists (scons ttrue var), dvar; split; [reflexivity | split; [apply dcomp_id_r |]].
  intros [| k] [| j] sigma _; first [exact I | reflexivity | apply rsub_bot | apply rsub_refl].
Qed.
