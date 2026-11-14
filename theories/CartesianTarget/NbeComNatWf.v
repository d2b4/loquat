(** The predecessors of a Kan composition at the natural numbers in
    C5's completeness model are well-founded ([com_nat_nwf]), so the
    composition behaves as a natural number ([com_nat_numeric]). Where
    it reads a successor at a stage, it reads its tube there and at
    every later stage, whose predecessors are well-founded, or its
    numeral's head is its base's, whose predecessors are smaller in
    [nwf]'s order ([nwf_dom]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeComNat.v
    ([com_nat_stable]), whose stages this reads; [nwf] is this
    collection's (NbeNwf.v).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeStageCases.
From Loquat.CartesianTarget Require Export NbeComNat.

(** * Numerals with [k] successors over [u] *)

Fixpoint nsucc (k : nat) (u : tm) : tm :=
  match k with 0 => u | S k => nsucc k (tsucc u) end.

Lemma nsucc_succ k u : nsucc k (tsucc u) = tsucc (nsucc k u).
Proof. revert u; induction k as [| k IH]; intros u; [reflexivity | cbn [nsucc]; apply IH]. Qed.

Lemma nsame_nsucc k u y : nsame (nsucc k u) y -> exists y', y = nsucc k y'.
Proof.
  revert u y; induction k as [| k IH]; intros u y H; [exists y; reflexivity |].
  cbn [nsucc] in H; rewrite nsucc_succ in H; destruct H as (y0 & -> & H).
  destruct (IH _ _ H) as (y' & ->); exists y'; cbn [nsucc]; rewrite nsucc_succ; reflexivity.
Qed.

(** * Laws of [nwf] *)

(** Readings with well-founded predecessors that read [k + 1]
    successors at a stage: the readings under those successors from
    that stage on have well-founded predecessors. *)
Lemma nwf_inv_n P k : (forall sigma sigma' t, seq sigma sigma' -> P sigma t -> P sigma' t) -> nwf P ->
  forall sigma x, P sigma (nsucc (S k) x) -> nwf (fun s u => P (dcomp s sigma) (nsucc (S k) u)).
Proof.
  intros HP W; induction k as [| k IH]; intros sigma x H; [exact (nwf_inv _ W sigma x H) |].
  apply (nwf_incl _ _ (nwf_inv _ (IH sigma (tsucc x) H) dvar x
           (HP _ _ _ (seq_sym _ _ (dcomp_id_l sigma)) H))).
  intros s u Hu; exact (HP _ _ _ (dcomp_seq _ _ _ _ (seq_sym _ _ (dcomp_id_r s)) (seq_refl sigma)) Hu).
Qed.

(** An invariant that, at each successor read, either bounds the
    predecessors by well-founded readings or passes to the predecessors
    of both sides, gives well-founded predecessors on the left from
    them on the right. *)
Lemma nwf_dom (Inv : (stage -> tm -> Prop) -> (stage -> tm -> Prop) -> Prop) :
  (forall Pc Pb, Inv Pc Pb -> forall sigma x, Pc sigma (tsucc x) ->
     (exists W, nwf W /\ forall s u, Pc (dcomp s sigma) (tsucc u) -> W s u) \/
     (exists xb, Pb sigma (tsucc xb) /\
        Inv (fun s u => Pc (dcomp s sigma) (tsucc u)) (fun s u => Pb (dcomp s sigma) (tsucc u)))) ->
  forall Pb, nwf Pb -> forall Pc, Inv Pc Pb -> nwf Pc.
Proof.
  intros HI Pb W; induction W as [Pb _ IH]; intros Pc I; constructor; intros sigma x Hc.
  destruct (HI _ _ I _ _ Hc) as [(W & Hw & Hs) | (xb & Hb & I')].
  - exact (nwf_incl _ _ Hw Hs).
  - exact (IH _ _ Hb _ I').
Qed.

(** * One composition *)

Section OneSide.

Variables (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta : stage).
Hypotheses (G : cereg rho)
  (Hb : nat_rel (ceval b rho delta) (ceval b rho delta))
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     nat_rel (ctube t rho delta sigma x) (ctube t rho delta sigma x))
  (Htb : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     nat_rel (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))).

Local Notation c := (ceval (com TNat r r' a t b) rho delta).
Local Notation cb := (ceval b rho delta).
Local Notation tube sigma := (ctube t rho delta sigma (dsubst (dcomp sigma delta) r')).

Lemma com_tube_read sigma s y x : cnf (ctube t rho delta (dcomp s sigma) (dsubst s y)) dvar x ->
  cnf (ctube t rho delta sigma y) s x.
Proof.
  apply evnf_ext; intros n; symmetry; apply rnfo_rrel, ctube_stage, G.
Qed.

(** Where the tube is read, the composition reads it from then on. *)
Lemma com_nat_tube_later sigma : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  Semantics.sat (dcomp sigma delta) a ->
  forall s x, cnf c (dcomp s sigma) x -> cnf (tube sigma) s x.
Proof.
  intros Er Ea s x H.
  assert (Sd : seq (dcomp (dcomp s sigma) delta) (dcomp s (dcomp sigma delta)))
    by (apply dcomp_assoc_seq, seq_refl).
  assert (Ds : forall q, dsubst (dcomp (dcomp s sigma) delta) q = dsubst s (dsubst (dcomp sigma delta) q))
    by (intros q; rewrite (dsubst_seq _ _ q Sd); apply dsubst_dcomp).
  assert (Ss : Semantics.sat (dcomp (dcomp s sigma) delta) a).
  { apply (sat_mono _ s) in Ea; refine (proj1 (sat_ext _ _ _ _) Ea).
    intros i; symmetry; apply Sd. }
  apply com_tube_read; rewrite <- Ds.
  destruct (stage_cases r r' a (dcomp (dcomp s sigma) delta)) as [Er' | [(Er' & Ea') | (Er' & Ea')]].
  - apply (com_nat_read_refl r r' a t b rho delta G _ _ Er') in H; rewrite <- Er'.
    destruct (Htb _ Ss) as (_ & _ & _ & _ & N); destruct (N dvar) as (y & H1 & H2).
    enough (E : x = y) by (rewrite E; exact H1).
    apply (cnf_unique _ _ _ _ H).
    exact (cnf_unshift _ _ _ (proj1 Hb) H2).
  - exact (proj1 (com_nat_read_tube r r' a t b rho delta G _ _ Er' Ea') H).
  - contradiction.
Qed.

(** The readings of the composition and of its base under [k]
    successors from the stage [τ] on. *)
Local Definition Inv (Pc Pb : stage -> tm -> Prop) : Prop :=
  exists tau k, (forall s u, Pc s u -> cnf c (dcomp s tau) (nsucc k u)) /\
    (forall s u, cnf cb (dcomp s tau) (nsucc k u) -> Pb s u).

Lemma com_nat_nwf : nwf (cnf c).
Proof.
  assert (Rc : creg c) by apply creg_eval, G.
  pose proof (proj1 Hb) as Rb.
  apply (nwf_dom Inv) with (Pb := cnf cb); [| exact (proj2 (proj2 (proj1 (proj2 (proj2 Hb))))) |].
  2: { exists dvar, 0; split; intros s u H.
       - exact (cnf_seq _ _ _ _ Rc (seq_sym _ _ (dcomp_id_r s)) H).
       - exact (cnf_seq _ _ _ _ Rb (dcomp_id_r s) H). }
  intros Pc Pb (tau & k & Hc & Hb') sigma x Hx.
  pose proof (Hc _ _ Hx) as H; change (cnf c (dcomp sigma tau) (nsucc (S k) x)) in H.
  assert (Hl : forall s u, Pc (dcomp s sigma) (tsucc u) -> cnf c (dcomp s (dcomp sigma tau)) (nsucc (S k) u))
    by (intros s u Hu; exact (cnf_seq _ _ _ _ Rc (dcomp_assoc_seq _ _ _ _ (seq_refl s)) (Hc _ _ Hu))).
  (* Where the base reads the same successors, pass to the predecessors. *)
  assert (Hr : forall xb, cnf cb (dcomp sigma tau) (nsucc (S k) xb) ->
    exists xb, Pb sigma (tsucc xb) /\
      Inv (fun s u => Pc (dcomp s sigma) (tsucc u)) (fun s u => Pb (dcomp s sigma) (tsucc u))).
  { intros xb Hxb; exists xb; split; [exact (Hb' _ _ Hxb) |].
    exists (dcomp sigma tau), (S k); split; [exact Hl |]; intros s u Hu; apply Hb'.
    exact (cnf_seq _ _ _ _ Rb (seq_sym _ _ (dcomp_assoc_seq _ _ _ _ (seq_refl s))) Hu). }
  destruct (stage_cases r r' a (dcomp (dcomp sigma tau) delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - right; apply (Hr x), (com_nat_read_refl r r' a t b rho delta G _ _ Er), H.
  - left; pose proof (Ht _ (dsubst (dcomp (dcomp sigma tau) delta) r') Ea) as (Rt & _ & (_ & _ & Wt) & _).
    apply (com_nat_read_tube r r' a t b rho delta G _ _ Er Ea) in H.
    eexists; split; [exact (nwf_inv_n _ k (fun s s' y E => cnf_seq _ s s' y Rt E) Wt dvar x H) |].
    intros s u Hu; apply (cnf_seq _ _ _ _ Rt (seq_sym _ _ (dcomp_id_r s))).
    exact (com_nat_tube_later _ Er Ea _ _ (Hl _ _ Hu)).
  - right; destruct (com_nat_stuck r r' a t b rho delta G Hb Ht _ Er Ea) as (f & xb & X & Hxb & _ & EX & HX).
    rewrite <- (cnf_unique _ _ _ _ H HX) in EX.
    destruct (nsame_nsucc _ _ _ (proj1 (rcom_nat_shape _ _ _ _ _ _ EX))) as (xb' & ->).
    exact (Hr xb' Hxb).
Qed.

(** So a composition at [nat] behaves as a natural number. *)
Lemma com_nat_numeric : cnumeric c.
Proof.
  split; [intros m sigma; apply com_nat_rnfs; assumption |].
  split; [intros sigma s x; apply com_nat_stable; assumption | exact com_nat_nwf].
Qed.

End OneSide.

(** * Examples *)

(** Two successors over zero. *)
Example nsucc_two : nsucc 2 tzero = tsucc (tsucc tzero).
Proof. reflexivity. Qed.
