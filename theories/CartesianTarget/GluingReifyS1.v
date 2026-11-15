(** Reification at the circle for C5's gluing: a term glued to a
    computation of the circle, by the clause [gs1] (GluingS1.v), is related
    (NfOf.v) to every normal form that readback gives of any of the
    computation's readings. Readback reads a stuck composition's tube at the
    unifiers of the clauses of its shifted canonical cofibration, where the
    cofibration holds, so the tube's instances there are glued, and the
    system read back is one of normal forms of the tube's instances
    ([rsys_nfsys]). By induction on the fuel. A neutral is a normal form
    that a reading of the circle holds ([gs1_head_ne]), for reflection.
    Part (n5d1) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingReifyS1.v
    (CartesianUniverses). Departures: a system is over the clauses of the
    canonical cofibration, as C1a-Conj writes it, with [abort] at an absurd
    clause ([ns_absurd]); the cofibration holds at a consistent clause's
    unifier by [clause_tail_sat] (NbeRbS1.v); and the normal composition's
    cofibration, the canonical one, is equivalent to the term's by
    [ccanon_entails].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianTarget Require Export GluingS1.
From Loquat.CartesianTarget Require Import NbeRbS1 NbeSat NbeSbS1 Presupposition NfOfInv.
From Loquat.CartesianTarget Require NbeStageCases.
Import ListNotations.

(** * The system of a stuck composition *)

(** The system of the tube's readings at the unifiers of the clauses,
    under the binder of the direction, is related to the tube when each
    reading at a consistent clause is a normal form of the tube's
    instance there; an absurd clause holds [abort] ([ns_absurd]). *)
Lemma rsys_nfsys Gamma T u f Cs s :
  (forall C n, In C Cs -> clause_ok C = true -> f C = Some n ->
     nf_of (dctx (face_mgu C) Gamma) (ty_dsubst (face_mgu C) T) (tm_dsubst (face_mgu C) u) n) ->
  rsys Cs f = Some s -> nfsys_of Gamma T u Cs s.
Proof.
  revert s; induction Cs as [| C Cs IH]; intros s He Hs; cbn [rsys] in Hs.
  - injection Hs as <-; apply ns_nil.
  - assert (He' : forall C' n, In C' Cs -> clause_ok C' = true -> f C' = Some n ->
      nf_of (dctx (face_mgu C') Gamma) (ty_dsubst (face_mgu C') T) (tm_dsubst (face_mgu C') u) n)
      by (intros C' n H; apply He; now right).
    destruct (clause_ok C) eqn:Hok.
    + destruct (f C) as [n |] eqn:Hn; [| discriminate].
      destruct (rsys Cs f) as [s' |] eqn:Hs'; [| discriminate]; injection Hs as <-.
      exact (ns_cons _ _ _ _ _ _ _ Hok (He C n (or_introl eq_refl) Hok Hn) (IH _ He' eq_refl)).
    + destruct (rsys Cs f) as [s' |] eqn:Hs'; [| discriminate]; injection Hs as <-.
      exact (ns_absurd _ _ _ _ _ _ Hok (IH _ He' eq_refl)).
Qed.

(** A cofibration holds at a consistent clause of its shifted canonical
    form, under the binder of the direction. *)
Lemma decide_face_shift a C : In C (nf (cshift (ccanon a))) -> clause_ok C = true ->
  decide [] (csubst (face_mgu C) (cshift a)) = true.
Proof.
  intros HC Hok; apply decide_complete, sat_entails_nil.
  apply NbeStageCases.sat_cshift, (clause_tail_sat _ _ HC Hok).
Qed.

(** Entailment between single hypotheses composes. *)
Lemma entails_one_trans a b c : entails [a] b -> entails [b] c -> entails [a] c.
Proof.
  intros E1 E2; apply entails_complete; intros sigma Hs.
  apply (Semantics.entails_sound _ _ E2); intros x [<- | []].
  exact (Semantics.entails_sound _ _ E1 sigma Hs).
Qed.

(** * Reification *)

(** A neutral is a normal form that a reading of the circle holds. *)
Lemma gs1_head_ne Gamma u e A : ne_of Gamma u e A -> gs1_head e.
Proof.
  intros H; pose proof (ne_of_head _ _ _ _ H) as Hh.
  destruct e; cbn in *; try easy; match goal with T : ty |- _ => destruct T; easy end.
Qed.

Theorem gs1_reify n : forall Delta u c rho delta k t, gs1 Delta u c -> creg c ->
  readback n TS1 rho delta (c k) = Some t -> nf_of Delta TS1 u t.
Proof.
  induction n as [| m IH]; intros Delta u c rho delta k t Hu Rc Hr; [discriminate |].
  cbn [readback] in Hr; destruct Hu as [Delta u c t0 Hc Hh Hn | Delta u c r r' a a0 t' b Hc Ha E1 E2 Hq Ht Hw].
  - destruct Hc as (m0 & Hc).
    pose proof (proj1 Rc k (Nat.max k m0) (Nat.le_max_l _ _) dvar) as L.
    rewrite (Hc _ (Nat.le_max_r k m0)) in L.
    destruct (c k dvar) as [t1 | | | | | | | | | | |]; cbn in L; try contradiction; [| discriminate].
    injection L as ->; injection Hr as <-; exact Hn.
  - destruct Hc as (m0 & Hc).
    destruct (Hc (Nat.max k m0) (Nat.le_max_r _ _)) as (t1 & w1 & Eh).
    pose proof (proj1 Rc k (Nat.max k m0) (Nat.le_max_l _ _) dvar) as L.
    rewrite Eh in L.
    destruct (c k dvar) as [| | | | | | r2 r2' a2 t2 u2 | | | | |] eqn:Ev; cbn in L; try contradiction;
      [discriminate | | discriminate].
    destruct L as (-> & -> & -> & _).
    destruct (rsys _ _) as [T |] eqn:ET; [| discriminate].
    destruct (readback m TS1 rho delta u2) as [bn |] eqn:Eb; [| discriminate].
    injection Hr as <-.
    pose proof (has_ty_wf_ty _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ Hq))) as HW.
    refine (nf_conv _ _ _ _ _ _ _ (E_sym _ _ _ _ _ Hq) (TE_refl _ _ _ HW)).
    destruct (creg_tube_base _ Rc) as [Rt Rb].
    apply nf_fhcom; [exact (proj2 (tm_eq_has_ty _ _ _ _ _ Hq)) | | | |].
    + exact (entails_one_trans _ _ _ E2 (proj1 (ccanon_entails _ Ha))).
    + exact (entails_one_trans _ _ _ (proj2 (ccanon_entails _ Ha)) E1).
    + refine (rsys_nfsys _ _ _ _ _ _ _ ET).
      intros C j HC Hok Ej.
      refine (IH _ _ (comp_shift (face_mgu C) (chtube c)) rho delta k _
        (Ht _ (decide_face_shift a C HC Hok)) (creg_shift _ _ Rt) _).
      unfold comp_shift, chtube; rewrite Ev; exact Ej.
    + pose proof (Hw dvar) as H0; rewrite dctx_id, tm_dsubst_id in H0.
      pose proof (gs1_ext _ _ _ H0 _ (comp_eq_shift_dvar _ Rb)) as H1.
      refine (IH _ _ (chbase c) rho delta k _ H1 Rb _).
      unfold chbase; rewrite Ev; exact Eb.
Qed.

(** * Examples *)

(** [base], glued to a computation that reads it, is related to its
    readback. *)
Example gs1_reify_base : nf_of [] TS1 tbase tbase.
Proof.
  apply (gs1_reify 1 [] tbase (fun _ _ => RNf tbase) (fun _ _ => RBot) dvar 0); [exact gs1_base | | reflexivity].
  split; [intros m m' _ s; apply rle_refl | intros m s s' _; reflexivity].
Qed.
