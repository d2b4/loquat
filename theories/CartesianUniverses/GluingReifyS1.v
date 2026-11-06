(** Reification at the circle for C4's gluing family (Gluing.v): a term
    glued to a computation of the circle, by the clause [gs1] (GluingS1.v),
    is related (NfOf.v) to every normal form that readback gives of any of
    the computation's readings. Readback reads a stuck composition's tube at
    the unifiers of its cofibration's faces, under the binder of the
    direction, where the cofibration holds, so the tube's instances there
    are glued, and the system read back is one of normal forms of the tube's
    instances ([rsys_nfsys]). By induction on the fuel. A neutral is a normal
    form that a reading of the circle holds ([gs1_head_ne]), for reflection.
    Part (n4c5a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingReifyS1.v (CartesianCircle),
    whose [rsys_nfsys], [decide_face_shift], [gs1_head_ne] and [gs1_reify] it
    restates. Departures: the clause is at one stage and reads computations,
    so a reading is compared with what the clause holds from some fuel on,
    and the composition's cofibration is one the reading's is equivalent to.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingS1,
    CartesianUniverses.ContextLaws, CartesianUniverses.NbeSbS1,
    CartesianUniverses.Presupposition, CartesianUniverses.NfOfInv,
    CartesianInterval.Faces, CartesianInterval.Normal,
    CartesianInterval.InstanceLaws, CartesianInterval.Stability,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Faces Decision Normal Stability.
From Loquat.CartesianInterval Require InstanceLaws.
From Loquat.CartesianUniverses Require Export GluingS1.
From Loquat.CartesianUniverses Require Import ContextLaws NbeSbS1 Presupposition NfOfInv.
Import ListNotations.

(** * The system of a stuck composition *)

(** The system of the tube's readings at the faces' unifiers, under the
    binder of the direction, is related to the tube when each reading is a
    normal form of the tube's instance at its face. *)
Lemma rsys_nfsys Gamma T u f es s :
  (forall e, In e es -> proper e = true) ->
  (forall e n, In e es -> f e = Some n ->
     nf_of (dctx (dup (face_mgu e)) Gamma) (ty_dsubst (dup (face_mgu e)) T)
       (tm_dsubst (dup (face_mgu e)) u) n) ->
  rsys es f = Some s -> nfsys_of Gamma T u cshift (fun e => dup (face_mgu e)) es s.
Proof.
  revert s; induction es as [| e es IH]; intros s Hp He Hs; cbn [rsys] in Hs.
  - injection Hs as <-; apply ns_nil.
  - destruct (f e) as [n |] eqn:Hn; [| discriminate].
    destruct (rsys es f) as [s' |] eqn:Hs'; [| discriminate]; injection Hs as <-.
    apply ns_cons; [now apply Hp; left | exact (He e n (or_introl eq_refl) Hn) |].
    apply IH; [intros e' H; apply Hp; now right | intros e' n' H; apply He; now right | reflexivity].
Qed.

(** A cofibration holds at a face of it, under the binder of the
    direction. *)
Lemma decide_face_shift a e : In e (faces a) ->
  decide [] (csubst (dup (face_mgu e)) (cshift a)) = true.
Proof.
  intros He; apply decide_complete; rewrite csubst_up_shift.
  exact (entails_shift [] _ (InstanceLaws.sat_entails_nil _ _ (face_mgu_sat_cof _ _ He))).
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
    destruct (c k dvar) as [t1 | | | | | | | |]; cbn in L; try contradiction; [| discriminate].
    injection L as ->; injection Hr as <-; exact Hn.
  - destruct Hc as (m0 & Hc).
    destruct (Hc (Nat.max k m0) (Nat.le_max_r _ _)) as (t1 & w1 & Eh).
    pose proof (proj1 Rc k (Nat.max k m0) (Nat.le_max_l _ _) dvar) as L.
    rewrite Eh in L.
    destruct (c k dvar) as [| | | | | | r2 r2' a2 t2 u2 | |] eqn:Ev; cbn in L; try contradiction;
      [discriminate | | discriminate].
    destruct L as (-> & -> & -> & _).
    destruct (rsys _ _) as [T |] eqn:ET; [| discriminate].
    destruct (readback m TS1 rho delta u2) as [bn |] eqn:Eb; [| discriminate].
    injection Hr as <-.
    pose proof (has_ty_wf_ty _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ Hq))) as HW.
    refine (nf_conv _ _ _ _ _ _ _ (E_sym _ _ _ _ _ Hq) (TE_refl _ _ _ HW)).
    destruct (creg_tube_base _ Rc) as [Rt Rb].
    apply nf_fhcom; [exact (proj2 (tm_eq_has_ty _ _ _ _ _ Hq)) | | | |].
    + refine (entails_cut _ _ _ E2 (entails_weaken _ _ (faces_cover a Ha) _ _)).
      intros y [<- | []]; now left.
    + assert (Ea : entails [disj (faces a)] a).
      { apply (disj_elim _ (faces a)); [apply E_hyp; now left |].
        intros e He; apply (entails_weaken _ _ (faces_sound _ _ He)).
        intros y [<- | []]; now left. }
      refine (entails_cut _ _ _ Ea (entails_weaken _ _ E1 _ _)).
      intros y [<- | []]; now left.
    + refine (rsys_nfsys _ _ _ _ _ _ (faces_proper _) _ ET).
      intros e j He Ej.
      refine (IH _ _ (comp_shift (dup (face_mgu e)) (chtube c)) rho delta k _
        (Ht _ (decide_face_shift a e He)) (creg_shift _ _ Rt) _).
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
