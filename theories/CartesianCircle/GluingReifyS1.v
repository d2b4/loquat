(** Reification at the circle for C3's gluing relation (Gluing.v): a
    term glued at every stage to a value of the circle, by the clause
    [gs1] (GluingS1.v), is related (NfOf.v) to every normal form that
    readback gives of the value (Evaluation.v). Readback reads a stuck
    composition's tube at the unifiers of its cofibration's faces,
    under the binder of the direction, where the cofibration holds, so
    the tube's instances there are glued, and the system read back is
    one of normal forms of the tube's instances ([rsys_nfsys]). By
    induction on the fuel. A neutral is a normal form that a reading
    of the circle holds ([gs1_head_ne]), for reflection. Part (d6c5) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, beside the clause at [bool] of C2's
    GluingReflection.v (CartesianGlue), with its [rsys_nfsys] from C2's
    GluingComBool.v; the stuck composition after Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Figs. 10 and 11 (p. 21).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingS1, CartesianCircle.Evaluation,
    CartesianCircle.ContextLaws, CartesianCircle.Presupposition,
    CartesianCircle.NfOfInv, CartesianInterval.Faces,
    CartesianInterval.InstanceLaws,
    CartesianInterval.Stability, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces Decision Stability.
From Loquat.CartesianInterval Require InstanceLaws.
From Loquat.CartesianCircle Require Export GluingS1.
From Loquat.CartesianCircle Require Import ContextLaws Presupposition NfOfInv.
Import ListNotations.

(** * The system of a stuck composition *)

(** The system of the tube's readings at the faces' unifiers, under
    the binder of the direction, is related to the tube when each
    reading is a normal form of the tube's instance at its face. *)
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

(** A cofibration whose instance at a face of [a], under the binder
    of the direction, holds at every later stage. *)
Lemma decide_face_shift a e sigma : In e (faces a) ->
  decide [] (csubst (dcomp sigma (dup (face_mgu e))) (cshift a)) = true.
Proof.
  intros He; apply decide_complete.
  assert (Ha : entails [] (csubst (dup (face_mgu e)) (cshift a))).
  { rewrite csubst_up_shift.
    exact (entails_shift [] _ (InstanceLaws.sat_entails_nil _ _ (face_mgu_sat_cof _ _ He))). }
  pose proof (entails_subst _ _ Ha sigma) as H; rewrite csubst_comp in H; exact H.
Qed.

(** * Reification *)

(** A neutral is a normal form that a reading of the circle holds. *)
Lemma gs1_head_ne Gamma u e A : ne_of Gamma u e A -> gs1_head e.
Proof.
  intros H; pose proof (ne_of_head _ _ _ _ H) as Hh.
  destruct e; cbn in *; try easy; match goal with T : ty |- _ => destruct T; easy end.
Qed.


Theorem gs1_reify n : forall Delta u v rho delta t,
  (forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma u) (v sigma)) ->
  readback n TS1 rho delta v = Some t -> nf_of Delta TS1 u t.
Proof.
  induction n as [| m IH]; intros Delta u v rho delta t Hu Hr; [discriminate |].
  pose proof (Hu dvar) as H0; rewrite dctx_id, tm_dsubst_id in H0.
  cbn [readback] in Hr; destruct (v dvar) as [t0 | | | | | | r r' c tt w |] eqn:Ev;
    try discriminate; try (inversion H0; fail).
  - injection Hr as <-; inversion H0; assumption.
  - destruct (rsys _ _) as [T |] eqn:ET; [| discriminate].
    destruct (readback m TS1 rho delta w) as [bn |] eqn:Eb; [| discriminate].
    injection Hr as <-.
    inversion H0 as [| | D u0 r0 r0' c0 t1 w0 t' b Hc Hq Ht Hw]; subst.
    pose proof (has_ty_wf_ty _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ Hq))) as HW.
    refine (nf_conv _ _ _ _ _ _ _ (E_sym _ _ _ _ _ Hq) (TE_refl _ _ _ HW)).
    apply nf_fhcom; [exact (proj2 (tm_eq_has_ty _ _ _ _ _ Hq)) | exact (faces_cover c Hc) | | |].
    + apply (disj_elim _ (faces c)); [apply E_hyp; now left |].
      intros e He; apply (entails_weaken _ _ (faces_sound _ _ He)).
      intros y [<- | []]; now left.
    + refine (rsys_nfsys _ _ _ _ _ _ (faces_proper _) _ ET).
      intros e k He Ek; refine (IH _ _ _ _ _ _ _ Ek).
      intros sigma; cbn [vshift]; rewrite dctx_comp, tm_dsubst_comp.
      exact (Ht _ (decide_face_shift c e sigma He)).
    + exact (IH _ _ _ _ _ _ Hw Eb).
Qed.

(** * Examples *)

(** [base], glued to its value, is related to its readback. *)
Example gs1_reify_base : nf_of [] TS1 tbase tbase.
Proof.
  apply (gs1_reify 1 [] tbase vbase (fun _ => vbase) dvar); [| reflexivity].
  intros sigma; apply gs1_nf; [exact I |]; apply nf_base, E_refl; now repeat constructor.
Qed.
