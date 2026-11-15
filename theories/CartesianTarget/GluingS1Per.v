(** C5's clause at the circle (GluingS1.v) holds along the completeness
    model's relation at the circle ([s1per], NbePerS1.v): by induction on
    it, a term glued to a computation is glued to every computation
    related to it. Part (n5d1) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingS1Per.v
    (CartesianUniverses). Departure: cofibrations are C1a-Conj's, so the
    cofibrations' agreement under decision ([decide_agree]), which C1a
    states, is proved here from its soundness and completeness, with the
    composition of entailments between single hypotheses
    ([entails_one_trans]), which C1a's cut gives.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingS1.
From Loquat.CartesianTarget Require Import NbeS1Laws NbeSat NbeSbS1.
From Loquat.CartesianTarget Require NbeStageCases.
Import ListNotations.

(** * The cofibrations of a related composition *)

Lemma sat_iff_entails a a' : (forall rho, Semantics.sat rho a <-> Semantics.sat rho a') -> entails [a] a'.
Proof. intros H; apply entails_complete; intros rho Hr; apply H, Hr; left; reflexivity. Qed.

(** Equivalent cofibrations are decided alike. *)
Lemma decide_agree a a' : entails [a] a' -> entails [a'] a -> decide [] a = decide [] a'.
Proof.
  intros E1 E2.
  destruct (decide [] a) eqn:Da, (decide [] a') eqn:Da'; try reflexivity.
  - rewrite <- Da'; symmetry; apply decide_complete, entails_complete; intros rho _.
    apply (entails_sound _ _ E1); intros x [<- | []].
    exact (entails_sound _ _ (decide_sound _ _ Da) rho (fun _ (H : In _ []) => match H with end)).
  - rewrite <- Da; apply decide_complete, entails_complete; intros rho _.
    apply (entails_sound _ _ E2); intros x [<- | []].
    exact (entails_sound _ _ (decide_sound _ _ Da') rho (fun _ (H : In _ []) => match H with end)).
Qed.

(** Entailment between single hypotheses composes. *)
Lemma entails_one_trans a b c : entails [a] b -> entails [b] c -> entails [a] c.
Proof.
  intros E1 E2; apply entails_complete; intros sigma Hs.
  apply (Semantics.entails_sound _ _ E2); intros x [<- | []].
  exact (Semantics.entails_sound _ _ E1 sigma Hs).
Qed.

(** The stages of a tube: a later stage where the cofibration, shifted
    past the direction, holds is one of [dscons]. *)
Lemma decide_cshift_sat sigma a :
  decide [] (csubst sigma (cshift a)) = true <-> Semantics.sat (fun n => sigma (S n)) a.
Proof.
  rewrite <- NbeStageCases.sat_cshift; split.
  - intros H; exact (entails_nil_sat _ _ (decide_sound _ _ H)).
  - intros H; exact (decide_complete _ _ (sat_entails_nil _ _ H)).
Qed.

(** * Along the relation *)

Theorem gs1_per c c' : s1per c c' -> creg c -> creg c' ->
  forall Delta u, gs1 Delta u c -> gs1 Delta u c'.
Proof.
  induction 1 as [c c' t H1 H2 _ _ | c c' r r' a a' Hc Hc' Hs _ IHt _ IHb _ _ _ _ _ _ _ _ _ _];
    intros Rc Rc' Delta u Hg.
  - destruct Hg as [Delta u c t0 H0 Hh Hu | Delta u c r r' a a0 t0 b Hc _ _ _ _ _ _].
    + rewrite (crnf_unique _ _ _ H0 H1) in Hh, Hu; exact (gs1_nf _ _ _ _ H2 Hh Hu).
    + exfalso; exact (crnf_chcom _ _ _ _ _ H1 Hc).
  - destruct Hg as [Delta u c t0 H0 _ _ | Delta u c r0 r0' a0 a1 t0 b Hc0 Ha E1 E2 Hu Ht Hw].
    + exfalso; exact (crnf_chcom _ _ _ _ _ H0 Hc).
    + destruct (chcom_unique _ _ _ _ _ _ _ Hc Hc0) as (<- & <- & <-).
      assert (Eaa : entails [a] a') by exact (sat_iff_entails _ _ Hs).
      assert (Eba : entails [a'] a).
      { apply sat_iff_entails; intros rho; symmetry; apply Hs. }
      assert (Rt := proj1 (creg_tube_base _ Rc)); assert (Rt' := proj1 (creg_tube_base _ Rc')).
      assert (Rb := proj2 (creg_tube_base _ Rc)); assert (Rb' := proj2 (creg_tube_base _ Rc')).
      apply (gs1_hcom _ _ _ _ _ a' a1 t0 b Hc').
      * rewrite <- (decide_agree _ _ Eaa Eba); exact Ha.
      * apply entails_complete; intros rho Hr.
        apply (entails_sound _ _ E1); intros x [<- | []]; apply Hs, Hr; left; reflexivity.
      * apply entails_complete; intros rho Hr; apply Hs.
        apply (entails_sound _ _ E2), Hr.
      * exact Hu.
      * intros sigma Hd.
        assert (Hsat := proj1 (decide_cshift_sat _ _) Hd); apply Hs in Hsat.
        assert (Sq : seq sigma (dscons (sigma 0) (fun n => sigma (S n)))) by (intros [| n]; reflexivity).
        refine (gs1_ext _ _ _ (IHt _ (sigma 0) Hsat (creg_shift _ _ Rt) (creg_shift _ _ Rt') _ _ _) _
          (comp_eq_sym _ _ (comp_eq_shift_seq _ _ _ Rt' Sq))).
        refine (gs1_ext _ _ _ (Ht sigma (proj2 (decide_cshift_sat _ _) Hsat)) _
          (comp_eq_shift_seq _ _ _ Rt Sq)).
      * intros sigma; exact (IHb sigma (creg_shift _ _ Rb) (creg_shift _ _ Rb') _ _ (Hw sigma)).
Qed.

(** * Examples *)

(** [base] stays glued along the relation of the computation that reads it
    to itself. *)
Example gs1_per_base : gs1 [] tbase (fun _ => vbase).
Proof.
  refine (gs1_per _ _ s1per_base _ _ _ _ gs1_base); split;
    first [intros m m' _ s; apply rle_refl | intros m s s' _; reflexivity].
Qed.
