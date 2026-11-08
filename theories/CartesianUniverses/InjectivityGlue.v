(** Injectivity of C4's Glue types under no cofibration hypotheses, at
    cofibrations that do not hold: equal Glue types have equivalent
    cofibrations, equal bases, and fibers equal under the cofibration
    ([glue_inj]). As Injectivity.v's, from normalization by evaluation,
    with no inversion of type equality: a Glue type off its cofibration
    reads as a Glue type at the canonical form of its cofibration whose
    base is its base's reading ([nbety_glue], by GluingPartsGlue.v's
    [crbty_glue_inv]), and equal types read alike, so the canonical
    forms agree, which makes the cofibrations equivalent
    (FacesCanon.v's [ccanon_entails]), and the bases read alike. Under
    the cofibration each Glue type is its fiber ([TE_glue_face]). Part
    (e3d3d3b1) of C4's Dec (docs/plans/c4-dec.md); the equivalences,
    and the parts under hypotheses, are parts (e3d3d3b2) and
    (e3d3d3b3).

    Source: Written here, following C3's Injectivity.v
    (CartesianCircle), its [glue_eq], whose first four conjuncts these
    are under no hypotheses, proved there by inversion of type equality
    (HypInversion.v's [glue_inv_prime]), and C4's Injectivity.v's
    [pi_inj].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import FacesCanon.
From Loquat.CartesianUniverses Require Import Presupposition Soundness NfOfNbe GluingPartsGlue.
Import ListNotations.

(** * Readings of Glue types *)

(** A Glue type off its cofibration reads as a Glue type at the
    canonical form of its cofibration, whose base is its base's
    reading. *)
Lemma nbety_glue Gamma c T f B N : ~ entails [] c -> nbety Gamma (TGlue c T f B) N ->
  decide [] c = false /\ exists S' s X, N = TGlue (ccanon c) S' s X /\ nbety Gamma B X.
Proof.
  intros Nc R.
  assert (Hoff : decide [] (csubst dvar c) = false).
  { rewrite csubst_id; destruct (decide [] c) eqn:Ed; [exfalso; exact (Nc (decide_sound _ _ Ed)) | reflexivity]. }
  destruct (crbty_glue_inv _ _ _ _ _ _ _ Hoff R) as (m & S' & s & X & -> & _ & _ & E3).
  rewrite csubst_id in Hoff |- *; split; [exact Hoff |]; exists S', s, X; split; [reflexivity |].
  exists (S m); exact (readback_ty_le _ _ _ _ _ _ _ _ (le_S _ _ (le_n _)) (env_le_refl _) (seq_refl _) E3).
Qed.

(** Cofibrations that do not hold, with one canonical form, are
    equivalent. *)
Lemma ccanon_cut c c' : decide [] c = false -> decide [] c' = false -> ccanon c = ccanon c' -> entails [c] c'.
Proof.
  intros Hc Hc' E; pose proof (Entailment.E_hyp _ _ (in_eq c [])) as Hh.
  pose proof (Entailment.E_hyp _ _ (in_eq c' [])) as Hh'.
  pose proof (proj1 (ccanon_entails _ _ Hh Hh Hc)) as H1; pose proof (proj2 (ccanon_entails _ _ Hh' Hh' Hc')) as H2.
  rewrite E in H1; apply (entails_cut_all _ _ H2); intros x [<- | []]; exact H1.
Qed.

(** * Under no hypotheses *)

Theorem glue_inj Gamma c T f B c' T' f' B' : ~ entails [] c -> ~ entails [] c' ->
  ty_eq [] Gamma (TGlue c T f B) (TGlue c' T' f' B') ->
  entails [c] c' /\ entails [c'] c /\ ty_eq [] Gamma B B' /\ ty_eq [c] Gamma T T'.
Proof.
  intros Nc Nc' E; destruct (ty_eq_wf_ty _ _ _ _ E) as [HP HP'].
  destruct (nfty_of_normty _ _ HP) as (N & R & _), (nfty_of_normty _ _ HP') as (N' & R' & _).
  rewrite <- (nbety_unique _ _ _ _ _ E R R') in R'.
  destruct (nbety_glue _ _ _ _ _ _ Nc R) as (Hc & S1 & s1 & X & -> & RB).
  destruct (nbety_glue _ _ _ _ _ _ Nc' R') as (Hc' & S2 & s2 & X' & EN & RB'); injection EN as Ec _ _ <-.
  pose proof (ccanon_cut _ _ Hc Hc' Ec) as H1; pose proof (ccanon_cut _ _ Hc' Hc (eq_sym Ec)) as H2.
  destruct (wf_glue_inv _ _ _ _ _ _ HP) as (HB & _), (wf_glue_inv _ _ _ _ _ _ HP') as (HB' & _).
  split; [exact H1 | split; [exact H2 | split]].
  - apply ty_eq_normty; [exact HB | exact HB' | exists X; exact (conj RB RB')].
  - pose proof (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ E _ (cof_le_tl [] c)) as Ec'.
    refine (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ (TE_glue_face _ _ _ _ _ _ (wf_ty_cof_cons _ _ _ _ HP)
      (Entailment.E_hyp _ _ (in_eq c [])))) _).
    exact (TE_trans _ _ _ _ _ Ec' (TE_glue_face _ _ _ _ _ _ (wf_ty_cof_cons _ _ _ _ HP') H1)).
Qed.

(** * Examples *)

(** Glue types of the booleans at [i = 0] are equal only at equal
    bases. *)
Example glue_base_inj f f' B B' :
  ty_eq [] [] (TGlue (ceq (dvar 0) d0) TBool f B) (TGlue (ceq (dvar 0) d0) TBool f' B') -> ty_eq [] [] B B'.
Proof.
  assert (N : ~ entails [] (ceq (dvar 0) d0)) by (intros H; discriminate (decide_complete _ _ H)).
  intros E; exact (proj1 (proj2 (proj2 (glue_inj _ _ _ _ _ _ _ _ _ N N E)))).
Qed.
