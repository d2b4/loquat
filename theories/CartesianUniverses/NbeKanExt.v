(** The Kan predicate of C4's completeness model is invariant under
    equal environments and stages, so the hypotheses of the aligned
    composition (NbeKanAlign.v) on the Kan predicate of [T], stated at
    the later stages of one stage, hold at the later stages of each
    later stage (C4's Norm, part (n3d8g5f2), docs/plans/c4-norm.md).

    Source: Written here, following C3's NbeKanExt.v (CartesianCircle),
    with the moves of NbeKanFill.v's [cper_move] and NbeSemDsubst.v's
    [cteq_eenv]. C3's file follows C2's NbeKanExt.v (CartesianGlue),
    which was written for C2's completeness model (NbeKan.v).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export NbeKanIcomPrem.
From Loquat.CartesianUniverses Require Import NbeKanFill NbeSemDsubst NbeSubst.
Import ListNotations.

(** * Equal environments and stages *)

Theorem ckan_at_ext l A A' rho rho' delta rho2 rho2' delta2 :
  cereg rho -> cereg rho' -> cereg rho2 -> cereg rho2' ->
  ceenv rho rho2 -> ceenv rho' rho2' -> seq delta delta2 ->
  ckan_at l A A' rho rho' delta -> ckan_at l A A' rho2 rho2' delta2.
Proof.
  intros G G' G2 G2' E E' Q K r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (Qr : forall x, dsubst delta x = dsubst delta2 x) by (intros; apply dsubst_seq, Q).
  assert (QS : forall sigma, seq (dcomp sigma delta) (dcomp sigma delta2))
    by (intros; apply dcomp_seq; [apply seq_refl | exact Q]).
  assert (QC : forall x y, x = y -> seq (dscons x delta) (dscons y delta2))
    by (intros x y ->; apply dscons_seq, Q).
  assert (GS : forall sigma E0, cereg E0 -> cereg (cenv_shift sigma E0)) by (intros; apply cereg_shift; assumption).
  assert (ES : forall sigma E0 E1, ceenv E0 E1 -> ceenv (cenv_shift sigma E1) (cenv_shift sigma E0))
    by (intros; apply ceenv_shift, ceenv_sym; assumption).
  assert (TS : forall u E0 E1 sigma x, ceenv E0 E1 ->
    comp_eq (ctube u E1 delta2 sigma x) (ctube u E0 delta sigma x))
    by (intros; apply comp_eq_eval; [apply ES; assumption | apply dscons_seq, seq_sym, QS]).
  assert (Er0 : dsubst delta r = dsubst delta r1) by (rewrite !Qr; exact Er).
  assert (Er0' : dsubst delta r' = dsubst delta r1') by (rewrite !Qr; exact Er').
  assert (Ea0 : forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a')
    by (intros sigma; rewrite !(Semantics.sat_ext _ _ _ (QS sigma)); apply Ea).
  assert (HA0 : forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
      A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).
  { intros sigma x.
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (GS _ _ G2) (GS _ _ G2') (GS _ _ G) (GS _ _ G')
      (ES _ _ _ E) (dscons_seq _ _ _ (seq_sym _ _ (QS sigma))) (ES _ _ _ E')
      (dscons_seq _ _ _ (seq_sym _ _ (QS sigma))) (HA sigma x)). }
  assert (Hb0 : cper A rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta)).
  { refine (cper_move A _ _ _ _ _ _ _ _ G2 G (ceenv_sym _ _ E) (seq_sym _ _ (QC _ _ (Qr r)))
      (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ E) (seq_sym _ _ Q))
      (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ E') (seq_sym _ _ Q)) (creg_eval _ _ _ G) (creg_eval _ _ _ G') Hb). }
  assert (Ht0 : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)).
  { intros sigma x Hs; apply (Semantics.sat_ext _ _ _ (QS sigma)) in Hs.
    exact (cper_move A _ _ _ _ _ _ _ _ (GS _ _ G2) (GS _ _ G) (ES _ _ _ E)
      (dscons_seq _ _ _ (seq_sym _ _ (QS sigma))) (TS _ _ _ _ _ E) (TS _ _ _ _ _ E')
      (creg_eval _ _ _ (GS _ _ G)) (creg_eval _ _ _ (GS _ _ G')) (Ht sigma x Hs)). }
  assert (Htb0 : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) (comp_shift sigma (ceval b rho delta))).
  { intros sigma Hs; apply (Semantics.sat_ext _ _ _ (QS sigma)) in Hs.
    rewrite (dsubst_seq _ _ r (QS sigma)).
    exact (cper_move A _ _ _ _ _ _ _ _ (GS _ _ G2) (GS _ _ G) (ES _ _ _ E)
      (dscons_seq _ _ _ (seq_sym _ _ (QS sigma))) (TS _ _ _ _ _ E)
      (comp_eq_shift _ _ _ (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ E) (seq_sym _ _ Q)))
      (creg_eval _ _ _ (GS _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G)) (Htb sigma Hs)). }
  destruct (K r r1 r' r1' a a' t t' b b' Er0 Er0' Ea0 HA0 Hb0 Ht0 Htb0) as (C1 & C2 & C3).
  assert (QC' : seq (dscons (dsubst delta r') delta) (dscons (dsubst delta2 r') delta2)) by apply QC, Qr.
  assert (CE : comp_eq (ceval (com A r r' a t b) rho delta) (ceval (com A r r' a t b) rho2 delta2))
    by (apply comp_eq_eval; [exact E | exact Q]).
  split; [| split].
  - exact (cper_move A _ _ _ _ _ _ _ _ G G2 E QC' CE (comp_eq_eval _ _ _ _ _ E' Q)
      (creg_eval _ _ _ G2) (creg_eval _ _ _ G2') C1).
  - intros Ha; apply (Semantics.sat_ext _ _ _ (seq_sym _ _ Q)) in Ha.
    exact (cper_move A _ _ _ _ _ _ _ _ G G2 E QC' CE (comp_eq_eval _ _ _ _ _ E' QC')
      (creg_eval _ _ _ G2) (creg_eval _ _ _ G2') (C2 Ha)).
  - intros Hr; rewrite <- !Qr in Hr.
    exact (cper_move A _ _ _ _ _ _ _ _ G G2 E QC' CE (comp_eq_eval _ _ _ _ _ E' Q)
      (creg_eval _ _ _ G2) (creg_eval _ _ _ G2') (C3 Hr)).
Qed.

(** The predicate at the identity's later stage is the predicate here. *)
Lemma ckan_at_dvar l A A' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l A A' (cenv_shift dvar rho) (cenv_shift dvar rho') (dcomp dvar delta) -> ckan_at l A A' rho rho' delta.
Proof.
  intros G G'.
  exact (ckan_at_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') G G'
    (ceenv_shift_dvar _ G) (ceenv_shift_dvar _ G') (dcomp_id_l _)).
Qed.

(** * The Kan hypotheses of [T] at later stages *)

(** The Kan predicate along the line where [∀z.α] holds, at the later
    stages of a later stage. *)
Lemma ckan_call_later l T T' a rho rho' delta sigma0 : cereg rho -> cereg rho' ->
  (forall s, Semantics.sat (dcomp s delta) (call a) ->
     ckan_at l T T' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta)) ->
  forall s, Semantics.sat (dcomp s (dcomp sigma0 delta)) (call a) ->
  ckan_at l T T' (cenv_shift s (cenv_shift sigma0 rho)) (cenv_shift s (cenv_shift sigma0 rho'))
    (dcomp s (dcomp sigma0 delta)).
Proof.
  intros G G' K s Hs.
  apply (ckan_at_ext _ _ _ (cenv_shift (dcomp s sigma0) rho) (cenv_shift (dcomp s sigma0) rho')
    (dcomp (dcomp s sigma0) delta)); try cregs.
  - apply ceenv_sym, ceenv_shift_comp, G.
  - apply ceenv_sym, ceenv_shift_comp, G'.
  - apply dcomp_assoc.
  - apply K, sat_later_iff, Hs.
Qed.

(** The Kan predicate of [T]'s filler line where [∀z.α] holds, at the
    later stages of a later stage. *)
Lemma ckan_fill_later l T T' a rho rho' delta sigma0 : cereg rho -> cereg rho' ->
  (forall s, Semantics.sat (dcomp s delta) (call a) ->
     forall sigma y, ckan_at l (ty_dsubst (dup dshift) T) (ty_dsubst (dup dshift) T')
       (cenv_shift sigma (cenv_shift s rho)) (cenv_shift sigma (cenv_shift s rho'))
       (dscons y (dcomp sigma (dcomp s delta)))) ->
  forall s, Semantics.sat (dcomp s (dcomp sigma0 delta)) (call a) ->
  forall sigma y, ckan_at l (ty_dsubst (dup dshift) T) (ty_dsubst (dup dshift) T')
    (cenv_shift sigma (cenv_shift s (cenv_shift sigma0 rho)))
    (cenv_shift sigma (cenv_shift s (cenv_shift sigma0 rho')))
    (dscons y (dcomp sigma (dcomp s (dcomp sigma0 delta)))).
Proof.
  intros G G' K s Hs sigma y.
  apply (ckan_at_ext _ _ _ (cenv_shift sigma (cenv_shift (dcomp s sigma0) rho))
    (cenv_shift sigma (cenv_shift (dcomp s sigma0) rho'))
    (dscons y (dcomp sigma (dcomp (dcomp s sigma0) delta)))); try cregs.
  - apply ceenv_shift, ceenv_sym, ceenv_shift_comp, G.
  - apply ceenv_shift, ceenv_sym, ceenv_shift_comp, G'.
  - apply dscons_seq, dcomp_seq; [apply seq_refl | apply dcomp_assoc].
  - apply K, sat_later_iff, Hs.
Qed.
