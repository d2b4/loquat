(** The Kan predicate of the cubical rungs' completeness model moves
    along a relation of environments in a direction, given a relation
    of computations in that direction and the moves of [cper] and
    [cteq] along them ([ckan_at_move]) (part (p6), item 2 of
    docs/plans/cubical-reuse.md). The rungs' NbeKanSim.v take it at
    similarity, and their NbeKanSb.v at the relation up to a
    substitution of terms. Stated over the classes of NbeModel.v, whose
    instances are C4's and C5's.

    Source: Written here, following C4's and C5's NbeKanMove.v
    (CartesianUniverses, CartesianTarget), identical but for their
    headers and imports, whose proof it keeps; C4's was moved from its
    NbeKanSim.v.

    System: LibCubical. Layer: algorithms.

    License: MIT. *)

From Loquat.LibCubical Require Import NbeModel NbeKan.

Section Move.
Context {dim cof ty tm rd : Type} {HI : NbeInterval dim cof}
  {HB : NbeBase dim cof ty tm rd} {HBool : NbeBool dim cof ty tm rd}.

Local Notation cenv := (nat -> comp dim rd).

Variables (den : bool -> cenv -> cenv -> Prop) (dr : bool -> comp dim rd -> comp dim rd -> Prop).

Hypothesis den_flip : forall b rho rho', den b rho rho' -> den (negb b) rho' rho.
Hypothesis den_shift : forall b sigma rho rho', den b rho rho' ->
  den b (cenv_shift sigma rho) (cenv_shift sigma rho').
Hypothesis dr_eval : forall b t rho rho' delta, den b rho rho' ->
  dr b (ceval t rho delta) (ceval t rho' delta).
Hypothesis dr_shift : forall b sigma c d, dr b c d -> dr b (comp_shift sigma c) (comp_shift sigma d).
Hypothesis cper_den : forall b A rho rho2 delta c c' d d', cereg rho -> cereg rho2 -> den b rho2 rho ->
  creg c -> creg c' -> creg d -> creg d' -> dr b d c -> dr b d' c' ->
  cper A rho delta c c' -> cper A rho2 delta d d'.
Hypothesis cteq_den : forall b l A rho delta A' rho' delta' rho2 rho2', cereg rho -> cereg rho' ->
  cereg rho2 -> cereg rho2' -> den b rho2 rho -> den b rho2' rho' ->
  cteq l A rho delta A' rho' delta' -> cteq l A rho2 delta A' rho2' delta'.

Theorem ckan_at_move b l A A' rho rho' delta rho2 rho2' :
  cereg rho -> cereg rho' -> cereg rho2 -> cereg rho2' ->
  den b rho2 rho -> den b rho2' rho' ->
  ckan_at l A A' rho rho' delta -> ckan_at l A A' rho2 rho2' delta.
Proof.
  intros G G' G2 G2' E E' K r r1 r' r1' a a' t t' b0 b0' Er Er' Ea HA Hb Ht Htb.
  assert (GS : forall sigma E0, cereg E0 -> cereg (cenv_shift sigma E0)) by (intros; apply cereg_shift; assumption).
  set (nb := negb b).
  assert (F : den nb rho rho2) by exact (den_flip _ _ _ E).
  assert (F' : den nb rho' rho2') by exact (den_flip _ _ _ E').
  assert (HA0 : forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
      A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).
  { intros sigma x.
    exact (cteq_den nb _ _ _ _ _ _ _ _ _ (GS _ _ G2) (GS _ _ G2') (GS _ _ G) (GS _ _ G')
      (den_shift _ _ _ _ F) (den_shift _ _ _ _ F') (HA sigma x)). }
  assert (Hb0 : cper A rho (dscons (dsubst delta r) delta) (ceval b0 rho delta) (ceval b0' rho' delta)).
  { exact (cper_den nb _ _ _ _ _ _ _ _ G2 G F (creg_eval _ _ _ G2) (creg_eval _ _ _ G2')
      (creg_eval _ _ _ G) (creg_eval _ _ _ G') (dr_eval _ _ _ _ _ F) (dr_eval _ _ _ _ _ F') Hb). }
  assert (Ht0 : forall sigma x, sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)).
  { intros sigma x Hs; generalize (Ht sigma x Hs); rewrite !ctube_eval; intros H0.
    exact (cper_den nb _ _ _ _ _ _ _ _ (GS _ _ G2) (GS _ _ G) (den_shift _ _ _ _ F)
      (creg_eval _ _ _ (GS _ _ G2)) (creg_eval _ _ _ (GS _ _ G2'))
      (creg_eval _ _ _ (GS _ _ G)) (creg_eval _ _ _ (GS _ _ G'))
      (dr_eval _ _ _ _ _ (den_shift _ _ _ _ F)) (dr_eval _ _ _ _ _ (den_shift _ _ _ _ F'))
      H0). }
  assert (Htb0 : forall sigma, sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) (comp_shift sigma (ceval b0 rho delta))).
  { intros sigma Hs; generalize (Htb sigma Hs); rewrite !ctube_eval; intros H0.
    exact (cper_den nb _ _ _ _ _ _ _ _ (GS _ _ G2) (GS _ _ G) (den_shift _ _ _ _ F)
      (creg_eval _ _ _ (GS _ _ G2)) (creg_shift _ _ (creg_eval _ _ _ G2))
      (creg_eval _ _ _ (GS _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G))
      (dr_eval _ _ _ _ _ (den_shift _ _ _ _ F)) (dr_shift _ _ _ _ (dr_eval _ _ _ _ _ F))
      H0). }
  destruct (K r r1 r' r1' a a' t t' b0 b0' Er Er' Ea HA0 Hb0 Ht0 Htb0) as (C1 & C2 & C3).
  assert (CE : dr b (ceval (com A r r' a t b0) rho2 delta) (ceval (com A r r' a t b0) rho delta))
    by exact (dr_eval _ _ _ _ _ E).
  split; [| split].
  - exact (cper_den b _ _ _ _ _ _ _ _ G G2 E (creg_eval _ _ _ G) (creg_eval _ _ _ G')
      (creg_eval _ _ _ G2) (creg_eval _ _ _ G2') CE (dr_eval _ _ _ _ _ E') C1).
  - intros Ha; exact (cper_den b _ _ _ _ _ _ _ _ G G2 E (creg_eval _ _ _ G) (creg_eval _ _ _ G')
      (creg_eval _ _ _ G2) (creg_eval _ _ _ G2') CE (dr_eval _ _ _ _ _ E') (C2 Ha)).
  - intros Hr; exact (cper_den b _ _ _ _ _ _ _ _ G G2 E (creg_eval _ _ _ G) (creg_eval _ _ _ G')
      (creg_eval _ _ _ G2) (creg_eval _ _ _ G2') CE (dr_eval _ _ _ _ _ E') (C3 Hr)).
Qed.

End Move.

(** * Examples *)

Section Examples.
Context {dim cof ty tm rd : Type} {HI : NbeInterval dim cof}
  {HB : NbeBase dim cof ty tm rd} {HBool : NbeBool dim cof ty tm rd}.

(** The relations may be equality. *)
Example ckan_at_move_eq l A A' rho rho' delta :
  cereg rho -> cereg rho' -> ckan_at l A A' rho rho' delta -> ckan_at l A A' rho rho' delta.
Proof.
  intros G G' K; refine (ckan_at_move (fun _ r r1 => r = r1) (fun _ c d => c = d) _ _ _ _ _ _ true _ _ _ _ _ _ _ _
    G G' G G' eq_refl eq_refl K); intros; subst; auto.
Qed.

End Examples.
