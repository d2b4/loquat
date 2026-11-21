(** The Kan predicate of the cubical rungs' completeness model moves
    along a relation of environments in a direction, given a relation
    of computations in that direction and the moves of [cper] and
    [cteq] along them ([ckan_at_move]) (part (p6), item 2 of
    docs/plans/cubical-reuse.md). The rungs' NbeKanSim.v take it at
    similarity, and their NbeKanSb.v at the relation up to a
    substitution of terms, and [ckan_at_cof] is its case at cofinally
    equivalent environments, which their NbeKanCof.v take. Stated over
    the classes of NbeModel.v, whose instances are C4's and C5's.

    Source: Written here, following C4's and C5's NbeKanMove.v
    (CartesianUniverses, CartesianTarget), identical but for their
    headers and imports, whose proof it keeps; C4's was moved from its
    NbeKanSim.v. [ckan_at_cof] replaces their NbeKanCof.v's own proof,
    which repeated this one at cofinal equivalence.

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

(** * Along cofinally equivalent environments *)

Section Cof.
Context {dim cof ty tm rd : Type} {HI : NbeInterval dim cof}
  {HB : NbeBase dim cof ty tm rd} {HBool : NbeBool dim cof ty tm rd}.

(** The Kan predicate moves to cofinally equivalent regular
    environments: [ckan_at_move] at regular environments related by
    [cenv_cof] and at cofinally equivalent computations, in either
    direction. *)
Theorem ckan_at_cof l A A' rho rho' delta rho2 rho2' :
  cereg rho -> cereg rho' -> cereg rho2 -> cereg rho2' ->
  cenv_cof rho rho2 -> cenv_cof rho' rho2' ->
  ckan_at l A A' rho rho' delta -> ckan_at l A A' rho2 rho2' delta.
Proof.
  intros G G' G2 G2' E E'.
  refine (ckan_at_move (fun _ x y => cereg x /\ cereg y /\ cenv_cof y x) (fun _ => ccof)
    _ _ _ _ _ _ true _ _ _ _ _ _ _ _ G G' G2 G2' (Logic.conj G2 (Logic.conj G E))
    (Logic.conj G2' (Logic.conj G' E'))).
  - intros _ x y (X & Y & H); exact (Logic.conj Y (Logic.conj X (cenv_cof_sym _ _ H))).
  - intros _ sigma x y (X & Y & H).
    exact (Logic.conj (cereg_shift _ _ X) (Logic.conj (cereg_shift _ _ Y) (cenv_cof_shift _ _ _ H))).
  - intros _ t x y d (X & Y & H); exact (ccof_sym _ _ (ccof_eval _ _ _ _ Y X H)).
  - intros _ sigma c d; apply ccof_shift.
  - intros _ X rho0 rho3 d0 c c' d d' R0 R3 (_ & _ & H) _ _ Rd Rd' Hc Hc'.
    exact (cper_cof _ _ _ _ _ _ _ _ R0 R3 H Rd Rd' (ccof_sym _ _ Hc) (ccof_sym _ _ Hc')).
  - intros _ l0 X rho0 d0 X' rho0' d0' rho3 rho3' R0 R0' R3 R3' (_ & _ & H) (_ & _ & H').
    exact (cteq_cof _ _ _ _ _ _ _ _ _ R0 R0' R3 R3' H H').
Qed.

End Cof.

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
