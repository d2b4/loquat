(** The premises of composition as a relation between the sides, and
    the symmetry of the Kan predicate, in C4's completeness model (C4's
    Norm, parts (n3d8g6c4d2) and (n3d8g6c4e), docs/plans/c4-norm.md).
    The premises of composition at a left side against a right side
    ([ckan_prem]) are symmetric and transitive across a middle side
    ([ckan_prem_sym], [ckan_prem_trans]), so they give the right side's
    premises with itself ([ckan_prem_rr]); the right side's Kan
    predicate with itself then relates its composition, at the left
    side, to itself, to its tube and to its base ([ckan_rr], [rr_kan]),
    and these relations relate it to the left side's base along a
    trivial direction and to its tube on the cofibration ([rr_base],
    [rr_tube]), as NbeKanElLeft.v asks at the base and tube stages of
    a composition at a decoding; part (n3d8h1c1) has those take the
    relations, which NbeKanEl.v also gives from the Kan predicate at
    the abstraction of a code's decoding.
    The Kan predicate itself is symmetric ([ckan_at_sym]), which gives
    NbeKanElRight.v's case.

    Source: Written here, after C3's [ckan_at_sym] and [ckan_at_trans]
    (CartesianCircle's NbeKanLineEq.v), whose premises at the swapped
    and the composed sides it states once, with C4's PER laws
    (NbeCtx.v), whose relations at the two sides of a derivation agree
    ([cper_teq]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKan, CartesianUniverses.NbeKanIcomPrem,
    CartesianUniverses.NbeKanFill, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeCperStat, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import NbeKan NbeKanIcomPrem NbeKanFill NbeSemDsubst NbeCperStat.
Import ListNotations.

(** * The premises as a relation *)

(** The line of the premises at the stage itself. *)
Lemma ckan_prem_line l A A' rho rho' delta r r1 r' r1' a a' t t' b b' x : cereg rho -> cereg rho' ->
  ckan_prem l A A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
  cteq l A rho (dscons x delta) A' rho' (dscons x delta).
Proof.
  intros G G' (_ & _ & _ & HA & _).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') G G' _ _ _ _
    (HA dvar x)).
  - exact (ceenv_shift_id _ G).
  - apply dscons_seq, dcomp_id_l.
  - exact (ceenv_shift_id _ G').
  - apply dscons_seq, dcomp_id_l.
Qed.

(** Premises are symmetric, ... *)
Lemma ckan_prem_sym l A A' rho rho' delta r r1 r' r1' a a' t t' b b' : cereg rho -> cereg rho' ->
  ckan_prem l A A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
  ckan_prem l A' A rho' rho delta r1 r r1' r' a' a t' t b' b.
Proof.
  intros G G' P; pose proof P as (Er & Er' & Ea & HA & Hb & Ht & Htb).
  assert (GS : forall sigma E, cereg E -> cereg (cenv_shift sigma E))
    by (intros; apply cereg_shift; assumption).
  assert (M : forall sigma x u v, cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta)) u v ->
    cper A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)) v u).
  { intros sigma x u v H; apply (cper_teq _ _ _ _ _ _ _ _ _ (GS _ _ G) (GS _ _ G') (HA sigma x)).
    exact (cper_sym _ _ _ _ _ (GS _ _ G) H). }
  split; [symmetry; exact Er |]; split; [symmetry; exact Er' |].
  split; [intros sigma; symmetry; exact (Ea sigma) |].
  split; [intros sigma x; exact (cteq_sym _ _ _ _ _ _ _ (GS _ _ G) (GS _ _ G') (HA sigma x)) |].
  split; [rewrite <- Er; apply (cper_teq _ _ _ _ _ _ _ _ _ G G'
    (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P)); exact (cper_sym _ _ _ _ _ G Hb) |].
  split; [intros sigma x Ha; exact (M _ _ _ _ (Ht sigma x (proj2 (Ea sigma) Ha))) |].
  intros sigma Ha; apply (proj2 (Ea sigma)) in Ha.
  assert (Es : dsubst (dcomp sigma delta) r1 = dsubst (dcomp sigma delta) r)
    by (rewrite !dsubst_dcomp, Er; reflexivity).
  rewrite Es; apply (cper_teq _ _ _ _ _ _ _ _ _ (GS _ _ G) (GS _ _ G') (HA sigma _)).
  refine (cper_trans _ _ _ _ _ _ (GS _ _ G) (cper_sym _ _ _ _ _ (GS _ _ G) (Ht sigma _ Ha))
    (cper_trans _ _ _ _ _ _ (GS _ _ G) (Htb sigma Ha) _)).
  apply (cper_eenv _ _ _ _ _ _ _ (GS _ _ G) (GS _ _ G) (ceenv_refl _) (seq_shift_cons _ _ _)).
  exact (cper_shift _ _ _ _ _ sigma G Hb).
Qed.

(** ... and transitive across a middle side. *)
Lemma ckan_prem_trans l A A' A'' rho rho' rho'' delta r r1 r2 r' r1' r2' a a' a'' t t' t'' b b' b'' :
  cereg rho -> cereg rho' -> cereg rho'' ->
  ckan_prem l A A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
  ckan_prem l A' A'' rho' rho'' delta r1 r2 r1' r2' a' a'' t' t'' b' b'' ->
  ckan_prem l A A'' rho rho'' delta r r2 r' r2' a a'' t t'' b b''.
Proof.
  intros G G' G'' P P'; pose proof P as (Er & Er' & Ea & HA & Hb & Ht & Htb).
  pose proof P' as (Fr & Fr' & Fa & HA' & Hb' & Ht' & _).
  assert (GS : forall sigma E, cereg E -> cereg (cenv_shift sigma E))
    by (intros; apply cereg_shift; assumption).
  split; [exact (eq_trans Er Fr) |]; split; [exact (eq_trans Er' Fr') |].
  split; [intros sigma; exact (iff_trans (Ea sigma) (Fa sigma)) |].
  split; [intros sigma x; exact (cteq_trans _ _ _ _ _ _ _ _ _ _ (GS _ _ G) (GS _ _ G') (GS _ _ G'')
    (HA sigma x) (HA' sigma x)) |].
  split; [refine (cper_trans _ _ _ _ _ _ G Hb _); rewrite Er;
    exact (proj2 (cper_teq _ _ _ _ _ _ _ _ _ G G'
      (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P)) Hb') |].
  split; [| exact Htb].
  intros sigma x Ha; refine (cper_trans _ _ _ _ _ _ (GS _ _ G) (Ht sigma x Ha) _).
  exact (proj2 (cper_teq _ _ _ _ _ _ _ _ _ (GS _ _ G) (GS _ _ G') (HA sigma x))
    (Ht' sigma x (proj1 (Ea sigma) Ha))).
Qed.

(** So the premises against a right side give the right side's
    premises with itself. *)
Lemma ckan_prem_rr l A A' rho rho' delta r r1 r' r1' a a' t t' b b' : cereg rho -> cereg rho' ->
  ckan_prem l A A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
  ckan_prem l A' A' rho' rho' delta r1 r1 r1' r1' a' a' t' t' b' b'.
Proof.
  intros G G' P; exact (ckan_prem_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' G G'
    (ckan_prem_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) P).
Qed.

(** The tubes at the target, at the stage itself. *)
Lemma ckan_prem_tube0 l A A' rho rho' delta r r1 r' r1' a a' t t' b b' : cereg rho -> cereg rho' ->
  ckan_prem l A A' rho rho' delta r r1 r' r1' a a' t t' b b' -> Semantics.sat delta a ->
  cper A rho (dscons (dsubst delta r') delta) (ceval t rho (dscons (dsubst delta r') delta))
    (ceval t' rho' (dscons (dsubst delta r') delta)).
Proof.
  intros G G' (_ & _ & _ & _ & _ & Ht & _) Ha.
  assert (S0 : seq (dscons (dsubst delta r') (dcomp dvar delta)) (dscons (dsubst delta r') delta))
    by (apply dscons_seq, dcomp_id_l).
  refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_id _ G) S0 _ _
    (creg_eval _ _ _ G) (creg_eval _ _ _ G') (Ht dvar (dsubst delta r') _)).
  - apply comp_eq_eval; [exact (ceenv_shift_id _ G) | exact S0].
  - apply comp_eq_eval; [exact (ceenv_shift_id _ G') | exact S0].
  - apply (Semantics.sat_ext _ _ _ (seq_sym _ _ (dcomp_id_l delta))), Ha.
Qed.

(** * The right side's Kan predicate with itself *)

(** [ckan_rr A A' ρ ρ' δ ...]: the right side's composition is related,
    at the left side, to itself, to its tube at the target on the
    cofibration, and to its base along a trivial direction. *)
Definition ckan_rr (A A' : ty) (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim) (a a' : cof)
  (t' b' : tm) : Prop :=
  cper A rho (dscons (dsubst delta r') delta) (ceval (com A' r1 r1' a' t' b') rho' delta)
    (ceval (com A' r1 r1' a' t' b') rho' delta) /\
  (Semantics.sat delta a -> cper A rho (dscons (dsubst delta r') delta)
     (ceval (com A' r1 r1' a' t' b') rho' delta) (ceval t' rho' (dscons (dsubst delta r') delta))) /\
  (dsubst delta r = dsubst delta r' -> cper A rho (dscons (dsubst delta r') delta)
     (ceval (com A' r1 r1' a' t' b') rho' delta) (ceval b' rho' delta)).

Section RR.

Variables (l : nat) (A A' : ty) (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l A A' rho rho' delta r r1 r' r1' a a' t t' b b').

Let D := dscons (dsubst delta r') delta.
Let R := ceval (com A' r1 r1' a' t' b') rho' delta.

(** The right side's composition, related to itself and to its tube
    and base by its Kan predicate with itself, at the left side. *)
Lemma rr_kan : ckan_at l A' A' rho' rho' delta -> ckan_rr A A' rho rho' delta r r1 r' r1' a a' t' b'.
Proof.
  intros KR; pose proof P as (Er & Er' & Ea & _).
  destruct (ckan_prem_rr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  destruct (KR _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (K1 & K2 & K3).
  unfold ckan_rr; rewrite Er'.
  pose proof (fun u v => cper_teq _ _ _ _ _ _ _ u v G G'
    (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst delta r1') G G' P)) as M.
  split; [apply M, K1 | split].
  - intros Ha; apply M, K2.
    apply (Semantics.sat_ext _ _ _ (dcomp_id_l delta)), (Ea dvar),
      (Semantics.sat_ext _ _ _ (dcomp_id_l delta)), Ha.
  - intros Hr; apply M, K3; rewrite <- Er, Hr; reflexivity.
Qed.

(** Along a trivial direction, the base is related to the right
    side's composition. *)
Lemma rr_base : ckan_rr A A' rho rho' delta r r1 r' r1' a a' t' b' ->
  dsubst delta r = dsubst delta r' -> cper A rho D (ceval b rho delta) R.
Proof.
  intros RK Hr; pose proof P as (_ & _ & _ & _ & Hb & _).
  unfold D; rewrite <- Hr.
  refine (cper_trans _ _ _ _ _ _ G Hb (cper_sym _ _ _ _ _ G _)).
  rewrite Hr; exact (proj2 (proj2 RK) Hr).
Qed.

(** On the cofibration, the tube at the target is. *)
Lemma rr_tube : ckan_rr A A' rho rho' delta r r1 r' r1' a a' t' b' ->
  Semantics.sat delta a -> cper A rho D (ceval t rho D) R.
Proof.
  intros RK Ha; refine (cper_trans _ _ _ _ _ _ G _ (cper_sym _ _ _ _ _ G (proj1 (proj2 RK) Ha))).
  exact (ckan_prem_tube0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Ha).
Qed.

End RR.

(** * Symmetry *)

(** The Kan predicate is symmetric: the composition on the swapped
    sides is related through the premises swapped, and the tube and
    base conclusions through the premises' own tube and base. *)
Lemma ckan_at_sym l A A' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l A A' rho rho' delta -> ckan_at l A' A rho' rho delta.
Proof.
  intros G G' K r r1 r' r1' a a' t t' b b' Er Er' Ea HL Hb Ht Htb.
  assert (P : ckan_prem l A' A rho' rho delta r r1 r' r1' a a' t t' b b')
    by exact (conj Er (conj Er' (conj Ea (conj HL (conj Hb (conj Ht Htb)))))).
  pose proof (ckan_prem_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' G P) as Ps.
  pose proof Ps as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  destruct (K _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (C1 & C2 & C3).
  rewrite <- Er' in C1, C2, C3.
  pose proof (fun u v => cper_teq _ _ _ _ _ _ _ u v G G'
    (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst delta r') G G' Ps)) as M.
  assert (C0 : cper A' rho' (dscons (dsubst delta r') delta) (ceval (com A' r r' a t b) rho' delta)
    (ceval (com A r1 r1' a' t' b') rho delta)) by exact (cper_sym _ _ _ _ _ G' (proj1 (M _ _) C1)).
  split; [exact C0 | split].
  - intros Ha; refine (cper_trans _ _ _ _ _ _ G' C0
      (cper_trans _ _ _ _ _ _ G' (proj1 (M _ _) (C2 _)) _)).
    + apply (Semantics.sat_ext _ _ _ (dcomp_id_l delta)), (Ea dvar),
        (Semantics.sat_ext _ _ _ (dcomp_id_l delta)), Ha.
    + exact (ckan_prem_tube0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' G P Ha).
  - intros Hr; refine (cper_trans _ _ _ _ _ _ G' C0
      (cper_trans _ _ _ _ _ _ G' (proj1 (M _ _) (C3 _)) _)).
    + rewrite <- Er, Hr; reflexivity.
    + rewrite <- Hr; exact Hb.
Qed.
