(** Toward C4's completeness model under stages (NbePerShift.v):
    cofibrations, the codes a term reads and ungluing at later stages,
    and derivations moved along related closures (NbeShiftNat.v states
    the naturality of the codes under a stage). Part (n3d5c2b) of C4's
    Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's NbePerShiftGlue.v
    (CartesianCircle). Departures: the codes, which C3 does not
    have; a computation reads each stage on its own, so the code it
    reads at a stage is moved to the composite stage of a shifted
    closure.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeShiftLaws, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianUniverses Require Export NbeShiftLaws.
Import ListNotations.

(** * Readings at later stages *)

(** The codes a term reads under a shifted closure are those it reads
    at the composite stage. *)
Lemma ccode_shift t rho delta tau sigma B e : cereg rho ->
  ccode (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma B e ->
  exists e', ccode (ceval t rho delta) (dcomp sigma tau) B e' /\ seq e e'.
Proof.
  intros G Hb; exact (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ (comp_eq_shift_eval tau t rho delta G)) Hb).
Qed.

Lemma ccode_shift_r t rho delta tau sigma B e : cereg rho ->
  ccode (ceval t rho delta) (dcomp sigma tau) B e ->
  exists e', ccode (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma B e' /\ seq e e'.
Proof.
  intros G Hb; exact (ccode_ext _ _ sigma _ _ (comp_eq_shift_eval tau t rho delta G) Hb).
Qed.

(** Every code at its head, at a later stage (NbePer.v's [cheads]). *)
Lemma cheads_eval_shift t rho delta tau : cereg rho ->
  cheads (ceval t rho delta) -> cheads (ceval t (cenv_shift tau rho) (dcomp tau delta)).
Proof.
  intros G H; exact (cheads_ext _ _ (comp_eq_sym _ _ (comp_eq_shift_eval tau t rho delta G)) (cheads_shift _ _ H)).
Qed.

Lemma ceenv_code_shift t rho delta tau sigma : cereg rho ->
  ceenv (ccode_env (ceval t rho delta) (dcomp sigma tau))
    (ccode_env (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma).
Proof. intros G; exact (ceenv_code _ _ sigma (comp_eq_shift_eval tau t rho delta G)). Qed.

Lemma ccne_shift t rho delta tau sigma e : cereg rho ->
  ccne (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma e <-> ccne (ceval t rho delta) (dcomp sigma tau) e.
Proof.
  intros G; pose proof (comp_eq_shift_eval tau t rho delta G) as E.
  split; intros H; [exact (ccne_ext _ _ _ _ (comp_eq_sym _ _ E) H) | exact (ccne_ext _ _ sigma _ E H)].
Qed.

Lemma decide_seq a s s' : seq s s' -> decide [] (csubst s a) = decide [] (csubst s' a).
Proof. intros S; rewrite (csubst_seq _ _ a S); reflexivity. Qed.

(** * Ungluing at later stages *)

Lemma comp_eq_unglue_comp a f rho delta sigma tau c : cereg rho ->
  comp_eq (cunglue a (cenv_shift (dcomp sigma tau) rho) (dcomp (dcomp sigma tau) delta)
             (ceval f (cenv_shift (dcomp sigma tau) rho) (dcomp (dcomp sigma tau) delta)) c)
    (cunglue a (cenv_shift sigma (cenv_shift tau rho)) (dcomp sigma (dcomp tau delta))
       (ceval f (cenv_shift sigma (cenv_shift tau rho)) (dcomp sigma (dcomp tau delta))) c).
Proof.
  intros G; apply comp_eq_unglue;
    [apply dcomp_assoc | apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_comp, G | apply dcomp_assoc]
    | apply comp_eq_refl].
Qed.

Lemma comp_eq_unglue_shift a f rho delta tau c : cereg rho -> creg c ->
  comp_eq (comp_shift tau (cunglue a rho delta (ceval f rho delta) c))
    (cunglue a (cenv_shift tau rho) (dcomp tau delta) (ceval f (cenv_shift tau rho) (dcomp tau delta))
       (comp_shift tau c)).
Proof.
  intros G C; eapply comp_eq_trans; [apply comp_eq_shift_unglue; [apply creg_eval, G | exact C] |].
  apply comp_eq_unglue; [apply seq_refl | apply comp_eq_shift_eval, G | apply comp_eq_refl].
Qed.

Section Codes.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_ext : forall j, j < l -> cext (U j).

(** * Moving a derivation *)

Lemma teq_mv A rho delta A' rho' delta' R rho1 delta1 rho1' delta1' :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho -> cereg rho' -> cereg rho1 -> cereg rho1' ->
  ceenv rho rho1 -> seq delta delta1 -> ceenv rho' rho1' -> seq delta' delta1' ->
  teq_ l U A rho1 delta1 A' rho1' delta1' R.
Proof.
  intros D G G'; exact (proj1 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ D G G') rho1 delta1 rho1' delta1').
Qed.

Lemma teq_cext A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho -> cereg rho' -> cext R.
Proof.
  intros D G G'; exact (proj2 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ D G G')).
Qed.

(** Two derivations from one left closure have one relation. *)
Lemma teq_irr A rho delta A' rho' delta' R A'' rho'' delta'' R' :
  teq_ l U A rho delta A' rho' delta' R -> teq_ l U A rho delta A'' rho'' delta'' R' ->
  cereg rho -> cereg rho'' -> releq R R'.
Proof.
  intros D D' G G''.
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg D (cereg_mono _ G) l U _ _ _ _ D' (cereg_mono _ G'')).
  intros; apply releq_refl.
Qed.

End Codes.
