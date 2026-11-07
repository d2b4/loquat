(** The environments reached by renamings and later stages in C4's
    completeness model (C4's Norm, part (n3d8g7a2),
    docs/plans/c4-norm.md): [kreach E E' D E1 E1' D1] says the pair
    [E1], [E1'] at [D1] is reached from [E], [E'] at [D] by renamings
    after later stages, and by later stages. The contractible closures
    of NbeContrEq.v ask their types to be equal at every pair reached.
    Here: the relation is transitive, keeps environments regular and
    cofibrations satisfied, has its right environments reached from the
    right one and any right environment in its place, is a renaming of a
    later stage at every pair reached, and keeps two related evaluations
    related where the type is equal at the pairs reached.

    Source: Written here, following C3's NbeReach.v (CartesianCircle),
    unchanged but for its last two lemmas: [kreach_norm] is new here,
    and C4's relations move along a renaming by [cper_kripke], which
    asks the type's equality at the renamed environment, so
    [kreach_cper_eval] takes it at every pair reached, where C3 moves
    them by [cper_ren]. C3's file follows C2's
    NbeReach.v (CartesianGlue), written for the definitions of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.7
    ([Contractible], p. 442).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianUniverses Require Export NbeKanContr.
From Loquat.CartesianUniverses Require Import NbeCperStat NbeAbsKripke.

(** [kreach E E' D E1 E1' D1]: the pair of environments [E1], [E1'] at
    [D1] is reached from [E], [E'] at [D] by renamings after later
    stages, and by later stages. *)
Inductive kreach (E E' : cenv) (D : stage) : cenv -> cenv -> stage -> Prop :=
  | kreach_refl : kreach E E' D E E' D
  | kreach_ren xi sigma E1 E1' D1 : kreach E E' D E1 E1' D1 ->
      kreach E E' D (cenv_ren xi (cenv_shift sigma E1)) (cenv_ren xi (cenv_shift sigma E1'))
        (dcomp sigma D1)
  | kreach_shift s E1 E1' D1 : kreach E E' D E1 E1' D1 ->
      kreach E E' D (cenv_shift s E1) (cenv_shift s E1') (dcomp s D1).

Lemma kreach_trans E E' D E1 E1' D1 E2 E2' D2 :
  kreach E E' D E1 E1' D1 -> kreach E1 E1' D1 E2 E2' D2 -> kreach E E' D E2 E2' D2.
Proof.
  intros K1 K2; induction K2; [exact K1 | apply kreach_ren; assumption | apply kreach_shift; assumption].
Qed.

Lemma kreach_ren1 E E' D xi sigma :
  kreach E E' D (cenv_ren xi (cenv_shift sigma E)) (cenv_ren xi (cenv_shift sigma E')) (dcomp sigma D).
Proof. apply kreach_ren, kreach_refl. Qed.

Lemma kreach_reg E E' D E1 E1' D1 : cereg E -> cereg E' ->
  kreach E E' D E1 E1' D1 -> cereg E1 /\ cereg E1'.
Proof.
  intros G G' K; induction K as [| xi sigma E1 E1' D1 K (G1 & G1') | s E1 E1' D1 K (G1 & G1')];
    [split; assumption | split; apply cereg_ren, cereg_shift; assumption |
     split; apply cereg_shift; assumption].
Qed.

Lemma kreach_sat E E' D E1 E1' D1 e : Semantics.sat D e -> kreach E E' D E1 E1' D1 ->
  Semantics.sat D1 e.
Proof.
  intros H K; induction K; [exact H | apply Semantics.sat_mono; assumption |
    apply Semantics.sat_mono; assumption].
Qed.

(** The right environments of the pairs reached are reached from the
    right one. *)
Lemma kreach_r E E' D E1 E1' D1 : kreach E E' D E1 E1' D1 -> kreach E' E' D E1' E1' D1.
Proof.
  intros K; induction K; [apply kreach_refl | apply kreach_ren; assumption |
    apply kreach_shift; assumption].
Qed.

(** The environments reached from a pair are reached from it with any
    other right environment. *)
Lemma kreach_swap E E0 D E1 E2 D1 E' : kreach E E0 D E1 E2 D1 ->
  exists E1', kreach E E' D E1 E1' D1.
Proof.
  intros K; induction K as [| xi sigma E1 E2 D1 K (E1' & IH) | s E1 E2 D1 K (E1' & IH)].
  - exists E'; apply kreach_refl.
  - exists (cenv_ren xi (cenv_shift sigma E1')); apply kreach_ren, IH.
  - exists (cenv_shift s E1'); apply kreach_shift, IH.
Qed.

(** Every pair reached is a renaming of a later stage. *)
Lemma kreach_norm E E' D E1 E1' D1 : cereg E -> cereg E' -> kreach E E' D E1 E1' D1 ->
  exists xi sigma, ceenv E1 (cenv_ren xi (cenv_shift sigma E)) /\
    ceenv E1' (cenv_ren xi (cenv_shift sigma E')) /\ seq D1 (dcomp sigma D).
Proof.
  intros G G' K; induction K as [| xi s E1 E1' D1 K (xi0 & s0 & H1 & H1' & HD) |
    s E1 E1' D1 K (xi0 & s0 & H1 & H1' & HD)].
  - exists (fun n => n), dvar; split; [| split].
    + exact (ceenv_sym _ _ (ceenv_trans _ _ _ (ceenv_ren_id _) (ceenv_shift_dvar _ G))).
    + exact (ceenv_sym _ _ (ceenv_trans _ _ _ (ceenv_ren_id _) (ceenv_shift_dvar _ G'))).
    + exact (seq_sym _ _ (dcomp_id_l D)).
  - exists (fun n => xi (xi0 n)), (dcomp s s0); split; [| split].
    + exact (ceenv_trans _ _ _ (ceenv_kripke xi s _ _ H1) (ceenv_kripke2 xi0 s0 xi s E G)).
    + exact (ceenv_trans _ _ _ (ceenv_kripke xi s _ _ H1') (ceenv_kripke2 xi0 s0 xi s E' G')).
    + exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ (seq_refl s) HD) (seq_sym _ _ (dcomp_assoc s s0 D))).
  - exists (fun n => xi0 n), (dcomp s s0); split; [| split].
    + refine (ceenv_trans _ _ _ (ceenv_sym _ _ (ceenv_ren_id _)) _).
      exact (ceenv_trans _ _ _ (ceenv_kripke (fun n => n) s _ _ H1) (ceenv_kripke2 xi0 s0 (fun n => n) s E G)).
    + refine (ceenv_trans _ _ _ (ceenv_sym _ _ (ceenv_ren_id _)) _).
      exact (ceenv_trans _ _ _ (ceenv_kripke (fun n => n) s _ _ H1') (ceenv_kripke2 xi0 s0 (fun n => n) s E' G')).
    + exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ (seq_refl s) HD) (seq_sym _ _ (dcomp_assoc s s0 D))).
Qed.

(** Two terms related at a pair of environments stay so at the pairs
    reached, where the type is equal there. *)
Lemma kreach_cper_eval l X X' t t' E E' D E1 E1' D1 : cereg E -> cereg E' ->
  (forall E2 E2' D2, kreach E E' D E2 E2' D2 -> cteq l X E2 D2 X' E2' D2) ->
  cper X E D (ceval t E D) (ceval t' E' D) -> kreach E E' D E1 E1' D1 ->
  cper X E1 D1 (ceval t E1 D1) (ceval t' E1' D1).
Proof.
  intros G G' HX H K; induction K as [| xi sigma E1 E1' D1 K IH | s E1 E1' D1 K IH]; [exact H | |].
  - destruct (kreach_reg _ _ _ _ _ _ G G' K) as (G1 & G1').
    assert (GK : cereg (cenv_ren xi (cenv_shift sigma E1'))) by (apply cereg_ren, cereg_shift, G1').
    pose proof (cper_kripke _ _ _ _ xi sigma _ _ _ _ _ G1 GK (HX _ _ _ (kreach_ren _ _ _ _ _ _ _ _ K)) IH)
      as P.
    exact (cper_ext _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ G1))
      (comp_eq_eval_kripke _ _ _ _ _ G1) (comp_eq_eval_kripke _ _ _ _ _ G1')
      (creg_eval _ _ _ (cereg_ren _ _ (cereg_shift _ _ G1))) (creg_eval _ _ _ GK) P).
  - destruct (kreach_reg _ _ _ _ _ _ G G' K) as (G1 & G1').
    exact (cper_shift_eval _ _ _ _ _ _ _ _ _ s G1 G1 G1' IH).
Qed.
