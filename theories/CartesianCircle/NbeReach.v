(** The environments reached by renamings and later stages in C3's
    completeness model: [kreach E E' D E1 E1' D1] says the pair [E1],
    [E1'] at [D1] is reached from [E], [E'] at [D] by renamings after
    later stages, and by later stages. C2 has no [cteq] closed under
    renamings, so the contractible closures of NbeContrEq.v and the
    fibers of NbeKanIcomContr.v ask their types to be equal at every
    pair reached. Here: the relation is transitive, keeps environments
    regular and cofibrations satisfied, has its right environments
    reached from the right one and any right environment in its place,
    and keeps two related evaluations related.

    Source: Written here, following C2's NbeReach.v (CartesianGlue),
    unchanged; C2's file was written for the definitions of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and models
    of Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 ([Contractible], p. 442),
    read in the completeness model of NbePer.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanContr, CartesianCircle.NbePerRen,
    CartesianCircle.NbePerShiftGlue, CartesianInterval.Stages.

    License: MIT. *)

From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianCircle Require Export NbeKanContr.
From Loquat.CartesianCircle Require Import NbePerRen NbePerShiftGlue.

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

(** Two terms related at a pair of environments stay so at the pairs
    reached. *)
Lemma kreach_cper_eval X t t' E E' D E1 E1' D1 : cereg E -> cereg E' ->
  cper X E D (ceval t E D) (ceval t' E' D) -> kreach E E' D E1 E1' D1 ->
  cper X E1 D1 (ceval t E1 D1) (ceval t' E1' D1).
Proof.
  intros G G' H K; induction K as [| xi sigma E1 E1' D1 K IH | s E1 E1' D1 K IH]; [exact H | |].
  - destruct (kreach_reg _ _ _ _ _ _ G G' K) as (G1 & G1').
    assert (Q : forall u E2, cereg E2 -> comp_eq (cren xi (comp_shift sigma (ceval u E2 D1)))
      (ceval u (cenv_ren xi (cenv_shift sigma E2)) (dcomp sigma D1))).
    { intros u E2 G2.
      eapply comp_eq_trans; [apply comp_eq_ren, comp_eq_eval_shift, G2 | apply comp_eq_ren_eval]. }
    pose proof (cper_ren X _ _ _ _ xi (cereg_shift _ _ G1) (cper_shift X _ _ _ _ sigma G1 IH)) as P.
    refine (cper_ext X _ _ _ _ _ _ _ _ _ _ (ceenv_ren _ _ _ (ceenv_shift _ _ _ (fun k => comp_eq_refl _)))
      (seq_refl _) (Q t _ G1) (Q t' _ G1') (creg_eval _ _ _ _) (creg_eval _ _ _ _) P);
      apply cereg_ren, cereg_shift; assumption.
  - destruct (kreach_reg _ _ _ _ _ _ G G' K) as (G1 & G1').
    pose proof (cper_shift X _ _ _ _ s G1 IH) as P.
    refine (cper_ext X _ _ _ _ _ _ _ _ _ _ (fun k => comp_eq_refl _) (seq_refl _)
      (comp_eq_eval_shift _ _ _ _ G1) (comp_eq_eval_shift _ _ _ _ G1')
      (creg_eval _ _ _ _) (creg_eval _ _ _ _) P);
      apply cereg_shift; assumption.
Qed.
