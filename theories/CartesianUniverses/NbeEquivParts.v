(** The parts of two types of equivalences read off a derivation that
    relates them, in C4's completeness model (C4's Norm, part
    (n3d8h2c3a), docs/plans/c4-norm.md): a derivation of [teq_] from
    [equiv T B] to [equiv T' B'] relating two computations relates [T]
    to [T'] at every renaming of every later stage, by the clause of
    [teq_pi] at the domain of the functions' type, and [B] to [B'] the
    same, by that clause at the domain of the second component's type,
    read at the two functions ([teq_equiv_parts]). [teq_glue]'s clauses
    at the parts hold only at later stages, so the parts at renamings
    of a stage where the cofibration holds come from its clause at the
    equivalences.

    Source: Written here; C3 (CartesianCircle) relates the parts at the
    renamings through its semantic judgments.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanPiLaws,
    CartesianUniverses.Equivalences, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeKanPiLaws.
From Loquat.CartesianUniverses Require Import Equivalences.
Import ListNotations.

(** * The parts of the types of equivalences *)

Section Parts.

Variables (l : nat) (U : nat -> crel).

(** A derivation between two types of equivalences that relates two
    computations relates their parts at every renaming of every later
    stage. *)
Lemma teq_equiv_parts_ T B E D T' B' E' D' R c c' :
  teq_ l U (equiv T B) E D (equiv T' B') E' D' R -> R c c' ->
  (forall xi sigma, exists R1, teq_ l U T (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D)
     T' (cenv_ren xi (cenv_shift sigma E')) (dcomp sigma D') R1) /\
  (forall xi sigma, exists R1, teq_ l U (ty_ren S B) (cenv_ren xi (cenv_shift sigma (ccons (cfst c) E)))
     (dcomp sigma D) (ty_ren S B') (cenv_ren xi (cenv_shift sigma (ccons (cfst c') E'))) (dcomp sigma D') R1).
Proof.
  unfold equiv; intros X Hc; inversion X; subst.
  apply H13 in Hc; destruct Hc as (_ & _ & HA & _); clear X H5 H8 H12 H13.
  specialize (H4 _ _ HA).
  inversion H3; subst; split; [intros xi sigma; eexists; eauto |].
  inversion H4; subst; intros xi sigma; eexists; eauto.
Qed.

End Parts.

(** The same at [cteq]. *)
Theorem teq_equiv_parts l T B E D T' B' E' D' R c c' : cereg E -> cereg E' -> creg c -> creg c' ->
  teq l (equiv T B) E D (equiv T' B') E' D' R -> R c c' ->
  (forall xi sigma, cteq l T (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D)
     T' (cenv_ren xi (cenv_shift sigma E')) (dcomp sigma D')) /\
  (forall xi sigma, cteq l B (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D)
     B' (cenv_ren xi (cenv_shift sigma E')) (dcomp sigma D')).
Proof.
  intros G G' Rc Rc' X Hc; destruct (teq_equiv_parts_ _ _ _ _ _ _ _ _ _ _ _ _ _ X Hc) as (HT & HB).
  split; [exact HT |]; intros xi sigma; destruct (HB xi sigma) as (R1 & Y).
  refine (proj1 (cteq_ty_ren l B B' S S _ _ _ _ _ _) (ex_intro _ R1 Y)).
  - apply cereg_ren, cereg_shift; intros [| k]; [apply creg_fst, Rc | apply G].
  - apply cereg_ren, cereg_shift; intros [| k]; [apply creg_fst, Rc' | apply G'].
Qed.
