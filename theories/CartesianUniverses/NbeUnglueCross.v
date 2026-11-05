(** The relation at a Glue type and the interchange of [unglue]s
    along related equivalences in C4's completeness model (C4's Norm,
    part (n3d8f1), docs/plans/c4-norm.md): the relation at a Glue type
    read from any derivation from it to itself, where its cofibration
    holds and where it does not; the function of related equivalences;
    and, where two Glue types' cofibrations hold at the same later
    stages and their equivalences' functions send related computations
    at [T] to related ones at the base there, an [unglue] along one
    equivalence related to the [unglue] along the other, in the two
    forms that NbePer.v's [teq_glue] asks of its relation at the base.
    The interchange glues at the base (NbeCperStat.v's [cper_glue]):
    at a stage where the cofibration holds, the [unglue]s read the
    functions applied, and elsewhere both read the same [vunglue].

    Source: Written here, following C3's NbeUnglueCross.v
    (CartesianCircle), whose lemmas it restates, and C3's
    NbeSemGlueTy.v for the function of related equivalences. C3's
    file follows C2's and C1c's NbeSplit.v (CartesianPiSigma), whose
    [cper_split] relates a split by gluing its branches at the stages
    where each is taken. Departures:
    - C3's relation at a Glue type is a clause of [cper] (NbePerGlue.v's
      [gteq]); C4's is the relation of a derivation by [teq_glue] or,
      where the cofibration holds, by [teq_glue_l], so the clause is
      read from any derivation ([cper_glue_on], [cper_glue_off_iff]).
    - C3's interchange is one clause, [ich]; C4's [teq_glue] asks it as
      two implications at the relation at the base, stated here as
      [cper_cung_cross_l] and [cper_cung_cross_r].
    - Gluing is C4's, by agreement ([cagree]), whose first disjunct is
      C3's cofinality.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Decision, CartesianUniverses.NbeSemSigmaRel,
    CartesianUniverses.NbeCperStat, CartesianUniverses.Equivalences,
    CartesianUniverses.NbeNeUnglue, CartesianUniverses.NbePerUnfold,
    CartesianUniverses.NbeShiftCodes, CartesianUniverses.NbeAgree,
    CartesianUniverses.NbeCofReadings, CartesianUniverses.NbeSubstWk, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeSemSigmaRel NbeCperStat.
From Loquat.CartesianUniverses Require Import Equivalences NbeNeUnglue NbePerUnfold NbeShiftCodes NbeAgree
  NbeCofReadings NbeSubstWk.
Import ListNotations.

(** * The relation at a Glue type *)

(** Where the cofibration holds, the relation at a Glue type is the
    relation at its [T]. *)
Lemma cper_glue_on a T f B rho delta c c' : cereg rho -> decide [] (csubst delta a) = true ->
  cper (TGlue a T f B) rho delta c c' <-> cper T rho delta c c'.
Proof.
  intros G E; split; intros (l & R & D & H).
  - apply (proj2 (cper_iff _ _ _ _ _ _ _ _ c c' G G (teq_glue_l_inv l (uels l) _ _ _ _ _ _ _ _ _ _ E D))), H.
  - exists l, R; split; [| exact H].
    apply teq_glue_l; [exact E |].
    exact (teq_glue_r_any l (uels l) _ _ _ _ _ _ _ D (cereg_mono _ G) _ _ _ E).
Qed.

(** Elsewhere, read from any derivation from the Glue type to itself,
    it relates regular computations whose [unglue]s relate at the base
    and whose parts at [T] relate at the later stages where the
    cofibration holds. *)
Lemma cper_glue_off_iff l a T f B rho delta R c c' : cereg rho -> decide [] (csubst delta a) = false ->
  teq l (TGlue a T f B) rho delta (TGlue a T f B) rho delta R ->
  cper (TGlue a T f B) rho delta c c' <-> creg c /\ creg c' /\
    cper B rho delta (cunglue a rho delta (ceval f rho delta) c)
      (cunglue a rho delta (ceval f rho delta) c') /\
    forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
      cper T (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c) (comp_shift sigma c').
Proof.
  intros G E D; rewrite (cper_iff _ _ _ _ _ _ _ _ c c' G G D).
  inversion D as [| | | | | | ? ? ? ? ? ? ? ? ? ? ? ? RB0 RB RT RT2 ? ? _ _ _ HB0 _ HT _ _ _ _ _ _ HR _ _
                 | | | | | ]; subst; try congruence.
  rewrite (HR c c').
  assert (IB : forall x y, cper B rho delta x y <-> RB0 x y)
    by (intros x y; apply (cper_iff _ _ _ _ _ _ _ _ _ _ G G HB0)).
  assert (IT : forall sigma x y, decide [] (csubst (dcomp sigma delta) a) = true ->
    cper T (cenv_shift sigma rho) (dcomp sigma delta) x y <-> RT sigma x y)
    by (intros sigma x y Ed; apply (cper_iff _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G)
          (HT sigma Ed))).
  split; intros (Rc & Rc' & P & Q); (split; [exact Rc | split; [exact Rc' |]]).
  - split; [apply IB, P |]; intros sigma Ed; apply IT, Q; exact Ed.
  - split; [apply IB, P |]; intros sigma Ed; apply IT, Q; exact Ed.
Qed.

(** * The function of related equivalences *)

(** The functions of related equivalences send related computations at
    [T] to related ones at the base. *)
Lemma cper_equiv_app T B rho delta F F' x x' : cereg rho ->
  cper (equiv T B) rho delta F F' -> cper T rho delta x x' ->
  cper B rho delta (capp (cfst F) x) (capp (cfst F') x').
Proof.
  intros G P Px; destruct P as (l & R & D & H).
  pose proof (proj1 (cper_sigma_iff _ _ _ _ _ _ _ _ G D) (ex_intro _ l (ex_intro _ R (conj D H))))
    as (_ & _ & P1 & _).
  destruct (cper_reg _ _ _ _ _ Px) as (Rx & Rx').
  exact (proj1 (cper_ty_ren B S _ _ _ _ (cereg_ccons _ _ Rx G)) (cper_pi_app _ _ _ _ _ _ _ _ G P1 Px)).
Qed.

(** * [unglue]s along two equivalences where both cofibrations hold *)

Lemma cung_cross_on a f a' f' T B rho delta rho' delta' c sigma :
  cereg rho -> cereg rho' -> creg c ->
  decide [] (csubst (dcomp sigma delta) a) = true ->
  decide [] (csubst (dcomp sigma delta') a') = true ->
  cper T (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c) (comp_shift sigma c) ->
  (forall x x', cper T (cenv_shift sigma rho) (dcomp sigma delta) x x' ->
     cper B (cenv_shift sigma rho) (dcomp sigma delta)
       (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) x)
       (capp (cfst (ceval f' (cenv_shift sigma rho') (dcomp sigma delta'))) x')) ->
  cper B (cenv_shift sigma rho) (dcomp sigma delta)
    (comp_shift sigma (cunglue a rho delta (ceval f rho delta) c))
    (comp_shift sigma (cunglue a' rho' delta' (ceval f' rho' delta') c)).
Proof.
  intros G G' Rc E E' P F.
  pose proof (cereg_shift sigma _ G) as Gs; pose proof (cereg_shift sigma _ G') as Gs'.
  pose proof (creg_shift sigma _ Rc) as Rcs.
  refine (cper_ext _ _ _ _ _ _ _ Gs (comp_eq_sym _ _ (comp_eq_unglue_shift _ _ _ _ _ _ G Rc))
    (comp_eq_sym _ _ (comp_eq_unglue_shift _ _ _ _ _ _ G' Rc)) _ _ _);
    [apply creg_shift, creg_unglue; [apply creg_eval, G | exact Rc]
    | apply creg_shift, creg_unglue; [apply creg_eval, G' | exact Rc] |].
  refine (cper_ccof B _ _ _ _ _ _ Gs _ _ _ _ (F _ _ P));
    first [apply ccof_sym, ccof_unglue_on; [assumption | apply creg_eval; assumption | exact Rcs]
          | apply creg_unglue; [apply creg_eval; assumption | exact Rcs]].
Qed.

(** * Gluing [unglue]s along two equivalences *)

Section Cross.

Variables (l : nat) (a : cof) (f : tm) (a' : cof) (f' : tm) (T B : ty) (rho : cenv) (delta : stage)
  (rho' : cenv) (delta' : stage).

Hypotheses (G : cereg rho) (G' : cereg rho') (BB : cteq l B rho delta B rho delta)
  (D : forall sigma, decide [] (csubst (dcomp sigma delta) a)
                     = decide [] (csubst (dcomp sigma delta') a'))
  (FF : forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
     cper T (cenv_shift sigma rho) (dcomp sigma delta) x x' ->
     cper B (cenv_shift sigma rho) (dcomp sigma delta)
       (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) x)
       (capp (cfst (ceval f' (cenv_shift sigma rho') (dcomp sigma delta'))) x')).

Let U := cunglue a rho delta (ceval f rho delta).
Let U' := cunglue a' rho' delta' (ceval f' rho' delta').

(** The parts at [T] of [c], at the later stages where the cofibration
    holds. *)
Let TP c c' := forall s, decide [] (csubst (dcomp s delta) a) = true ->
  cper T (cenv_shift s rho) (dcomp s delta) (comp_shift s c) (comp_shift s c').

(** At each later stage, where the cofibration holds the [unglue]s
    relate by the equivalences' functions, and elsewhere both read the
    same [vunglue]. *)
Lemma cung_cross_stage c sigma : creg c -> TP c c ->
  decide [] (csubst (dcomp sigma delta) a) = true ->
  cper B (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma (U c)) (comp_shift sigma (U' c)).
Proof.
  intros Rc P E; apply cung_cross_on with T; try assumption; [rewrite <- D; exact E | |].
  - apply P, E.
  - apply FF, E.
Qed.

Lemma rcof_cung_off c sigma : creg c ->
  decide [] (csubst (dcomp sigma delta) a) = false ->
  rcof (fun m => U c m sigma) (fun m => comp_shift sigma (U' c) m dvar).
Proof.
  intros Rc E; eapply rcof_trans; [apply rcof_cunglue_off; [apply creg_mono, Rc | exact E] |].
  eapply rcof_trans; [apply rcof_sym, rcof_cunglue_off; [apply creg_mono, Rc | rewrite <- D; exact E] |].
  apply rcof_shift_id, creg_unglue; [apply creg_eval, G' | exact Rc].
Qed.

Lemma rcof_cung_off_l c sigma : creg c ->
  decide [] (csubst (dcomp sigma delta) a) = false ->
  rcof (fun m => U' c m sigma) (fun m => comp_shift sigma (U c) m dvar).
Proof.
  intros Rc E; eapply rcof_trans; [apply rcof_cunglue_off; [apply creg_mono, Rc | rewrite <- D; exact E] |].
  eapply rcof_trans; [apply rcof_sym, rcof_cunglue_off; [apply creg_mono, Rc | exact E] |].
  apply rcof_shift_id, creg_unglue; [apply creg_eval, G | exact Rc].
Qed.

(** An [unglue] along the first equivalence relates to its [unglue]
    along the second, given that the second relates to itself; and
    conversely. *)
Lemma cper_cung_glue_r c : creg c -> TP c c ->
  cper B rho delta (U' c) (U' c) -> cper B rho delta (U c) (U' c).
Proof.
  intros Rc P H.
  apply (cper_glue l B rho delta _ _ G BB (creg_unglue _ _ _ _ _ (creg_eval _ _ _ G) Rc) H).
  intros sigma; destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:E.
  - exists (comp_shift sigma (U c)); split; [apply cung_cross_stage; assumption |].
    left; apply rcof_shift_id, creg_unglue; [apply creg_eval, G | exact Rc].
  - exists (comp_shift sigma (U' c)); split; [apply cper_shift; [exact G | exact H] |].
    left; apply rcof_cung_off; assumption.
Qed.

Lemma cper_cung_glue_l c : creg c -> TP c c ->
  cper B rho delta (U c) (U c) -> cper B rho delta (U' c) (U c).
Proof.
  intros Rc P H.
  apply (cper_glue l B rho delta _ _ G BB (creg_unglue _ _ _ _ _ (creg_eval _ _ _ G') Rc) H).
  intros sigma; destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:E.
  - exists (comp_shift sigma (U' c)); split.
    + apply (cper_sym _ _ _ _ _ (cereg_shift _ _ G)), cung_cross_stage; assumption.
    + left; apply rcof_shift_id, creg_unglue; [apply creg_eval, G' | exact Rc].
  - exists (comp_shift sigma (U c)); split; [apply cper_shift; [exact G | exact H] |].
    left; apply rcof_cung_off_l; assumption.
Qed.

(** So the [unglue]s along the two equivalences interchange, in the
    two forms that [teq_glue] asks. *)
Theorem cper_cung_cross_l c c' : creg c -> creg c' ->
  cper B rho delta (U c) (U c') -> TP c c' -> cper B rho delta (U c) (U' c').
Proof.
  intros Rc Rc' H P.
  apply (cper_trans _ _ _ _ _ _ G H), (cper_sym _ _ _ _ _ G), cper_cung_glue_l; [exact Rc' | |].
  - intros s E; exact (cper_refl_r _ _ _ _ _ (cereg_shift _ _ G) (P s E)).
  - exact (cper_refl_r _ _ _ _ _ G H).
Qed.

Theorem cper_cung_cross_r c c' : creg c -> creg c' ->
  cper B rho delta (U' c) (U' c') -> TP c c' -> cper B rho delta (U c) (U' c').
Proof.
  intros Rc Rc' H P.
  refine (cper_trans _ _ _ _ _ _ G _ H); apply cper_cung_glue_r; [exact Rc | |].
  - intros s E; exact (cper_refl _ _ _ _ _ (cereg_shift _ _ G) (P s E)).
  - exact (cper_refl _ _ _ _ _ G H).
Qed.

End Cross.
