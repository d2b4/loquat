(** The relations of C1c's completeness model on computations, by
    recursion on types: [cper], a relation on the computations of one
    type closure (a type, an environment of computations and a stage),
    and [cteq], an equality of type closures; at a closure equal to
    some closure, [cper] is a partial equivalence, the same as at that
    closure.

    Source: Written here, following Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.4 (p. 46): the dependent function space [Π A F] of a PER
    [A] and a family [F] that respects it, the equality of [Fun A F] and
    [Fun A' F'], and the PER laws proved simultaneously with the
    definition. Departures:
    - C1c has no universes, so types are syntax and both relations are
      defined by recursion on the type, not inductive-recursively; a
      type closure stands for a semantic type, and [cper] at a closure
      is the PER only when [cteq] relates the closure to some closure.
    - Relations are on the computations of Computations.v, not on
      values: the fuel an application needs may differ from stage to
      stage. At [bool], two computations relate when, at each stage,
      both eventually read the same normal form.
    - Π is Kripke over renamings of term variables and stages, the
      binders that readback passes; a path relates at every stage and
      dimension, and at [0] and [1] to its type's endpoints. Σ relates
      the projections. A function's family is read at the left argument,
      as Abel's [Π A F] reads [F(a)].
    - Related computations are regular, reading pointwise equal stages
      alike, since stages compose only up to pointwise equality, and
      monotone in the fuel, since a neutral path's endpoint is read
      with one fuel less than the path (NbeCofinal.v).

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.Computations, CartesianPiSigma.StageLaws,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianPiSigma Require Export StageLaws Computations.

(** * Normal forms at [bool] *)

(** [c] reads [t] at the stage [σ] with every fuel from some fuel on. *)
Definition cnf (c : comp) (sigma : stage) (t : tm) : Prop :=
  exists m, forall m', m <= m' -> rnfo (c m' sigma) = Some t.

Lemma cnf_unique c sigma t t' : cnf c sigma t -> cnf c sigma t' -> t = t'.
Proof.
  intros (m & H) (m' & H').
  pose proof (H _ (Nat.le_max_l m m')) as E. pose proof (H' _ (Nat.le_max_r m m')) as E'.
  congruence.
Qed.

Lemma cnf_mono c sigma m t : cmono c -> rnfo (c m sigma) = Some t -> cnf c sigma t.
Proof. intros Hc H. exists m; intros m' Hm. eapply rnfo_le; [apply Hc, Hm | exact H]. Qed.

(** * The relations *)

(** A computation is regular when it is monotone in the fuel and at
    each fuel reads pointwise equal stages alike (StageLaws.v), as
    evaluation's values do. *)
Definition creg (c : comp) : Prop := cmono c /\ forall m, vrel (c m) (c m).

(** [cper A ρ δ c c']: [c] and [c'] are equal at [A]'s instance under
    [ρ] and [δ]; both are regular. *)
Fixpoint cper (A : ty) (rho : cenv) (delta : stage) (c c' : comp) {struct A} : Prop :=
  creg c /\ creg c' /\
  match A with
  | TBool => forall sigma, exists t, cnf c sigma t /\ cnf c' sigma t
  | TPi A B =>
      forall xi sigma a a',
        cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
        cper B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
          (capp (cren xi (comp_shift sigma c)) a) (capp (cren xi (comp_shift sigma c')) a')
  | TSigma A B =>
      cper A rho delta (cfst c) (cfst c') /\
      cper B (ccons (cfst c) rho) delta (csnd c) (csnd c')
  | TPath A a0 a1 =>
      (forall sigma r,
         cper A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
           (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r)) /\
      cper A rho (dscons d0 delta) (cpapp c d0) (ceval a0 rho delta) /\
      cper A rho (dscons d0 delta) (cpapp c' d0) (ceval a0 rho delta) /\
      cper A rho (dscons d1 delta) (cpapp c d1) (ceval a1 rho delta) /\
      cper A rho (dscons d1 delta) (cpapp c' d1) (ceval a1 rho delta)
  end.

(** [cteq A ρ δ A' ρ' δ']: the closures are equal types. A family is
    asked to respect [cper] at the left closure, as Abel's [F ∈ A →
    Per]. *)
Fixpoint cteq (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
  (delta' : stage) {struct A} : Prop :=
  match A, A' with
  | TBool, TBool => True
  | TPi A B, TPi A' B' =>
      (forall xi sigma,
         cteq A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
           A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')) /\
      (forall xi sigma a a',
         cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
         cteq B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
           B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta'))
  | TSigma A B, TSigma A' B' =>
      cteq A rho delta A' rho' delta' /\
      (forall a a', cper A rho delta a a' ->
         cteq B (ccons a rho) delta B' (ccons a' rho') delta')
  | TPath A a0 a1, TPath A' a0' a1' =>
      (forall sigma r,
         cteq A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
           A' (cenv_shift sigma rho') (dscons r (dcomp sigma delta'))) /\
      cteq A rho (dscons d0 delta) A' rho' (dscons d0 delta') /\
      cteq A rho (dscons d1 delta) A' rho' (dscons d1 delta') /\
      cper A rho (dscons d0 delta) (ceval a0 rho delta) (ceval a0' rho' delta') /\
      cper A rho (dscons d1 delta) (ceval a1 rho delta) (ceval a1' rho' delta')
  | _, _ => False
  end.

(** * The partial-equivalence laws *)

(** At a closure equal to another, [cper] is the other's relation, and
    a partial equivalence. *)
Definition claws (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
  (delta' : stage) : Prop :=
  (forall c c', cper A rho delta c c' <-> cper A' rho' delta' c c') /\
  (forall c c', cper A rho delta c c' -> cper A rho delta c' c) /\
  (forall c c' c'', cper A rho delta c c' -> cper A rho delta c' c'' ->
     cper A rho delta c c'').

(** Two closures equal to a third have the same relation. *)
Lemma claws_move B rho1 delta1 rho2 delta2 B' rho' delta' :
  (forall rho delta, cteq B rho delta B' rho' delta' -> claws B rho delta B' rho' delta') ->
  cteq B rho1 delta1 B' rho' delta' -> cteq B rho2 delta2 B' rho' delta' ->
  forall c c', cper B rho1 delta1 c c' <-> cper B rho2 delta2 c c'.
Proof.
  intros L H1 H2 c c'. rewrite (proj1 (L _ _ H1)), (proj1 (L _ _ H2)). reflexivity.
Qed.

Lemma claws_refl A rho delta A' rho' delta' c c' :
  claws A rho delta A' rho' delta' -> cper A rho delta c c' -> cper A rho delta c c.
Proof. intros (_ & S & T) H. eapply T; [exact H | apply S, H]. Qed.

Theorem cteq_claws A : forall rho delta A' rho' delta',
  cteq A rho delta A' rho' delta' -> claws A rho delta A' rho' delta'.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1];
    intros rho delta A' rho' delta' H;
    destruct A' as [| A' B' | A' B' | A' a0' a1']; try contradiction H.
  - split; [reflexivity | split].
    + intros c c' (R & R' & Hc). split; [exact R' | split; [exact R |]].
      intros sigma. destruct (Hc sigma) as (t & H1 & H2).
      exists t; split; assumption.
    + intros c c' c'' (R & _ & H1) (_ & R'' & H2).
      split; [exact R | split; [exact R'' |]].
      intros sigma.
      destruct (H1 sigma) as (t & Ha & Hb), (H2 sigma) as (t' & Hb' & Hc).
      rewrite (cnf_unique _ _ _ _ Hb Hb') in Ha. exists t'; split; assumption.
  - destruct H as (HA & HB).
    assert (LA : forall xi sigma,
      claws A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
        A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta'))
      by (intros; apply IHA, HA).
    assert (LB : forall xi sigma a a',
      cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
      claws B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
        B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta'))
      by (intros; apply IHB, HB; assumption).
    assert (RA : forall xi sigma a a',
      cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
      cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a)
      by (intros xi sigma a a'; apply claws_refl with (1 := LA xi sigma)).
    split; [split | split].
    + intros (R & R' & Hf). split; [exact R | split; [exact R' |]].
      intros xi sigma a a' Ha.
      pose proof (proj2 (proj1 (LA xi sigma) a a') Ha) as Ha0.
      apply (proj1 (LB xi sigma a a (RA _ _ _ _ Ha0))), Hf, Ha0.
    + intros (R & R' & Hf). split; [exact R | split; [exact R' |]].
      intros xi sigma a a' Ha.
      pose proof (RA _ _ _ _ Ha) as Haa.
      apply (proj1 (LB xi sigma a a Haa)), Hf, (proj1 (LA xi sigma)), Ha.
    + (* [f' a] and [f a'] relate at [B] read at [a'], which is [B] read
         at [a], since both equal [B'] read at [a]. *)
      intros f f' (R & R' & Hf). split; [exact R' | split; [exact R |]].
      intros xi sigma a a' Ha.
      pose proof (proj1 (proj2 (LA xi sigma)) _ _ Ha) as Ha'.
      pose proof (proj1 (proj2 (LB _ _ _ _ Ha')) _ _ (Hf xi sigma a' a Ha')) as E.
      refine (proj1 (claws_move _ _ _ _ _ _ _ _ (fun r d => IHB r d _ _ _)
        (HB _ _ _ _ Ha') (HB _ _ _ _ (RA _ _ _ _ Ha)) _ _) E).
    + intros f f' f'' (R & _ & H1) (_ & R'' & H2).
      split; [exact R | split; [exact R'' |]].
      intros xi sigma a a' Ha.
      eapply (proj2 (proj2 (LB _ _ _ _ (RA _ _ _ _ Ha))));
        [apply H1, (RA _ _ _ _ Ha) | apply H2, Ha].
  - destruct H as (HA & HB).
    pose proof (IHA _ _ _ _ _ HA) as LA.
    assert (RA : forall a a', cper A rho delta a a' -> cper A rho delta a a)
      by (intros a a'; apply claws_refl with (1 := LA)).
    assert (MB : forall a1 a2 a', cper A rho delta a1 a' -> cper A rho delta a2 a' ->
      forall c c', cper B (ccons a1 rho) delta c c' <-> cper B (ccons a2 rho) delta c c')
      by (intros a1 a2 a' H1 H2; exact (claws_move _ _ _ _ _ _ _ _
            (fun r d => IHB r d _ _ _) (HB _ _ H1) (HB _ _ H2))).
    split; [split | split].
    + intros (R & R' & H1 & H2). split; [exact R | split; [exact R' |]].
      split; [apply LA, H1 |].
      apply (proj1 (IHB _ _ _ _ _ (HB _ _ (RA _ _ H1)))), H2.
    + intros (R & R' & H1 & H2). split; [exact R | split; [exact R' |]].
      apply (proj1 LA) in H1. split; [exact H1 |].
      apply (proj1 (IHB _ _ _ _ _ (HB _ _ (RA _ _ H1)))), H2.
    + intros c c' (R & R' & H1 & H2). split; [exact R' | split; [exact R |]].
      pose proof (proj1 (proj2 LA) _ _ H1) as H1'.
      split; [exact H1' |].
      apply (MB _ _ _ H1 (RA _ _ H1')).
      apply (proj1 (proj2 (IHB _ _ _ _ _ (HB _ _ H1)))), H2.
    + intros c c' c'' (R & _ & H1 & H2) (_ & R'' & H3 & H4).
      split; [exact R | split; [exact R'' |]].
      split; [eapply (proj2 (proj2 LA)); eassumption |].
      apply (MB _ _ _ H1 (RA _ _ (proj1 (proj2 LA) _ _ H1))) in H4.
      eapply (proj2 (proj2 (IHB _ _ _ _ _ (HB _ _ (RA _ _ H1))))); eassumption.
  - destruct H as (HS & H0 & H1 & Q0 & Q1).
    pose proof (IHA _ _ _ _ _ H0) as (L0 & S0 & T0).
    pose proof (IHA _ _ _ _ _ H1) as (L1 & S1 & T1).
    assert (LS : forall sigma r,
      claws A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
        A' (cenv_shift sigma rho') (dscons r (dcomp sigma delta')))
      by (intros; apply IHA, HS).
    split; [split | split].
    + intros (R & R' & P & E0 & E0' & E1 & E1').
      split; [exact R | split; [exact R' |]].
      split; [intros sigma r; apply (proj1 (LS sigma r)), P |].
      repeat split; apply L0 + apply L1; eapply T0 + eapply T1; eassumption.
    + intros (R & R' & P & E0 & E0' & E1 & E1').
      split; [exact R | split; [exact R' |]].
      split; [intros sigma r; apply (proj1 (LS sigma r)), P |].
      repeat split; (eapply T0; [apply L0; eassumption | apply S0, Q0])
        + (eapply T1; [apply L1; eassumption | apply S1, Q1]).
    + intros c c' (R & R' & P & E0 & E0' & E1 & E1').
      split; [exact R' | split; [exact R |]].
      split; [intros sigma r; apply (proj1 (proj2 (LS sigma r))), P |].
      repeat split; assumption.
    + intros c c' c'' (R & _ & P & E0 & E0' & E1 & E1') (_ & R'' & P' & F0 & F0' & F1 & F1').
      split; [exact R | split; [exact R'' |]].
      split; [intros sigma r; eapply (proj2 (proj2 (LS sigma r))); [apply P | apply P'] |].
      repeat split; assumption.
Qed.

(** * Examples *)

(** The constant [true] relates to itself at [bool], at every closure. *)
Example cper_true rho delta : cper TBool rho delta (fun _ => vtrue) (fun _ => vtrue).
Proof.
  assert (R : creg (fun _ => vtrue))
    by (split; [intros m m' _ sigma; apply rle_refl | intros m; apply (vrel_nf ttrue)]).
  split; [exact R | split; [exact R |]].
  intros sigma; exists ttrue; split; exists 0; reflexivity.
Qed.

(** The closure of [bool → bool] is equal to itself. *)
Example cteq_pi_bool rho delta : cteq (TPi TBool TBool) rho delta (TPi TBool TBool) rho delta.
Proof. split; intros; exact I. Qed.
