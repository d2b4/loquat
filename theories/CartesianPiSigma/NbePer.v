(** The relations of C1c's completeness model on computations, by
    recursion on types: [cper], a relation on the computations of one
    type closure (a type, an environment of computations and a stage),
    and [cteq], an equality of type closures, defined together. Their
    laws are in NbePerLaws.v.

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
      both eventually read the same normal form, each reads only normal
      forms, and each reads [true] or [false] at a stage only if it
      reads it at every later stage, so that [if] selects a branch
      from the stage its scrutinee is canonical on.
    - Π is Kripke over renamings of term variables and stages, the
      binders that readback passes; a path relates at every stage and
      dimension, and at [0] and [1] to its type's endpoints. Σ relates
      the projections, and asks of a neutral reading of either side
      that its family be equal to [B]'s, so that reflection can glue
      second projections whose first projections are read at later
      stages (decided 2026-10-21; backlog). The equality of Σ closures
      is then Kripke too, so that this clause moves between equal
      closures (NbePerLaws.v). A function's family is read at the left argument, as
      Abel's [Π A F] reads [F(a)].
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

(** [g] reads the normal form [x] from some fuel on. *)
Definition evnf (g : nat -> rd) (x : tm) : Prop :=
  exists m, forall m', m <= m' -> rnfo (g m') = Some x.

Lemma evnf_sandwich f g x : (forall n, rle (f n) (g n)) -> (forall n, rle (g n) (f (S n))) ->
  evnf f x <-> evnf g x.
Proof.
  intros H1 H2; split; intros (m & H).
  - exists m; intros m' Hm; apply (rnfo_le _ _ _ (H1 m')), H, Hm.
  - exists (S m); intros [| m'] Hm; [lia |]; apply (rnfo_le _ _ _ (H2 m')), H; lia.
Qed.

Lemma evnf_succ g x : evnf g x <-> evnf (fun n => g (S n)) x.
Proof.
  split; intros (m & H); [exists m; intros m' Hm; apply H; lia |].
  exists (S m); intros [| m'] Hm; [lia |]; apply H; lia.
Qed.

Lemma evnf_ext f g x : (forall n, rnfo (f n) = rnfo (g n)) -> evnf f x -> evnf g x.
Proof. intros E (m & H); exists m; intros m' Hm; rewrite <- E; apply H, Hm. Qed.

Lemma evnf_unique g x y : evnf g x -> evnf g y -> x = y.
Proof.
  intros (m & H) (m' & H').
  pose proof (H _ (Nat.le_max_l m m')) as E; rewrite (H' _ (Nat.le_max_r m m')) in E.
  congruence.
Qed.

(** [c] reads [t] at the stage [σ] with every fuel from some fuel on. *)
Definition cnf (c : comp) (sigma : stage) (t : tm) : Prop := evnf (fun m => c m sigma) t.

Lemma cnf_unique c sigma t t' : cnf c sigma t -> cnf c sigma t' -> t = t'.
Proof. apply evnf_unique. Qed.

Lemma cnf_mono c sigma m t : cmono c -> rnfo (c m sigma) = Some t -> cnf c sigma t.
Proof. intros Hc H. exists m; intros m' Hm. eapply rnfo_le; [apply Hc, Hm | exact H]. Qed.

(** * The relations *)

(** A computation is regular when it is monotone in the fuel and at
    each fuel reads pointwise equal stages alike (StageLaws.v), as
    evaluation's values do. *)
Definition creg (c : comp) : Prop := cmono c /\ forall m, vrel (c m) (c m).

(** A computation is stable at [bool] when it reads [true] or [false]
    at a stage only if it reads it at every later stage: a scrutinee
    that selects a branch at a stage selects it from that stage on. *)
Definition cstable (c : comp) : Prop :=
  forall sigma s t, t = ttrue \/ t = tfalse -> cnf c sigma t -> cnf c (dcomp s sigma) t.

(** A reading at [bool] is a normal form, or undefined. *)
Definition rnfs (a : rd) : Prop := a = RBot \/ exists t, a = RNf t.

(** A computation behaves as a boolean when it reads only normal forms
    and is stable: [if] reads a closure, a pair or a path as [abort],
    but the normal form [abort] as a neutral. *)
Definition cbool (c : comp) : Prop := (forall m sigma, rnfs (c m sigma)) /\ cstable c.

(** The environment of a reading that is a reflected neutral, and
    [vbot] for any other reading. *)
Definition rd_env (a : rd) : nat -> val :=
  match a with RNe _ rho _ _ => rho | _ => fun _ => vbot end.

(** The environment of the neutral readings of [c] at the stage [σ],
    fuel by fuel. *)
Definition cne_env (c : comp) (sigma : stage) : cenv := fun k m => rd_env (c m sigma) k.

(** [cper A ρ δ c c']: [c] and [c'] are equal at [A]'s instance under
    [ρ] and [δ]; both are regular. [cteq A ρ δ A' ρ' δ']: the closures
    are equal types; a family is asked to respect [cper] at the left
    closure, as Abel's [F ∈ A → Per]. At [Σ A B], a neutral reading of
    either side, at every renaming and stage, reflects at a family
    equal to [B]'s instance at related first projections: [csnd] reads
    a neutral's family at first projections read at later stages, and
    reflection needs that family to be [B]'s. *)
Fixpoint cper (A : ty) (rho : cenv) (delta : stage) (c c' : comp) {struct A} : Prop :=
  creg c /\ creg c' /\
  match A with
  | TBool => cbool c /\ cbool c' /\ forall sigma, exists t, cnf c sigma t /\ cnf c' sigma t
  | TPi A B =>
      forall xi sigma a a',
        cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
        cper B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
          (capp (cren xi (comp_shift sigma c)) a) (capp (cren xi (comp_shift sigma c')) a')
  | TSigma A B =>
      cper A rho delta (cfst c) (cfst c') /\
      cper B (ccons (cfst c) rho) delta (csnd c) (csnd c') /\
      forall d xi sigma m A1 B1 rho1 delta1 e, d = c \/ d = c' ->
        d m sigma = RNe (TSigma A1 B1) rho1 delta1 e ->
        forall a a', cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
        cteq B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
          B1 (ccons a' (cenv_ren xi (cne_env d sigma))) delta1
  | TPath A a0 a1 =>
      (forall sigma r,
         cper A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
           (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r)) /\
      cper A rho (dscons d0 delta) (cpapp c d0) (ceval a0 rho delta) /\
      cper A rho (dscons d0 delta) (cpapp c' d0) (ceval a0 rho delta) /\
      cper A rho (dscons d1 delta) (cpapp c d1) (ceval a1 rho delta) /\
      cper A rho (dscons d1 delta) (cpapp c' d1) (ceval a1 rho delta)
  end
with cteq (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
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
         cteq B (ccons a rho) delta B' (ccons a' rho') delta') /\
      (forall xi sigma,
         cteq A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
           A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')) /\
      (forall xi sigma a a',
         cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
         cteq B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
           B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta'))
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

(** * Examples *)

(** The constant [true] relates to itself at [bool], at every closure. *)
Example cper_true rho delta : cper TBool rho delta (fun _ => vtrue) (fun _ => vtrue).
Proof.
  assert (R : creg (fun _ => vtrue))
    by (split; [intros m m' _ sigma; apply rle_refl | intros m; apply (vrel_nf ttrue)]).
  assert (S : cbool (fun _ => vtrue))
    by (split; [intros m sigma; right; exists ttrue; reflexivity
               | intros sigma s t _ (m & H); exists m; exact H]).
  split; [exact R | split; [exact R |]]. split; [exact S | split; [exact S |]].
  intros sigma; exists ttrue; split; exists 0; reflexivity.
Qed.

(** The closure of [bool → bool] is equal to itself. *)
Example cteq_pi_bool rho delta : cteq (TPi TBool TBool) rho delta (TPi TBool TBool) rho delta.
Proof. split; intros; exact I. Qed.

(** The closure of [bool × bool] is equal to itself, at every renaming
    and stage. *)
Example cteq_sigma_bool rho delta :
  cteq (TSigma TBool TBool) rho delta (TSigma TBool TBool) rho delta.
Proof. repeat split; intros; exact I. Qed.
