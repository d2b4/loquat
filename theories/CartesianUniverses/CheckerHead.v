(** The head of a closure for C4's checker, which reads types as
    closures of the completeness model (decisions.md, 2026-11-07, part
    (e3c)). A closure unfolds at a fuel to its head ([cwhd]): a Glue
    type whose cofibration holds to its part, a decoding to the closure
    of the code its term reads at the identity stage. Unfolding keeps a
    closure equal to one at its head; a closure equal to one at its head
    unfolds, at some fuel, to one at its head; and a closure equal to a
    Π, Σ or path type unfolds to one, each an instance of
    [cwhd_former]. Part (e3d1a) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, for C4's model, after the constructors of
    NbePer.v's [teq_] that unfold the right side of an equality,
    [teq_glue_r] and [teq_el_r].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import CheckerCtx NbeReflectPi NbeNePair NbeNePath.
Import ListNotations.

(** * The head of a closure *)

(** [cwhd m C]: [C] unfolded to its head at the fuel [m]: a Glue type
    whose cofibration holds to its part, and a decoding of a code read
    at the identity stage to the code's closure, which is at its head
    ([cheads]); any other closure, and one whose code [m] does not
    read, is left. *)
Fixpoint cwhd (m : nat) (A : ty) (rho : cenv) (delta : stage) : clo :=
  match A with
  | TGlue a T _ _ => if decide [] (csubst delta a) then cwhd m T rho delta else (A, rho, delta)
  | TEl c =>
      match ceval c rho delta m dvar with
      | RCode A1 _ delta1 => (A1, ccode_env (ceval c rho delta) dvar, delta1)
      | _ => (A, rho, delta)
      end
  | _ => (A, rho, delta)
  end.

(** Unfolding a closure keeps it equal to a closure at its head. *)
Theorem cwhd_teq l Z rho0 delta0 R m A rho delta : cereg rho -> lhead Z rho0 delta0 ->
  teq l Z rho0 delta0 A rho delta R ->
  let '(A', rho', delta') := cwhd m A rho delta in teq l Z rho0 delta0 A' rho' delta' R.
Proof.
  intros Gr Hz; unfold teq; induction A; intros D; cbn [cwhd]; try exact D.
  - destruct (decide [] (csubst delta c)) eqn:E; [| exact D].
    apply IHA1; inversion D; subst;
      first [congruence | assumption | (unfold lhead in Hz; congruence)
            | (destruct (proj1 H) as (A0 & d1 & Hc); destruct (Hz _ _ Hc))].
  - destruct (ceval t rho delta m dvar) as [| | | | | | | A1 r1 d1 |] eqn:E; try exact D.
    inversion D; subst; unfold lhead in Hz.
    + congruence.
    + destruct (proj1 H) as (A0 & d0 & Hc); destruct (Hz _ _ Hc).
    + apply H2; exists m, r1; exact E.
    + destruct H0 as (e & e' & _ & He & _).
      exfalso; apply (ccne_ccode _ _ _ A1 d1 (cmono_eval _ _ _ (cereg_mono _ Gr)) He); exists m, r1; exact E.
Qed.

(** A closure equal to one at its head unfolds, at some fuel, to a
    closure at its head. *)
Theorem cwhd_lhead l Z rho0 delta0 R A rho delta : cereg rho -> lhead Z rho0 delta0 ->
  teq l Z rho0 delta0 A rho delta R ->
  exists m, let '(A', rho', delta') := cwhd m A rho delta in lhead A' rho' delta'.
Proof.
  intros Gr Hz; unfold teq; induction A; intros D; try (exists 0; exact I).
  - destruct (decide [] (csubst delta c)) eqn:E; [| exists 0; cbn [cwhd]; rewrite E; exact E].
    destruct IHA1 as (m & Hm).
    + inversion D; subst;
        first [congruence | assumption | (unfold lhead in Hz; congruence)
              | (destruct (proj1 H) as (A0 & d1 & Hc); destruct (Hz _ _ Hc))].
    + exists m; cbn [cwhd]; rewrite E; exact Hm.
  - inversion D; subst; unfold lhead in Hz.
    + congruence.
    + destruct (proj1 H) as (A0 & d0 & Hc); destruct (Hz _ _ Hc).
    + destruct (proj1 H1) as (A1 & d1 & m & r1 & Ec); exists m; cbn [cwhd]; rewrite Ec.
      pose proof (H8 _ _ _ (ex_intro _ m (ex_intro _ r1 Ec))) as Hh.
      destruct A1; cbn in Hh |- *; first [exact I | exact Hh | contradiction].
    + destruct H0 as (e & e' & _ & He & _); exists 0; cbn [cwhd].
      destruct (ceval t rho delta 0 dvar) as [| | | | | | | A1 r1 d1 |] eqn:E;
        try exact (lhead_ne _ _ _ _ (cereg_mono _ Gr) He).
      exfalso; apply (ccne_ccode _ _ _ A1 d1 (cmono_eval _ _ _ (cereg_mono _ Gr)) He); exists 0, r1; exact E.
Qed.

(** A closure equal to a closure at its head unfolds, at some fuel, to
    a closure at its head equal to it, of which holds whatever holds of
    every closure at its head equal to the first: for a type former,
    that it is one. *)
Theorem cwhd_former l Z rho0 delta0 R (P : ty -> cenv -> stage -> Prop) C rho delta :
  cereg rho -> lhead Z rho0 delta0 ->
  (forall A2 rho2 delta2, teq l Z rho0 delta0 A2 rho2 delta2 R -> lhead A2 rho2 delta2 -> P A2 rho2 delta2) ->
  teq l Z rho0 delta0 C rho delta R ->
  exists m A' rho' delta', cwhd m C rho delta = (A', rho', delta') /\ P A' rho' delta' /\
    teq l Z rho0 delta0 A' rho' delta' R.
Proof.
  intros Gr Hz HP D; destruct (cwhd_lhead _ Z _ _ _ _ _ _ Gr Hz D) as (m & Hl).
  pose proof (cwhd_teq _ Z _ _ _ m _ _ _ Gr Hz D) as Dm.
  destruct (cwhd m C rho delta) as [[A1 r1] d1] eqn:E.
  exists m, A1, r1, d1; exact (conj E (conj (HP _ _ _ Dm Hl) Dm)).
Qed.

(** A closure equal to a Π type unfolds, at some fuel, to a Π type
    equal to it. *)
Theorem cwhd_pi l A B rho0 delta0 R C rho delta : cereg rho ->
  teq l (TPi A B) rho0 delta0 C rho delta R ->
  exists m A' B' rho' delta', cwhd m C rho delta = (TPi A' B', rho', delta') /\
    teq l (TPi A B) rho0 delta0 (TPi A' B') rho' delta' R.
Proof.
  intros Gr D; destruct (cwhd_former _ (TPi A B) _ _ _
    (fun A2 _ _ => exists A' B', A2 = TPi A' B') _ _ _ Gr I
    (fun _ _ _ D Hl => teq_pi_head _ _ _ _ _ _ _ _ _ _ D Hl) D)
    as (m & A1 & r1 & d1 & E & (A' & B' & ->) & Dm).
  exists m, A', B', r1, d1; exact (conj E Dm).
Qed.

Theorem cwhd_sigma l A B rho0 delta0 R C rho delta : cereg rho ->
  teq l (TSigma A B) rho0 delta0 C rho delta R ->
  exists m A' B' rho' delta', cwhd m C rho delta = (TSigma A' B', rho', delta') /\
    teq l (TSigma A B) rho0 delta0 (TSigma A' B') rho' delta' R.
Proof.
  intros Gr D; destruct (cwhd_former _ (TSigma A B) _ _ _
    (fun A2 _ _ => exists A' B', A2 = TSigma A' B') _ _ _ Gr I
    (fun _ _ _ D Hl => teq_sigma_head _ _ _ _ _ _ _ _ _ _ D Hl) D)
    as (m & A1 & r1 & d1 & E & (A' & B' & ->) & Dm).
  exists m, A', B', r1, d1; exact (conj E Dm).
Qed.

Theorem cwhd_path l A a0 a1 rho0 delta0 R C rho delta : cereg rho ->
  teq l (TPath A a0 a1) rho0 delta0 C rho delta R ->
  exists m A' b0 b1 rho' delta', cwhd m C rho delta = (TPath A' b0 b1, rho', delta') /\
    teq l (TPath A a0 a1) rho0 delta0 (TPath A' b0 b1) rho' delta' R.
Proof.
  intros Gr D; destruct (cwhd_former _ (TPath A a0 a1) _ _ _
    (fun A2 _ _ => exists A' b0 b1, A2 = TPath A' b0 b1) _ _ _ Gr I
    (fun _ _ _ D Hl => teq_path_head _ _ _ _ _ _ _ _ _ _ _ D Hl) D)
    as (m & A1 & r1 & d1 & E & (A' & b0 & b1 & ->) & Dm).
  exists m, A', b0, b1, r1, d1; exact (conj E Dm).
Qed.

(** * Examples *)

(** The booleans are at their head at every fuel. *)
Example cwhd_bool m rho delta : cwhd m TBool rho delta = (TBool, rho, delta).
Proof. reflexivity. Qed.
