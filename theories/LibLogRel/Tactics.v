(** General tactics for the MLTT core: splitting products, the refolding
    tactic, constructor tactics that refold, and helpers for induction
    principles.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Utils.v at commit 9ca549d. Smpl is not used: the refolding
    tactic is extended by redefinition, and the deprecated fixme axiom
    of that file is removed.

    System: LibLogRel. Layer: specification.
    Dependencies: LibLogRel.Utils.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.

Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Primitive Projections.

(** ** Tactics *)

(* To use in intro patterns, similar to SSReflects' /dup view *)
Definition dup {A : Type} : A -> A × A := fun x => (x,x).

Ltac tea := try eassumption.
#[global] Ltac easy ::= solve [intuition eauto 3 with core crelations].

Ltac prod_splitter :=
  repeat match goal with
  | |- sigT _ => eexists
  | |- prod _ _ => split
  | |- and3 _ _ _ => split
  | |- and4 _ _ _ _ => split
  | |- and5 _ _ _ _ _ => split
  | |- _ /\ _ => split
  end.

Ltac prod_hyp_splitter :=
  repeat match goal with
    | H : ∑ _, _ |- _ => destruct H
    | H : [× _ & _] |- _ => destruct H
    | H : [× _, _ & _] |- _ => destruct H
    | H : [× _, _, _ & _] |- _ => destruct H
    | H : [× _, _, _, _ & _] |- _ => destruct H
    | H : [× _, _, _, _, _ & _] |- _ => destruct H
    | H : [× _, _, _, _, _, _ & _] |- _ => destruct H
    | H : [× _, _, _, _, _, _, _ & _] |- _ => destruct H
    | H : [× _, _, _, _, _, _, _, _ & _] |- _ => destruct H
  end.

Ltac by_prod_splitter :=
  solve [now prod_splitter].

(** The database used for generic typing *)
Create HintDb gen_typing.
#[global] Hint Constants Opaque : gen_typing.
#[global] Hint Variables Transparent : gen_typing.

Ltac gen_typing := typeclasses eauto bfs 6 with gen_typing typeclass_instances.
Ltac gtyping := timeout 2 gen_typing.

(** A general refolding tactic to recover lost typeclasses
  (due for instance to the cbn or constructor tactics).
  LogRel-Coq extends it on the fly with the Smpl plugin; here each file
  that adds a refolding step redefines [refold_step] to try it as well,
  most specific step first. *)
Ltac refold_step := fail.

Ltac refold := repeat (progress refold_step).

Ltac core_constructor := constructor.
Tactic Notation "constructor" := core_constructor ; refold.

Ltac core_econstructor := econstructor.
Tactic Notation "econstructor" := core_econstructor ; refold.

(** A tactic for presuppositions, ie deriving the well-formation of parts of a typing
judgment from said typing judgement. For instance, [Γ |- A] from [Γ |- t : A].
Made stronger over time, as we prove more of these properties. *)

Create HintDb boundary.
#[global] Hint Constants Opaque : boundary.
#[global] Hint Variables Transparent : boundary.

Ltac boundary := solve[eauto 3 with boundary typeclass_instances].

(** Tactics used to create good induction principles using Scheme *)

Ltac polymorphise t :=
  lazymatch t with
    | forall x : ?Hyp, @?T x => constr:(forall x : Hyp, ltac:(
        let T' := ltac:(eval hnf in (T x)) in let T'' := polymorphise T' in exact T''))
    | (?t1 * ?t2)%type => let t1' := polymorphise t1 in let t2' := polymorphise t2 in
        constr:(t1' × t2')
    | ?t' => t'
  end.

Ltac remove_steps t :=
  lazymatch t with
  | _ -> ?T => remove_steps T
  | forall x : ?Hyp, @?T x => constr:(fun  x : Hyp => ltac:(
      let T' := ltac:(eval hnf in (T x)) in let T'' := remove_steps T' in exact T''))
  | ?t' => t'
  end.

Definition NotShelved (A:Type) := A.
Definition Shelved (A:Type) := A.

(** Opaque econstructor:
  similar to unshelve econstructor but makes the unshelved goal opaque in subsquent goals.
  Provided by Gaetan Gilbert, modified K.M for recursive dependencies
*)
Ltac gen_shelved_evar_rec :=
  repeat match goal with
      |- context [ ?x ] =>
        is_evar x;
        let t := type of x in
        match t with
          Shelved ?t' =>
            (* cast to t' so that we get a name based on the real type in intro
                instead of "s" based on "Shelved" *)
            generalize (x:t');
            try gen_shelved_evar_rec ;
            intro
        end
  end.

Ltac opector :=
  unshelve (econstructor;match goal with |- ?g => change (NotShelved g) end);
  match goal with |- NotShelved ?g => idtac | |- ?g => change (Shelved g) end; revgoals;
  match goal with
    |- NotShelved ?g => change g; gen_shelved_evar_rec
    | |- Shelved ?g => change g; gen_shelved_evar_rec
  end; revgoals.

(** To block and unblock hypotheses from the context
  (see the tactic escape in LogicalRelations/Escape.v for example)*)
Definition Block (A : Type) := A.

Ltac block H :=
  let T := type of H in (change T with (Block T) in H).

Ltac unblock := unfold Block in *.
