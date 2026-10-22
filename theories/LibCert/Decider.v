(** Certificates of the Dec column of the system map: a [Decider] of a
    judgment [J] on a domain [Dom] is a boolean function on the
    judgment's inputs that, on each input in the domain, returns [true]
    exactly when the judgment holds. Dec means decidable type checking
    in this sense, a decision procedure for one judgment of the system,
    not the decidability of a theory's theorems. The domain holds what
    the procedure presupposes, such as a well-formed context; for most
    systems it is [True].

    Source: Written here (owner request of 2026-10-22, recorded in
    docs/process/backlog.md), after the characterization of a decision
    procedure by [reflect] in the Stdlib's [Bool].

    System: LibCert. Layer: algorithms.
    Dependencies: none.

    License: MIT. *)

Record Decider {I : Type} (Dom J : I -> Prop) : Type := {
  decide : I -> bool;
  decide_correct : forall i, Dom i -> (decide i = true <-> J i)
}.

Arguments decide {I Dom J} _ _.
Arguments decide_correct {I Dom J} _ _ _.

(** A decider gives the judgment's decision on its domain. *)
Lemma decider_dec {I : Type} {Dom J : I -> Prop} (d : Decider Dom J) i :
  Dom i -> {J i} + {~ J i}.
Proof.
  intros Hi; destruct (decide d i) eqn:E.
  - left; exact (proj1 (decide_correct d i Hi) E).
  - right; intros HJ; rewrite (proj2 (decide_correct d i Hi) HJ) in E; discriminate.
Qed.

(** A decision of the domain, and of the judgment on it, give a decider
    that returns [false] off the domain. *)
Definition decider_on {I : Type} {Dom J : I -> Prop}
  (fd : forall i, {Dom i} + {~ Dom i}) (f : forall i, Dom i -> {J i} + {~ J i}) :
  Decider Dom J.
Proof.
  refine {| decide i := match fd i with
                        | left H => if f i H then true else false
                        | right _ => false end |}.
  intros i Hi; destruct (fd i) as [H | H]; [| contradiction].
  destruct (f i H) as [HJ | HJ]; split; congruence || tauto.
Defined. (* transparent: its [decide] is the decision procedure, run by reduction *)
