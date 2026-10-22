(** Fixture certificates that break the rule. *)

Definition c1a : nat := Loquat.CartesianInterval.Decision.n.

Definition c1b :
  Decider (I := MyIn Loquat.CartesianPaths.Typing.wf_ty) (fun _ => True) (fun _ => True).
Proof. exact tt. Defined.

Definition c1c :
  Decider (fun _ => True) (fun '(G, t, A) => Loquat.CartesianPaths.Typing.has_ty G t A) := tt.

Definition c3a :
  Decider (fun _ => True) (fun '(G, t, A) => Loquat.Circle.Typing.has_ty G t A) := tt.

Definition c3b :
  Decider (fun _ => True) (fun '(G, t, A) => Loquat.Circle.Typing.has_ty G t A) := tt.

Definition c4 :
  @Decider nat (fun _ => True) (fun n => Loquat.Universes.Typing.wf n) := tt.
