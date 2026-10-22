(** Fixture certificates. *)

Definition stlc_dec :
  Decider (fun _ => True) (fun '(G, t, A) => Loquat.STLC.Typing.has_type G t A) :=
  {| decide '(G, t, A) := Loquat.STLC.Checker.check G t A |}.

Module D1.
Import Loquat.MLTT.Syntax.All Loquat.MLTT.DeclarativeTyping.

Definition deciders :
  TypeDeciders (fun G => [|-[de] G]) (fun G A => [G |-[de] A]).
Proof. exact tt. Defined.

End D1.
