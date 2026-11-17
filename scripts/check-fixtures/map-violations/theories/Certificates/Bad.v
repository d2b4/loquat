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

Definition c1b_cons :
  Decider (fun _ => True) (fun '(G, t, A) => Loquat.CartesianPaths.Typing.has_ty G t A) := tt.

Definition c1b_norm :
  Consistent (Loquat.CartesianPaths.Typing.has_ty nil) Loquat.CartesianPaths.Syntax.empty := tt.

Definition c1c_cons :
  Consistent (Loquat.CartesianPaths.Typing.has_ty nil) Loquat.CartesianPaths.Syntax.empty := tt.

Definition c2_cons :
  Canonical (Loquat.CartesianGlue.Typing.has_ty nil) (fun _ _ _ => True) tt (fun _ => True) := tt.
