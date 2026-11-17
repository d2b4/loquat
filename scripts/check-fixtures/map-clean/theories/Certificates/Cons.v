(** Fixture certificates. *)

Definition stlc_canonical :
  Canonical (Loquat.STLC.Typing.has_type nil)
    (fun t u _ => Loquat.STLC.Typing.steps t u) Loquat.STLC.Syntax.TBool
    (fun c => c = Loquat.STLC.Syntax.tru \/ c = Loquat.STLC.Syntax.fls).
Proof. exact tt. Qed.
