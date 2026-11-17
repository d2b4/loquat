(** Fixture certificates of the Norm column. *)

Definition stlc_normalizing :
  Normalizing (fun (_ : unit) t A => Loquat.STLC.Typing.has_type nil t A)
    (fun _ t v _ => Loquat.STLC.Typing.steps t v)
    (fun _ _ v => Loquat.STLC.Typing.value v).
Proof. exact tt. Qed.
