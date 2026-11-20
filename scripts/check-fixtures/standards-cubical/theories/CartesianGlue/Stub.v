(** A fixture file.

    Source: Written here.

    System: CartesianGlue. Layer: specification.

    License: MIT. *)

From Loquat.LibCubical Require Functor.

Module Row.
  Definition tm := nat.
End Row.

Include Loquat.LibCubical.Functor.Make2
  Row.

Module Type Interface.
  Include Loquat.LibCubical.Functor.Make Row.
End Interface.

Module Inner.
  Include Missing.Make Row.
End Inner.
