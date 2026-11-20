(** A fixture file.

    Source: Written here.

    System: LibCubical. Layer: specification.

    License: MIT. *)

Module Type Base.
  Parameter Inline tm : Type.
End Base.

Module Make (Import R : Base).
  Definition shared (x : tm) := x.
End Make.

Module Make2 (Import R : Base).
  Include Make R.
  Definition other (x : tm) := x.
End Make2.
