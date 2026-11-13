(** A fixture file.

    Source: Written here.

    System: LibCubical. Layer: specification.

    License: MIT. *)

Module Type Iface.
  Parameter Inline tm : Type.
  Parameter Inline(10) ren : tm -> tm.
End Iface.
