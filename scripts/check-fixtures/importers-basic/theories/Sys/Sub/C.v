(** Imports B by a partial name, over two lines; the comment's
    From Loquat.Other Require Import D. is no import (* nested *). *)
From Loquat Require
  Sys.B.
Definition s := "(* From Loquat.Other Require D. *)".
