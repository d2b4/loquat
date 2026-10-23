(** A fixture file: its header names three of its five imports.

    Source: Written here.

    System: STLC. Layer: specification.
    Dependencies: STLC.Sub.Deep, .Other, the files of LibSteps, and
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.STLC.Sub Require Import Deep
  Other.
From Loquat.LibSteps Require Steps.
From Equations Require Import Equations.
From Loquat.STLC Require Import Imports.
