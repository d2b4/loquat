(** Kripke families of D3's logical relation, instantiated at the
    identity weakening and at the last variable: a type reducible in
    every weakening is reducible, and a family reducible at every pair
    of reducibly equal arguments is reducible in the extended context.
    They are generic over the terms and the relation and come from
    LibLogRel.LogRelInstKripkeProp, abbreviated here at this system's
    relation, its symmetry, transitivity and escape, and the reflection
    of the last variable.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/InstKripke.v at commit 9ca549d, its
    instKripke and instKripkeFam.

    System: MLTTUniverses. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTUniverses.LogicalRelation Require Import Escape Symmetry Transitivity Neutral.
From Loquat.LibLogRel Require LogRelInstKripkeProp.

(** LibLogRel's Kripke families at this system's relation. *)
Notation instKripke := (LogRelInstKripkeProp.instKripke_prop LogRel).
Notation instKripkeFam_at := (LogRelInstKripkeProp.instKripkeFam_at_prop LogRel
  (fun _ _ _ _ _ h => LogRel_sym h) (fun _ _ _ _ _ _ _ _ h h' => LogRel_trans h h')
  (fun _ _ _ _ h c t => RedTmEq_var0 h c t)).
Notation instKripkeFam := (LogRelInstKripkeProp.instKripkeFam_prop LogRel
  (fun _ _ _ _ _ h => LogRel_sym h) (fun _ _ _ _ _ _ _ _ h h' => LogRel_trans h h')
  (fun _ _ _ _ _ h => escape h) (fun _ _ _ _ h c t => RedTmEq_var0 h c t)).
