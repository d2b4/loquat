(** The shape of D5's logical relation: a reducibility relation in
    [Prop] between two types, with the reducible equality of their
    terms as an argument, and equivalence of term relations, up to
    which every case of the relation holds.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Prelude.v at commit 9ca549d, its
    RedRel, here valued in Prop; and McTT (Jang, Gaulin, Hu and
    Pientka, McTT: A Verified Kernel for a Proof Assistant, ICFP 2025),
    file theories/Core/Semantic/PER/Definitions.v at commit 2643df3,
    whose per_univ_elem is a Prop-valued relation with its
    term relation as an argument, taken up to equivalence.
    The file is D3's MLTTUniverses.LogicalRelation.Definition.Prelude,
    unchanged but for its imports, which give D5's terms and
    judgments.
    The definitions are generic over the terms and come from
    LibLogRel.LogRelPreludeProp, which this file re-exports; the
    reducibility relation is named here for this system's terms.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.LibLogRel Require Export LogRelPreludeProp.

Notation RedRel := (LogRelPreludeProp.RedRel term).
