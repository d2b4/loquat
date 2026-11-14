(** Reducibility of D5's dependent products: the data of a type former
    with a domain and a codomain, shared with dependent sums, and the
    reducible equality of functions, given the term relations of the
    domain and of each instance of the codomain.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Definition/Poly.v and Pi.v at commit
    9ca549d, their ParamRedTyPack, isLRFun, PiRedTm and PiRedTmEq, with
    the reducibility packs of the domain and codomain replaced by
    families of term relations, indexed by terms rather than by
    reducibility proofs. McTT (Jang, Gaulin, Hu and Pientka, McTT: A
    Verified Kernel for a Proof Assistant, ICFP 2025) also uses
    relations there: the out_rel of its per_univ_elem_core_pi, in
    theories/Core/Semantic/PER/Definitions.v at commit 2643df3, is
    indexed by two values and a proof, in Prop, that the domain's
    relation relates them; here the index is the two terms alone.
    The file is D3's MLTTUniverses.LogicalRelation.Definition.Pi,
    unchanged but for its imports, which give D5's terms and
    judgments.
    The definitions are generic over the terms and come from
    LibLogRel.LogRelPiProp, which this file re-exports; they are named
    here for this system's λ and application.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.LibLogRel Require Export LogRelPiProp.

Notation isLRFun := (LogRelPiProp.isLRFunProp (term := term) (Lam := tLambda)).
Notation PiRedTmEq := (LogRelPiProp.PiRedTmEq (term := term) (Lam := tLambda) (App := tApp)).
