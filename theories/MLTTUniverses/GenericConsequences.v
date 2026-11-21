(** First consequences of the generic typing interface of D3:
    well-typed reduction. Conversion up to equality of indices is
    generic over the terms and comes from LibLogRel.GenericProperties,
    and the lemmas on well-typed reduction from
    LibLogRel.SigIdGenericConsequences, which this file re-exports;
    redtywf_el, for decodings, from LibLogRel.LevelRedProperties, which
    GenericTypingBundle.v re-exports. The first lemmas on well-formed
    reduction of types (tyr_wf_l, redty_red, redtywf_red, redtywf_refl
    and redtywf_trans) come from LibLogRel.RedTypeProperties, and those
    on well-formed reduction of terms (tmr_wf_l, redtm_red,
    redtmwf_red, redtmwf_refl, redtmwf_trans, redtmwf_wk and
    redtmwf_conv) from LibLogRel.RedTermBaseProperties.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d; its lemmas moved to the
    LibLogRel files named above.

    System: MLTTUniverses. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Export GenericProperties SigIdGenericConsequences.
