(** The properties of the abstract typing interface of the systems built
    from LogRel-Coq that mention the terms only through contexts and the
    judgment classes of LibLogRel.JudgmentNotations: those of
    well-formed contexts. Each system's GenericTypingProperties.v
    re-exports them, and its GenericTypingProperties class bundles them
    with the properties that mention its term constructors.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: WfContextProperties and
    its hints. Moved here from the copies of GenericTypingProperties.v
    and GenericTypingBundle.v in MLTT, MLTTSigmaId, MLTTSigmaId_WeakJ,
    MLTTUniverses and MLTTTarget.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Tactics, LibLogRel.JudgmentNotations.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Tactics JudgmentNotations.

(** Contexts as the systems write them. *)
Local Notation "'ε'" := (@nil _).
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

(** ** Properties of the abstract interface *)

Section GenericTyping.

  Context {term : Set} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Class WfContextProperties :=
  {
    wfc_nil : [|- ε ] ;
    wfc_cons {Γ} {A} : [|- Γ] -> [Γ |- A] -> [|- Γ,,A];
    wfc_wft {Γ A} : [Γ |- A] -> [|- Γ];
    wfc_ty {Γ A t} : [Γ |- t : A] -> [|- Γ];
    wfc_convty {Γ A B} : [Γ |- A ≅ B] -> [|- Γ];
    wfc_convtm {Γ A t u} : [Γ |- t ≅ u : A] -> [|- Γ];
    wfc_redty {Γ A B} : [Γ |- A ⤳* B] -> [|- Γ];
    wfc_redtm {Γ A t u} : [Γ |- t ⤳* u : A] -> [|- Γ];
  }.

End GenericTyping.

(** Hints for gen_typing *)
(* Priority 0 *)
#[export] Hint Resolve wfc_wft wfc_ty wfc_convty wfc_convtm wfc_redty wfc_redtm : gen_typing.
(* Priority 2 *)
#[export] Hint Resolve wfc_nil wfc_cons | 2 : gen_typing.
