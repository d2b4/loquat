(** The properties of type formation and type conversion at Π, Σ and
    identity types that the logical relation asks of a typing instance,
    for the systems built from LogRel-Coq that have Σ and identity
    types, generic over the terms. Each system's
    GenericTypingProperties.v re-exports them and names the classes for
    its terms, and the bundle of its GenericTypingBundle.v pairs them
    with the base classes.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the fields wft_prod,
    wft_sig and wft_Id of the class WfTypeProperties, and convty_prod,
    convty_sig and convty_Id of the class ConvTypeProperties. Moved
    here from the copies of GenericTypingProperties.v in MLTTSigmaId
    and MLTTSigmaId_WeakJ, with the terms made a parameter and Π, Σ and
    the identity type found by instance resolution
    (LibLogRel.TermFormers).

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.TermFormers, LibLogRel.JudgmentNotations.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section SigIdTypeProperties.

  Context {term : Set}
    `{Prod : HasProd term} `{Sig : HasSig term} `{Id : HasId term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Class WfTypeProperties :=
  {
    wft_prod {Γ} {A B} :
      [ Γ |- A ] ->
      [Γ ,, A |- B ] ->
      [ Γ |- Prod A B ] ;
    wft_sig {Γ} {A B} :
      [ Γ |- A ] ->
      [Γ ,, A |- B ] ->
      [ Γ |- Sig A B ] ;
    wft_Id {Γ} {A x y} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ |- y : A] ->
      [Γ |- Id A x y] ;
  }.

  Class ConvTypeProperties :=
  {
    convty_prod {Γ A A' B B'} :
      [Γ |- A] ->
      [Γ |- A ≅ A'] -> [Γ,, A |- B ≅ B'] ->
      [Γ |- Prod A B ≅ Prod A' B'] ;
    convty_sig {Γ A A' B B'} :
      [Γ |- A] ->
      [Γ |- A ≅ A'] -> [Γ,, A |- B ≅ B'] ->
      [Γ |- Sig A B ≅ Sig A' B'] ;
    convty_Id {Γ A A' x x' y y'} :
      (* [Γ |- A] -> ?  *)
      [Γ |- A ≅ A'] ->
      [Γ |- x ≅ x' : A] ->
      [Γ |- y ≅ y' : A] ->
      [Γ |- Id A x y ≅ Id A' x' y' ] ;
  }.

End SigIdTypeProperties.
