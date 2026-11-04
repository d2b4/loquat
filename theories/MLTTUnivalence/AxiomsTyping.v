(** The axioms of D4 are well formed: contractibility, propositions,
    fibres and equivalences are types whenever their parts are,
    univalence and resizing are types in every well-formed context, and
    the context that assumes them is well formed. The proofs use only
    the generic typing interface of D3, so they hold at every instance.

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    2013), sections 3.5 and 4.4, for the statements of
    MLTTUnivalence.Axioms. The proofs are LibLogRel.UnivalenceAxiomsTyping's,
    given this system's formation of universes and decoding of codes.

    System: MLTTUnivalence. Layer: specification.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericTyping,
    MLTTUniverses.GenericTypingProperties, MLTTUniverses.GenericTypingBundle,
    MLTTUniverses.GenericConsequences, LibLogRel.SigIdGenericDerived,
    MLTTUnivalence.Axioms,
    LibLogRel.UnivalenceAxiomsTyping.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericTyping GenericTypingProperties
  GenericTypingBundle GenericConsequences.
From Loquat.LibLogRel Require Import SigIdGenericDerived.
From Loquat.MLTTUnivalence Require Import Axioms.
From Loquat.LibLogRel Require UnivalenceAxiomsTyping.

Section AxiomsTyping.
  Context `{ta : tag}
  `{!WfContext ta} `{!WfType ta} `{!Typing ta}
  `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
  `{!RedType ta} `{!RedTerm ta}
  `{!WfContextProperties} `{!WfTypeBaseProperties ta} `{!WfTypeProperties ta}
  `{!WfTypeLevelProperties}
  `{!TypingBaseProperties ta} `{!TypingProperties ta}
  `{!TypingLevelProperties} `{!ConvTypeBaseProperties ta}
  `{!ConvTypeProperties ta} `{!ConvTypeLevelProperties}
  `{!ConvTermBaseProperties ta} `{!ConvTermProperties ta}
  `{!ConvTermLevelProperties}
  `{!ConvNeuBaseProperties ta} `{!ConvNeuProperties ta} `{!ConvNeuLevelProperties}
  `{!RedTypeProperties ta} `{!RedTypeElProperties}
  `{!RedTermBaseProperties ta} `{!RedTermProperties ta} `{!RedTermLevelProperties}.

  Lemma wft_isContr {Γ X} : [Γ |- X] -> [Γ |- isContr X].
  Proof. apply UnivalenceAxiomsTyping.wft_isContr. Qed.

  Lemma wft_isProp {Γ X} : [Γ |- X] -> [Γ |- isProp X].
  Proof. apply UnivalenceAxiomsTyping.wft_isProp. Qed.

  Lemma wft_fiber {Γ X Y f y} : [Γ |- X] -> [Γ |- Y] ->
    [Γ |- f : arr X Y] -> [Γ |- y : Y] -> [Γ |- fiber X Y f y].
  Proof. apply UnivalenceAxiomsTyping.wft_fiber. Qed.

  Lemma wft_isEquiv {Γ X Y f} : [Γ |- X] -> [Γ |- Y] ->
    [Γ |- f : arr X Y] -> [Γ |- isEquiv X Y f].
  Proof. apply UnivalenceAxiomsTyping.wft_isEquiv. Qed.

  Lemma wft_Equiv {Γ X Y} : [Γ |- X] -> [Γ |- Y] -> [Γ |- Equiv X Y].
  Proof. apply UnivalenceAxiomsTyping.wft_Equiv. Qed.

  Lemma wft_UA {Γ} l : [|- Γ] -> [Γ |- UA l].
  Proof.
    apply UnivalenceAxiomsTyping.wft_UA.
    - intros; now apply wft_U.
    - intros; now eapply wft_el.
  Qed.

  Lemma wft_Resize {Γ} l : [|- Γ] -> [Γ |- Resize l].
  Proof.
    apply UnivalenceAxiomsTyping.wft_Resize.
    - intros; now apply wft_U.
    - intros; now eapply wft_el.
  Qed.

  Lemma wfc_axioms n : [|- axioms n].
  Proof.
    apply UnivalenceAxiomsTyping.wfc_axioms.
    - intros; now apply wft_U.
    - intros; now eapply wft_el.
  Qed.

End AxiomsTyping.
