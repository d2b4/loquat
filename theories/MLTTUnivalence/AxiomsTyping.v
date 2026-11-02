(** The axioms of D4 are well formed: contractibility, propositions,
    fibres and equivalences are types whenever their parts are,
    univalence and resizing are types in every well-formed context, and
    the context that assumes them is well formed. The proofs use only
    the generic typing interface of D3, so they hold at every instance.

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    2013), sections 3.5 and 4.4, for the statements of
    MLTTUnivalence.Axioms.

    System: MLTTUnivalence. Layer: specification.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericTyping,
    MLTTUniverses.GenericTypingProperties, MLTTUniverses.GenericTypingBundle,
    MLTTUniverses.GenericTypingRenToWk, MLTTUniverses.GenericConsequences,
    MLTTUniverses.GenericDerived, MLTTUnivalence.Axioms, Stdlib.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericTyping GenericTypingProperties
  GenericTypingBundle GenericTypingRenToWk GenericConsequences GenericDerived.
From Loquat.MLTTUnivalence Require Import Axioms.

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

  Lemma ty_wk1 {Γ A t B} : [Γ |- A] -> [Γ |- t : B] -> [Γ ,, A |- t⟨↑⟩ : B⟨↑⟩].
  Proof.
    intros; renToWk; eapply ty_wk; gen_typing.
  Qed.

  Lemma ty_var1 {Γ A B} : [Γ |- A] -> [Γ ,, A |- B] ->
    [Γ ,, A ,, B |- tRel 1 : A⟨↑⟩⟨↑⟩].
  Proof.
    intros HA HB; refine (ty_var _ (in_there _ _ _ _ (in_here _ _))).
    apply wfc_cons; [eapply wfc_wft; exact HB | exact HB].
  Qed.

  Lemma wft_isContr {Γ X} : [Γ |- X] -> [Γ |- isContr X].
  Proof.
    intros HX; unfold isContr.
    assert [Γ ,, X |- X⟨↑⟩] by now apply wft_wk1.
    assert [Γ ,, X ,, X⟨↑⟩ |- X⟨↑⟩⟨↑⟩] by now apply wft_wk1.
    apply wft_sig; tea; apply wft_prod; tea; apply wft_Id; tea.
    - now apply ty_var1.
    - now apply ty_var0.
  Qed.

  Lemma wft_isProp {Γ X} : [Γ |- X] -> [Γ |- isProp X].
  Proof.
    intros HX; unfold isProp.
    assert [Γ ,, X |- X⟨↑⟩] by now apply wft_wk1.
    assert [Γ ,, X ,, X⟨↑⟩ |- X⟨↑⟩⟨↑⟩] by now apply wft_wk1.
    apply wft_prod; tea; apply wft_prod; tea; apply wft_Id; tea.
    - now apply ty_var1.
    - now apply ty_var0.
  Qed.

  Lemma wft_fiber {Γ X Y f y} : [Γ |- X] -> [Γ |- Y] ->
    [Γ |- f : arr X Y] -> [Γ |- y : Y] -> [Γ |- fiber X Y f y].
  Proof.
    intros HX HY Hf Hy; unfold fiber.
    assert [Γ ,, X |- X⟨↑⟩] by now apply wft_wk1.
    assert [Γ ,, X |- Y⟨↑⟩] by now apply wft_wk1.
    apply wft_sig; tea; apply wft_Id; tea.
    - eapply (ty_simple_app (A := X⟨↑⟩)); tea.
      + rewrite <- arr_ren1; now apply ty_wk1.
      + now apply ty_var0.
    - now apply ty_wk1.
  Qed.

  Lemma wft_isEquiv {Γ X Y f} : [Γ |- X] -> [Γ |- Y] ->
    [Γ |- f : arr X Y] -> [Γ |- isEquiv X Y f].
  Proof.
    intros HX HY Hf; unfold isEquiv.
    apply wft_prod; tea; apply wft_isContr, wft_fiber.
    - now apply wft_wk1.
    - now apply wft_wk1.
    - rewrite <- arr_ren1; now apply ty_wk1.
    - now apply ty_var0.
  Qed.

  Lemma wft_Equiv {Γ X Y} : [Γ |- X] -> [Γ |- Y] -> [Γ |- Equiv X Y].
  Proof.
    intros HX HY; unfold Equiv.
    assert [Γ |- arr X Y] by now apply wft_simple_arr.
    apply wft_sig; tea; apply wft_isEquiv.
    - now apply wft_wk1.
    - now apply wft_wk1.
    - rewrite <- arr_ren1; now apply ty_var0.
  Qed.

  Lemma wft_UA {Γ} l : [|- Γ] -> [Γ |- UA l].
  Proof.
    intros HΓ; unfold UA.
    assert [Γ |- U l] by now apply wft_U.
    assert [|- Γ ,, U l] by now apply wfc_cons.
    assert [Γ ,, U l |- U l] by now apply wft_U.
    assert [|- Γ ,, U l ,, U l] by now apply wfc_cons.
    apply wft_prod; tea; apply wft_isContr, wft_sig; tea.
    apply wft_Equiv; eapply wft_el.
    - now apply (ty_var1 (A := U l) (B := U l)).
    - now refine (ty_var0 (A := U l) _).
  Qed.

  Lemma wft_Resize {Γ} l : [|- Γ] -> [Γ |- Resize l].
  Proof.
    intros HΓ; unfold Resize.
    assert [Γ |- U (S l)] by now apply wft_U.
    assert [Γ ,, U (S l) |- tEl (tRel 0)]
      by (eapply wft_el; now refine (ty_var0 (A := U (S l)) _)).
    assert [Γ ,, U (S l) |- U l] by (apply wft_U; gen_typing).
    assert [Γ ,, U (S l) ,, U l |- tEl (tRel 1)]
      by (eapply wft_el; now apply (ty_var1 (A := U (S l)) (B := U l))).
    assert [Γ ,, U (S l) ,, U l |- tEl (tRel 0)]
      by (eapply wft_el; now refine (ty_var0 (A := U l) _)).
    apply wft_prod; tea; apply wft_simple_arr.
    - now apply wft_isProp.
    - apply wft_sig; tea; now apply wft_Equiv.
  Qed.

  Lemma wfc_axioms n : [|- axioms n].
  Proof.
    induction n as [|n IH]; cbn.
    all: match goal with |- [|- ?Γ ,, _ ,, _] =>
      assert [|- Γ] as HΓ by (tea + apply wfc_nil) end.
    all: apply wfc_cons; [apply wfc_cons; [tea | now apply wft_UA] |].
    all: apply wft_Resize, wfc_cons; [tea | now apply wft_UA].
  Qed.

End AxiomsTyping.
