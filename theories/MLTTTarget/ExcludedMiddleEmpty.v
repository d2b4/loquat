(** The code of the empty type is equivalent to a type with a
    refutation, in D5 (part (m2) of docs/plans/d5-lem.md): for a type
    [X] with a refutation [r : X → Empty], [empty_equiv l X r] is an
    element of [Equiv (El (cEmpty l)) X] ([ty_empty_equiv]), in every
    well-formed context: the map out of the decoding of the empty code
    by the eliminator ([empty_fun]), and each fibre's contractibility
    at an element of [X] by the eliminator at the refutation of that
    element ([empty_isEquiv]).

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    first edition), whose equivalences and contractible fibres
    LibLogRel.UnivalenceAxioms states and ExcludedMiddle.v cites.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping GenericTypingProperties GenericTypingBundle Axioms.
From Loquat.LibLogRel Require SigIdGenericDerived UnivalenceAxioms UnivalenceAxiomsTyping.
From Loquat.LibLogRel.Syntax Require PiLaws.

(** ** The terms *)

(** The map out of the empty code, [λ (x : El (cEmpty l)), emptyElim X x]. *)
Definition empty_fun (l : nat) (X : term) : term :=
  tLambda (tEl (cEmpty l)) (tEmptyElim X⟨↑⟩⟨↑⟩ (tRel 0)).

(** Each fibre over [y : X] is contractible: [y] is refuted. *)
Definition empty_isEquiv (l : nat) (X r : term) : term :=
  tLambda X (tEmptyElim (isContr (fiber (tEl (cEmpty l))⟨↑⟩ X⟨↑⟩ (empty_fun l X)⟨↑⟩ (tRel 0)))⟨↑⟩
    (tApp r⟨↑⟩ (tRel 0))).

(** The equivalence, the map with the proof that it is one. *)
Definition empty_equiv (l : nat) (X r : term) : term :=
  tPair (tProd (tEl (cEmpty l)) X⟨↑⟩) (isEquiv (tEl (cEmpty l))⟨↑⟩ X⟨↑⟩ (tRel 0))
    (empty_fun l X) (empty_isEquiv l X r).

(** ** Typing *)

Section EmptyEquivTyping.
  Context `{ta : tag}
  `{!WfContext ta} `{!WfType ta} `{!Typing ta}
  `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
  `{!RedType ta} `{!RedTerm ta}
  `{!WfContextProperties} `{!WfTypeBaseProperties ta} `{!WfTypeProperties ta}
  `{!WfTypeLevelProperties ta}
  `{!TypingBaseProperties ta} `{!TypingProperties ta}
  `{!TypingLevelProperties ta} `{!ConvTypeBaseProperties ta}
  `{!ConvTypeProperties ta} `{!ConvTypeLevelProperties ta}
  `{!ConvTermBaseProperties ta} `{!ConvTermProperties ta}
  `{!ConvTermLevelProperties ta}
  `{!ConvNeuBaseProperties ta} `{!ConvNeuProperties ta} `{!ConvNeuLevelProperties ta}
  `{!RedTypeProperties ta} `{!RedTypeElProperties ta}
  `{!RedTermBaseProperties ta} `{!RedTermProperties ta} `{!RedTermLevelProperties ta}.

  (** The decoding of the empty code, a type converting to [Empty]. *)
  Lemma wft_El_empty {Γ} l : [|- Γ] -> [Γ |- tEl (cEmpty l)].
  Proof. intros HΓ; apply (wft_el (l := l)), ty_cEmpty, HΓ. Qed.

  Lemma conv_El_empty {Γ} l : [|- Γ] -> [Γ |- tEl (cEmpty l) ≅ tEmpty].
  Proof.
    intros HΓ; eapply convty_exp; [now apply redty_elEmpty | now apply redty_refl, wft_empty |].
    now apply convty_empty.
  Qed.

  Lemma ty_empty_fun {Γ} l X : [Γ |- X] -> [Γ |- empty_fun l X : tProd (tEl (cEmpty l)) X⟨↑⟩].
  Proof.
    intros HX; pose proof (wfc_wft HX) as HΓ; pose proof (wft_El_empty l HΓ) as HE.
    assert [|- Γ ,, tEl (cEmpty l)] as HΓ' by now apply wfc_cons.
    assert [Γ ,, tEl (cEmpty l) |- tRel 0 : tEmpty] as Hv.
    { eapply ty_conv; [now apply SigIdGenericDerived.ty_var0 | exact (conv_El_empty l HΓ')]. }
    assert [Γ ,, tEl (cEmpty l) ,, tEmpty |- X⟨↑⟩⟨↑⟩] as HX2.
    { apply SigIdGenericDerived.wft_wk1; [now apply wft_empty |].
      now apply SigIdGenericDerived.wft_wk1. }
    unfold empty_fun; apply ty_lam; [exact HE |].
    pose proof (ty_emptyElim HX2 Hv) as Hel.
    enough (E : X⟨↑⟩⟨↑⟩[(tRel 0)..] = X⟨↑⟩) by (rewrite E in Hel; exact Hel).
    asimpl; now rewrite rinstInst'_term.
  Qed.

  Lemma ty_empty_isEquiv {Γ} l X r : [Γ |- X] -> [Γ |- r : tProd X tEmpty] ->
    [Γ |- empty_isEquiv l X r : isEquiv (tEl (cEmpty l)) X (empty_fun l X)].
  Proof.
    intros HX Hr; pose proof (wfc_wft HX) as HΓ; pose proof (wft_El_empty l HΓ) as HE.
    assert [|- Γ ,, X] as HΓX by now apply wfc_cons.
    set (Q := isContr (fiber (tEl (cEmpty l))⟨↑⟩ X⟨↑⟩ (empty_fun l X)⟨↑⟩ (tRel 0))).
    assert [Γ ,, X |- Q] as HQ.
    { apply UnivalenceAxiomsTyping.wft_isContr, UnivalenceAxiomsTyping.wft_fiber.
      - now apply SigIdGenericDerived.wft_wk1.
      - now apply SigIdGenericDerived.wft_wk1.
      - pose proof (SigIdGenericDerived.ty_wk1 HX (ty_empty_fun l X HX)) as Hf.
        rewrite PiLaws.arr_ren in Hf; exact Hf.
      - now apply SigIdGenericDerived.ty_var0. }
    assert [Γ ,, X ,, tEmpty |- Q⟨↑⟩] as HQ1.
    { apply SigIdGenericDerived.wft_wk1; [now apply wft_empty | exact HQ]. }
    assert [Γ ,, X |- tApp r⟨↑⟩ (tRel 0) : tEmpty] as Ha.
    { pose proof (SigIdGenericDerived.ty_wk1 HX Hr) as Hr1.
      pose proof (ty_app Hr1 (SigIdGenericDerived.ty_var0 HX)) as Hap; exact Hap. }
    unfold isEquiv, empty_isEquiv; apply ty_lam; [exact HX |].
    pose proof (ty_emptyElim HQ1 Ha) as Hel.
    enough (E : Q⟨↑⟩[(tApp r⟨↑⟩ (tRel 0))..] = Q) by (rewrite E in Hel; exact Hel).
    asimpl; reflexivity.
  Qed.

  (** The equivalence, in every well-formed context. *)
  Theorem ty_empty_equiv {Γ} l X r : [Γ |- X] -> [Γ |- r : tProd X tEmpty] ->
    [Γ |- empty_equiv l X r : Equiv (tEl (cEmpty l)) X].
  Proof.
    intros HX Hr; pose proof (wfc_wft HX) as HΓ; pose proof (wft_El_empty l HΓ) as HE.
    pose proof (ty_empty_fun l X HX) as Hf.
    assert [Γ |- tProd (tEl (cEmpty l)) X⟨↑⟩] as HP.
    { apply wft_prod; [exact HE | now apply SigIdGenericDerived.wft_wk1]. }
    unfold Equiv, empty_equiv; apply ty_pair; [exact HP | | exact Hf |].
    - apply UnivalenceAxiomsTyping.wft_isEquiv.
      + now apply SigIdGenericDerived.wft_wk1.
      + now apply SigIdGenericDerived.wft_wk1.
      + pose proof (SigIdGenericDerived.ty_var0 HP) as Hv; rewrite PiLaws.arr_ren in Hv; exact Hv.
    - pose proof (ty_empty_isEquiv l X r HX Hr) as Hi.
      enough (E : (isEquiv (tEl (cEmpty l))⟨↑⟩ X⟨↑⟩ (tRel 0))[(empty_fun l X)..]
                  = isEquiv (tEl (cEmpty l)) X (empty_fun l X)) by (rewrite E; exact Hi).
      rewrite UnivalenceAxioms.isEquiv_subst; f_equal; now asimpl.
  Qed.
End EmptyEquivTyping.
