(** The axioms of D4 and D5 are well formed, generic over the terms:
    contractibility, propositions, fibres and equivalences are types
    when their arguments are, univalence and resizing are closed types
    at every level, and the context of the axioms is well formed. The
    proofs use only the generic typing interface of the systems with Σ
    and identity types and two rules of the universe at each level, its
    formation and the decoding of its codes, taken as hypotheses, so
    they hold at every instance.

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    2013), sections 3.5 and 4.4, for the statements of
    LibLogRel.UnivalenceAxioms. Moved here from the copies of AxiomsTyping.v in MLTTUnivalence and
    MLTTTarget, with the terms made a parameter, the term formers found
    by instance resolution (LibLogRel.TermFormers), the rules of the
    universes as section hypotheses, and the simple arrow Prod A B⟨↑⟩
    written out.

    System: LibLogRel. Layer: specification.
    Dependencies: LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.JudgmentNotations, LibLogRel.GenericProperties,
    LibLogRel.AutoSubst, LibLogRel.Syntax, the property classes of
    LibLogRel.TypingBaseProperties, LibLogRel.ConvTypeBaseProperties,
    LibLogRel.SigIdTypeProperties, LibLogRel.SigIdTypingProperties and
    LibLogRel.SigIdConvNeuProperties, LibLogRel.SigIdGenericDerived and
    LibLogRel.UnivalenceAxioms.

    License: MIT. *)

From Loquat.LibLogRel Require Import Tactics TermFormers JudgmentNotations
  GenericProperties TypingBaseProperties ConvTypeBaseProperties
  SigIdTypeProperties SigIdTypingProperties SigIdConvNeuProperties
  SigIdGenericDerived UnivalenceAxioms.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  ContextAccess Lifts PiLaws FormerLaws SigIdLaws WellWeakeningLemmas.
Import UnscopedNotations.

Section UnivalenceAxiomsTyping.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {Laws : RenamingLaws term} {SLaws : SubstitutionLaws term}
    {elimSuccHypTy : term -> term}
    `{U : HasU term} `{Rel : HasRel term} `{Prod : HasProd term}
    `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
    `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{IdElim : HasIdElim term}
    `{Sort : HasSort term} `{El : HasEl term} `{Lift : HasLift term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    {FLaws : FormerLaws (Sort := Sort)}
    {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
      (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}
    {LLaws : LiftLaws (Lift := Lift) (El := El)}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!WfTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!WfTypeProperties (term := term) (ta := ta)}
    `{!ConvTypeProperties (term := term) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvNeuProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}.

  (** The formation of the universe at each level and the decoding of
      its codes. *)
  Context (wft_sort : forall Γ l, [|- Γ] -> [Γ |- Sort l])
    (wft_El : forall Γ l a, [Γ |- a : Sort l] -> [Γ |- El a]).

  (** A simple arrow renamed is the arrow of the renamed types, by the
      section's instance. *)
  Let arr_ren := arr_ren (PLaws := PLaws).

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
    [Γ |- f : Prod X Y⟨↑⟩] -> [Γ |- y : Y] -> [Γ |- fiber X Y f y].
  Proof.
    intros HX HY Hf Hy; unfold fiber.
    assert [Γ ,, X |- X⟨↑⟩] by now apply wft_wk1.
    assert [Γ ,, X |- Y⟨↑⟩] by now apply wft_wk1.
    apply wft_sig; tea; apply wft_Id; tea.
    - eapply (ty_simple_app (A := X⟨↑⟩)); tea.
      + rewrite <- arr_ren; now apply ty_wk1.
      + now apply ty_var0.
    - now apply ty_wk1.
  Qed.

  Lemma wft_isEquiv {Γ X Y f} : [Γ |- X] -> [Γ |- Y] ->
    [Γ |- f : Prod X Y⟨↑⟩] -> [Γ |- isEquiv X Y f].
  Proof.
    intros HX HY Hf; unfold isEquiv.
    apply wft_prod; tea; apply wft_isContr, wft_fiber.
    - now apply wft_wk1.
    - now apply wft_wk1.
    - rewrite <- arr_ren; now apply ty_wk1.
    - now apply ty_var0.
  Qed.

  Lemma wft_Equiv {Γ X Y} : [Γ |- X] -> [Γ |- Y] -> [Γ |- Equiv X Y].
  Proof.
    intros HX HY; unfold Equiv.
    assert [Γ |- Prod X Y⟨↑⟩] by now apply wft_simple_arr.
    apply wft_sig; tea; apply wft_isEquiv.
    - now apply wft_wk1.
    - now apply wft_wk1.
    - rewrite <- arr_ren; now apply ty_var0.
  Qed.

  (** The last two variables of a context ending in universes. *)
  Let ty_sort_var0 {Γ l} : [Γ |- Sort l] -> [Γ ,, Sort l |- Rel 0 : Sort l].
  Proof.
    intros H; pose proof (ty_var0 H) as Hv.
    now rewrite (@Sort_ren _ _ _ _ FLaws) in Hv.
  Qed.

  Let ty_sort_var1 {Γ l l'} : [Γ |- Sort l] -> [Γ ,, Sort l |- Sort l'] ->
    [Γ ,, Sort l ,, Sort l' |- Rel 1 : Sort l].
  Proof.
    intros H H'; pose proof (ty_var1 H H') as Hv.
    now rewrite !(@Sort_ren _ _ _ _ FLaws) in Hv.
  Qed.

  Lemma wft_UA {Γ} l : [|- Γ] -> [Γ |- UA l].
  Proof.
    intros HΓ; unfold UA.
    assert [Γ |- Sort l] by now apply wft_sort.
    assert [|- Γ ,, Sort l] by now apply wfc_cons.
    assert [Γ ,, Sort l |- Sort l] by now apply wft_sort.
    assert [|- Γ ,, Sort l ,, Sort l] by now apply wfc_cons.
    apply wft_prod; tea; apply wft_isContr, wft_sig; tea.
    apply wft_Equiv; apply (wft_El _ l).
    - now apply ty_sort_var1.
    - now apply ty_sort_var0.
  Qed.

  Lemma wft_Resize {Γ} l : [|- Γ] -> [Γ |- Resize l].
  Proof.
    intros HΓ; unfold Resize.
    assert [Γ |- Sort (S l)] by now apply wft_sort.
    assert [|- Γ ,, Sort (S l)] by now apply wfc_cons.
    assert [Γ ,, Sort (S l) |- El (Rel 0)]
      by (apply (wft_El _ (S l)); now apply ty_sort_var0).
    assert [Γ ,, Sort (S l) |- Sort l] by now apply wft_sort.
    assert [|- Γ ,, Sort (S l) ,, Sort l] by now apply wfc_cons.
    assert [Γ ,, Sort (S l) ,, Sort l |- El (Rel 1)]
      by (apply (wft_El _ (S l)); now apply ty_sort_var1).
    assert [Γ ,, Sort (S l) ,, Sort l |- El (Rel 0)]
      by (apply (wft_El _ l); now apply ty_sort_var0).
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

End UnivalenceAxiomsTyping.
