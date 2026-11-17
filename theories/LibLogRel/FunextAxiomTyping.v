(** Function extensionality of LibLogRel.FunextAxiom is well formed,
    generic over the terms: [Funext l] is a closed type at every level,
    the context [funext_axioms n] is well formed, and in every
    well-formed context extending it, function extensionality at each
    level up to its bound is a variable of its type. The proofs use the
    generic typing interface of the systems with Σ and identity types
    and two rules of the universe at each level, its formation and the
    decoding of its codes, taken as hypotheses, as
    LibLogRel.UnivalenceAxiomsTyping does.

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    first edition, the online build held here), §4.9, Definition 4.9.1
    (p. 146), for the statement of LibLogRel.FunextAxiom; the variable
    lemma is LibLogRel.UnivalenceAxiomsWeakening's for univalence.

    System: LibLogRel. Layer: specification.

    License: MIT. *)

From Loquat.LibLogRel Require Import Tactics TermFormers JudgmentNotations
  GenericProperties TypingBaseProperties ConvTypeBaseProperties
  SigIdTypeProperties SigIdTypingProperties SigIdConvNeuProperties
  SigIdGenericDerived UnivalenceAxioms UnivalenceAxiomsTyping
  UnivalenceAxiomsWeakening FunextAxiom.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  ContextAccess Lifts PiLaws FormerLaws SigIdLaws WellWeakeningLemmas.
Import UnscopedNotations.

Section FunextAxiomTyping.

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

  (** Pushes the renamings of the variables' types through the
      formers. *)
  Local Ltac push := repeat progress (
    rewrite ?(@Prod_ren _ _ _ _ _ _ _ PLaws),
      ?(@Rel_ren _ _ _ _ _ _ _ PLaws),
      ?(@Sort_ren _ _ _ _ FLaws),
      ?(@El_ren _ _ _ _ _ LLaws),
      ?(@Sort_subst _ _ _ _ FLaws); cbn).

  (** A variable whose type is the declared one, renamed. *)
  Let ty_rel {Γ n d A} : [|- Γ] -> in_ctx Γ n d -> d = A -> [Γ |- Rel n : A].
  Proof. intros HΓ Hin <-; now apply ty_var. Qed.

  (** Application of a family into the universe of level [l]. *)
  Let ty_app_sort {Γ A f a l} : [Γ |- f : Prod A (Sort l)] -> [Γ |- a : A] ->
    [Γ |- App f a : Sort l].
  Proof.
    intros Hf Ha; pose proof (ty_app Hf Ha) as H.
    now rewrite (@Sort_subst _ _ _ _ FLaws) in H.
  Qed.

  Lemma wft_Funext {Γ} l : [|- Γ] -> [Γ |- Funext l].
  Proof.
    intros HΓ; unfold Funext.
    assert [Γ |- Sort l] as HU by now apply wft_sort.
    set (Γ0 := Γ ,, Sort l).
    assert [|- Γ0] as H0 by now apply wfc_cons.
    assert [Γ0 |- El (Rel 0)] as HA0.
    { apply (wft_El _ l), (ty_rel H0 (in_here _ _)); now push. }
    assert [Γ0 |- Prod (El (Rel 0)) (Sort l)] as HP.
    { apply wft_prod; tea; apply wft_sort, wfc_cons; tea. }
    set (Γ1 := Γ0 ,, Prod (El (Rel 0)) (Sort l)).
    assert [|- Γ1] as H1 by now apply wfc_cons.
    assert [Γ1 |- El (Rel 1)] as HA1.
    { apply (wft_El _ l), (ty_rel H1 (in_there _ _ _ _ (in_here _ _))); now push. }
    assert [|- Γ1 ,, El (Rel 1)] as H1' by now apply wfc_cons.
    assert [Γ1 ,, El (Rel 1) |- isContr (El (App (Rel 1) (Rel 0)))] as HC.
    { apply wft_isContr, (wft_El _ l), (ty_app_sort (A := El (Rel 2))).
      - apply (ty_rel H1' (in_there _ _ _ _ (in_here _ _))); now push.
      - apply (ty_rel H1' (in_here _ _)); now push. }
    set (Γ2 := Γ1 ,, Prod (El (Rel 1)) (isContr (El (App (Rel 1) (Rel 0))))).
    assert [|- Γ2] as H2 by (apply wfc_cons; tea; now apply wft_prod).
    assert [Γ2 |- El (Rel 2)] as HA2.
    { apply (wft_El _ l), (ty_rel H2 (in_there _ _ _ _ (in_there _ _ _ _ (in_here _ _)))).
      now push. }
    assert [|- Γ2 ,, El (Rel 2)] as H2' by now apply wfc_cons.
    apply wft_prod; tea; apply wft_prod; tea; apply wft_prod.
    - now apply wft_prod.
    - apply wft_isContr, wft_prod; tea.
      apply (wft_El _ l), (ty_app_sort (A := El (Rel 3))).
      + apply (ty_rel H2' (in_there _ _ _ _ (in_there _ _ _ _ (in_here _ _)))); now push.
      + apply (ty_rel H2' (in_here _ _)); now push.
  Qed.

  Lemma wfc_funext_axioms n : [|- funext_axioms n].
  Proof.
    induction n as [|n IH]; cbn.
    - apply wfc_cons; [apply wfc_nil|]; apply wft_Funext, wfc_nil.
    - apply wfc_cons; tea; now apply wft_Funext.
  Qed.

  (** In every well-formed context extending [funext_axioms n],
      function extensionality at each level up to [n] is a variable of
      its type. *)
  Theorem ty_funext_axiom {Γ} (D : FunextContext Γ) l : l <= funext_level D -> [|- Γ] ->
    [Γ |- Rel (length (funext_local D) + funext_index (funext_level D) l) : Funext l].
  Proof.
    destruct D as [n Ξ ->]; cbn; intros Hl HΓ.
    apply ty_var; [exact HΓ|]; apply in_ctx_app_closed; [apply Funext_ren|].
    now apply in_funext_axioms.
  Qed.

End FunextAxiomTyping.
