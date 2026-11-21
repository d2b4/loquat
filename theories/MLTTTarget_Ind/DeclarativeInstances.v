(** Typed reduction and the two declarative notions of neutral
    conversion for D5-Ind, and the instances that bind the typing
    notations to the declarative judgments: D5's
    (MLTTTarget/DeclarativeInstances.v), with the neutral conversion of
    a family's eliminator, and the instances of Families/Rules.v's
    FamilyRules and Families/Congruence.v's FamilyCongruence at the
    judgments, the telescope judgments read as tele_ty and tele_conv.

    Source: Adapted from D5's DeclarativeInstances.v, itself adapted
    from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/DeclarativeTyping.v at commit 9ca549d. The eliminator's
    neutral conversion, after D5's of the natural numbers, and the
    instances of the two classes are written here.

    System: MLTTTarget_Ind. Layer: specification.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import List.
From Loquat.MLTTTarget_Ind.AutoSubst Require Import FamilyInstances.
From Loquat.MLTTTarget_Ind.Syntax Require Import All.
From Loquat.MLTTTarget_Ind Require Import DeclarativeTyping.
From Loquat.MLTTTarget.Families Require Import Schema Rules Congruence.
From Loquat.LibLogRel Require Import GenericJudgments.

Set Primitive Projections.

Section Definitions.
  Context {Σ : Signature}.

  (* As in MLTTTarget_Ind.DeclarativeTyping, the typing notations are bound here
  to the declarative judgments, before the instances below exist. *)
  Close Scope typing_scope.

  Notation "[   |- Γ ]" := (WfContextDecl Γ).
  Notation "[ Γ |- T ]" := (WfTypeDecl Γ T).
  Notation "[ Γ |- t : T ]" := (TypingDecl Γ T t).
  Notation "[ Γ |- A ≅ B ]" := (ConvTypeDecl Γ A B).
  Notation "[ Γ |- t ≅ t' : T ]" := (ConvTermDecl Γ T t t').


(** ** Declarative neutral conversion *)

(** We have two notions of "convertible neutrals". The first is relatively weak, and says only that
  the two terms are neutral and are convertible (wrt. standard conversion). The good side is that
  it can be shown to satisfy the interface of generic typing already. The bad side is that it does not
  give us strong enough inversion principles. *)

  Record WeakDeclNeutralConversion (Γ : context) (A : term) (t u : term) := {
    convnedecl_whne_l : whne t;
    convnedecl_whne_r : whne u;
    convnedecl_conv : [ Γ |- t ≅ u : A ];
  }.

(** The second, much stronger notion compares neutrals only "structurally".
  In particular, it does *not* embed transitivity.
  The price is that at this stage we cannot show that it is transitive, yet – we need injectivity of
  type constructors for that. So we defer that until that later point. *)

  Inductive DeclNeutralConversion (Γ : context) : term -> term -> term -> Type :=

  | neuConvRel T n : [|- Γ] -> in_ctx Γ n T -> [Γ |- tRel n ~ tRel n : T]

  | neuConvApp A B n n' a a' :
      [Γ |- n ~ n' : tProd A B] ->
      [Γ |- a ≅ a' : A] ->
      [Γ |- tApp n a ~ tApp n' a' : B[a..]]

  | neuConvNat {P P' hz hz' hs hs' n n'} :
      [Γ |- n ~ n' : tNat] ->
      [Γ ,, tNat |- P ≅ P'] ->
      [Γ |- hz ≅ hz' : P[tZero..]] ->
      [Γ |- hs ≅ hs' : elimSuccHypTy P] ->
      [Γ |- tNatElim P hz hs n ~ tNatElim P' hz' hs' n' : P[n..]]

  | neuConvEmpty {P P' e e'} :
      [Γ ,, tEmpty |- P ≅ P'] ->
      [Γ |- e ~ e' : tEmpty] ->
      [Γ |- tEmptyElim P e ~ tEmptyElim P' e' : P[e..]]

  | neuConvFst {A B p p'} :
      [Γ |- p ~ p' : tSig A B] ->
      [Γ |- tFst p ~ tFst p' : A]

  | neuConvSnd {A B p p'} :
      [Γ |- p ~ p' : tSig A B] ->
      [Γ |- tSnd p ~ tSnd p' : B[(tFst p)..]]

  | neuConvId {A A' x x' P P' hr hr' y y' e e'} :
      [Γ |- A ≅ A'] ->
      [Γ |- x ≅ x' : A] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
      [Γ |- hr ≅ hr' : P[tRefl A x .: x..]] ->
      [Γ |- y ≅ y' : A] ->
      [Γ |- e ~ e' : tId A x y] ->
      [Γ |- tIdElim A x P hr y e ~ tIdElim A' x' P' hr' y' e' : P[e .: y..]]

  | neuConvBool {P P' ht ht' hf hf' b b'} :
      [Γ |- b ~ b' : tBool] ->
      [Γ ,, tBool |- P ≅ P'] ->
      [Γ |- ht ≅ ht' : P[tTrue..]] ->
      [Γ |- hf ≅ hf' : P[tFalse..]] ->
      [Γ |- tBoolElim P ht hf b ~ tBoolElim P' ht' hf' b' : P[b..]]

  | neuConvSum {A A' B B' P P' hl hl' hr hr' s s'} :
      [Γ |- A ≅ A'] ->
      [Γ |- B ≅ B'] ->
      [Γ ,, tSum A B |- P ≅ P'] ->
      [Γ ,, A |- hl ≅ hl' : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ ,, B |- hr ≅ hr' : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] ->
      [Γ |- s ~ s' : tSum A B] ->
      [Γ |- tSumElim A B P hl hr s ~ tSumElim A' B' P' hl' hr' s' : P[s..]]

  | neuConvLift {l n n'} :
      [Γ |- n ~ n' : U l] ->
      [Γ |- cLift n ~ cLift n' : U (S l)]

  | neuConvElim {d D l ps ps' P P' bs bs' ixs ixs' t t'} :
      nth_error Σ d = Some D ->
      TeleConvDecl Γ nil ps ps' (d_pars D) ->
      [Γ |- P ≅ P' : motive_ty d D ps l] ->
      length bs = length (d_ctors D) -> length bs' = length (d_ctors D) ->
      (forall k c, nth_error (d_ctors D) k = Some c ->
        [Γ |- nth k bs fam_dflt ≅ nth k bs' fam_dflt : branch_ty d D ps P k c]) ->
      TeleConvDecl Γ nil ixs ixs' (inst_tele ps (d_idx D)) ->
      [Γ |- t ~ t' : tInd d ps ixs] ->
      [Γ |- tElim d ps P bs ixs t ~ tElim d ps' P' bs' ixs' t' : motive_at P ixs t]

  | neuConvConv {A B n n'} :
      [Γ |- n ~ n' : A] ->
      [Γ |- A ≅ B] ->
      [Γ |- n ~ n' : B]

  where "[ Γ |- m ~ n : A ]" := (DeclNeutralConversion Γ A m n).

End Definitions.

(** An eliminator of a family with no parameters and no indices at a
    neutral scrutinee: the telescope premises are those of the empty
    telescope. *)
Example neu_conv_elim_closed {Σ : Signature} Γ d D l P P' bs bs' t t' :
  nth_error Σ d = Some D -> d_pars D = nil -> d_idx D = nil ->
  ConvTermDecl Γ (motive_ty d D nil l) P P' ->
  length bs = length (d_ctors D) -> length bs' = length (d_ctors D) ->
  (forall k c, nth_error (d_ctors D) k = Some c ->
    ConvTermDecl Γ (branch_ty d D nil P k c) (nth k bs fam_dflt) (nth k bs' fam_dflt)) ->
  DeclNeutralConversion Γ (tInd d nil nil) t t' ->
  DeclNeutralConversion Γ (motive_at P nil t)
    (tElim d nil P bs nil t) (tElim d nil P' bs' nil t').
Proof.
  intros hD hP hI HP Hl Hl' Hb Ht.
  eapply neuConvElim; [exact hD | rewrite hP; constructor | exact HP
    | exact Hl | exact Hl' | exact Hb | rewrite hI; constructor | exact Ht].
Qed.

(** ** Instances *)
(** Used for printing (see Notations) and as a support for the generic typing
properties used for the logical relation (see GenericTyping). *)
Module DeclarativeTypingData.

  Definition de : tag.
  Proof.
  constructor.
  Qed.

  #[export] Instance WfContext_Decl {Σ : Signature} : WfContext de := WfContextDecl.
  #[export] Instance WfType_Decl {Σ : Signature} : WfType de := WfTypeDecl.
  #[export] Instance Typing_Decl {Σ : Signature} : Typing de := TypingDecl.
  #[export] Instance ConvType_Decl {Σ : Signature} : ConvType de := ConvTypeDecl.
  #[export] Instance ConvTerm_Decl {Σ : Signature} : ConvTerm de := ConvTermDecl.

  (** Typed reduction: LibLogRel's record at the declarative judgments
      and untyped reduction, defined after them rather than mutually. *)
  Definition RedClosureDecl {Σ : Signature} := RedClosureClass (ta := de) RedClosureAlg.
  Definition TermRedClosure {Σ : Signature} Γ A t u := RedClosureDecl Γ (isterm A) t u.
  Definition TypeRedClosure {Σ : Signature} Γ A B := RedClosureDecl Γ istype A B.

  #[export] Instance RedType_Decl {Σ : Signature} : RedType de := TypeRedClosure.
  #[export] Instance RedTerm_Decl {Σ : Signature} : RedTerm de := TermRedClosure.
  #[export] Instance ConvNeuConv_Decl {Σ : Signature} : ConvNeuConv de := DeclNeutralConversion.

  Ltac fold_decl :=
    change WfContextDecl with (wf_context (ta := de)) in * ;
    change WfTypeDecl with (wf_type (ta := de)) in *;
    change TypingDecl with (typing (ta := de)) in * ;
    change ConvTypeDecl with (conv_type (ta := de)) in * ;
    change ConvTermDecl with (conv_term (ta := de)) in * ;
    change TypeRedClosure with (red_ty (ta := de)) in *;
    change TermRedClosure with (red_tm (ta := de)) in *;
    change DeclNeutralConversion with (conv_neu_ty (ta := de)) in *.

  Ltac refold_step ::= first
    [ progress change_well_wk | progress fold_wk_ren
    | progress change_autosubst | progress fold_autosubst
    | progress fold_decl ].

End DeclarativeTypingData.

Notation RedClosureDecl := DeclarativeTypingData.RedClosureDecl.
Notation "[ Γ |- t ⤳* u ∈ A ]" := (RedClosureDecl Γ A t u).

(** This weaker instance is necessary to break circularity: indeed, we can only derive
  that the above instance is an instance of generic typing once we have injectivity
  of type constructors, because we need said injectivity to show that neutral conversion
  is transitive. So we will first instantiate the logical relation once with this
  weaker instance, obtain injectivity of type constructors, then derive that the above
  instance is also an instance of generic typing, then instantiate the logical relation again.
*)
Module WeakDeclarativeTypingData.

  Import DeclarativeTypingData.
  #[export] Remove Hints DeclNeutralConversion : typeclass_instances.
  #[export] Instance ConvNeuConv_WeakDecl {Σ : Signature} : ConvNeuConv de := WeakDeclNeutralConversion.

End WeakDeclarativeTypingData.

(** ** The families' rules at the declarative judgments *)

Section FamilyInstances.
  Context {Σ : Signature}.
  Import DeclarativeTypingData.

  (** The telescope judgments are Families/Rules.v's [tele_ty] and
      Families/Congruence.v's [tele_conv] at the judgments. *)
  Lemma tele_typing_ty Γ pre ts D :
    TeleTypingDecl Γ pre ts D -> tele_ty (ta := de) Γ pre ts D.
  Proof. induction 1; cbn; [exact tt | split; assumption]. Qed.

  Lemma tele_ty_typing Γ pre ts D :
    tele_ty (ta := de) Γ pre ts D -> TeleTypingDecl Γ pre ts D.
  Proof.
    revert pre D; induction ts as [|t ts IH]; intros pre [|A D] H; cbn in H;
      try contradiction; [constructor|].
    destruct H as [Ht H]; constructor; [exact Ht | now apply IH].
  Qed.

  Lemma tele_conv_conv Γ pre ts us D :
    TeleConvDecl Γ pre ts us D -> tele_conv (ta := de) Γ pre ts us D.
  Proof. induction 1; cbn; [exact tt | split; assumption]. Qed.

  Lemma tele_conv_decl Γ pre ts us D :
    tele_conv (ta := de) Γ pre ts us D -> TeleConvDecl Γ pre ts us D.
  Proof.
    revert pre us D; induction ts as [|t ts IH]; intros pre [|u us] [|A D] H;
      cbn in H; try contradiction; [constructor|].
    destruct H as [Ht H]; constructor; [exact Ht | now apply IH].
  Qed.

  #[export] Instance FamilyRules_Decl : FamilyRules (ta := de) Σ.
  Proof.
    split; intros.
    - eapply wfTypeInd; eauto using tele_ty_typing.
    - eapply wfTermCon; eauto using tele_ty_typing.
    - eapply wfTermElim; eauto using tele_ty_typing.
    - eapply TermElimIota; eauto using tele_ty_typing.
  Qed.

  #[export] Instance FamilyCongruence_Decl : FamilyCongruence (ta := de) Σ.
  Proof.
    split; intros.
    - eapply TypeIndCong; eauto using tele_conv_decl.
    - eapply TermConCong; eauto using tele_conv_decl.
    - eapply TermElimCong; eauto using tele_conv_decl.
  Qed.

End FamilyInstances.
