(** The mutual induction principle of the declarative judgments of
    D5-Ind, the telescope judgments among them, and generation:
    inversion of a typing derivation up to conversion. D5's
    (MLTTTarget/DeclarativeInduction.v), with the generation data of a
    family's constructors and eliminator.

    Source: Adapted from D5's DeclarativeInduction.v, itself adapted
    from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/DeclarativeTyping.v at commit 9ca549d. The telescope
    judgments' place in the scheme and the generation data of the
    families' forms are written here.

    System: MLTTTarget_Ind. Layer: specification.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import List.
From Loquat.MLTTTarget_Ind.AutoSubst Require Import FamilyInstances.
From Loquat.MLTTTarget_Ind.Syntax Require Import All.
From Loquat.MLTTTarget_Ind Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.Families Require Import Schema.

Set Primitive Projections.

Import DeclarativeTypingData.

(** We use Scheme to generate mutual induction principle. Sadly, Scheme uses
the product of the standard library, which is not universe polymorphic, which
causes universe issues, typically in the fundamental lemma. So
we use some Ltac code to generate properly polymorphic versions of the inductive
principle. We also use Ltac to generate the conclusion of the mutual induction
proof, to alleviate the user from the need to write it down every time: they
only need write the predicates to be proven. *)
Section InductionPrinciples.

Scheme
    Minimality for WfContextDecl Sort Type with
    Minimality for WfTypeDecl   Sort Type with
    Minimality for TypingDecl    Sort Type with
    Minimality for ConvTypeDecl  Sort Type with
    Minimality for ConvTermDecl  Sort Type with
    Minimality for TeleTypingDecl Sort Type with
    Minimality for TeleConvDecl  Sort Type.

Combined Scheme _WfDeclInduction from
    WfContextDecl_rect_nodep,
    WfTypeDecl_rect_nodep,
    TypingDecl_rect_nodep,
    ConvTypeDecl_rect_nodep,
    ConvTermDecl_rect_nodep,
    TeleTypingDecl_rect_nodep,
    TeleConvDecl_rect_nodep.

Let _WfDeclInductionType :=
  ltac:(let ind := fresh "ind" in
      pose (ind := _WfDeclInduction);
      refold ;
      let ind_ty := type of ind in
      exact ind_ty).

Let WfDeclInductionType :=
  ltac: (let ind := eval cbv delta [_WfDeclInductionType] zeta
    in _WfDeclInductionType in
    let ind' := polymorphise ind in
  exact ind').

Lemma WfDeclInduction : WfDeclInductionType.
Proof.
  intros Σ PCon PTy PTm PTyEq PTmEq PTele PTeleConv **.
  pose proof (_WfDeclInduction Σ PCon PTy PTm PTyEq PTmEq PTele PTeleConv) as H.
  destruct H as [?[?[?[?[? []]]]]].
  all: try (assumption ; fail).
  repeat (split;[assumption|]); assumption.
Qed.

Definition WfDeclInductionConcl :=
  ltac:(
    let t := eval cbv delta [WfDeclInductionType] beta in WfDeclInductionType in
    let t' := remove_steps t in
    exact t').

End InductionPrinciples.

Arguments WfDeclInduction {Σ} PCon PTy PTm PTyEq PTmEq PTele PTeleConv : rename.
Arguments WfDeclInductionConcl {Σ} PCon PTy PTm PTyEq PTmEq PTele PTeleConv : rename.

(** ** Generation *)

(** The generation lemma (the name comes from the PTS literature), gives a
stronger inversion principle on typing derivations, that give direct access
to the last non-conversion rule, and bundle together all conversions.

Note that because we do not yet know that [Γ |- t : T] implies [Γ |- T],
we cannot use reflexivity in the case where the last rule was not a conversion
one, and we get the slightly clumsy disjunction of either an equality or a
conversion proof. We get a better version of generation later on, once we have
this implication. *)

Section Generation.
Context {Σ : Signature}.

Definition termGenData (Γ : context) (t T : term) : Type :=
  match t with
    | tRel n => ∑ decl, [× T = decl, [|- Γ]& in_ctx Γ n decl]
    | tLambda A t => ∑ B, [× T = tProd A B, [Γ |- A] & [Γ,, A |- t : B]]
    | tApp f a => ∑ A B, [× T = B[a..], [Γ |- f : tProd A B] & [Γ |- a : A]]
    | tSort _ | tProd _ _ | tNat | tEmpty | tSig _ _ | tId _ _ _ | tEl _
    | tUnit | tBool | tSum _ _ | tInd _ _ _ => False
    | tZero => T = tNat
    | tSucc n => T = tNat × [Γ |- n : tNat]
    |  tNatElim P hz hs n =>
      [× T = P[n..], [Γ,, tNat |- P], [Γ |- hz : P[tZero..]], [Γ |- hs : elimSuccHypTy P] & [Γ |- n : tNat]]
    | tEmptyElim P e =>
      [× T = P[e..], [Γ,, tEmpty |- P] & [Γ |- e : tEmpty]]
    | tPair A B a b =>
     [× T = tSig A B, [Γ |- A], [Γ,, A |- B], [Γ |- a : A] & [Γ |- b : B[a..]]]
    | tFst p => ∑ A B, T = A × [Γ |- p : tSig A B]
    | tSnd p => ∑ A B, T = B[(tFst p)..] × [Γ |- p : tSig A B]
    | tRefl A x => [× T = tId A x x, [Γ |- A] & [Γ |- x : A]]
    | tIdElim A x P hr y e =>
      [× T = P[e .: y..], [Γ |- A], [Γ |- x : A], [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P], [Γ |- hr : P[tRefl A x .: x..]], [Γ |- y : A] & [Γ |- e : tId A x y]]
    | tCon d k ps xs => ∑ D c,
      [× T = tInd d ps (con_ret c ps xs), nth_error Σ d = Some D,
        nth_error (d_ctors D) k = Some c, [|- Γ],
        TeleTypingDecl Γ nil ps (d_pars D) &
        TeleTypingDecl Γ nil xs (inst_tele ps (arg_tele d D c))]
    | tElim d ps P bs ixs t => ∑ D l,
      [× T = motive_at P ixs t, nth_error Σ d = Some D,
        TeleTypingDecl Γ nil ps (d_pars D), [Γ |- P : motive_ty d D ps l],
        length bs = length (d_ctors D),
        (forall k c, nth_error (d_ctors D) k = Some c ->
          [Γ |- nth k bs fam_dflt : branch_ty d D ps P k c]),
        TeleTypingDecl Γ nil ixs (inst_tele ps (d_idx D)) &
        [Γ |- t : tInd d ps ixs]]
    | tTt => T = tUnit
    | tTrue | tFalse => T = tBool
    | tBoolElim P ht hf b =>
      [× T = P[b..], [Γ,, tBool |- P], [Γ |- ht : P[tTrue..]], [Γ |- hf : P[tFalse..]] & [Γ |- b : tBool]]
    | tInl A B a => [× T = tSum A B, [Γ |- A], [Γ |- B] & [Γ |- a : A]]
    | tInr A B b => [× T = tSum A B, [Γ |- A], [Γ |- B] & [Γ |- b : B]]
    | tSumElim A B P hl hr s =>
      [× T = P[s..], [Γ |- A], [Γ |- B], [Γ,, tSum A B |- P],
        [Γ,, A |- hl : P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑],
        [Γ,, B |- hr : P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑] & [Γ |- s : tSum A B]]
    | cU l j => T = U l × j < l
    | cNat l => T = U l
    | cEmpty l => T = U l
    | cProd a b => ∑ l, [× T = U l, [Γ |- a : U l] & [Γ,, tEl a |- b : U l]]
    | cSig a b => ∑ l, [× T = U l, [Γ |- a : U l] & [Γ,, tEl a |- b : U l]]
    | cId a x y =>
      ∑ l, [× T = U l, [Γ |- a : U l], [Γ |- x : tEl a] & [Γ |- y : tEl a]]
    | cUnit l | cBool l => T = U l
    | cSum a b => ∑ l, [× T = U l, [Γ |- a : U l] & [Γ |- b : U l]]
    | cLift a => ∑ l, T = U (S l) × [Γ |- a : U l]
  end.

(* Use `termGen` from later on instead after this file. *)
Lemma _termGen Γ t A :
  [Γ |- t : A] ->
  ∑ A', (termGenData Γ t A') × ((A' = A) + [Γ |- A' ≅ A]).
Proof.
  induction 1.
  all: try (eexists ; split ; [..|left ; reflexivity] ; cbn ; by_prod_splitter).
  + destruct IHTypingDecl as [? [? [-> | ]]].
    * prod_splitter; tea; now right.
    * prod_splitter; tea; right; now eapply TypeTrans.
Qed.

Lemma prod_ty_inv Γ A B :
  [Γ |- tProd A B] ->
  [Γ |- A] × [Γ,, A |- B].
Proof.
  intros Hty.
  now inversion Hty.
Qed.

Lemma sig_ty_inv Γ A B :
  [Γ |- tSig A B] ->
  [Γ |- A] × [Γ,, A |- B].
Proof.
  intros Hty.
  now inversion Hty.
Qed.

Lemma id_ty_inv Γ A x y :
  [Γ |- tId A x y] ->
  [× [Γ |- A], [Γ |- x : A] & [Γ |- y : A]].
Proof.
  intros Hty.
  now inversion Hty.
Qed.

Lemma sum_ty_inv Γ A B :
  [Γ |- tSum A B] ->
  [Γ |- A] × [Γ |- B].
Proof.
  intros Hty.
  now inversion Hty.
Qed.

Lemma ind_ty_inv Γ d ps ixs :
  [Γ |- tInd d ps ixs] ->
  ∑ D, [× nth_error Σ d = Some D, [|- Γ],
    TeleTypingDecl Γ nil ps (d_pars D) &
    TeleTypingDecl Γ nil ixs (inst_tele ps (d_idx D))].
Proof.
  intros Hty.
  inversion Hty ; subst.
  eexists ; now split.
Qed.

Lemma el_ty_inv Γ a :
  [Γ |- tEl a] -> ∑ l, [Γ |- a : U l].
Proof.
  intros Hty.
  inversion Hty ; subst ; refold.
  now eexists.
Qed.

(** A neutral type is the decoding of a code. *)
Lemma neutral_ty_inv Γ A :
  [Γ |- A] -> whne A -> ∑ a l, (A = tEl a) × [Γ |- a : U l].
Proof.
  intros Hty Hne.
  inversion Hty ; subst ; refold.
  all: try solve [inversion Hne].
  now do 2 eexists.
Qed.

End Generation.
