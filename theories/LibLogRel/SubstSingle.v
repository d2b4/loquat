(** Substitution of one and of two terms in the declarative judgments,
    for the systems built from LogRel-Coq, generic over the terms and
    over the judgments of one tag: a term, or a pair of convertible
    terms, of a context's last type substituted for its last variable
    (typing_subst1), or for the last variable under itself
    (typing_substmap1), and two terms substituted for a context's last
    two variables (scons2_well_subst, typing_subst2). The four parts of
    the substitution theorem, the typing of a variable, the reflexivity
    of term conversion and the inversion of a context extension are
    hypotheses, the three classes of LibLogRel's SubstProperties, of
    which each system gives instances from its declarative rules; each
    lemma takes only the classes its proof uses.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/SubstConsequences.v at commit 9ca549d, its
    lemmas typing_subst1, typing_substmap1, scons2_well_subst and
    typing_subst2 (section MoreSubst). Moved here from
    TypingProperties/SubstConsequences.v of MLTT, MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter, the
    substitutions' typing proved once (well_subst_shift,
    conv_subst_single, well_subst_map1, conv_subst_map1), and the
    substitution's laws rewritten in place of AutoSubst's tactics.
    The tactics eapply_typing_subst1 and eapply_typing_subst2, written
    here, apply typing_subst1 and typing_subst2 at a system's tag.

    System: LibLogRel. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils JudgmentNotations GenericJudgments
  GenericProperties TypingBaseProperties SubstProperties SubstBasics.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  ContextAccess.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section SubstSingle.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}.

  (** The basic group of hypotheses: the typing of a variable, the
      reflexivity of term conversion, and the inversion of a context
      extension, among others. *)
  Context `{!SubstBaseProperties (term := term) (ta := ta)}.

  (** The substitution theorem at a well-typed substitution, and its
      conversions at convertible ones. *)
  Context `{!SubstTheoremProperties (term := term) (ta := ta)}
    `{!SubstConvProperties (term := term) (ta := ta)}.

  (** ** The substitutions *)

  (** The substitution of convertible terms for the last variable. *)
  Lemma conv_subst_single {Γ} A a a' :
    [|- Γ] -> [Γ |- a ≅ a' : A] -> [Γ |-s (a .: ids) ≅ (a' .: ids) : Γ ,, A].
  Proof.
    intros wfΓ ha; constructor.
    - exact (subst_refl (id_subst wfΓ)).
    - cbn; eapply convtm_meta_conv; [exact ha| |reflexivity].
      rewrite (subst_ext _ ids); [apply subst_ids|now intros n].
  Qed.

  (** The weakening of the identity substitution. *)
  Lemma well_subst_shift {Γ} A :
    [Γ |- A] -> [Γ ,, A |-s ↑ >> ids : Γ].
  Proof.
    intros hA.
    eapply well_subst_ext;
      [|exact (well_subst_up A _ hA (id_subst (wfc_wft hA)))].
    intros n; cbn.
    change ((ids n)⟨↑⟩ = ids (↑ n)).
    now rewrite (ren_as_subst _ (ids n)), subst_var.
  Qed.

  (** The substitution of a term for the last variable under itself. *)
  Lemma well_subst_map1 {Γ} T t :
    [Γ ,, T |- t : T⟨↑⟩] -> [Γ ,, T |-s (t .: ↑ >> ids) : Γ ,, T].
  Proof.
    intros ht.
    destruct (sbp_cons _ _ (wfc_ty ht)) as [_ hT].
    constructor; [exact (well_subst_shift T hT)|].
    cbn; eapply typing_meta_conv; [exact ht|].
    rewrite ren_as_subst; apply subst_ext; now intros n.
  Qed.

  Lemma conv_subst_map1 {Γ} T t t' :
    [Γ ,, T |- t ≅ t' : T⟨↑⟩] ->
    [Γ ,, T |-s (t .: ↑ >> ids) ≅ (t' .: ↑ >> ids) : Γ ,, T].
  Proof.
    intros ht.
    destruct (sbp_cons _ _ (wfc_convtm ht)) as [_ hT].
    constructor; [exact (subst_refl (well_subst_shift T hT))|].
    cbn; eapply convtm_meta_conv; [exact ht| |reflexivity].
    rewrite ren_as_subst; apply subst_ext; now intros n.
  Qed.

  (** ** Substitution of one term *)

  Theorem typing_subst1 Γ T :
  (forall (t : term), [Γ |- t : T] ->
    forall (A : term), [Γ,, T |- A] -> [Γ |- A[t..]]) ×
  (forall (t : term), [Γ |- t : T] ->
    forall (A u : term), [Γ,, T |- u : A] -> [Γ |- u[t..] : A[t..]]) ×
  (forall (t t' : term), [Γ |- t ≅ t' : T] ->
    forall (A B : term), [Γ,, T |- A ≅ B] -> [Γ |- A[t..] ≅ B[t'..]]) ×
  (forall (t t' : term), [Γ |- t ≅ t' : T] ->
    forall (A u v : term), [Γ,, T |- u ≅ v : A] -> [Γ |- u[t..] ≅ v[t'..] : A[t..]]).
  Proof.
    repeat split; intros * Ht * Hty.
    - exact (sbp_ty _ _ _ _ (wfc_ty Ht)
        (well_subst_single T t (wfc_ty Ht) Ht) Hty).
    - exact (sbp_tm _ _ _ _ _ (wfc_ty Ht)
        (well_subst_single T t (wfc_ty Ht) Ht) Hty).
    - exact (sbp_tyconv _ _ _ _ _ _ (wfc_convtm Ht)
        (conv_subst_single T t t' (wfc_convtm Ht) Ht) Hty).
    - exact (sbp_tmconv _ _ _ _ _ _ _ (wfc_convtm Ht)
        (conv_subst_single T t t' (wfc_convtm Ht) Ht) Hty).
  Qed.

  Theorem typing_substmap1 Γ T :
  (forall (t : term), [Γ ,, T |- t : T⟨↑⟩] ->
    forall (A : term), [Γ,, T |- A] ->
      [Γ,, T |- A[t .: ↑ >> ids]]) ×
  (forall (t : term), [Γ ,, T |- t : T⟨↑⟩] ->
    forall (A u : term), [Γ,, T |- u : A] ->
      [Γ,, T |- u[t .: ↑ >> ids] : A[t .: ↑ >> ids]]) ×
  (forall (t t' : term), [Γ ,, T |- t ≅ t' : T⟨↑⟩] ->
    forall (A B : term), [Γ,, T |- A ≅ B] ->
      [Γ,, T |- A[t .: ↑ >> ids] ≅ B[t' .: ↑ >> ids]]) ×
  (forall (t t' : term), [Γ ,, T |- t ≅ t' : T⟨↑⟩] ->
    forall (A u v : term), [Γ,, T |- u ≅ v : A] ->
      [Γ,, T |- u[t .: ↑ >> ids] ≅ v[t' .: ↑ >> ids] : A[t .: ↑ >> ids]]).
  Proof.
    repeat split; intros * Ht * Hty.
    - exact (sbp_ty _ _ _ _ (wfc_ty Ht) (well_subst_map1 T t Ht) Hty).
    - exact (sbp_tm _ _ _ _ _ (wfc_ty Ht) (well_subst_map1 T t Ht) Hty).
    - exact (sbp_tyconv _ _ _ _ _ _ (wfc_convtm Ht) (conv_subst_map1 T t t' Ht) Hty).
    - exact (sbp_tmconv _ _ _ _ _ _ _ (wfc_convtm Ht) (conv_subst_map1 T t t' Ht) Hty).
  Qed.

  (** ** Substitution of two terms *)

  Lemma scons2_well_subst {Γ A B} :
    (forall a b, [Γ |- a : A] -> [Γ |- b : B[a..]] ->
      [Γ |-s (b .: a ..) : (Γ ,, A),, B])
    × (forall a a' b b', [Γ |- a ≅ a' : A] -> [Γ |- b ≅ b' : B[a..]] ->
      [Γ |-s (b .: a..) ≅ (b' .: a'..) : (Γ ,, A),, B]).
  Proof.
    split; intros * ha hb; constructor.
    - exact (well_subst_single A a (wfc_ty ha) ha).
    - exact hb.
    - exact (conv_subst_single A a a' (wfc_convtm ha) ha).
    - exact hb.
  Qed.

  Lemma typing_subst2 {Γ A B} :
    [|- Γ] ->
    (forall P a b, [Γ |- a : A] -> [Γ |- b : B[a..]] -> [Γ,, A,, B |- P] ->
      [Γ |- P[b .: a ..]])
    × (forall P P' a a' b b', [Γ |- a ≅ a' : A] -> [Γ |- b ≅ b' : B[a..]] ->
      [Γ,, A ,, B |- P ≅ P'] -> [Γ |- P[b .: a..] ≅ P'[b' .: a'..]]).
  Proof.
    intros wfΓ; split; intros * ha hb hP.
    - exact (sbp_ty _ _ _ _ wfΓ (fst scons2_well_subst _ _ ha hb) hP).
    - exact (sbp_tyconv _ _ _ _ _ _ wfΓ (snd scons2_well_subst _ _ _ _ ha hb) hP).
  Qed.

End SubstSingle.

(** [eapply typing_subst1] and [eapply typing_subst2] at a system's
    tag [ta], their instances found first, at the type of the goal's
    last argument, a term: applied directly, the evars of the lemmas'
    classes would unify with any of the four judgments, and [eapply]
    would take the wrong component of the product. *)
Ltac eapply_typing_subst1 ta :=
  let hs := fresh "hs" in
  lazymatch goal with |- _ ?x =>
    let T := type of x in
    epose proof (typing_subst1 (term := T) (ta := ta)) as hs
  end; eapply hs; clear hs.

Ltac eapply_typing_subst2 ta :=
  let hs := fresh "hs" in
  lazymatch goal with |- _ ?x =>
    let T := type of x in
    epose proof (typing_subst2 (term := T) (ta := ta)) as hs
  end; eapply hs; clear hs.
