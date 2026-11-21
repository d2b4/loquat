(** The cases of stability under weakening of the declarative judgments
    for the terms and term conversions of Σ and identity types, for the
    systems built from LogRel-Coq whose universes are a hierarchy of
    codes, generic over the terms and over the judgments of one tag:
    the predicates that weakening proves, one for each judgment, and
    each case's conclusion from its premises and their predicates. The
    declarative rules the cases apply are hypotheses, the class
    WkSigIdRules stated here, of which each system gives an instance
    from its declarative rules where its mutual induction proves
    weakening.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/DeclarativeProperties.v at commit 9ca549d,
    the corresponding cases of the proof of typing_wk. Moved here from
    TypingProperties/WeakeningCases.v of MLTTUniverses and MLTTTarget,
    with the terms made a parameter, the term formers found by instance
    resolution (LibLogRel.TermFormers), the formers' renaming rewritten
    by LibLogRel.Syntax.SigIdLaws and PiLaws, and the rules applied as
    the fields of WkSigIdRules in place of the constructors.

    System: LibLogRel. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Tactics TermFormers JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  WellWeakening WellWeakeningLemmas WeakeningSubstLemmas ContextAccess PiLaws
  SigIdLaws.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section WkSigIdRules.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    `{Rel : HasRel term} `{Sig : HasSig term} `{Pair : HasPair term}
    `{Fst : HasFst term} `{Snd : HasSnd term} `{Id : HasId term}
    `{Refl : HasRefl term} `{IdElim : HasIdElim term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta}
    `{!Typing term ta} `{!ConvType term ta} `{!ConvTerm term ta}.

  (** The declarative rules of the cases below, as LogRel-Coq's
      DeclarativeTyping.v states them: the extension of a context, the
      formation of an identity type, a variable, and the typing and
      conversion rules of Σ and identity types. *)
  Class WkSigIdRules :=
  {
    wkr_concons {Γ A} : [ |- Γ ] -> [ Γ |- A ] -> [ |- Γ ,, A] ;
    wkr_wfId {Γ A x y} : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] ->
      [Γ |- Id A x y] ;
    wkr_var {Γ n decl} : [ |- Γ ] -> in_ctx Γ n decl -> [ Γ |- Rel n : decl ] ;
    wkr_pair {Γ A B a b} : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- a : A] ->
      [Γ |- b : B[a..]] -> [Γ |- Pair A B a b : Sig A B] ;
    wkr_fst {Γ A B p} : [Γ |- p : Sig A B] -> [Γ |- Fst p : A] ;
    wkr_snd {Γ A B p} : [Γ |- p : Sig A B] -> [Γ |- Snd p : B[(Fst p)..]] ;
    wkr_refl {Γ A x} : [Γ |- A] -> [Γ |- x : A] -> [Γ |- Refl A x : Id A x x] ;
    wkr_idElim {Γ A x P hr y e} : [Γ |- A] -> [Γ |- x : A] ->
      [Γ ,, A ,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P] ->
      [Γ |- hr : P[Refl A x .: x..]] -> [Γ |- y : A] ->
      [Γ |- e : Id A x y] -> [Γ |- IdElim A x P hr y e : P[e .: y..]] ;
    wkr_pairCong {Γ A A' A'' B B' B'' a a' b b'} : [Γ |- A] ->
      [Γ |- A ≅ A'] -> [Γ |- A ≅ A''] -> [Γ,, A |- B ≅ B'] ->
      [Γ,, A |- B ≅ B''] -> [Γ |- a ≅ a' : A] -> [Γ |- b ≅ b' : B[a..]] ->
      [Γ |- Pair A' B' a b ≅ Pair A'' B'' a' b' : Sig A B] ;
    wkr_pairEta {Γ A B p} : [Γ |- p : Sig A B] ->
      [Γ |- Pair A B (Fst p) (Snd p) ≅ p : Sig A B] ;
    wkr_fstCong {Γ A B p p'} : [Γ |- p ≅ p' : Sig A B] ->
      [Γ |- Fst p ≅ Fst p' : A] ;
    wkr_fstBeta {Γ A B a b} : [Γ |- A] -> [Γ ,, A |- B] -> [Γ |- a : A] ->
      [Γ |- b : B[a..]] -> [Γ |- Fst (Pair A B a b) ≅ a : A] ;
    wkr_sndCong {Γ A B p p'} : [Γ |- p ≅ p' : Sig A B] ->
      [Γ |- Snd p ≅ Snd p' : B[(Fst p)..]] ;
    wkr_sndBeta {Γ A B a b} : [Γ |- A] -> [Γ ,, A |- B] -> [Γ |- a : A] ->
      [Γ |- b : B[a..]] ->
      [Γ |- Snd (Pair A B a b) ≅ b : B[(Fst (Pair A B a b))..]] ;
    wkr_reflCong {Γ A A' x x'} : [Γ |- A ≅ A'] -> [Γ |- x ≅ x' : A] ->
      [Γ |- Refl A x ≅ Refl A' x' : Id A x x] ;
    wkr_idElimCong {Γ A A' x x' P P' hr hr' y y' e e'} :
      [Γ |- A] -> [Γ |- x : A] -> [Γ |- A ≅ A'] -> [Γ |- x ≅ x' : A] ->
      [Γ ,, A ,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P ≅ P'] ->
      [Γ |- hr ≅ hr' : P[Refl A x .: x..]] -> [Γ |- y ≅ y' : A] ->
      [Γ |- e ≅ e' : Id A x y] ->
      [Γ |- IdElim A x P hr y e ≅ IdElim A' x' P' hr' y' e' : P[e .: y..]] ;
    wkr_idElimRefl {Γ A x P hr y A' z} : [Γ |- A] -> [Γ |- x : A] ->
      [Γ ,, A ,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P] ->
      [Γ |- hr : P[Refl A x .: x..]] -> [Γ |- y : A] -> [Γ |- A'] ->
      [Γ |- z : A] -> [Γ |- A ≅ A'] -> [Γ |- x ≅ y : A] ->
      [Γ |- x ≅ z : A] ->
      [Γ |- IdElim A x P hr y (Refl A' z) ≅ hr : P[Refl A' z .: y..]] ;
  }.

End WkSigIdRules.

(** The predicates proved by weakening, one for each judgment. *)
Section WkPredicates.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta}
    `{!Typing term ta} `{!ConvType term ta} `{!ConvTerm term ta}.

  Definition WkTy (Γ : list term) (A : term) :=
    forall Δ (ρ : Δ ≤ Γ), [|- Δ ] -> [Δ |- A⟨ρ⟩].
  Definition WkTm (Γ : list term) (A t : term) :=
    forall Δ (ρ : Δ ≤ Γ), [|- Δ ] -> [Δ |- t⟨ρ⟩ : A⟨ρ⟩].
  Definition WkTyEq (Γ : list term) (A B : term) :=
    forall Δ (ρ : Δ ≤ Γ), [|- Δ ] -> [Δ |- A⟨ρ⟩ ≅ B⟨ρ⟩].
  Definition WkTmEq (Γ : list term) (A t u : term) :=
    forall Δ (ρ : Δ ≤ Γ), [|- Δ ] -> [Δ |- t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩].

End WkPredicates.

Ltac unfold_wk := unfold WkTy, WkTm, WkTyEq, WkTmEq.

Section WeakeningCasesSigId.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
    `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
    `{App : HasApp term} `{Sig : HasSig term} `{Pair : HasPair term}
    `{Fst : HasFst term} `{Snd : HasSnd term} `{Id : HasId term}
    `{Refl : HasRefl term} `{IdElim : HasIdElim term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
      (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta}
    `{!Typing term ta} `{!ConvType term ta} `{!ConvTerm term ta}
    `{!WkSigIdRules (term := term) (ta := ta)}.

  (** The type of the second variable of J's motive, weakened under two
      binders, as the systems' typing rules write it. *)
  Lemma wk_up_Id_var {Γ Δ A x} (ρ : Δ ≤ Γ) :
    Id A⟨@wk1 _ _ _ Γ A⟩⟨wk_up A ρ⟩ x⟨@wk1 _ _ _ Γ A⟩⟨wk_up A ρ⟩ (Rel 0) =
    (Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0))⟨wk_up A ρ⟩.
  Proof. rewrite <- (wk_Id (SILaws := SILaws)); f_equal; symmetry; exact (Rel_ren 0 _). Qed.

  (** The weakened context of the motive of J is well-formed. *)
  Lemma wk_idElim_ctx {Γ Δ A x} (ρ : Δ ≤ Γ) : [|- Δ] -> WkTy Γ A -> WkTm Γ A x ->
    [|- Δ,, A⟨ρ⟩,, Id A⟨@wk1 _ _ _ Γ A⟩⟨wk_up A ρ⟩ x⟨@wk1 _ _ _ Γ A⟩⟨wk_up A ρ⟩ (Rel 0)].
  Proof.
    unfold_wk; intros ? IHA IHx.
    assert [|- Δ ,, A⟨ρ⟩] by (apply wkr_concons; tea; eauto).
    apply wkr_concons; tea; apply wkr_wfId.
    * rewrite <- wk_up_wk1, wk_step_wk1; eauto.
    * rewrite <- 2!wk_up_wk1, 2!wk_step_wk1; eauto.
    * rewrite <- wk_up_wk1, wk1_ren_on; apply wkr_var; tea; constructor.
  Qed.

  Lemma wk_idElim_motive {Γ Δ A x P} (ρ : Δ ≤ Γ) : [|- Δ] -> [Γ |- A] -> WkTy Γ A ->
    WkTm Γ A x -> [Γ,, A,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P] ->
    WkTy (Γ,, A,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0)) P ->
    [Δ,, A⟨ρ⟩,, Id A⟨@wk1 _ _ _ Γ A⟩⟨wk_up A ρ⟩ x⟨@wk1 _ _ _ Γ A⟩⟨wk_up A ρ⟩ (Rel 0) |-
      P⟨wk_up (Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0)) (wk_up A ρ)⟩].
  Proof.
    intros ? _ IHA IHx _ IHP.
    rewrite wk_up_Id_var; eapply IHP; rewrite <- wk_up_Id_var.
    now apply wk_idElim_ctx.
  Qed.

  (** ** Typing *)

  Lemma wk_tm_pair Γ A B a b : [Γ |- A] -> WkTy Γ A -> [Γ,, A |- B] ->
    WkTy (Γ,, A) B -> [Γ |- a : A] -> WkTm Γ A a -> [Γ |- b : B[a..]] ->
    WkTm Γ B[a..] b -> WkTm Γ (Sig A B) (Pair A B a b).
  Proof.
    unfold_wk; intros ? ihA ? ihB ? iha ? ihb **.
    rewrite <- (wk_sig (SILaws := SILaws)); rewrite <- (wk_pair (SILaws := SILaws)).
    apply wkr_pair; eauto.
    1: eapply ihB; apply wkr_concons; eauto.
    rewrite <- subst_ren_wk_up.
    now eapply ihb.
  Qed.

  Lemma wk_tm_fst Γ A B p : [Γ |- p : Sig A B] -> WkTm Γ (Sig A B) p ->
    WkTm Γ A (Fst p).
  Proof.
    unfold_wk; intros ? ih **; rewrite <- (wk_fst (SILaws := SILaws)).
    apply (wkr_fst (B := B⟨wk_up A ρ⟩)); rewrite (wk_sig (SILaws := SILaws)); eauto.
  Qed.

  Lemma wk_tm_snd Γ A B p : [Γ |- p : Sig A B] -> WkTm Γ (Sig A B) p ->
    WkTm Γ B[(Fst p)..] (Snd p).
  Proof.
    unfold_wk; intros ? ih **.
    rewrite (subst_ren_wk_up (A := A)), <- (wk_snd (SILaws := SILaws)),
      <- (wk_fst (SILaws := SILaws)).
    apply (wkr_snd (A := A⟨ρ⟩)); rewrite (wk_sig (SILaws := SILaws)).
    now eapply ih.
  Qed.

  Lemma wk_tm_refl Γ A x : [Γ |- A] -> WkTy Γ A -> [Γ |- x : A] -> WkTm Γ A x ->
    WkTm Γ (Id A x x) (Refl A x).
  Proof.
    unfold_wk; intros * _ IHA _ IHx **; rewrite <- (wk_Id (SILaws := SILaws)), <- (wk_refl (SILaws := SILaws)).
    apply wkr_refl; eauto.
  Qed.

  Lemma wk_tm_IdElim Γ A x P hr y e : [Γ |- A] -> WkTy Γ A -> [Γ |- x : A] ->
    WkTm Γ A x -> [Γ,, A,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P] ->
    WkTy (Γ,, A,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0)) P ->
    [Γ |- hr : P[Refl A x .: x..]] -> WkTm Γ P[Refl A x .: x..] hr ->
    [Γ |- y : A] -> WkTm Γ A y -> [Γ |- e : Id A x y] -> WkTm Γ (Id A x y) e ->
    WkTm Γ P[e .: y..] (IdElim A x P hr y e).
  Proof.
    unfold_wk; intros * ? IHA ? IHx ? IHP ? IHhr ? IHy ? IHe Δ ρ ?.
    rewrite <- (wk_idElim (SILaws := SILaws)).
    erewrite subst_ren_wk_up2.
    apply wkr_idElim; eauto.
    + rewrite 2!(wk_up_wk1 ρ); now apply wk_idElim_motive.
    + rewrite (wk_refl (SILaws := SILaws)), <- subst_ren_wk_up2; eauto.
    + rewrite (wk_Id (SILaws := SILaws)); eauto.
  Qed.

  (** ** Conversion of terms *)

  Lemma wk_tmeq_pair Γ A A' A'' B B' B'' a a' b b' : [Γ |- A] -> WkTy Γ A ->
    [Γ |- A ≅ A'] -> WkTyEq Γ A A' -> [Γ |- A ≅ A''] -> WkTyEq Γ A A'' ->
    [Γ,, A |- B ≅ B'] -> WkTyEq (Γ,, A) B B' -> [Γ,, A |- B ≅ B''] ->
    WkTyEq (Γ,, A) B B'' -> [Γ |- a ≅ a' : A] -> WkTmEq Γ A a a' ->
    [Γ |- b ≅ b' : B[a..]] -> WkTmEq Γ B[a..] b b' ->
    WkTmEq Γ (Sig A B) (Pair A' B' a b) (Pair A'' B'' a' b').
  Proof.
    unfold_wk; intros * ? ihA₀ ? ihA ? ihA' ? ihB ? ihB' ? iha ? ihb Δ ρ **.
    rewrite <- (wk_sig (SILaws := SILaws)), <- !(wk_pair (SILaws := SILaws)).
    assert [|- Δ,, A⟨ρ⟩] by (apply wkr_concons; eauto).
    apply wkr_pairCong; eauto.
    rewrite <- subst_ren_wk_up; now apply ihb.
  Qed.

  Lemma wk_tmeq_pair_eta Γ A B p : [Γ |- p : Sig A B] -> WkTm Γ (Sig A B) p ->
    WkTmEq Γ (Sig A B) (Pair A B (Fst p) (Snd p)) p.
  Proof.
    unfold_wk; intros * ? ihp Δ ρ **.
    rewrite <- (wk_sig (SILaws := SILaws)), <- (wk_pair (SILaws := SILaws)), <- (wk_fst (SILaws := SILaws)), <- (wk_snd (SILaws := SILaws)).
    apply wkr_pairEta; rewrite (wk_sig (SILaws := SILaws)); eauto.
  Qed.

  Lemma wk_tmeq_fst Γ A B p p' : [Γ |- p ≅ p' : Sig A B] ->
    WkTmEq Γ (Sig A B) p p' -> WkTmEq Γ A (Fst p) (Fst p').
  Proof.
    unfold_wk; intros * ? ih **; rewrite <- !(wk_fst (SILaws := SILaws)).
    apply (wkr_fstCong (B := B⟨wk_up A ρ⟩)); rewrite (wk_sig (SILaws := SILaws)); now eapply ih.
  Qed.

  Lemma wk_tmeq_fst_beta Γ A B a b : [Γ |- A] -> WkTy Γ A -> [Γ,, A |- B] ->
    WkTy (Γ,, A) B -> [Γ |- a : A] -> WkTm Γ A a -> [Γ |- b : B[a..]] ->
    WkTm Γ B[a..] b -> WkTmEq Γ A (Fst (Pair A B a b)) a.
  Proof.
    unfold_wk; intros * ??? ihB ** ; rewrite <- (wk_fst (SILaws := SILaws)); rewrite <- (wk_pair (SILaws := SILaws)).
    apply wkr_fstBeta; eauto.
    1: eapply ihB; apply wkr_concons; eauto.
    rewrite <- subst_ren_wk_up; eauto.
  Qed.

  Lemma wk_tmeq_snd Γ A B p p' : [Γ |- p ≅ p' : Sig A B] ->
    WkTmEq Γ (Sig A B) p p' -> WkTmEq Γ B[(Fst p)..] (Snd p) (Snd p').
  Proof.
    unfold_wk; intros * ? ih **.
    rewrite (subst_ren_wk_up (A := A)), <- !(wk_snd (SILaws := SILaws)),
      <- (wk_fst (SILaws := SILaws)).
    apply (wkr_sndCong (A := A⟨ρ⟩)); rewrite (wk_sig (SILaws := SILaws)).
    now eapply ih.
  Qed.

  Lemma wk_tmeq_snd_beta Γ A B a b : [Γ |- A] -> WkTy Γ A -> [Γ,, A |- B] ->
    WkTy (Γ,, A) B -> [Γ |- a : A] -> WkTm Γ A a -> [Γ |- b : B[a..]] ->
    WkTm Γ B[a..] b ->
    WkTmEq Γ B[(Fst (Pair A B a b))..] (Snd (Pair A B a b)) b.
  Proof.
    unfold_wk; intros * ??? ihB **.
    rewrite (subst_ren_wk_up (A := A)), <- (wk_snd (SILaws := SILaws)),
      <- (wk_fst (SILaws := SILaws)), <- (wk_pair (SILaws := SILaws)).
    apply wkr_sndBeta; eauto.
    1: eapply ihB; apply wkr_concons; eauto.
    rewrite <- subst_ren_wk_up; eauto.
  Qed.

  Lemma wk_tmeq_refl Γ A A' x x' : [Γ |- A ≅ A'] -> WkTyEq Γ A A' ->
    [Γ |- x ≅ x' : A] -> WkTmEq Γ A x x' ->
    WkTmEq Γ (Id A x x) (Refl A x) (Refl A' x').
  Proof.
    unfold_wk; intros * _ IHA _ IHx **.
    rewrite <- 2!(wk_refl (SILaws := SILaws)), <- (wk_Id (SILaws := SILaws)); apply wkr_reflCong; eauto.
  Qed.

  Lemma wk_tmeq_IdElim Γ A A' x x' P P' hr hr' y y' e e' : [Γ |- A] -> WkTy Γ A ->
    [Γ |- x : A] -> WkTm Γ A x -> [Γ |- A ≅ A'] -> WkTyEq Γ A A' ->
    [Γ |- x ≅ x' : A] -> WkTmEq Γ A x x' ->
    [Γ,, A,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P ≅ P'] ->
    WkTyEq (Γ,, A,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0)) P P' ->
    [Γ |- hr ≅ hr' : P[Refl A x .: x..]] ->
    WkTmEq Γ P[Refl A x .: x..] hr hr' -> [Γ |- y ≅ y' : A] ->
    WkTmEq Γ A y y' -> [Γ |- e ≅ e' : Id A x y] -> WkTmEq Γ (Id A x y) e e' ->
    WkTmEq Γ P[e .: y..] (IdElim A x P hr y e) (IdElim A' x' P' hr' y' e').
  Proof.
    unfold_wk; intros * _ IHA0 _ IHx0 _ IHA _ IHx _ IHP _ IHhr _ IHy _ IHe **.
    rewrite <- 2!(wk_idElim (SILaws := SILaws)); erewrite subst_ren_wk_up2.
    assert [|- Δ ,, A⟨ρ⟩] by (apply wkr_concons; tea; eauto).
    apply wkr_idElimCong; eauto.
    + rewrite 2!(wk_up_wk1 ρ), wk_up_Id_var.
      eapply IHP; rewrite <- wk_up_Id_var.
      now apply wk_idElim_ctx.
    + rewrite (wk_refl (SILaws := SILaws)), <- subst_ren_wk_up2; eauto.
    + rewrite (wk_Id (SILaws := SILaws)); eauto.
  Qed.

  Lemma wk_tmeq_IdElimRefl Γ A x P hr y A' z : [Γ |- A] -> WkTy Γ A ->
    [Γ |- x : A] -> WkTm Γ A x ->
    [Γ,, A,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P] ->
    WkTy (Γ,, A,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0)) P ->
    [Γ |- hr : P[Refl A x .: x..]] -> WkTm Γ P[Refl A x .: x..] hr ->
    [Γ |- y : A] -> WkTm Γ A y -> [Γ |- A'] -> WkTy Γ A' -> [Γ |- z : A] ->
    WkTm Γ A z -> [Γ |- A ≅ A'] -> WkTyEq Γ A A' -> [Γ |- x ≅ y : A] ->
    WkTmEq Γ A x y -> [Γ |- x ≅ z : A] -> WkTmEq Γ A x z ->
    WkTmEq Γ P[Refl A' z .: y..] (IdElim A x P hr y (Refl A' z)) hr.
  Proof.
    intros * ? IHA ? IHx ? IHP ?? ?? ?? ?? ?? ?? ??; unfold_wk; intros Δ ρ **.
    rewrite <- (wk_idElim (SILaws := SILaws)); erewrite subst_ren_wk_up2.
    rewrite <- (wk_refl (SILaws := SILaws)).
    assert [|- Δ ,, A⟨ρ⟩] by (apply wkr_concons; tea; eauto).
    apply wkr_idElimRefl; eauto.
    + rewrite 2!(wk_up_wk1 ρ); now apply wk_idElim_motive.
    + rewrite (wk_refl (SILaws := SILaws)), <- subst_ren_wk_up2; eauto.
  Qed.

End WeakeningCasesSigId.
