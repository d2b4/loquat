(** The cases of stability under weakening of the declarative judgments
    for the unit type, the booleans and binary sums, generic over the
    terms and over the judgments of one tag: the formation and
    congruence of sums, η at the unit type, and the eliminators,
    injections and computation rules of booleans and sums. The
    declarative rules the cases apply are hypotheses, the class
    WkSumRules stated here beside LibLogRel.WeakeningCasesSigId's
    WkSigIdRules, of which each system gives an instance from its
    declarative rules where its mutual induction proves weakening.

    Source: Written here, in the form of the cases of the proof of
    typing_wk of LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot
    and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/DeclarativeProperties.v at commit 9ca549d,
    as adapted in LibLogRel.WeakeningCasesSigId. Moved here from
    MLTTTarget's TypingProperties/WeakeningCasesSum.v, with the terms
    made a parameter, the formers found by instance resolution
    (LibLogRel.TermFormers and SumFormers), their renaming rewritten by
    LibLogRel.Syntax.PiLaws and SumLaws, and the rules applied as the
    fields of WkSumRules in place of the constructors. wk_up_ty,
    wk_up_tyeq, wk_inl_var, wk_inr_var and the four wk_sum_branch
    lemmas are new: the steps that the system's proofs did by
    conversion and bsimpl.

    System: LibLogRel. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import Tactics TermFormers SumFormers
  JudgmentNotations WeakeningCasesSigId.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  WellWeakening WellWeakeningLemmas WeakeningSubstLemmas PiLaws SumLaws.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section WkSumRules.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    `{Rel : HasRel term} `{Unit : HasUnit term} `{Bool : HasBool term}
    `{BTrue : HasTrue term} `{BFalse : HasFalse term}
    `{BoolElim : HasBoolElim term} `{Sum : HasSum term}
    `{Inl : HasInl term} `{Inr : HasInr term} `{SumElim : HasSumElim term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta}
    `{!Typing term ta} `{!ConvType term ta} `{!ConvTerm term ta}.

  (** The declarative rules of the cases below, as D5's
      DeclarativeTyping.v states them: the formation of the booleans
      and of sums, the eliminators and injections, and their
      conversions. *)
  Class WkSumRules :=
  {
    wks_bool {Γ} : [|- Γ] -> [Γ |- (Bool : term)] ;
    wks_sum {Γ A B} : [Γ |- A] -> [Γ |- B] -> [Γ |- Sum A B] ;
    wks_boolElim {Γ P ht hf b} : [Γ ,, (Bool : term) |- P] ->
      [Γ |- ht : P[(BTrue : term)..]] -> [Γ |- hf : P[(BFalse : term)..]] ->
      [Γ |- b : (Bool : term)] -> [Γ |- BoolElim P ht hf b : P[b..]] ;
    wks_inl {Γ A B a} : [Γ |- A] -> [Γ |- B] -> [Γ |- a : A] ->
      [Γ |- Inl A B a : Sum A B] ;
    wks_inr {Γ A B b} : [Γ |- A] -> [Γ |- B] -> [Γ |- b : B] ->
      [Γ |- Inr A B b : Sum A B] ;
    wks_sumElim {Γ A B P hl hr s} : [Γ |- A] -> [Γ |- B] ->
      [Γ ,, Sum A B |- P] ->
      [Γ ,, A |- hl : P[Inl A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ ,, B |- hr : P[Inr A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ |- s : Sum A B] -> [Γ |- SumElim A B P hl hr s : P[s..]] ;
    wks_sumCong {Γ A A' B B'} : [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
      [Γ |- Sum A B ≅ Sum A' B'] ;
    wks_unitEta {Γ t t'} : [Γ |- t : (Unit : term)] -> [Γ |- t' : (Unit : term)] ->
      [Γ |- t ≅ t' : (Unit : term)] ;
    wks_boolElimCong {Γ P P' ht ht' hf hf' b b'} :
      [Γ ,, (Bool : term) |- P ≅ P'] -> [Γ |- ht ≅ ht' : P[(BTrue : term)..]] ->
      [Γ |- hf ≅ hf' : P[(BFalse : term)..]] -> [Γ |- b ≅ b' : (Bool : term)] ->
      [Γ |- BoolElim P ht hf b ≅ BoolElim P' ht' hf' b' : P[b..]] ;
    wks_boolElimTrue {Γ P ht hf} : [Γ ,, (Bool : term) |- P] ->
      [Γ |- ht : P[(BTrue : term)..]] -> [Γ |- hf : P[(BFalse : term)..]] ->
      [Γ |- BoolElim P ht hf (BTrue : term) ≅ ht : P[(BTrue : term)..]] ;
    wks_boolElimFalse {Γ P ht hf} : [Γ ,, (Bool : term) |- P] ->
      [Γ |- ht : P[(BTrue : term)..]] -> [Γ |- hf : P[(BFalse : term)..]] ->
      [Γ |- BoolElim P ht hf (BFalse : term) ≅ hf : P[(BFalse : term)..]] ;
    wks_inlCong {Γ A A' B B' a a'} : [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
      [Γ |- a ≅ a' : A] -> [Γ |- Inl A B a ≅ Inl A' B' a' : Sum A B] ;
    wks_inrCong {Γ A A' B B' b b'} : [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
      [Γ |- b ≅ b' : B] -> [Γ |- Inr A B b ≅ Inr A' B' b' : Sum A B] ;
    wks_sumElimCong {Γ A A' B B' P P' hl hl' hr hr' s s'} :
      [Γ |- A] -> [Γ |- B] -> [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
      [Γ ,, Sum A B |- P ≅ P'] ->
      [Γ ,, A |- hl ≅ hl' : P[Inl A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ ,, B |- hr ≅ hr' : P[Inr A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ |- s ≅ s' : Sum A B] ->
      [Γ |- SumElim A B P hl hr s ≅ SumElim A' B' P' hl' hr' s' : P[s..]] ;
    wks_sumElimInl {Γ A B P hl hr A' B' a} : [Γ |- A] -> [Γ |- B] ->
      [Γ ,, Sum A B |- P] ->
      [Γ ,, A |- hl : P[Inl A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ ,, B |- hr : P[Inr A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ |- A'] -> [Γ |- B'] -> [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
      [Γ |- a : A] ->
      [Γ |- SumElim A B P hl hr (Inl A' B' a) ≅ hl[a..] :
        P[(Inl A' B' a)..]] ;
    wks_sumElimInr {Γ A B P hl hr A' B' b} : [Γ |- A] -> [Γ |- B] ->
      [Γ ,, Sum A B |- P] ->
      [Γ ,, A |- hl : P[Inl A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ ,, B |- hr : P[Inr A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids]] ->
      [Γ |- A'] -> [Γ |- B'] -> [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
      [Γ |- b : B] ->
      [Γ |- SumElim A B P hl hr (Inr A' B' b) ≅ hr[b..] :
        P[(Inr A' B' b)..]] ;
  }.

End WkSumRules.

Section WeakeningCasesSum.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
    `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
    `{App : HasApp term} `{Sig : HasSig term} `{Pair : HasPair term}
    `{Fst : HasFst term} `{Snd : HasSnd term} `{Id : HasId term}
    `{Refl : HasRefl term} `{IdElim : HasIdElim term}
    `{Unit : HasUnit term} `{Tt : HasTt term} `{Bool : HasBool term}
    `{BTrue : HasTrue term} `{BFalse : HasFalse term}
    `{BoolElim : HasBoolElim term} `{Sum : HasSum term}
    `{Inl : HasInl term} `{Inr : HasInr term} `{SumElim : HasSumElim term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    {SuLaws : SumLaws (Unit := Unit) (Tt := Tt) (Bool := Bool)
      (BTrue := BTrue) (BFalse := BFalse) (BoolElim := BoolElim) (Sum := Sum)
      (Inl := Inl) (Inr := Inr) (SumElim := SumElim)}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta}
    `{!Typing term ta} `{!ConvType term ta} `{!ConvTerm term ta}
    `{!WkSigIdRules (term := term) (Rel := Rel) (Sig := Sig) (Pair := Pair)
      (Fst := Fst) (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)
      (ta := ta)}
    `{!WkSumRules (term := term) (Rel := Rel) (ta := ta)}.

  (** The renaming of the formers at this section's laws. *)
  Local Notation wk_unit := (wk_unit (SuLaws := SuLaws)).
  Local Notation wk_bool := (wk_bool (SuLaws := SuLaws)).
  Local Notation wk_true := (wk_true (SuLaws := SuLaws)).
  Local Notation wk_false := (wk_false (SuLaws := SuLaws)).
  Local Notation wk_sum := (wk_sum (SuLaws := SuLaws)).
  Local Notation wk_inl := (wk_inl (SuLaws := SuLaws)).
  Local Notation wk_inr := (wk_inr (SuLaws := SuLaws)).

  (** ** Renaming equations *)

  (** A type under a binder whose type a weakening renames to A'. *)
  Lemma wk_up_ty {Γ Δ A A' P} (ρ : Δ ≤ Γ) : A⟨ρ⟩ = A' -> [|- Δ,, A'] ->
    WkTy (Γ,, A) P -> [Δ,, A' |- P⟨wk_up A ρ⟩].
  Proof. intros e; subst A'; intros HΔ ihP; exact (ihP _ _ HΔ). Qed.

  Lemma wk_up_tyeq {Γ Δ A A' F P P'} (ρ : Δ ≤ Γ) : A⟨ρ⟩ = A' -> [|- Δ,, A'] ->
    WkTyEq (Γ,, A) P P' -> [Δ,, A' |- P⟨wk_up A ρ⟩ ≅ P'⟨wk_up F ρ⟩].
  Proof.
    intros e; subst A'; intros HΔ ihP.
    rewrite (wk_up_up_ren F ρ P'), <- (wk_up_up_ren A ρ P'); exact (ihP _ _ HΔ).
  Qed.

  (** The injections at the first variable, as the branches' types
      hold them, under a weakening lifted past one binder. *)
  Lemma wk_inl_var {Γ Δ A B F} (ρ : Δ ≤ Γ) :
    (Inl A⟨↑⟩ B⟨↑⟩ (Rel 0))⟨wk_up F ρ⟩ = Inl A⟨ρ⟩⟨↑⟩ B⟨ρ⟩⟨↑⟩ (Rel 0).
  Proof.
    rewrite wk_up_up_ren, Inl_ren, 2!shift_up_ren, Rel_ren; reflexivity.
  Qed.

  Lemma wk_inr_var {Γ Δ A B F} (ρ : Δ ≤ Γ) :
    (Inr A⟨↑⟩ B⟨↑⟩ (Rel 0))⟨wk_up F ρ⟩ = Inr A⟨ρ⟩⟨↑⟩ B⟨ρ⟩⟨↑⟩ (Rel 0).
  Proof.
    rewrite wk_up_up_ren, Inr_ren, 2!shift_up_ren, Rel_ren; reflexivity.
  Qed.

  (** The weakened contexts of the motive and branches are well formed. *)
  Lemma wk_bool_ctx {Δ} : [|- Δ] -> [|- Δ,, (Bool : term)].
  Proof. intros; apply wkr_concons; tea; now apply wks_bool. Qed.

  Lemma wk_sum_ctx {Γ Δ A B} (ρ : Δ ≤ Γ) : [|- Δ] -> WkTy Γ A -> WkTy Γ B ->
    [|- Δ,, Sum A⟨ρ⟩ B⟨ρ⟩].
  Proof. unfold_wk; intros; apply wkr_concons; tea; apply wks_sum; eauto. Qed.

  Lemma wk_ty_sum Γ A B : WkTy Γ A -> WkTy Γ B -> WkTy Γ (Sum A B).
  Proof. unfold_wk; intros; rewrite (wk_sum); apply wks_sum; eauto. Qed.

  (** The branches of the eliminator of sums under a weakening. *)
  Lemma wk_sum_branch_l {Γ Δ A B P hl} (ρ : Δ ≤ Γ) : [|- Δ] -> WkTy Γ A ->
    WkTm (Γ,, A) P[Inl A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids] hl ->
    [Δ,, A⟨ρ⟩ |- hl⟨wk_up A ρ⟩ :
      P⟨wk_up (Sum A B) ρ⟩[Inl A⟨ρ⟩⟨↑⟩ B⟨ρ⟩⟨↑⟩ (Rel 0) .: ↑ >> ids]].
  Proof.
    unfold_wk; intros HΔ ihA ihl.
    rewrite <- (wk_inl_var (F := A) ρ), <- subst_shift_ren_wk_up.
    apply ihl; apply wkr_concons; eauto.
  Qed.

  Lemma wk_sum_branch_r {Γ Δ A B P hr} (ρ : Δ ≤ Γ) : [|- Δ] -> WkTy Γ B ->
    WkTm (Γ,, B) P[Inr A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids] hr ->
    [Δ,, B⟨ρ⟩ |- hr⟨wk_up B ρ⟩ :
      P⟨wk_up (Sum A B) ρ⟩[Inr A⟨ρ⟩⟨↑⟩ B⟨ρ⟩⟨↑⟩ (Rel 0) .: ↑ >> ids]].
  Proof.
    unfold_wk; intros HΔ ihB ihr.
    rewrite <- (wk_inr_var (F := B) ρ), <- subst_shift_ren_wk_up.
    apply ihr; apply wkr_concons; eauto.
  Qed.

  Lemma wk_sum_branch_eq_l {Γ Δ A B F P hl hl'} (ρ : Δ ≤ Γ) : [|- Δ] ->
    WkTy Γ A -> WkTmEq (Γ,, A) P[Inl A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids] hl hl' ->
    [Δ,, A⟨ρ⟩ |- hl⟨wk_up A ρ⟩ ≅ hl'⟨wk_up F ρ⟩ :
      P⟨wk_up (Sum A B) ρ⟩[Inl A⟨ρ⟩⟨↑⟩ B⟨ρ⟩⟨↑⟩ (Rel 0) .: ↑ >> ids]].
  Proof.
    unfold_wk; intros HΔ ihA ihl.
    rewrite (wk_up_up_ren F ρ hl'), <- (wk_up_up_ren A ρ hl').
    rewrite <- (wk_inl_var (F := A) ρ), <- subst_shift_ren_wk_up.
    apply ihl; apply wkr_concons; eauto.
  Qed.

  Lemma wk_sum_branch_eq_r {Γ Δ A B F P hr hr'} (ρ : Δ ≤ Γ) : [|- Δ] ->
    WkTy Γ B -> WkTmEq (Γ,, B) P[Inr A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids] hr hr' ->
    [Δ,, B⟨ρ⟩ |- hr⟨wk_up B ρ⟩ ≅ hr'⟨wk_up F ρ⟩ :
      P⟨wk_up (Sum A B) ρ⟩[Inr A⟨ρ⟩⟨↑⟩ B⟨ρ⟩⟨↑⟩ (Rel 0) .: ↑ >> ids]].
  Proof.
    unfold_wk; intros HΔ ihB ihr.
    rewrite (wk_up_up_ren F ρ hr'), <- (wk_up_up_ren B ρ hr').
    rewrite <- (wk_inr_var (F := B) ρ), <- subst_shift_ren_wk_up.
    apply ihr; apply wkr_concons; eauto.
  Qed.

  (** ** Typing *)

  Lemma wk_tm_boolElim Γ P ht hf b : WkTy (Γ,, (Bool : term)) P ->
    WkTm Γ P[(BTrue : term)..] ht -> WkTm Γ P[(BFalse : term)..] hf -> WkTm Γ (Bool : term) b ->
    WkTm Γ P[b..] (BoolElim P ht hf b).
  Proof.
    unfold_wk; intros ihP iht ihf ihb Δ ρ HΔ.
    rewrite <- (wk_boolElim ρ), (subst_ren_wk_up (A := (Bool : term))).
    apply wks_boolElim.
    - apply (wk_up_ty ρ (wk_bool ρ)); [now apply wk_bool_ctx | exact ihP].
    - rewrite <- (wk_true ρ), <- subst_ren_wk_up; eauto.
    - rewrite <- (wk_false ρ), <- subst_ren_wk_up; eauto.
    - rewrite <- (wk_bool ρ); eauto.
  Qed.

  Lemma wk_tm_inl Γ A B a : WkTy Γ A -> WkTy Γ B -> WkTm Γ A a ->
    WkTm Γ (Sum A B) (Inl A B a).
  Proof. unfold_wk; intros; rewrite (wk_sum), (wk_inl); apply wks_inl; eauto. Qed.

  Lemma wk_tm_inr Γ A B b : WkTy Γ A -> WkTy Γ B -> WkTm Γ B b ->
    WkTm Γ (Sum A B) (Inr A B b).
  Proof. unfold_wk; intros; rewrite (wk_sum), (wk_inr); apply wks_inr; eauto. Qed.

  Lemma wk_tm_sumElim Γ A B P hl hr s : WkTy Γ A -> WkTy Γ B ->
    WkTy (Γ,, Sum A B) P ->
    WkTm (Γ,, A) P[Inl A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids] hl ->
    WkTm (Γ,, B) P[Inr A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids] hr ->
    WkTm Γ (Sum A B) s -> WkTm Γ P[s..] (SumElim A B P hl hr s).
  Proof.
    intros ihA ihB ihP ihl ihr ihs Δ ρ HΔ.
    rewrite <- (wk_sumElim ρ), (subst_ren_wk_up (A := Sum A B)).
    apply wks_sumElim.
    1,2: eauto.
    - apply (wk_up_ty ρ (wk_sum ρ)); [now apply wk_sum_ctx | exact ihP].
    - now apply wk_sum_branch_l.
    - now apply wk_sum_branch_r.
    - rewrite <- (wk_sum); eauto.
  Qed.

  (** ** Conversion *)

  Lemma wk_tyeq_sum Γ A A' B B' : WkTyEq Γ A A' -> WkTyEq Γ B B' ->
    WkTyEq Γ (Sum A B) (Sum A' B').
  Proof. unfold_wk; intros; rewrite 2!(wk_sum); apply wks_sumCong; eauto. Qed.

  Lemma wk_tmeq_unit_eta Γ t t' : WkTm Γ (Unit : term) t -> WkTm Γ (Unit : term) t' ->
    WkTmEq Γ (Unit : term) t t'.
  Proof.
    unfold_wk; intros iht iht' Δ ρ HΔ; rewrite (wk_unit) in *.
    apply wks_unitEta; [rewrite <- (wk_unit ρ); eauto ..].
  Qed.

  Lemma wk_tmeq_boolElim Γ P P' ht ht' hf hf' b b' : WkTyEq (Γ,, (Bool : term)) P P' ->
    WkTmEq Γ P[(BTrue : term)..] ht ht' -> WkTmEq Γ P[(BFalse : term)..] hf hf' ->
    WkTmEq Γ (Bool : term) b b' ->
    WkTmEq Γ P[b..] (BoolElim P ht hf b) (BoolElim P' ht' hf' b').
  Proof.
    unfold_wk; intros ihP iht ihf ihb Δ ρ HΔ.
    rewrite <- 2!(wk_boolElim ρ), (subst_ren_wk_up (A := (Bool : term))).
    apply wks_boolElimCong.
    - apply (wk_up_tyeq ρ (wk_bool ρ)); [now apply wk_bool_ctx | exact ihP].
    - rewrite <- (wk_true ρ), <- subst_ren_wk_up; eauto.
    - rewrite <- (wk_false ρ), <- subst_ren_wk_up; eauto.
    - rewrite <- (wk_bool ρ); eauto.
  Qed.

  Lemma wk_tmeq_boolElimTrue Γ P ht hf : WkTy (Γ,, (Bool : term)) P ->
    WkTm Γ P[(BTrue : term)..] ht -> WkTm Γ P[(BFalse : term)..] hf ->
    WkTmEq Γ P[(BTrue : term)..] (BoolElim P ht hf (BTrue : term)) ht.
  Proof.
    unfold_wk; intros ihP iht ihf Δ ρ HΔ.
    rewrite <- (wk_boolElim ρ), (subst_ren_wk_up (A := (Bool : term))), (wk_true).
    apply wks_boolElimTrue.
    - apply (wk_up_ty ρ (wk_bool ρ)); [now apply wk_bool_ctx | exact ihP].
    - rewrite <- (wk_true ρ), <- subst_ren_wk_up; eauto.
    - rewrite <- (wk_false ρ), <- subst_ren_wk_up; eauto.
  Qed.

  Lemma wk_tmeq_boolElimFalse Γ P ht hf : WkTy (Γ,, (Bool : term)) P ->
    WkTm Γ P[(BTrue : term)..] ht -> WkTm Γ P[(BFalse : term)..] hf ->
    WkTmEq Γ P[(BFalse : term)..] (BoolElim P ht hf (BFalse : term)) hf.
  Proof.
    unfold_wk; intros ihP iht ihf Δ ρ HΔ.
    rewrite <- (wk_boolElim ρ), (subst_ren_wk_up (A := (Bool : term))), (wk_false).
    apply wks_boolElimFalse.
    - apply (wk_up_ty ρ (wk_bool ρ)); [now apply wk_bool_ctx | exact ihP].
    - rewrite <- (wk_true ρ), <- subst_ren_wk_up; eauto.
    - rewrite <- (wk_false ρ), <- subst_ren_wk_up; eauto.
  Qed.

  Lemma wk_tmeq_inl Γ A A' B B' a a' : WkTyEq Γ A A' -> WkTyEq Γ B B' ->
    WkTmEq Γ A a a' -> WkTmEq Γ (Sum A B) (Inl A B a) (Inl A' B' a').
  Proof.
    unfold_wk; intros; rewrite (wk_sum), 2!(wk_inl); apply wks_inlCong; eauto.
  Qed.

  Lemma wk_tmeq_inr Γ A A' B B' b b' : WkTyEq Γ A A' -> WkTyEq Γ B B' ->
    WkTmEq Γ B b b' -> WkTmEq Γ (Sum A B) (Inr A B b) (Inr A' B' b').
  Proof.
    unfold_wk; intros; rewrite (wk_sum), 2!(wk_inr); apply wks_inrCong; eauto.
  Qed.

  Lemma wk_tmeq_sumElim Γ A A' B B' P P' hl hl' hr hr' s s' :
    WkTy Γ A -> WkTy Γ B -> WkTyEq Γ A A' -> WkTyEq Γ B B' ->
    WkTyEq (Γ,, Sum A B) P P' ->
    WkTmEq (Γ,, A) P[Inl A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids] hl hl' ->
    WkTmEq (Γ,, B) P[Inr A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids] hr hr' ->
    WkTmEq Γ (Sum A B) s s' ->
    WkTmEq Γ P[s..] (SumElim A B P hl hr s) (SumElim A' B' P' hl' hr' s').
  Proof.
    intros ihA ihB ihAA ihBB ihP ihl ihr ihs Δ ρ HΔ.
    rewrite <- 2!(wk_sumElim ρ), (subst_ren_wk_up (A := Sum A B)).
    apply wks_sumElimCong.
    1-4: eauto.
    - apply (wk_up_tyeq ρ (wk_sum ρ)); [now apply wk_sum_ctx | exact ihP].
    - now apply wk_sum_branch_eq_l.
    - now apply wk_sum_branch_eq_r.
    - rewrite <- (wk_sum); eauto.
  Qed.

  Lemma wk_tmeq_sumElimInl Γ A B P hl hr A' B' a : WkTy Γ A -> WkTy Γ B ->
    WkTy (Γ,, Sum A B) P ->
    WkTm (Γ,, A) P[Inl A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids] hl ->
    WkTm (Γ,, B) P[Inr A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids] hr ->
    WkTy Γ A' -> WkTy Γ B' -> WkTyEq Γ A A' -> WkTyEq Γ B B' -> WkTm Γ A a ->
    WkTmEq Γ P[(Inl A' B' a)..] (SumElim A B P hl hr (Inl A' B' a)) hl[a..].
  Proof.
    intros ihA ihB ihP ihl ihr ihA' ihB' ihAA ihBB iha Δ ρ HΔ.
    rewrite <- (wk_sumElim ρ), (subst_ren_wk_up (A := Sum A B)),
      (subst_ren_wk_up (A := A)), (wk_inl).
    apply wks_sumElimInl.
    1,2,6-10: eauto.
    - apply (wk_up_ty ρ (wk_sum ρ)); [now apply wk_sum_ctx | exact ihP].
    - now apply wk_sum_branch_l.
    - now apply wk_sum_branch_r.
  Qed.

  Lemma wk_tmeq_sumElimInr Γ A B P hl hr A' B' b : WkTy Γ A -> WkTy Γ B ->
    WkTy (Γ,, Sum A B) P ->
    WkTm (Γ,, A) P[Inl A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids] hl ->
    WkTm (Γ,, B) P[Inr A⟨↑⟩ B⟨↑⟩ (Rel 0) .: ↑ >> ids] hr ->
    WkTy Γ A' -> WkTy Γ B' -> WkTyEq Γ A A' -> WkTyEq Γ B B' -> WkTm Γ B b ->
    WkTmEq Γ P[(Inr A' B' b)..] (SumElim A B P hl hr (Inr A' B' b)) hr[b..].
  Proof.
    intros ihA ihB ihP ihl ihr ihA' ihB' ihAA ihBB ihb Δ ρ HΔ.
    rewrite <- (wk_sumElim ρ), (subst_ren_wk_up (A := Sum A B)),
      (subst_ren_wk_up (A := B)), (wk_inr).
    apply wks_sumElimInr.
    1,2,6-10: eauto.
    - apply (wk_up_ty ρ (wk_sum ρ)); [now apply wk_sum_ctx | exact ihP].
    - now apply wk_sum_branch_l.
    - now apply wk_sum_branch_r.
  Qed.

End WeakeningCasesSum.
