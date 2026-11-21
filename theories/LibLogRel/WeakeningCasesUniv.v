(** The cases of stability under weakening of the declarative judgments
    for the universes of the systems built from LogRel-Coq whose
    universes are a hierarchy of codes, generic over the terms and over
    the judgments of one tag: decoding, the codes of Π, Σ and identity
    types, the lift, and the conversions that compute them. The
    declarative rules the cases apply are hypotheses, the class
    WkUnivRules stated here beside LibLogRel.WeakeningCasesSigId's
    WkSigIdRules, of which each system gives an instance from its
    declarative rules where its mutual induction proves weakening.

    Source: Written here, in the form of the cases of the proof of
    typing_wk of LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot
    and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/DeclarativeProperties.v at commit 9ca549d,
    as adapted in LibLogRel.WeakeningCasesSigId. Moved here from
    TypingProperties/WeakeningCasesUniv.v of MLTTUniverses and
    MLTTTarget, with the terms made a parameter, the formers found by
    instance resolution (LibLogRel.TermFormers and LevelFormers), their
    renaming rewritten by LibLogRel.Syntax.FormerLaws, Lifts and
    CodeLaws, and the rules applied as the fields of WkUnivRules in
    place of the constructors. wk_code, wk_code_up, wk_codeEq_up and
    wk_el_tm are new: the steps that the systems' proofs did by cbn.

    System: LibLogRel. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import Tactics TermFormers LevelFormers
  JudgmentNotations WeakeningCasesSigId.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening
  FormerLaws Lifts PiLaws SigIdLaws CodeLaws.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section WkUnivRules.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term}
    `{Sort : HasSort term} `{El : HasEl term} `{Lift : HasLift term}
    `{Prod : HasProd term} `{Sig : HasSig term} `{Id : HasId term}
    `{CProd : HasCProd term} `{CSig : HasCSig term} `{CId : HasCId term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta}
    `{!Typing term ta} `{!ConvType term ta} `{!ConvTerm term ta}.

  (** The declarative rules of the cases below, as D3's and D5's
      DeclarativeTyping.v state them: decoding, the codes and the lift,
      the decoding of each code, and the lift of each code. *)
  Class WkUnivRules :=
  {
    wku_el {Γ l a} : [Γ |- a : Sort l] -> [Γ |- El a] ;
    wku_cprod {Γ l a b} : [Γ |- a : Sort l] -> [Γ ,, El a |- b : Sort l] ->
      [Γ |- CProd a b : Sort l] ;
    wku_csig {Γ l a b} : [Γ |- a : Sort l] -> [Γ ,, El a |- b : Sort l] ->
      [Γ |- CSig a b : Sort l] ;
    wku_cid {Γ l a x y} : [Γ |- a : Sort l] -> [Γ |- x : El a] ->
      [Γ |- y : El a] -> [Γ |- CId a x y : Sort l] ;
    wku_clift {Γ l a} : [Γ |- a : Sort l] -> [Γ |- Lift a : Sort (S l)] ;
    wku_elCong {Γ l a a'} : [Γ |- a ≅ a' : Sort l] -> [Γ |- El a ≅ El a'] ;
    wku_elProd {Γ l a b} : [Γ |- a : Sort l] -> [Γ ,, El a |- b : Sort l] ->
      [Γ |- El (CProd a b) ≅ Prod (El a) (El b)] ;
    wku_elSig {Γ l a b} : [Γ |- a : Sort l] -> [Γ ,, El a |- b : Sort l] ->
      [Γ |- El (CSig a b) ≅ Sig (El a) (El b)] ;
    wku_elId {Γ l a x y} : [Γ |- a : Sort l] -> [Γ |- x : El a] ->
      [Γ |- y : El a] -> [Γ |- El (CId a x y) ≅ Id (El a) x y] ;
    wku_elLift {Γ l a} : [Γ |- a : Sort l] -> [Γ |- El (Lift a) ≅ El a] ;
    wku_cprodCong {Γ l a a' b b'} : [Γ |- a : Sort l] ->
      [Γ |- a ≅ a' : Sort l] -> [Γ ,, El a |- b ≅ b' : Sort l] ->
      [Γ |- CProd a b ≅ CProd a' b' : Sort l] ;
    wku_csigCong {Γ l a a' b b'} : [Γ |- a : Sort l] ->
      [Γ |- a ≅ a' : Sort l] -> [Γ ,, El a |- b ≅ b' : Sort l] ->
      [Γ |- CSig a b ≅ CSig a' b' : Sort l] ;
    wku_cidCong {Γ l a a' x x' y y'} : [Γ |- a ≅ a' : Sort l] ->
      [Γ |- x ≅ x' : El a] -> [Γ |- y ≅ y' : El a] ->
      [Γ |- CId a x y ≅ CId a' x' y' : Sort l] ;
    wku_cliftCong {Γ l a a'} : [Γ |- a ≅ a' : Sort l] ->
      [Γ |- Lift a ≅ Lift a' : Sort (S l)] ;
    wku_cliftProd {Γ l a b} : [Γ |- a : Sort l] -> [Γ ,, El a |- b : Sort l] ->
      [Γ |- Lift (CProd a b) ≅ CProd (Lift a) (Lift b) : Sort (S l)] ;
    wku_cliftSig {Γ l a b} : [Γ |- a : Sort l] -> [Γ ,, El a |- b : Sort l] ->
      [Γ |- Lift (CSig a b) ≅ CSig (Lift a) (Lift b) : Sort (S l)] ;
    wku_cliftId {Γ l a x y} : [Γ |- a : Sort l] -> [Γ |- x : El a] ->
      [Γ |- y : El a] ->
      [Γ |- Lift (CId a x y) ≅ CId (Lift a) x y : Sort (S l)] ;
  }.

End WkUnivRules.

Section WeakeningCasesUniv.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {RLaws : RenamingLaws term}
    `{Rel : HasRel term} `{Sort : HasSort term} `{El : HasEl term}
    `{Lift : HasLift term} `{Prod : HasProd term} `{Lam : HasLam term}
    `{App : HasApp term} `{Sig : HasSig term}
    `{Pair : HasPair term} `{Fst : HasFst term} `{Snd : HasSnd term}
    `{Id : HasId term} `{Refl : HasRefl term} `{IdElim : HasIdElim term}
    `{CProd : HasCProd term} `{CSig : HasCSig term} `{CId : HasCId term}
    {FLaws : FormerLaws (Sort := Sort)}
    {LLaws : LiftLaws (Lift := Lift) (El := El)}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
      (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}
    {CLaws : CodeLaws (CProd := CProd) (CSig := CSig) (CId := CId)}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta}
    `{!Typing term ta} `{!ConvType term ta} `{!ConvTerm term ta}
    `{!WkSigIdRules (term := term) (ta := ta)}
    `{!WkUnivRules (term := term) (ta := ta)}.

  (** The universe, the decoding and the lift under a well-formed
      weakening, and the types that decode the codes of Π, Σ and
      identity types. *)
  Lemma wk_sort {l Γ Δ} (ρ : Δ ≤ Γ) : (Sort l)⟨ρ⟩ = Sort l.
  Proof. exact (Sort_ren _ _). Qed.

  Lemma wk_el {a Γ Δ} (ρ : Δ ≤ Γ) : (El a)⟨ρ⟩ = El a⟨ρ⟩.
  Proof. exact (El_ren _ _). Qed.

  Lemma wk_lift {a Γ Δ} (ρ : Δ ≤ Γ) : (Lift a)⟨ρ⟩ = Lift a⟨ρ⟩.
  Proof. exact (Lift_ren _ _). Qed.

  Lemma wk_el_prod {a b Γ Δ} (ρ : Δ ≤ Γ) :
    (Prod (El a) (El b))⟨ρ⟩ = Prod (El a⟨ρ⟩) (El b⟨wk_up (El a) ρ⟩).
  Proof. rewrite <- (wk_prod (PLaws := PLaws)); f_equal; apply wk_el. Qed.

  Lemma wk_el_sig {a b Γ Δ} (ρ : Δ ≤ Γ) :
    (Sig (El a) (El b))⟨ρ⟩ = Sig (El a⟨ρ⟩) (El b⟨wk_up (El a) ρ⟩).
  Proof. rewrite <- (wk_sig (SILaws := SILaws)); f_equal; apply wk_el. Qed.

  Lemma wk_el_id {a x y Γ Δ} (ρ : Δ ≤ Γ) :
    (Id (El a) x y)⟨ρ⟩ = Id (El a⟨ρ⟩) x⟨ρ⟩ y⟨ρ⟩.
  Proof. rewrite <- (wk_Id (SILaws := SILaws)); f_equal; apply wk_el. Qed.

  (** A weakened code, element of a decoding, and code under the
      decoding of a code. *)
  Lemma wk_code {Γ Δ l a} (ρ : Δ ≤ Γ) : [|- Δ] -> WkTm Γ (Sort l) a ->
    [Δ |- a⟨ρ⟩ : Sort l].
  Proof. intros HΔ iha; rewrite <- (wk_sort ρ); now apply iha. Qed.

  Lemma wk_codeEq {Γ Δ l a a'} (ρ : Δ ≤ Γ) : [|- Δ] -> WkTmEq Γ (Sort l) a a' ->
    [Δ |- a⟨ρ⟩ ≅ a'⟨ρ⟩ : Sort l].
  Proof. intros HΔ iha; rewrite <- (wk_sort ρ); now apply iha. Qed.

  Lemma wk_el_tm {Γ Δ a x} (ρ : Δ ≤ Γ) : [|- Δ] -> WkTm Γ (El a) x ->
    [Δ |- x⟨ρ⟩ : El a⟨ρ⟩].
  Proof. intros HΔ ihx; rewrite <- wk_el; now apply ihx. Qed.

  Lemma wk_el_tmeq {Γ Δ a x x'} (ρ : Δ ≤ Γ) : [|- Δ] -> WkTmEq Γ (El a) x x' ->
    [Δ |- x⟨ρ⟩ ≅ x'⟨ρ⟩ : El a⟨ρ⟩].
  Proof. intros HΔ ihx; rewrite <- wk_el; now apply ihx. Qed.

  (** The context of a code under a binder stays well-formed. *)
  Lemma wk_el_ctx {Γ Δ l a} (ρ : Δ ≤ Γ) : [|- Δ] -> WkTm Γ (Sort l) a ->
    [|- Δ,, (El a)⟨ρ⟩].
  Proof.
    intros HΔ iha; apply wkr_concons; tea.
    rewrite wk_el; apply (wku_el (l := l)); eapply wk_code; eassumption.
  Qed.

  Lemma wk_code_up {Γ Δ l a b} (ρ : Δ ≤ Γ) : [|- Δ] -> WkTm Γ (Sort l) a ->
    WkTm (Γ,, El a) (Sort l) b -> [Δ,, El a⟨ρ⟩ |- b⟨wk_up (El a) ρ⟩ : Sort l].
  Proof.
    intros HΔ iha ihb; rewrite <- wk_el.
    apply (wk_code (wk_up (El a) ρ)); [now eapply wk_el_ctx | exact ihb].
  Qed.

  Lemma wk_codeEq_up {Γ Δ l a b b'} (ρ : Δ ≤ Γ) : [|- Δ] -> WkTm Γ (Sort l) a ->
    WkTmEq (Γ,, El a) (Sort l) b b' ->
    [Δ,, El a⟨ρ⟩ |- b⟨wk_up (El a) ρ⟩ ≅ b'⟨wk_up (El a) ρ⟩ : Sort l].
  Proof.
    intros HΔ iha ihb; rewrite <- wk_el.
    apply (wk_codeEq (wk_up (El a) ρ)); [now eapply wk_el_ctx | exact ihb].
  Qed.

  (** ** Types and codes *)

  Lemma wk_ty_el Γ l a : WkTm Γ (Sort l) a -> WkTy Γ (El a).
  Proof.
    unfold_wk; intros iha Δ ρ HΔ; rewrite wk_el.
    apply (wku_el (l := l)); eapply wk_code; eassumption.
  Qed.

  Lemma wk_tm_cprod Γ l a b : WkTm Γ (Sort l) a -> WkTm (Γ,, El a) (Sort l) b ->
    WkTm Γ (Sort l) (CProd a b).
  Proof.
    unfold_wk; intros iha ihb Δ ρ HΔ; rewrite wk_sort, <- wk_cprod.
    apply wku_cprod; [eapply wk_code; eassumption | eapply wk_code_up; eassumption].
  Qed.

  Lemma wk_tm_csig Γ l a b : WkTm Γ (Sort l) a -> WkTm (Γ,, El a) (Sort l) b ->
    WkTm Γ (Sort l) (CSig a b).
  Proof.
    unfold_wk; intros iha ihb Δ ρ HΔ; rewrite wk_sort, <- wk_csig.
    apply wku_csig; [eapply wk_code; eassumption | eapply wk_code_up; eassumption].
  Qed.

  Lemma wk_tm_cid Γ l a x y : WkTm Γ (Sort l) a -> WkTm Γ (El a) x ->
    WkTm Γ (El a) y -> WkTm Γ (Sort l) (CId a x y).
  Proof.
    unfold_wk; intros iha ihx ihy Δ ρ HΔ; rewrite wk_sort, <- wk_cid.
    apply wku_cid; [eapply wk_code; eassumption | eapply wk_el_tm; eassumption ..].
  Qed.

  Lemma wk_tm_clift Γ l a : WkTm Γ (Sort l) a -> WkTm Γ (Sort (S l)) (Lift a).
  Proof.
    unfold_wk; intros iha Δ ρ HΔ; rewrite wk_sort, wk_lift.
    apply wku_clift; eapply wk_code; eassumption.
  Qed.

  (** ** Conversion of types *)

  Lemma wk_tyeq_el Γ l a a' : WkTmEq Γ (Sort l) a a' -> WkTyEq Γ (El a) (El a').
  Proof.
    unfold_wk; intros iha Δ ρ HΔ; rewrite 2!wk_el.
    apply (wku_elCong (l := l)); eapply wk_codeEq; eassumption.
  Qed.

  Lemma wk_tyeq_el_prod Γ l a b : WkTm Γ (Sort l) a -> WkTm (Γ,, El a) (Sort l) b ->
    WkTyEq Γ (El (CProd a b)) (Prod (El a) (El b)).
  Proof.
    unfold_wk; intros iha ihb Δ ρ HΔ; rewrite wk_el, <- wk_cprod, wk_el_prod.
    apply (wku_elProd (l := l)); [eapply wk_code; eassumption | eapply wk_code_up; eassumption].
  Qed.

  Lemma wk_tyeq_el_sig Γ l a b : WkTm Γ (Sort l) a -> WkTm (Γ,, El a) (Sort l) b ->
    WkTyEq Γ (El (CSig a b)) (Sig (El a) (El b)).
  Proof.
    unfold_wk; intros iha ihb Δ ρ HΔ; rewrite wk_el, <- wk_csig, wk_el_sig.
    apply (wku_elSig (l := l)); [eapply wk_code; eassumption | eapply wk_code_up; eassumption].
  Qed.

  Lemma wk_tyeq_el_id Γ l a x y : WkTm Γ (Sort l) a -> WkTm Γ (El a) x ->
    WkTm Γ (El a) y -> WkTyEq Γ (El (CId a x y)) (Id (El a) x y).
  Proof.
    unfold_wk; intros iha ihx ihy Δ ρ HΔ; rewrite wk_el, <- wk_cid, wk_el_id.
    apply (wku_elId (l := l)); [eapply wk_code; eassumption | eapply wk_el_tm; eassumption ..].
  Qed.

  Lemma wk_tyeq_el_lift Γ l a : WkTm Γ (Sort l) a ->
    WkTyEq Γ (El (Lift a)) (El a).
  Proof.
    unfold_wk; intros iha Δ ρ HΔ; rewrite 2!wk_el, wk_lift.
    apply (wku_elLift (l := l)); eapply wk_code; eassumption.
  Qed.

  (** ** Conversion of codes *)

  Lemma wk_tmeq_cprod Γ l a a' b b' : WkTm Γ (Sort l) a -> WkTmEq Γ (Sort l) a a' ->
    WkTmEq (Γ,, El a) (Sort l) b b' -> WkTmEq Γ (Sort l) (CProd a b) (CProd a' b').
  Proof.
    unfold_wk; intros iha iha' ihb Δ ρ HΔ; rewrite wk_sort, <- 2!wk_cprod.
    apply wku_cprodCong; [eapply wk_code; eassumption | eapply wk_codeEq; eassumption | ].
    exact (wk_codeEq_up ρ HΔ iha ihb).
  Qed.

  Lemma wk_tmeq_csig Γ l a a' b b' : WkTm Γ (Sort l) a -> WkTmEq Γ (Sort l) a a' ->
    WkTmEq (Γ,, El a) (Sort l) b b' -> WkTmEq Γ (Sort l) (CSig a b) (CSig a' b').
  Proof.
    unfold_wk; intros iha iha' ihb Δ ρ HΔ; rewrite wk_sort, <- 2!wk_csig.
    apply wku_csigCong; [eapply wk_code; eassumption | eapply wk_codeEq; eassumption | ].
    exact (wk_codeEq_up ρ HΔ iha ihb).
  Qed.

  Lemma wk_tmeq_cid Γ l a a' x x' y y' : WkTmEq Γ (Sort l) a a' ->
    WkTmEq Γ (El a) x x' -> WkTmEq Γ (El a) y y' ->
    WkTmEq Γ (Sort l) (CId a x y) (CId a' x' y').
  Proof.
    unfold_wk; intros iha ihx ihy Δ ρ HΔ; rewrite wk_sort, <- 2!wk_cid.
    apply wku_cidCong; [eapply wk_codeEq; eassumption | eapply wk_el_tmeq; eassumption ..].
  Qed.

  Lemma wk_tmeq_clift Γ l a a' : WkTmEq Γ (Sort l) a a' ->
    WkTmEq Γ (Sort (S l)) (Lift a) (Lift a').
  Proof.
    unfold_wk; intros iha Δ ρ HΔ; rewrite wk_sort, 2!wk_lift.
    apply wku_cliftCong; eapply wk_codeEq; eassumption.
  Qed.

  Lemma wk_tmeq_clift_prod Γ l a b : WkTm Γ (Sort l) a -> WkTm (Γ,, El a) (Sort l) b ->
    WkTmEq Γ (Sort (S l)) (Lift (CProd a b)) (CProd (Lift a) (Lift b)).
  Proof.
    unfold_wk; intros iha ihb Δ ρ HΔ.
    rewrite wk_sort, wk_lift, <- wk_cprod, <- wk_cprod, wk_lift, wk_lift.
    apply wku_cliftProd; [eapply wk_code; eassumption | eapply wk_code_up; eassumption].
  Qed.

  Lemma wk_tmeq_clift_sig Γ l a b : WkTm Γ (Sort l) a -> WkTm (Γ,, El a) (Sort l) b ->
    WkTmEq Γ (Sort (S l)) (Lift (CSig a b)) (CSig (Lift a) (Lift b)).
  Proof.
    unfold_wk; intros iha ihb Δ ρ HΔ.
    rewrite wk_sort, wk_lift, <- wk_csig, <- wk_csig, wk_lift, wk_lift.
    apply wku_cliftSig; [eapply wk_code; eassumption | eapply wk_code_up; eassumption].
  Qed.

  Lemma wk_tmeq_clift_id Γ l a x y : WkTm Γ (Sort l) a -> WkTm Γ (El a) x ->
    WkTm Γ (El a) y ->
    WkTmEq Γ (Sort (S l)) (Lift (CId a x y)) (CId (Lift a) x y).
  Proof.
    unfold_wk; intros iha ihx ihy Δ ρ HΔ.
    rewrite wk_sort, wk_lift, <- 2!wk_cid, wk_lift.
    apply wku_cliftId; [eapply wk_code; eassumption | eapply wk_el_tm; eassumption ..].
  Qed.

End WeakeningCasesUniv.
