(** The axioms of D4 and D5 as types, generic over the terms:
    contractibility, propositions, fibres and equivalences, univalence
    and propositional resizing at each level, and the context that
    assumes them up to a level (axioms, AxiomsContext), with their laws
    of renaming and substitution, and the context that assumes
    univalence alone up to a level (ua_axioms). Univalence at the
    universe of level l is Π (A : U l), isContr (Σ (B : U l), El A ≃
    El B), and resizing is
    Π (P : U (S l)), isProp (El P) → Σ (Q : U l), El Q ≃ El P. A
    context is finite, so it assumes the axioms up to a level, not at
    every level.

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    first edition, 2013): equivalences as maps with contractible fibres
    (§4.4, Definition 4.4.1, p. 138); univalence as the contractibility
    of the type of equivalences out of a type, which is (v) of Theorem
    5.8.4 (p. 175) for the family of equivalences, where the univalence
    axiom is its (iv), as p. 176 says, the theorem making the two
    equivalent; and propositional resizing (§3.5, p. 116) in the form
    of the paragraph after Axiom 3.5.5, every proposition of the larger
    universe equivalent to one of the smaller, where the axiom asks
    that the map from the propositions of the smaller universe to those
    of the larger be an equivalence: the half saying it is onto. The
    book's universes are cumulative and hold types; here they are
    Tarski universes, holding codes decoded by [El]. Moved here from the copies of Axioms.v in
    MLTTUnivalence and MLTTTarget, with the terms made a parameter, the
    term formers found by instance resolution (LibLogRel.TermFormers),
    and the proofs by asimpl written with the laws of
    LibLogRel.Syntax.PiLaws, LibLogRel.Syntax.SigIdLaws,
    LibLogRel.Syntax.FormerLaws, LibLogRel.Syntax.WellWeakeningLemmas
    and LibLogRel.Syntax.Lifts.

    System: LibLogRel. Layer: specification.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  ContextAccess Lifts PiLaws FormerLaws SigIdLaws WellWeakeningLemmas.

Open Scope asubst_scope.

Section UnivalenceAxioms.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Sig : HasSig term}
  `{Id : HasId term} `{App : HasApp term} `{Sort : HasSort term}
  `{El : HasEl term}.

(** ** Contractibility, propositions and equivalences *)

(** [Σ (x : X), Π (y : X), Id X x y]. *)
Definition isContr (X : term) : term :=
  Sig X (Prod X⟨↑⟩ (Id X⟨↑⟩⟨↑⟩ (Rel 1) (Rel 0))).

(** [Π (x : X) (y : X), Id X x y]. *)
Definition isProp (X : term) : term :=
  Prod X (Prod X⟨↑⟩ (Id X⟨↑⟩⟨↑⟩ (Rel 1) (Rel 0))).

(** The fibre of [f : X → Y] over [y : Y]: [Σ (x : X), Id Y (f x) y]. *)
Definition fiber (X Y f y : term) : term :=
  Sig X (Id Y⟨↑⟩ (App f⟨↑⟩ (Rel 0)) y⟨↑⟩).

(** [f : X → Y] has contractible fibres. *)
Definition isEquiv (X Y f : term) : term :=
  Prod Y (isContr (fiber X⟨↑⟩ Y⟨↑⟩ f⟨↑⟩ (Rel 0))).

(** [Σ (f : X → Y), isEquiv f], the arrow written out. *)
Definition Equiv (X Y : term) : term :=
  Sig (Prod X Y⟨↑⟩) (isEquiv X⟨↑⟩ Y⟨↑⟩ (Rel 0)).

(** ** Univalence and resizing *)

(** Univalence for the universe of level [l]: for every code [A], the
    codes equivalent to it, with their equivalences, form a
    contractible type. *)
Definition UA (l : nat) : term :=
  Prod (Sort l) (isContr (Sig (Sort l) (Equiv (El (Rel 1)) (El (Rel 0))))).

(** Propositional resizing from the universe of level [S l] to that of
    level [l]: every proposition of the first is equivalent to one of
    the second. The arrow is written out. *)
Definition Resize (l : nat) : term :=
  Prod (Sort (S l))
    (Prod (isProp (El (Rel 0)))
      (Sig (Sort l) (Equiv (El (Rel 0)) (El (Rel 1))))⟨↑⟩).

(** The context that assumes univalence and resizing for every level
    up to [n], lowest level first. *)
Fixpoint axioms (n : nat) : list term :=
  match n with
  | 0 => ε ,, UA 0 ,, Resize 0
  | S m => axioms m ,, UA (S m) ,, Resize (S m)
  end.

(** The context that assumes univalence alone for every level up to
    [n], lowest level first. *)
Fixpoint ua_axioms (n : nat) : list term :=
  match n with
  | 0 => ε ,, UA 0
  | S m => ua_axioms m ,, UA (S m)
  end.

(** A context with the axioms extends [axioms n] for some [n]. *)
Record AxiomsContext (Γ : list term) : Type := {
  axioms_level : nat ;
  local_context : list term ;
  extends_axioms : Γ = axioms axioms_level ,,, local_context
}.

Definition axioms_AxiomsContext n : AxiomsContext (axioms n) :=
  {| axioms_level := n ; local_context := ε ; extends_axioms := eq_refl |}.

Definition AxiomsContext_cons {Γ} (A : term) (H : AxiomsContext Γ) :
  AxiomsContext (Γ ,, A) :=
  {| axioms_level := axioms_level _ H ;
     local_context := local_context _ H ,, A ;
     extends_axioms := f_equal (cons A) (extends_axioms _ H) |}.

End UnivalenceAxioms.

Arguments axioms_level {term RenT Rel Prod Sig Id App Sort El Γ}.
Arguments local_context {term RenT Rel Prod Sig Id App Sort El Γ}.
Arguments extends_axioms {term RenT Rel Prod Sig Id App Sort El Γ}.

(** Renaming goes through these definitions by the lemmas below, not
    by unfolding them. *)
Arguments isContr : simpl never.
Arguments isProp : simpl never.
Arguments fiber : simpl never.
Arguments isEquiv : simpl never.
Arguments Equiv : simpl never.

Section AxiomsSubst.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Sig : HasSig term}
  `{Id : HasId term} `{App : HasApp term} `{Sort : HasSort term}
  `{El : HasEl term} `{Lift : HasLift term} `{Lam : HasLam term}
  `{Pair : HasPair term} `{Fst : HasFst term} `{Snd : HasSnd term}
  `{Refl : HasRefl term} `{IdElim : HasIdElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {FLaws : FormerLaws (Sort := Sort)}
  {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
    (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}
  {LLaws : LiftLaws (Lift := Lift) (El := El)}.

(** Pushes a renaming or a substitution through the formers, then
    moves the shifts past it. The laws take the section's instances,
    which rewriting would not find by itself. *)
Local Ltac push := repeat progress (
  rewrite ?(@Sig_ren _ _ _ _ _ _ _ _ _ _ _ SILaws),
    ?(@Prod_ren _ _ _ _ _ _ _ PLaws),
    ?(@Id_ren _ _ _ _ _ _ _ _ _ _ _ SILaws),
    ?(@App_ren _ _ _ _ _ _ _ PLaws),
    ?(@Rel_ren _ _ _ _ _ _ _ PLaws),
    ?(@Sort_ren _ _ _ _ FLaws),
    ?(@El_ren _ _ _ _ _ LLaws),
    ?(@Sig_subst _ _ _ _ _ _ _ _ _ _ _ SILaws),
    ?(@Prod_subst _ _ _ _ _ _ _ PLaws),
    ?(@Id_subst _ _ _ _ _ _ _ _ _ _ _ SILaws),
    ?(@App_subst _ _ _ _ _ _ _ PLaws),
    ?(@Rel_subst _ _ _ _ _ _ _ PLaws),
    ?(@Sort_subst _ _ _ _ FLaws),
    ?(@El_subst _ _ _ _ _ LLaws),
    ?shift_up_ren, ?shift_up_subst; cbn).

(** ** Renaming *)

Lemma isContr_ren X ρ : (isContr X)⟨ρ⟩ = isContr X⟨ρ⟩.
Proof. unfold isContr; push; now rewrite ?shift_up_ren. Qed.

Lemma isProp_ren X ρ : (isProp X)⟨ρ⟩ = isProp X⟨ρ⟩.
Proof. unfold isProp; push; now rewrite ?shift_up_ren. Qed.

Lemma fiber_ren X Y f y ρ :
  (fiber X Y f y)⟨ρ⟩ = fiber X⟨ρ⟩ Y⟨ρ⟩ f⟨ρ⟩ y⟨ρ⟩.
Proof. unfold fiber; push; now rewrite ?shift_up_ren. Qed.

Lemma isEquiv_ren X Y f ρ : (isEquiv X Y f)⟨ρ⟩ = isEquiv X⟨ρ⟩ Y⟨ρ⟩ f⟨ρ⟩.
Proof.
  unfold isEquiv; push; rewrite isContr_ren, fiber_ren; push; now rewrite ?shift_up_ren.
Qed.

Lemma Equiv_ren X Y ρ : (Equiv X Y)⟨ρ⟩ = Equiv X⟨ρ⟩ Y⟨ρ⟩.
Proof.
  unfold Equiv; push; rewrite isEquiv_ren; push; now rewrite ?shift_up_ren.
Qed.

(** The axioms are closed. *)
Lemma UA_ren l ρ : (UA l)⟨ρ⟩ = UA l.
Proof.
  unfold UA; push; rewrite isContr_ren; push; rewrite Equiv_ren; push; rewrite ?Equiv_ren; now push.
Qed.

Lemma Resize_ren l ρ : (Resize l)⟨ρ⟩ = Resize l.
Proof.
  unfold Resize; push; rewrite isProp_ren; push; rewrite Equiv_ren; push; rewrite ?Equiv_ren; now push.
Qed.

(** ** Substitution *)

Lemma isContr_subst X σ : (isContr X)[σ] = isContr X[σ].
Proof. unfold isContr; push; now rewrite ?shift_up_subst. Qed.

Lemma fiber_subst X Y f y σ :
  (fiber X Y f y)[σ] = fiber X[σ] Y[σ] f[σ] y[σ].
Proof. unfold fiber; push; now rewrite ?shift_up_subst. Qed.

Lemma isEquiv_subst X Y f σ : (isEquiv X Y f)[σ] = isEquiv X[σ] Y[σ] f[σ].
Proof.
  unfold isEquiv; push; rewrite isContr_subst, fiber_subst; push;
    now rewrite ?shift_up_subst.
Qed.

Lemma Equiv_subst X Y σ : (Equiv X Y)[σ] = Equiv X[σ] Y[σ].
Proof.
  unfold Equiv; push; rewrite isEquiv_subst; push; now rewrite ?shift_up_subst.
Qed.

End AxiomsSubst.
