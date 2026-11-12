(** The axioms of D4 as types of D3: contractibility, propositions,
    fibres and equivalences, univalence and propositional resizing at
    each level, and the context that assumes them up to a level
    (axioms, D4Context). Univalence at U l is
    Π (A : U l), isContr (Σ (B : U l), El A ≃ El B), and resizing is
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
    Tarski universes, holding codes decoded by [El]. The definitions are LibLogRel.UnivalenceAxioms'
    at D3's terms, the lemmas proved by it from the laws of
    LibLogRel.Syntax.FormerLaws, which hold here by computation, and of
    LibLogRel.Syntax.PiLaws, given with D3's terms.

    System: MLTTUnivalence. Layer: specification.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.Syntax Require Import FormerLaws.
From Loquat.LibLogRel Require UnivalenceAxioms.

(** ** The formers and their laws at D3's terms *)

#[export] Hint Extern 0 (HasRel _) => exact tRel : typeclass_instances.
#[export] Hint Extern 0 (HasProd _) => exact tProd : typeclass_instances.
#[export] Hint Extern 0 (HasLam _) => exact tLambda : typeclass_instances.
#[export] Hint Extern 0 (HasSig _) => exact tSig : typeclass_instances.
#[export] Hint Extern 0 (HasId _) => exact tId : typeclass_instances.
#[export] Hint Extern 0 (HasPair _) => exact tPair : typeclass_instances.
#[export] Hint Extern 0 (HasFst _) => exact tFst : typeclass_instances.
#[export] Hint Extern 0 (HasSnd _) => exact tSnd : typeclass_instances.
#[export] Hint Extern 0 (HasRefl _) => exact tRefl : typeclass_instances.
#[export] Hint Extern 0 (HasIdElim _) => exact tIdElim : typeclass_instances.
#[export] Hint Extern 0 (HasApp _) => exact tApp : typeclass_instances.
#[export] Hint Extern 0 (HasSort _) => exact tSort : typeclass_instances.

(** ** Contractibility, propositions and equivalences *)

(** [Σ (x : X), Π (y : X), Id X x y]. *)
Notation isContr := UnivalenceAxioms.isContr.

(** [Π (x : X) (y : X), Id X x y]. *)
Notation isProp := UnivalenceAxioms.isProp.

(** The fibre of [f : X → Y] over [y : Y]: [Σ (x : X), Id Y (f x) y]. *)
Notation fiber := UnivalenceAxioms.fiber.

(** [f : X → Y] has contractible fibres. *)
Notation isEquiv := UnivalenceAxioms.isEquiv.

(** [Σ (f : X → Y), isEquiv f]. *)
Notation Equiv := UnivalenceAxioms.Equiv.

(** ** Univalence and resizing *)

(** Univalence for the universe [U l]: for every code [A], the codes
    equivalent to it, with their equivalences, form a contractible
    type. *)
Notation UA := UnivalenceAxioms.UA.

(** Propositional resizing from [U (S l)] to [U l]: every proposition
    of [U (S l)] is equivalent to one of [U l]. *)
Notation Resize := UnivalenceAxioms.Resize.

(** The context that assumes univalence and resizing for every level
    up to [n], lowest level first. *)
Notation axioms := UnivalenceAxioms.axioms.

(** A context of D4 extends [axioms n] for some [n]; D4's judgments are
    D3's judgments in such contexts. *)
Notation D4Context := UnivalenceAxioms.AxiomsContext.
Notation axioms_level := UnivalenceAxioms.axioms_level.
Notation local_context := UnivalenceAxioms.local_context.
Notation extends_axioms := UnivalenceAxioms.extends_axioms.
Notation axioms_D4Context := UnivalenceAxioms.axioms_AxiomsContext.
Notation D4Context_cons := UnivalenceAxioms.AxiomsContext_cons.

(** ** Renaming *)

Lemma isContr_ren X ρ : (isContr X)⟨ρ⟩ = isContr X⟨ρ⟩.
Proof. apply UnivalenceAxioms.isContr_ren. Qed.

Lemma isProp_ren X ρ : (isProp X)⟨ρ⟩ = isProp X⟨ρ⟩.
Proof. apply UnivalenceAxioms.isProp_ren. Qed.

Lemma fiber_ren X Y f y ρ :
  (fiber X Y f y)⟨ρ⟩ = fiber X⟨ρ⟩ Y⟨ρ⟩ f⟨ρ⟩ y⟨ρ⟩.
Proof. apply UnivalenceAxioms.fiber_ren. Qed.

Lemma isEquiv_ren X Y f ρ : (isEquiv X Y f)⟨ρ⟩ = isEquiv X⟨ρ⟩ Y⟨ρ⟩ f⟨ρ⟩.
Proof. apply UnivalenceAxioms.isEquiv_ren. Qed.

Lemma Equiv_ren X Y ρ : (Equiv X Y)⟨ρ⟩ = Equiv X⟨ρ⟩ Y⟨ρ⟩.
Proof. apply UnivalenceAxioms.Equiv_ren. Qed.

(** The axioms are closed. *)
Lemma UA_ren l ρ : (UA l)⟨ρ⟩ = UA l.
Proof. apply UnivalenceAxioms.UA_ren. Qed.

Lemma Resize_ren l ρ : (Resize l)⟨ρ⟩ = Resize l.
Proof. apply UnivalenceAxioms.Resize_ren. Qed.

(** ** Substitution *)

Lemma isContr_subst X σ : (isContr X)[σ] = isContr X[σ].
Proof. apply UnivalenceAxioms.isContr_subst. Qed.

Lemma isProp_subst X σ : (isProp X)[σ] = isProp X[σ].
Proof. apply UnivalenceAxioms.isProp_subst. Qed.

Lemma fiber_subst X Y f y σ :
  (fiber X Y f y)[σ] = fiber X[σ] Y[σ] f[σ] y[σ].
Proof. apply UnivalenceAxioms.fiber_subst. Qed.

Lemma isEquiv_subst X Y f σ : (isEquiv X Y f)[σ] = isEquiv X[σ] Y[σ] f[σ].
Proof. apply UnivalenceAxioms.isEquiv_subst. Qed.

Lemma Equiv_subst X Y σ : (Equiv X Y)[σ] = Equiv X[σ] Y[σ].
Proof. apply UnivalenceAxioms.Equiv_subst. Qed.
