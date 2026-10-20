(** The axioms of D5 as types of D5, as D4 states them over D3:
    contractibility, propositions, fibres and equivalences, univalence
    and propositional resizing at each level, and the context that
    assumes them up to a level (D5Context).

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    2013): equivalences as maps with contractible fibres (section 4.4),
    univalence as the contractibility of the type of equivalences out of
    a type, which the fundamental theorem of identity types (Theorem
    5.8.4) makes equivalent to the usual statement, and propositional
    resizing (section 3.5).

    System: MLTTTarget. Layer: specification.
    Dependencies: MLTTTarget.Syntax.All, Stdlib.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.

(** ** Contractibility, propositions and equivalences *)

(** [Σ (x : X), Π (y : X), Id X x y]. *)
Definition isContr (X : term) : term :=
  tSig X (tProd X⟨↑⟩ (tId X⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0))).

(** [Π (x : X) (y : X), Id X x y]. *)
Definition isProp (X : term) : term :=
  tProd X (tProd X⟨↑⟩ (tId X⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0))).

(** The fibre of [f : X → Y] over [y : Y]: [Σ (x : X), Id Y (f x) y]. *)
Definition fiber (X Y f y : term) : term :=
  tSig X (tId Y⟨↑⟩ (tApp f⟨↑⟩ (tRel 0)) y⟨↑⟩).

(** [f : X → Y] has contractible fibres. *)
Definition isEquiv (X Y f : term) : term :=
  tProd Y (isContr (fiber X⟨↑⟩ Y⟨↑⟩ f⟨↑⟩ (tRel 0))).

(** [Σ (f : X → Y), isEquiv f]. *)
Definition Equiv (X Y : term) : term :=
  tSig (arr X Y) (isEquiv X⟨↑⟩ Y⟨↑⟩ (tRel 0)).

(** Renaming goes through these definitions by the lemmas below, not
    by unfolding them. *)
Arguments isContr : simpl never.
Arguments isProp : simpl never.
Arguments fiber : simpl never.
Arguments isEquiv : simpl never.
Arguments Equiv : simpl never.

(** ** Univalence and resizing *)

(** Univalence for the universe [U l]: for every code [A], the codes
    equivalent to it, with their equivalences, form a contractible
    type. *)
Definition UA (l : nat) : term :=
  tProd (U l) (isContr (tSig (U l) (Equiv (tEl (tRel 1)) (tEl (tRel 0))))).

(** Propositional resizing from [U (S l)] to [U l]: every proposition
    of [U (S l)] is equivalent to one of [U l]. *)
Definition Resize (l : nat) : term :=
  tProd (U (S l))
    (arr (isProp (tEl (tRel 0)))
      (tSig (U l) (Equiv (tEl (tRel 0)) (tEl (tRel 1))))).

(** The context that assumes univalence and resizing for every level
    up to [n], lowest level first. *)
Fixpoint axioms (n : nat) : context :=
  match n with
  | 0 => ε ,, UA 0 ,, Resize 0
  | S m => axioms m ,, UA (S m) ,, Resize (S m)
  end.

(** A context of D5 extends [axioms n] for some [n]; D5's judgments are
    the declarative judgments in such contexts. *)
Record D5Context (Γ : context) : Type := {
  axioms_level : nat ;
  local_context : context ;
  extends_axioms : Γ = axioms axioms_level ,,, local_context
}.

Arguments axioms_level {Γ}.
Arguments local_context {Γ}.
Arguments extends_axioms {Γ}.

Definition axioms_D5Context n : D5Context (axioms n) :=
  {| axioms_level := n ; local_context := ε ; extends_axioms := eq_refl |}.

Definition D5Context_cons {Γ} (A : term) (H : D5Context Γ) : D5Context (Γ ,, A) :=
  {| axioms_level := axioms_level H ;
     local_context := local_context H ,, A ;
     extends_axioms := f_equal (cons A) (extends_axioms H) |}.

(** ** Renaming *)

Lemma isContr_ren X ρ : (isContr X)⟨ρ⟩ = isContr X⟨ρ⟩.
Proof. unfold isContr; cbn; now asimpl. Qed.

Lemma isProp_ren X ρ : (isProp X)⟨ρ⟩ = isProp X⟨ρ⟩.
Proof. unfold isProp; cbn; now asimpl. Qed.

Lemma fiber_ren X Y f y ρ :
  (fiber X Y f y)⟨ρ⟩ = fiber X⟨ρ⟩ Y⟨ρ⟩ f⟨ρ⟩ y⟨ρ⟩.
Proof. unfold fiber; cbn; now asimpl. Qed.

Lemma isEquiv_ren X Y f ρ : (isEquiv X Y f)⟨ρ⟩ = isEquiv X⟨ρ⟩ Y⟨ρ⟩ f⟨ρ⟩.
Proof.
  unfold isEquiv; cbn; rewrite isContr_ren, fiber_ren; now asimpl.
Qed.

Lemma Equiv_ren X Y ρ : (Equiv X Y)⟨ρ⟩ = Equiv X⟨ρ⟩ Y⟨ρ⟩.
Proof.
  unfold Equiv; cbn; rewrite isEquiv_ren; now asimpl.
Qed.

(** The axioms are closed. *)
Lemma UA_ren l ρ : (UA l)⟨ρ⟩ = UA l.
Proof.
  unfold UA; cbn; rewrite isContr_ren; cbn; now rewrite Equiv_ren.
Qed.

Lemma Resize_ren l ρ : (Resize l)⟨ρ⟩ = Resize l.
Proof.
  unfold Resize; cbn; rewrite isProp_ren; cbn; now rewrite Equiv_ren.
Qed.

(** ** Substitution *)

Lemma isContr_subst X σ : (isContr X)[σ] = isContr X[σ].
Proof. unfold isContr; cbn; now asimpl. Qed.

Lemma isProp_subst X σ : (isProp X)[σ] = isProp X[σ].
Proof. unfold isProp; cbn; now asimpl. Qed.

Lemma fiber_subst X Y f y σ :
  (fiber X Y f y)[σ] = fiber X[σ] Y[σ] f[σ] y[σ].
Proof. unfold fiber; cbn; now asimpl. Qed.

Lemma isEquiv_subst X Y f σ : (isEquiv X Y f)[σ] = isEquiv X[σ] Y[σ] f[σ].
Proof.
  unfold isEquiv; cbn; rewrite isContr_subst, fiber_subst; now asimpl.
Qed.

Lemma Equiv_subst X Y σ : (Equiv X Y)[σ] = Equiv X[σ] Y[σ].
Proof.
  unfold Equiv; cbn; rewrite isEquiv_subst; now asimpl.
Qed.
