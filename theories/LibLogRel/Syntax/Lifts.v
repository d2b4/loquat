(** Iterated lifts of codes, generic over the terms: [lifts n a] lifts
    the code [a] [n] times, from [U j] to [U (n + j)]. The universe case
    of D3's and D5's logical relation quantifies over them. The lift and
    the decoding are the formers [HasLift] and [HasEl]; their laws under
    renaming and substitution, and the neutrality of a lifted neutral,
    are classes that each system instantiates, as their proofs compute
    on its terms.

    Source: Written here, for D3; moved from the copies in
    MLTTUniverses and MLTTTarget, made generic over the terms.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.TermFormers, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped, LibLogRel.AutoSubst.SubstNotations,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.Syntax.WellWeakening.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening.

Open Scope asubst_scope.

(** The lift and the decoding commute with renaming and substitution. *)
Class LiftLaws {term : Set} `{Lift : HasLift term} `{El : HasEl term}
  `{RenT : Ren1 (nat -> nat) term term}
  `{SubstT : Subst1 (nat -> term) term term} := {
  Lift_ren a (ρ : nat -> nat) : (Lift a)⟨ρ⟩ = Lift (a⟨ρ⟩) ;
  Lift_subst a (σ : nat -> term) : (Lift a)[σ] = Lift (a[σ]) ;
  El_ren a (ρ : nat -> nat) : (El a)⟨ρ⟩ = El (a⟨ρ⟩) ;
  El_subst a (σ : nat -> term) : (El a)[σ] = El (a[σ]) }.

(** A lift of a neutral is neutral. *)
Class WhneLiftLaw {term : Set} (whne : term -> Type)
  `{Lift : HasLift term} :=
  whne_Lift a : whne a -> whne (Lift a).

Section Lifts.

Context {term : Set} {Lift : HasLift term}.

(** [lifts n a] is [Lift] applied [n] times to [a]. *)
Fixpoint lifts (n : nat) (a : term) : term :=
  match n with
  | 0 => a
  | S n => Lift (lifts n a)
  end.

(** Lifting a lift lifts once more. *)
Lemma lifts_Lift n a : lifts n (Lift a) = lifts (S n) a.
Proof. induction n as [|n ih]; cbn; [reflexivity|now rewrite ih]. Qed.

Lemma whne_lifts {whne : term -> Type} `{!WhneLiftLaw whne} n a :
  whne a -> whne (lifts n a).
Proof. intros h; induction n as [|n ih]; cbn; [exact h|now apply whne_Lift]. Qed.

Context {El : HasEl term} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {Laws : LiftLaws}.

Lemma lifts_subst n a σ : (lifts n a)[σ] = lifts n (a[σ]).
Proof.
  induction n as [|n ih]; cbn; [reflexivity|now rewrite Lift_subst, ih].
Qed.

Lemma lifts_ren n a (ρ : nat -> nat) : (lifts n a)⟨ρ⟩ = lifts n (a⟨ρ⟩).
Proof.
  induction n as [|n ih]; cbn; [reflexivity|now rewrite Lift_ren, ih].
Qed.

Lemma lifts_wk {RLaws : RenamingLaws term} n a {Γ Δ} (ρ : Δ ≤ Γ) :
  (lifts n a)⟨ρ⟩ = lifts n (a⟨ρ⟩).
Proof. apply lifts_ren. Qed.

(** The same under a decoding. *)
Lemma el_lifts_subst n a σ : (El (lifts n a))[σ] = El (lifts n (a[σ])).
Proof. now rewrite El_subst, lifts_subst. Qed.

Lemma el_lifts_wk {RLaws : RenamingLaws term} n a {Γ Δ} (ρ : Δ ≤ Γ) :
  (El (lifts n a))⟨ρ⟩ = El (lifts n (a⟨ρ⟩)).
Proof. exact (eq_trans (El_ren _ _) (f_equal El (lifts_wk n a ρ))). Qed.

End Lifts.
