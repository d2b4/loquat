(** Equality of types glued from the prime faces of its hypotheses,
    generic over the types and the judgments: two types well formed
    under some hypotheses, and equal under each prime list below them,
    are equal under them ([ty_eq_primes]), since equality of types is
    closed under weakening, case splits and absurd hypotheses. A module
    type [PrimesJudgments] holds C1a's cofibrations, their order,
    entailment and prime lists, its gluing over prime lists
    ([cover_primes], CartesianInterval's `Pointed.v`), and the row's
    judgments, rules and laws the proof uses; a functor [Make] over it
    proves the theorem. A rung's `RowPrimes.v` gives the fields, and
    its `Primes.v` includes [Make] at that row.

    Source: Written here, for the shared cubical library; the statement
    and proof are those of C2's and C3's [Primes.v] (CartesianGlue,
    CartesianCircle), after Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, Remark 4.18 (p. 23). The module type and
    functor follow the reuse pilot (`docs/experiments/cubical-reuse.md`,
    "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** C1a's cofibrations, their order, entailment, prime lists and
    gluing, and the row's types, judgments, rules and laws. *)
Module Type PrimesJudgments.
  Parameter Inline cof : Type.
  Parameter Inline cbot : cof.
  Parameter Inline cor : cof -> cof -> cof.
  Parameter Inline entails : list cof -> cof -> Prop.
  Parameter Inline cof_le : list cof -> list cof -> Prop.
  Parameter Inline cof_prime : list cof -> Prop.
  Parameter Inline ty : Type.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.

  (** ** C1a's gluing over prime lists, and its least hypotheses *)
  Parameter Inline cover_primes : forall (phi0 : list cof) (J : list cof -> Prop),
    (forall phi psi, cof_le psi phi -> J phi -> J psi) ->
    (forall phi a b, cof_le phi phi0 -> entails phi (cor a b) -> J (a :: phi) -> J (b :: phi) ->
       J phi) ->
    (forall phi, entails phi cbot -> J phi) ->
    (forall psi, cof_prime psi -> cof_le psi phi0 -> J psi) -> J phi0.
  Parameter Inline cof_le_bot : forall psi phi, entails psi cbot -> cof_le psi phi.

  (** ** The row's rules and laws *)
  Parameter Inline wf_ty_cof_le : forall phi Gamma A, wf_ty phi Gamma A ->
    forall psi, cof_le psi phi -> wf_ty psi Gamma A.
  Parameter Inline ty_eq_cof_le : forall phi Gamma A B, ty_eq phi Gamma A B ->
    forall psi, cof_le psi phi -> ty_eq psi Gamma A B.
  Parameter Inline TE_absurd : forall phi Gamma A B,
    entails phi cbot -> wf_ty phi Gamma A -> wf_ty phi Gamma B -> ty_eq phi Gamma A B.
  Parameter Inline TE_split : forall phi Gamma A B a b,
    entails phi (cor a b) -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    ty_eq (a :: phi) Gamma A B -> ty_eq (b :: phi) Gamma A B -> ty_eq phi Gamma A B.
End PrimesJudgments.

Module Make (Import R : PrimesJudgments).

(** * Judgments glued *)

Theorem ty_eq_primes phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  (forall psi, cof_prime psi -> cof_le psi phi -> ty_eq psi Gamma A B) ->
  ty_eq phi Gamma A B.
Proof.
  intros HA HB; apply (cover_primes phi (fun psi => ty_eq psi Gamma A B)).
  - intros psi chi Hle H; exact (ty_eq_cof_le _ _ _ _ H _ Hle).
  - intros psi a b Hle Hab Ha Hb.
    exact (TE_split _ _ _ _ _ _ Hab (wf_ty_cof_le _ _ _ HA _ Hle)
      (wf_ty_cof_le _ _ _ HB _ Hle) Ha Hb).
  - intros psi Hbot; pose proof (cof_le_bot psi phi Hbot) as Hle.
    exact (TE_absurd _ _ _ _ Hbot (wf_ty_cof_le _ _ _ HA _ Hle)
      (wf_ty_cof_le _ _ _ HB _ Hle)).
Qed.

End Make.
