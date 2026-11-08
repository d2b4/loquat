(** Syntax of C1a's cofibrations with conjunction: cofibrations closed
    under equality, disjunction, conjunction and universal
    quantification over the interval, over C1a's dimension terms, and
    the parallel substitution of dimension terms for dimension
    variables, with its laws.

    Source: Written here, following C1a's [Syntax.v], with the
    conjunction that Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
    and Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.16 (p. 454), add to the cofibrations of §2.4 (p. 438)
    for their identity types only.

    The dimension terms, their substitution and its laws are C1a's.
    The names of this file shadow C1a's names for cofibrations, which
    this system does not use.

    System: CartesianInterval_Conj. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Export SyntaxLaws.

(** * Cofibrations *)

(** [α ::= r = r' | α ∨ α | α ∧ α | ∀x:𝕀. α], the paper's §2.4 with the
    conjunction of §2.16. *)
Inductive cof : Type :=
| ceq : dim -> dim -> cof
| cor : cof -> cof -> cof
| cand : cof -> cof -> cof
| call : cof -> cof.

(** The false and the true cofibration. *)
Definition cbot : cof := ceq d0 d1.
Definition ctop : cof := ceq d0 d0.

(** * Substitution *)

Fixpoint csubst (sigma : nat -> dim) (a : cof) : cof :=
  match a with
  | ceq r s => ceq (dsubst sigma r) (dsubst sigma s)
  | cor a b => cor (csubst sigma a) (csubst sigma b)
  | cand a b => cand (csubst sigma a) (csubst sigma b)
  | call a => call (csubst (dup sigma) a)
  end.

(** Weaken a cofibration by one dimension variable. *)
Definition cshift (a : cof) : cof := csubst dshift a.

(** Substitute [r] for index 0 and shift the rest down: the paper's
    [α⟨r/x⟩]. *)
Definition csubst1 (r : dim) (a : cof) : cof := csubst (dscons r dvar) a.

(** Weaken a formula context by one dimension variable. *)
Definition cshift_ctx (phi : list cof) : list cof := map cshift phi.

Example csubst1_example :
  csubst1 d1 (call (cand (ceq (dvar 0) (dvar 1)) (ceq (dvar 2) d0)))
  = call (cand (ceq (dvar 0) d1) (ceq (dvar 1) d0)).
Proof. reflexivity. Qed.

(** * Laws *)

Lemma csubst_ext sigma tau a :
  (forall n, sigma n = tau n) -> csubst sigma a = csubst tau a.
Proof.
  revert sigma tau; induction a; intros sigma tau H; simpl.
  - f_equal; now apply dsubst_ext.
  - now rewrite (IHa1 sigma tau H), (IHa2 sigma tau H).
  - now rewrite (IHa1 sigma tau H), (IHa2 sigma tau H).
  - now rewrite (IHa (dup sigma) (dup tau) (dup_ext sigma tau H)).
Qed.

Lemma csubst_id a : csubst dvar a = a.
Proof.
  induction a; simpl.
  - now rewrite !dsubst_id.
  - now rewrite IHa1, IHa2.
  - now rewrite IHa1, IHa2.
  - now rewrite (csubst_ext (dup dvar) dvar a dup_id), IHa.
Qed.

Lemma map_csubst_id phi : map (csubst dvar) phi = phi.
Proof. rewrite <- (map_id phi) at 2; apply map_ext, csubst_id. Qed.

Lemma csubst_comp sigma tau a :
  csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a.
Proof.
  revert sigma tau; induction a; intros sigma tau; simpl.
  - now rewrite !dsubst_comp.
  - now rewrite IHa1, IHa2.
  - now rewrite IHa1, IHa2.
  - now rewrite IHa, (csubst_ext _ _ a (dup_comp sigma tau)).
Qed.

(** Substitution under a binder commutes with weakening. *)
Lemma csubst_up_shift sigma a :
  csubst (dup sigma) (cshift a) = cshift (csubst sigma a).
Proof. unfold cshift; rewrite !csubst_comp; now apply csubst_ext. Qed.

(** Substitution commutes with single substitution. *)
Lemma csubst_csubst1 sigma r a :
  csubst sigma (csubst1 r a) = csubst1 (dsubst sigma r) (csubst (dup sigma) a).
Proof.
  unfold csubst1; rewrite !csubst_comp; apply csubst_ext.
  intros [|n]; simpl; [reflexivity|].
  rewrite dsubst_comp; symmetry; apply dsubst_id.
Qed.

Lemma csubst1_shift r a : csubst1 r (cshift a) = a.
Proof.
  unfold csubst1, cshift; rewrite csubst_comp.
  rewrite (csubst_ext _ dvar a); [apply csubst_id | reflexivity].
Qed.
