(** Syntax of the Cartesian interval and its cofibrations: dimension
    terms, cofibrations closed under equality, disjunction and
    universal quantification over the interval, and the parallel
    substitution of dimension terms for dimension variables, with its
    laws, the weakening of a context of cofibrations, and the
    substitutions that insert a variable at index 1 and exchange
    indices 0 and 1, which the Kan operation of path types uses (§2.10,
    pp. 446–447).

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.3 (dimension terms, p. 436) and §2.4 (the
    rules for cofibrations, p. 438), with the σ-calculus operations of
    Abadi, Cardelli, Curien and Lévy (Explicit Substitutions, JFP 1991).

    Dimension variables are unscoped de Bruijn indices, as in the
    dependent ladder; [call] binds index 0. The paper's dimension
    context [Ψ] is left implicit: a cofibration is well formed in any
    context that covers its free indices, so the rules need no scoping
    premises. A renaming is the substitution of variables for variables,
    so only substitution is defined. Conjunction is not a connective, as
    in the paper: it is the comma of a formula context.

    System: CartesianInterval. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.

(** * Dimension terms and cofibrations *)

(** [r ::= 0 | 1 | x], the paper's §2.3. *)
Inductive dim : Type :=
| d0 : dim
| d1 : dim
| dvar : nat -> dim.

(** [α ::= r = r' | α ∨ α | ∀x:𝕀. α], the paper's §2.4. *)
Inductive cof : Type :=
| ceq : dim -> dim -> cof
| cor : cof -> cof -> cof
| call : cof -> cof.

(** The false and the true cofibration. *)
Definition cbot : cof := ceq d0 d1.
Definition ctop : cof := ceq d0 d0.

(** * Substitution *)

Definition dsubst (sigma : nat -> dim) (r : dim) : dim :=
  match r with
  | d0 => d0
  | d1 => d1
  | dvar n => sigma n
  end.

(** Extend a substitution with a dimension term for index 0. *)
Definition dscons (r : dim) (sigma : nat -> dim) (n : nat) : dim :=
  match n with
  | 0 => r
  | S m => sigma m
  end.

(** The substitution that shifts every index up by one. *)
Definition dshift (n : nat) : dim := dvar (S n).

(** Lift a substitution under one binder. *)
Definition dup (sigma : nat -> dim) : nat -> dim :=
  dscons (dvar 0) (fun n => dsubst dshift (sigma n)).

Fixpoint csubst (sigma : nat -> dim) (a : cof) : cof :=
  match a with
  | ceq r s => ceq (dsubst sigma r) (dsubst sigma s)
  | cor a b => cor (csubst sigma a) (csubst sigma b)
  | call a => call (csubst (dup sigma) a)
  end.

(** Weaken a dimension term and a cofibration by one dimension
    variable. *)
Definition dshift_dim (r : dim) : dim := dsubst dshift r.
Definition cshift (a : cof) : cof := csubst dshift a.

(** Substitute [r] for index 0 and shift the rest down: the paper's
    [α⟨r/x⟩]. *)
Definition csubst1 (r : dim) (a : cof) : cof := csubst (dscons r dvar) a.

Example csubst1_example :
  csubst1 d1 (call (cor (ceq (dvar 0) (dvar 1)) (ceq (dvar 2) d0)))
  = call (cor (ceq (dvar 0) d1) (ceq (dvar 1) d0)).
Proof. reflexivity. Qed.

(** * Laws *)

(** Substitution depends only on the values of its argument, which
    avoids the functional extensionality axiom. *)
Lemma dsubst_ext sigma tau r :
  (forall n, sigma n = tau n) -> dsubst sigma r = dsubst tau r.
Proof. intros H; destruct r; simpl; auto. Qed.

Lemma dup_ext sigma tau :
  (forall n, sigma n = tau n) -> forall n, dup sigma n = dup tau n.
Proof. intros H [|n]; simpl; [reflexivity | now rewrite H]. Qed.

Lemma csubst_ext sigma tau a :
  (forall n, sigma n = tau n) -> csubst sigma a = csubst tau a.
Proof.
  revert sigma tau; induction a; intros sigma tau H; simpl.
  - f_equal; now apply dsubst_ext.
  - now rewrite (IHa1 sigma tau H), (IHa2 sigma tau H).
  - now rewrite (IHa (dup sigma) (dup tau) (dup_ext sigma tau H)).
Qed.

Lemma dsubst_id r : dsubst dvar r = r.
Proof. now destruct r. Qed.

Lemma dup_id n : dup dvar n = dvar n.
Proof. now destruct n. Qed.

Lemma csubst_id a : csubst dvar a = a.
Proof.
  induction a; simpl.
  - now rewrite !dsubst_id.
  - now rewrite IHa1, IHa2.
  - now rewrite (csubst_ext (dup dvar) dvar a dup_id), IHa.
Qed.

Lemma dsubst_comp sigma tau r :
  dsubst sigma (dsubst tau r) = dsubst (fun n => dsubst sigma (tau n)) r.
Proof. now destruct r. Qed.

Lemma dup_comp sigma tau n :
  dsubst (dup sigma) (dup tau n) = dup (fun m => dsubst sigma (tau m)) n.
Proof.
  destruct n as [|n]; simpl; [reflexivity|].
  rewrite !dsubst_comp; apply dsubst_ext; reflexivity.
Qed.

Lemma dup_shift_comp sigma n :
  dsubst (dup (dup sigma)) (dup dshift n) = dsubst (dup dshift) (dup sigma n).
Proof.
  destruct n as [|n]; simpl; try reflexivity.
  now destruct (sigma n).
Qed.

Lemma csubst_comp sigma tau a :
  csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a.
Proof.
  revert sigma tau; induction a; intros sigma tau; simpl.
  - now rewrite !dsubst_comp.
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

Lemma dsubst_up_shift sigma r :
  dsubst (dup sigma) (dshift_dim r) = dshift_dim (dsubst sigma r).
Proof. now destruct r. Qed.

(** A weakened dimension term is not index 0. *)
Lemma dshift_dim_neq r : dshift_dim r <> dvar 0.
Proof. now destruct r. Qed.

(** Single substitution cancels weakening. *)
Lemma csubst1_shift r a : csubst1 r (cshift a) = a.
Proof.
  unfold csubst1, cshift; rewrite csubst_comp.
  rewrite (csubst_ext _ dvar a); [apply csubst_id | reflexivity].
Qed.

(** Substitution commutes with single substitution. *)
Lemma dscons_comp sigma r n :
  dsubst sigma (dscons r dvar n)
  = dsubst (dscons (dsubst sigma r) dvar) (dup sigma n).
Proof.
  destruct n as [|n]; simpl; [reflexivity|].
  rewrite dsubst_comp; symmetry; apply dsubst_id.
Qed.

(** A substitution under a binder, then one that fills the binder. *)
Lemma dup_dscons rho rho' r n :
  dsubst (dscons r rho') (dup rho n) = dscons r (fun m => dsubst rho' (rho m)) n.
Proof.
  destruct n as [|n]; simpl; [reflexivity |].
  rewrite dsubst_comp; apply dsubst_ext; reflexivity.
Qed.

Lemma dup_0 sigma : dup sigma 0 = dvar 0.
Proof. reflexivity. Qed.

(** Weakening under a binder and then giving index 0 the value [dvar 0]
    is the identity: the filler's line (§2.7, p. 442). *)
Lemma dvar0_dup_dshift n : dsubst (dscons (dvar 0) dvar) (dup dshift n) = dvar n.
Proof. now destruct n. Qed.

(** * Contexts of cofibrations, and two renamings *)

(** Weaken the cofibrations of a context by one dimension variable, to
    go under a binder of a dimension. *)
Definition cshift_ctx (phi : list cof) : list cof := map cshift phi.

(** Insert a dimension variable at index 1. *)
Definition dins1 (n : nat) : dim :=
  match n with
  | 0 => dvar 0
  | S k => dvar (S (S k))
  end.

(** Exchange indices 0 and 1. *)
Definition dswap (n : nat) : dim :=
  match n with
  | 0 => dvar 1
  | 1 => dvar 0
  | n => dvar n
  end.

(** Give index 1 the value [c], and fix the others. *)
Definition dpin1 (c : dim) (n : nat) : dim :=
  match n with 1 => c | n => dvar n end.

(** Under [z] and [x], inserting [x] under the binder of [z] and then
    giving it the value [c] is swapping [z] and [x] and then pinning
    [x] to [c]; at [c = x], the pin is the identity. The Kan equation
    of path types uses these at its endpoints (LibCubical.KanTyping). *)
Lemma dins1_dswap n : dsubst (dscons (dvar 1) dvar) (dup dins1 n) = dswap n.
Proof. now destruct n as [|[|k]]. Qed.

Lemma dins1_dpin1 c n :
  dsubst (dscons c dvar) (dup dins1 n) = dsubst (dpin1 c) (dswap n).
Proof. now destruct n as [|[|k]]. Qed.

Lemma dswap_comp sigma n :
  dsubst (dup (dup sigma)) (dswap n) = dsubst dswap (dup (dup sigma) n).
Proof.
  destruct n as [|[|n]]; simpl; try reflexivity.
  now destruct (sigma n).
Qed.

Lemma dins1_comp sigma n :
  dsubst (dup (dup sigma)) (dins1 n) = dsubst dins1 (dup sigma n).
Proof.
  destruct n as [|n]; simpl; try reflexivity.
  now destruct (sigma n).
Qed.

(** * Shifts undone *)

Lemma csubst_dscons_cshift r a : csubst (dscons r dvar) (cshift a) = a.
Proof.
  unfold cshift; rewrite csubst_comp; transitivity (csubst dvar a); [| apply csubst_id].
  apply csubst_ext; intros n; reflexivity.
Qed.

Lemma dsubst_dscons_shift q s r : dsubst (dscons q s) (dshift_dim r) = dsubst s r.
Proof. now destruct r. Qed.

Lemma dsubst_shift_dim e r : dsubst (dscons e dvar) (dshift_dim r) = r.
Proof. rewrite dsubst_dscons_shift; apply dsubst_id. Qed.

(** The substitutions of the Kan equation of path types (§2.10,
    p. 447), pointwise: its line under [z] and [x] at [r] and at the
    endpoints, and its tube's parts there. *)
Lemma dswap_dscons_shift r n :
  dsubst (dscons (dshift_dim r) dvar) (dswap n) = dup (dscons r dvar) n.
Proof. now destruct n as [|[|n]]. Qed.

Lemma dins1_dscons_shift r n :
  dsubst (dscons (dshift_dim r) dvar) (dins1 n) = dsubst dshift (dscons r dvar n).
Proof. now destruct n. Qed.

Lemma dup_dshift_dscons c n : dsubst (dscons c dvar) (dup dshift n) = dscons c dshift n.
Proof. now destruct n. Qed.

Lemma dshift_dscons c n :
  dsubst dshift c = c -> dsubst dshift (dscons c dvar n) = dscons c dshift n.
Proof. intros H; now destruct n. Qed.

Lemma dup_dscons_swap c r n :
  dsubst (dscons c dvar) (dup (dscons r dvar) n) = dsubst (dscons r (dscons c dvar)) (dswap n).
Proof. destruct n as [|[|n]]; simpl; [reflexivity | apply dsubst_shift_dim | reflexivity]. Qed.

Lemma dup_dscons2 r c n :
  dsubst (dscons r dvar) (dup (dscons c dvar) n) = dscons r (dscons c dvar) n.
Proof. destruct n as [|[|n]]; simpl; [reflexivity | apply dsubst_shift_dim | reflexivity]. Qed.

Lemma dins1_dscons2 r c n : dscons r dvar n = dsubst (dscons r (dscons c dvar)) (dins1 n).
Proof. now destruct n. Qed.

(** Two shifts undone by instances of the variables they skip. *)
Lemma csubst_shift2 r' e a :
  csubst (dscons r' dvar) (csubst (dup (dscons e dvar)) (cshift (cshift a))) = a.
Proof.
  unfold cshift; rewrite !csubst_comp.
  rewrite (csubst_ext _ dvar); [apply csubst_id | reflexivity].
Qed.
