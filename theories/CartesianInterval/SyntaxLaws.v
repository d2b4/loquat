(** The laws of the substitutions of dimension terms and cofibrations
    of [Syntax.v]: substitution depends only on the values, respects
    composition and the identity; and the substitutions that insert a
    variable at index 1, exchange indices 0 and 1 and pin index 1, with
    the shifts they undo, which the Kan operation of path types uses.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.3 (p. 436), §2.4 (p. 438), §2.7 (filling,
    p. 442) and §2.10 (path types, p. 447), with the σ-calculus laws of
    Abadi, Cardelli, Curien and Lévy (Explicit Substitutions, JFP 1991,
    the authors' version of 31 May 1991). Here the laws are of the
    substitutions defined by recursion on the syntax, which that
    calculus states as rules of its explicit substitutions: composition
    is its rule Clos, [a[s][t] = a[s ∘ t]] (§3.1, p. 11), and the
    identity law its rule Id, [a[id] = a], one of the rules its §3.2
    adds (p. 17); the laws at a lifted or a single substitution are
    equations derived with the rules its §3.2 adds (pp. 17–18). The
    substitutions of that calculus are terms, not functions, so the laws
    by which a substitution acts only through its values have no
    counterpart there.

    System: CartesianInterval. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval Require Export Syntax.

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
