(** Valuations of dimension variables in the points 0 and 1: the
    substitution of the constants [d0] and [d1] that a valuation gives,
    the value of a dimension term, a decision of the satisfaction of a
    cofibration, and the valuations that satisfy a formula context,
    with their laws.

    Source: Written here, for the models over the points 0 and 1 of the
    consistency proofs of C1b and C1c, which shared these until they
    moved here; satisfaction is that of [Semantics.v], the cube model of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.4
    (pp. 437–439), read at substitutions of constants.

    System: CartesianInterval. Layer: semantic metatheory.
    Dependencies: CartesianInterval.Semantics, CartesianInterval.Unify,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Export Semantics Unify.
Import ListNotations.

(** * Valuations *)

(** The points of the interval. *)
Definition bdim (z : bool) : dim := if z then d1 else d0.

(** The substitution of constants that a valuation gives. *)
Definition dval (rho : nat -> bool) (n : nat) : dim := bdim (rho n).

Definition deval (rho : nat -> bool) (r : dim) : bool :=
  match r with
  | d0 => false
  | d1 => true
  | dvar n => rho n
  end.

Definition bcons (z : bool) (rho : nat -> bool) (n : nat) : bool :=
  match n with
  | 0 => z
  | S m => rho m
  end.

Lemma dsubst_dval rho r : dsubst (dval rho) r = bdim (deval rho r).
Proof. now destruct r. Qed.

Lemma bdim_inj z z' : bdim z = bdim z' -> z = z'.
Proof. now destruct z, z'. Qed.

Lemma deval_dsubst rho sigma r :
  deval rho (dsubst sigma r) = deval (fun n => deval rho (sigma n)) r.
Proof. now destruct r. Qed.

Lemma deval_shift z rho r : deval (bcons z rho) (dshift_dim r) = deval rho r.
Proof. now destruct r. Qed.

Lemma bcons_ext z rho rho' :
  (forall n, rho n = rho' n) -> forall n, bcons z rho n = bcons z rho' n.
Proof. intros H [|n]; simpl; auto. Qed.

Lemma bcons_dup z rho sigma n :
  deval (bcons z rho) (dup sigma n) = bcons z (fun m => deval rho (sigma m)) n.
Proof. destruct n; simpl; [reflexivity | apply deval_shift]. Qed.

Lemma dval_bcons z rho n :
  dsubst (dscons (bdim z) dvar) (dup (dval rho) n) = dval (bcons z rho) n.
Proof. destruct n as [|n]; [reflexivity | unfold dval; cbn; now destruct (rho n)]. Qed.

(** * Satisfaction at a valuation *)

(** Decide [sat], for any substitution. *)
Fixpoint satb (sigma : nat -> dim) (a : cof) : bool :=
  match a with
  | ceq r s => dim_eqb (dsubst sigma r) (dsubst sigma s)
  | cor a b => satb sigma a || satb sigma b
  | call a => satb (dup sigma) a
  end.

Lemma satb_spec sigma a : satb sigma a = true <-> sat sigma a.
Proof.
  revert sigma; induction a; intros sigma; simpl.
  - apply dim_eqb_spec.
  - rewrite orb_true_iff, IHa1, IHa2; reflexivity.
  - apply IHa.
Qed.

Lemma sat_satb rho a : sat (dval rho) a <-> satb (dval rho) a = true.
Proof. symmetry; apply satb_spec. Qed.

Lemma satb_ext sigma tau a :
  (forall n, sigma n = tau n) -> satb sigma a = satb tau a.
Proof.
  intros H; apply eq_true_iff_eq; rewrite !satb_spec; now apply sat_ext.
Qed.

Lemma satb_csubst rho sigma a :
  satb (dval rho) (csubst sigma a) = satb (dval (fun n => deval rho (sigma n))) a.
Proof.
  apply eq_true_iff_eq; rewrite !satb_spec, sat_csubst; apply sat_ext.
  intros n; apply dsubst_dval.
Qed.

Lemma satb_shift z rho a :
  satb (dval (bcons z rho)) (cshift a) = satb (dval rho) a.
Proof. unfold cshift; rewrite satb_csubst; now apply satb_ext. Qed.

Lemma sat_shift_bcons z rho a :
  sat (dval (bcons z rho)) (cshift a) <-> sat (dval rho) a.
Proof. unfold cshift; rewrite sat_csubst; apply sat_ext; reflexivity. Qed.

Lemma sat_dval_closed rho a : sat dvar (csubst (dval rho) a) <-> sat (dval rho) a.
Proof.
  rewrite sat_csubst; apply sat_ext; intros n; apply dsubst_id.
Qed.

(** An entailed equation of dimensions holds at every valuation. *)
Lemma sat_ceq rho r s : sat (dval rho) (ceq r s) -> deval rho r = deval rho s.
Proof. simpl; rewrite !dsubst_dval; apply bdim_inj. Qed.

(** * Valuations of formula contexts *)

(** [ρ] satisfies the cofibrations [φ]. *)
Definition scof (phi : list cof) (rho : nat -> bool) : Prop :=
  forall c, In c phi -> sat (dval rho) c.

Lemma scof_entails phi a rho : entails phi a -> scof phi rho -> sat (dval rho) a.
Proof. intros H Hs; exact (entails_sound _ _ H _ Hs). Qed.

Lemma scof_cbot phi rho : entails phi cbot -> scof phi rho -> False.
Proof. intros H Hs; discriminate (scof_entails _ _ _ H Hs). Qed.

Lemma deval_entails phi rho r r' :
  entails phi (ceq r r') -> scof phi rho -> deval rho r = deval rho r'.
Proof. intros H Hs; exact (sat_ceq _ _ _ (scof_entails _ _ _ H Hs)). Qed.

Lemma scof_cons phi a rho : sat (dval rho) a -> scof phi rho -> scof (a :: phi) rho.
Proof. intros Ha Hs c [<- | Hc]; auto. Qed.

Lemma scof_shift phi z rho : scof phi rho -> scof (cshift_ctx phi) (bcons z rho).
Proof.
  intros Hs c Hc; unfold cshift_ctx in Hc; apply in_map_iff in Hc as (c' & <- & Hc).
  apply sat_shift_bcons, Hs, Hc.
Qed.

Lemma scof_cons_shift phi a z rho :
  sat (dval rho) a -> scof phi rho ->
  scof (cshift a :: cshift_ctx phi) (bcons z rho).
Proof.
  intros Ha H; apply scof_cons; [now apply sat_shift_bcons | now apply scof_shift].
Qed.

(** * Satisfaction decided *)

Lemma sat_dec sigma a : sat sigma a \/ ~ sat sigma a.
Proof.
  destruct (satb sigma a) eqn:E; [left; apply satb_spec, E |].
  right; intros H; apply satb_spec in H; congruence.
Qed.

Lemma sat_cbot : ~ sat dvar cbot.
Proof. discriminate. Qed.

Lemma sat_ctop : sat dvar ctop.
Proof. reflexivity. Qed.
