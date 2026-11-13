(** Laws of the instances of a cubical rung's types and terms, a
    substitution of dimensions followed by one of terms, over any
    cubical rung's syntax: pointwise equal substitutions extended by
    one term, and an instance renamed, substituted or instantiated
    again is an instance at the composite substitutions. A module type
    [SubstInstancesSyntax] holds C1a's dimension terms and their
    composition, the row's syntax, and the computations and laws the
    proofs use; a functor [Make] over it proves the five laws. A rung's
    `RowSubstInstances.v` gives the fields, and its `SubstInstances.v`
    includes [Make] at that row.

    Source: Written here, for the shared cubical library; the laws and
    their proofs are those of C1c's to C3's [SubstInstances.v]
    (CartesianPiSigma, CartesianGlue, CartesianCircle), which follow the
    composition laws of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
    and Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.6 (term substitution, and its composition with dimension
    substitution, p. 441), in the σ-calculus form of Abadi, Cardelli,
    Curien and Lévy (Explicit Substitutions, JFP 1991, the authors'
    version of 31 May 1991), whose rule Clos is the composition
    [a[s][t] = a[s ∘ t]] (§3.1, p. 11); the computations of [scons] are
    fields, and the conjunctions [dsubst_subst_all] and [ren_subst_all]
    are taken through their term halves. The module type and functor
    follow the reuse pilot (`docs/experiments/cubical-reuse.md`,
    "Variant (b)").

    System: LibCubical. Layer: syntax.

    License: MIT. *)

(** C1a's dimension terms and their composition, the row's syntax,
    the computations of [scons] the row proves by [eq_refl], and the
    laws of the row's substitutions. *)
Module Type SubstInstancesSyntax.
  Parameter Inline dim : Type.
  Parameter Inline dcomp : (nat -> dim) -> (nat -> dim) -> nat -> dim.
  Parameter Inline ty tm : Type.
  Parameter Inline scons : tm -> (nat -> tm) -> nat -> tm.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline ty_subst : (nat -> tm) -> ty -> ty.
  Parameter Inline tm_subst : (nat -> tm) -> tm -> tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.

  (** ** Computations *)
  Parameter Inline scons_0 : forall u sigma, scons u sigma 0 = u.
  Parameter Inline scons_S : forall u sigma n, scons u sigma (S n) = sigma n.

  (** ** The row's laws of substitutions *)
  Parameter Inline ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (dcomp sigma tau) A.
  Parameter Inline tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (dcomp sigma tau) t.
  Parameter Inline ty_ren_subst : forall A xi tau,
    ty_ren xi (ty_subst tau A) = ty_subst (fun n => tm_ren xi (tau n)) A.
  Parameter Inline tm_ren_subst : forall t xi tau,
    tm_ren xi (tm_subst tau t) = tm_subst (fun n => tm_ren xi (tau n)) t.
  Parameter Inline ty_dsubst_subst : forall A sigma tau,
    ty_dsubst sigma (ty_subst tau A)
    = ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst sigma A).
  Parameter Inline tm_dsubst_subst : forall t sigma tau,
    tm_dsubst sigma (tm_subst tau t)
    = tm_subst (fun n => tm_dsubst sigma (tau n)) (tm_dsubst sigma t).
  Parameter Inline ty_subst_comp : forall A tau rho,
    ty_subst tau (ty_subst rho A) = ty_subst (fun n => tm_subst tau (rho n)) A.
  Parameter Inline tm_subst_comp : forall t tau rho,
    tm_subst tau (tm_subst rho t) = tm_subst (fun n => tm_subst tau (rho n)) t.
End SubstInstancesSyntax.

Module Make (Import R : SubstInstancesSyntax).

(** * Instances *)

(** Pointwise equal substitutions extended by one term. *)
Lemma scons_ext (u : tm) sigma sigma' :
  (forall n, sigma n = sigma' n) -> forall n, scons u sigma n = scons u sigma' n.
Proof. intros H [| n]; rewrite ?scons_0, ?scons_S; [reflexivity | apply H]. Qed.

(** An instance renamed and substituted is an instance. *)
Lemma ty_inst_comp xi zeta' sigma zeta A :
  ty_ren xi (ty_dsubst zeta' (ty_subst sigma (ty_dsubst zeta A)))
  = ty_subst (fun n => tm_ren xi (tm_dsubst zeta' (sigma n))) (ty_dsubst (dcomp zeta' zeta) A).
Proof. rewrite ty_dsubst_subst, ty_ren_subst, ty_dsubst_comp; reflexivity. Qed.

Lemma tm_inst_comp xi zeta' sigma zeta t :
  tm_ren xi (tm_dsubst zeta' (tm_subst sigma (tm_dsubst zeta t)))
  = tm_subst (fun n => tm_ren xi (tm_dsubst zeta' (sigma n))) (tm_dsubst (dcomp zeta' zeta) t).
Proof. rewrite tm_dsubst_subst, tm_ren_subst, tm_dsubst_comp; reflexivity. Qed.

(** An instance of an instance is an instance. *)
Lemma ty_inst_inst sigma' zeta' sigma zeta A :
  ty_subst sigma' (ty_dsubst zeta' (ty_subst sigma (ty_dsubst zeta A)))
  = ty_subst (fun n => tm_subst sigma' (tm_dsubst zeta' (sigma n))) (ty_dsubst (dcomp zeta' zeta) A).
Proof. rewrite ty_dsubst_subst, ty_subst_comp, ty_dsubst_comp; reflexivity. Qed.

Lemma tm_inst_inst sigma' zeta' sigma zeta t :
  tm_subst sigma' (tm_dsubst zeta' (tm_subst sigma (tm_dsubst zeta t)))
  = tm_subst (fun n => tm_subst sigma' (tm_dsubst zeta' (sigma n))) (tm_dsubst (dcomp zeta' zeta) t).
Proof. rewrite tm_dsubst_subst, tm_subst_comp, tm_dsubst_comp; reflexivity. Qed.

End Make.
