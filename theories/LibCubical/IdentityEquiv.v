(** The identity equivalence of any type, with the paper's [isEquiv],
    and their laws under the three substitutions, over any rung's
    syntax. A module type [IdentitySyntax], the names and laws the
    proofs use beyond [LawsSyntax], and a functor [Make] over it and the
    rung's own [Equivalences], [ComGlue] and [ComGlueLaws] modules; a
    rung's `RowLaws.v` gives the fields, and its `IdentityEquiv.v`
    includes [Make] at that row.

    Each proof is the rungs' own, but for one change: where a rung's
    proof computes a substitution with [cbn], or [now] closes a goal by
    computing one, here [comp] rewrites with the computation rules
    until none applies.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (contractible types, homotopy fibers and
    equivalences, pp. 442–443) and §2.12 (p. 450), whose [e'] the
    identity equivalence's proof is; the definitions and lemmas of C4's
    and C5's [IdentityEquiv.v], and the module types and functors of
    the reuse pilot (`docs/experiments/cubical-reuse.md`,
    "`ComGlueLaws.v` whole, with `ComGlue.v`").

    The centre of the fiber over [b] is [(b, Λ_.b)]. Its path to an
    element [(t, p)] is [Λi.(q i, Λk.q' i k)], where [q' i k] composes
    from [1] to [k] the tube [i = 0 ↦ j.b, i = 1 ↦ j.p j] on the base
    [b], and [q i] is [q' i 0].

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibRen Require Import Renamings.
From Loquat.LibCubical Require Equivalences ComGlue ComGlueLawsSyntax ComGlueLaws.

(** The names and laws beyond [LawsSyntax]: the function former, the
    weakening of a dimension term, and the clauses and laws the proofs
    compute by. *)
Module Type IdentitySyntax.
  Include Loquat.LibCubical.ComGlueLawsSyntax.LawsSyntax.

  Parameter Inline lam : tm -> tm.
  Parameter Inline dshift_dim : dim -> dim.

  Parameter Inline dup_S : forall sigma n, dup sigma (S n) = dshift_dim (sigma n).
  Parameter Inline dshift_dim_dvar : forall n, dshift_dim (dvar n) = dvar (S n).
  Parameter Inline dlift_def : forall tau n, dlift tau n = tm_dshift (tau n).
  Parameter Inline tm_dshift_var : forall n, tm_dshift (var n) = var n.
  Parameter Inline tm_dsubst_lam : forall sigma t,
    tm_dsubst sigma (lam t) = lam (tm_dsubst sigma t).
  Parameter Inline tm_ren_lam : forall xi t,
    tm_ren xi (lam t) = lam (tm_ren (up_ren xi) t).
  Parameter Inline tm_subst_lam : forall tau t,
    tm_subst tau (lam t) = lam (tm_subst (up tau) t).

  Parameter Inline dsubst_up_shift : forall sigma r,
    dsubst (dup sigma) (dshift_dim r) = dshift_dim (dsubst sigma r).
End IdentitySyntax.

Module Make (Import R : IdentitySyntax)
  (Import E : Loquat.LibCubical.Equivalences.EquivDefs R)
  (Import G : Loquat.LibCubical.ComGlue.GlueDefs R E)
  (Import L : Loquat.LibCubical.ComGlueLaws.LawsDefs R E G).

(** What [cbn] computes in the rungs' proofs: each substitution at
    each former, until none applies. *)
Local Ltac comp :=
  repeat progress rewrite ?hcom_def, ?dsubst_d0, ?dsubst_d1, ?dsubst_dvar, ?dup_0,
    ?dup_S, ?dshift_dim_dvar, ?dlift_def, ?tm_dshift_var,
    ?csubst_ceq, ?csubst_cor, ?up_0, ?up_S,
    ?ty_dsubst_TSigma, ?ty_dsubst_TPi, ?ty_dsubst_TPath, ?tm_dsubst_var,
    ?tm_dsubst_pair, ?tm_dsubst_snd, ?tm_dsubst_lam,
    ?tm_dsubst_plam, ?tm_dsubst_papp, ?tm_dsubst_com, ?tm_dsubst_tsplit,
    ?ty_ren_TSigma, ?ty_ren_TPi, ?tm_ren_var, ?tm_ren_lam,
    ?tm_ren_pair, ?tm_ren_snd, ?tm_ren_plam, ?tm_ren_papp,
    ?tm_ren_com, ?tm_ren_tsplit,
    ?ty_subst_TSigma, ?ty_subst_TPi, ?tm_subst_var, ?tm_subst_lam,
    ?tm_subst_pair, ?tm_subst_snd, ?tm_subst_plam, ?tm_subst_papp,
    ?tm_subst_com, ?tm_subst_tsplit.

(** * The identity equivalence *)

(** The identity function. *)
Definition id_fun : tm := lam (var 0).

(** [q' i k] for the fiber's element [y] and point [b], the term
    indices 0 and 1, in a type [A]: the composition in [A] from [1] to
    [k] of the tube [i = 0 ↦ j.b, i = 1 ↦ j.p j], with [p] the path of
    [y], on the base [b]; under the composition [j] is the dimension
    index 0. *)
Definition sq_at (A : ty) (i k : dim) : tm :=
  hcom A d1 k (cor (ceq i d0) (ceq i d1))
    (tsplit (ceq (dshift_dim i) d0) (var 1) (ceq (dshift_dim i) d1)
       (papp (snd (var 0)) (dvar 0)))
    (var 1).

(** The centre of the fiber of the identity over the point [b], term
    index 0. *)
Definition centre : tm := pair (var 0) (plam (var 0)).

(** The contraction of the fiber of the identity of [A] over [b], term
    index 0, onto its centre, with [i] and then [k] the dimension
    index 0. *)
Definition contraction (A : ty) : tm :=
  lam (plam (pair (sq_at (ty_dshift (ty_ren S A)) (dvar 0) d0)
               (plam (sq_at (ty_dshift (ty_dshift (ty_ren S A))) (dvar 1) (dvar 0))))).

(** The paper's [isEquiv(f)] (§2.12, p. 450), which it names there
    without defining: [Πb:B.Contractible(HFiber(f, b))], Voevodsky's
    condition for [f : T → B] to be an equivalence (§2.7, p. 443). *)
Definition is_equiv (T B : ty) (f : tm) : ty :=
  TPi B (contractible (hfiber (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0))).

(** The paper's equivalences are a function paired with a proof that it
    is one. *)
Example equiv_is_equiv T B :
  equiv T B = TSigma (TPi T (ty_ren S B)) (is_equiv (ty_ren S T) (ty_ren S B) (var 0)).
Proof. unfold equiv, is_equiv; comp; reflexivity. Qed.

(** The paper's [e'], the proof that the identity of [A] is an
    equivalence, and the identity equivalence. *)
Definition id_is_equiv (A : ty) : tm := lam (pair centre (contraction (ty_ren S A))).

Definition id_equiv (A : ty) : tm := pair id_fun (id_is_equiv A).

(** * Laws under the three substitutions *)

Lemma tm_dsubst_sq_at sigma A i k :
  tm_dsubst sigma (sq_at A i k)
  = sq_at (ty_dsubst sigma A) (dsubst sigma i) (dsubst sigma k).
Proof.
  unfold sq_at; comp.
  rewrite ty_dsubst_up_shift, !dsubst_up_shift; comp; reflexivity.
Qed.

Lemma tm_ren_sq_at xi A i k :
  tm_ren (up_ren (up_ren xi)) (sq_at A i k)
  = sq_at (ty_ren (up_ren (up_ren xi)) A) i k.
Proof. unfold sq_at; comp; rewrite ty_ren_dshift; reflexivity. Qed.

(** The substitution of terms fixes the two variables of [sq_at] under
    the binders of [contraction]. *)
Lemma tm_subst_sq_at tau A i k :
  tau 0 = var 0 -> tau 1 = var 1 ->
  tm_subst tau (sq_at A i k) = sq_at (ty_subst tau A) i k.
Proof.
  intros H0 H1; unfold sq_at; comp.
  rewrite ty_subst_dshift, H0, H1; comp; reflexivity.
Qed.

Lemma tm_dsubst_contraction sigma A :
  tm_dsubst sigma (contraction A) = contraction (ty_dsubst sigma A).
Proof.
  unfold contraction; comp; rewrite !tm_dsubst_sq_at.
  rewrite !ty_dsubst_up_shift, ty_dsubst_ren; comp; reflexivity.
Qed.

Lemma tm_ren_contraction xi A :
  tm_ren (up_ren xi) (contraction A) = contraction (ty_ren (up_ren xi) A).
Proof.
  unfold contraction; comp; rewrite !tm_ren_sq_at.
  rewrite !ty_ren_dshift, ty_ren_up_shift; reflexivity.
Qed.

Lemma tm_subst_contraction tau A :
  tm_subst (up tau) (contraction A) = contraction (ty_subst (up tau) A).
Proof.
  unfold contraction; comp; rewrite !tm_subst_sq_at by (comp; reflexivity).
  rewrite !ty_subst_dshift, ty_subst_up_shift; reflexivity.
Qed.

Lemma ty_dsubst_is_equiv sigma T B f :
  ty_dsubst sigma (is_equiv T B f)
  = is_equiv (ty_dsubst sigma T) (ty_dsubst sigma B) (tm_dsubst sigma f).
Proof.
  unfold is_equiv; comp; rewrite ty_dsubst_contractible, ty_dsubst_hfiber.
  rewrite !ty_dsubst_ren, tm_dsubst_ren; comp; reflexivity.
Qed.

Lemma ty_ren_is_equiv xi T B f :
  ty_ren xi (is_equiv T B f)
  = is_equiv (ty_ren xi T) (ty_ren xi B) (tm_ren xi f).
Proof.
  unfold is_equiv; comp; rewrite ty_ren_contractible, ty_ren_hfiber.
  rewrite !ty_ren_up_shift, tm_ren_up_shift; comp; reflexivity.
Qed.

Lemma ty_subst_is_equiv tau T B f :
  ty_subst tau (is_equiv T B f)
  = is_equiv (ty_subst tau T) (ty_subst tau B) (tm_subst tau f).
Proof.
  unfold is_equiv; comp; rewrite ty_subst_contractible, ty_subst_hfiber.
  rewrite !ty_subst_up_shift, tm_subst_up_shift; comp; reflexivity.
Qed.

Lemma tm_dsubst_id_is_equiv sigma A :
  tm_dsubst sigma (id_is_equiv A) = id_is_equiv (ty_dsubst sigma A).
Proof.
  unfold id_is_equiv, centre; comp.
  rewrite tm_dsubst_contraction, ty_dsubst_ren; reflexivity.
Qed.

Lemma tm_ren_id_is_equiv xi A :
  tm_ren xi (id_is_equiv A) = id_is_equiv (ty_ren xi A).
Proof.
  unfold id_is_equiv, centre; comp.
  rewrite tm_ren_contraction, ty_ren_up_shift; reflexivity.
Qed.

Lemma tm_subst_id_is_equiv tau A :
  tm_subst tau (id_is_equiv A) = id_is_equiv (ty_subst tau A).
Proof.
  unfold id_is_equiv, centre; comp.
  rewrite tm_subst_contraction, ty_subst_up_shift; reflexivity.
Qed.

Lemma tm_dsubst_id_equiv sigma A :
  tm_dsubst sigma (id_equiv A) = id_equiv (ty_dsubst sigma A).
Proof. unfold id_equiv, id_fun; comp; rewrite tm_dsubst_id_is_equiv; reflexivity. Qed.

Lemma tm_ren_id_equiv xi A :
  tm_ren xi (id_equiv A) = id_equiv (ty_ren xi A).
Proof. unfold id_equiv, id_fun; comp; rewrite tm_ren_id_is_equiv; reflexivity. Qed.

Lemma tm_subst_id_equiv tau A :
  tm_subst tau (id_equiv A) = id_equiv (ty_subst tau A).
Proof. unfold id_equiv, id_fun; comp; rewrite tm_subst_id_is_equiv; reflexivity. Qed.

End Make.

(** The definitions and lemmas of [Make] at a row, as a module type, so
    that a functor over it takes a rung's own [IdentityEquiv] module. *)
Module Type IdentityDefs (R : IdentitySyntax)
  (E : Loquat.LibCubical.Equivalences.EquivDefs R)
  (G : Loquat.LibCubical.ComGlue.GlueDefs R E)
  (L : Loquat.LibCubical.ComGlueLaws.LawsDefs R E G).
  Include Make R E G L.
End IdentityDefs.
