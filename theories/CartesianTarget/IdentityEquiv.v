(** The identity equivalence of any type of C5, with the paper's
    [isEquiv], and their laws under the three substitutions.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (contractible types, homotopy fibers and
    equivalences, pp. 442–443) and §2.12 (p. 450), whose [e'] the
    identity equivalence's proof is; the contraction of the fibers of
    the identity is C3's at bool ([IdentityFibers.v], CartesianCircle)
    at any type; C4's [IdentityEquiv.v] (CartesianUniverses), over C5's
    terms.

    The centre of the fiber over [b] is [(b, Λ_.b)]. Its path to an
    element [(t, p)] is [Λi.(q i, Λk.q' i k)], where [q' i k] composes
    from [1] to [k] the tube [i = 0 ↦ j.b, i = 1 ↦ j.p j] on the base
    [b], and [q i] is [q' i 0], as in C3's file.

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianTarget Require Export ComGlueLaws.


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

(** At [bool], the contraction is C3's, whose compositions are in
    [bool]. *)
Example contraction_bool :
  contraction TBool
  = lam (plam (pair (sq_at TBool (dvar 0) d0) (plam (sq_at TBool (dvar 1) (dvar 0))))).
Proof. reflexivity. Qed.

(** The paper's [isEquiv(f)] (§2.12, p. 450), which it names there
    without defining: [Πb:B.Contractible(HFiber(f, b))], Voevodsky's
    condition for [f : T → B] to be an equivalence (§2.7, p. 443). *)
Definition is_equiv (T B : ty) (f : tm) : ty :=
  TPi B (contractible (hfiber (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0))).

(** The paper's equivalences are a function paired with a proof that it
    is one. *)
Example equiv_is_equiv T B :
  equiv T B = TSigma (TPi T (ty_ren S B)) (is_equiv (ty_ren S T) (ty_ren S B) (var 0)).
Proof. reflexivity. Qed.

(** The paper's [e'], the proof that the identity of [A] is an
    equivalence, and the identity equivalence. *)
Definition id_is_equiv (A : ty) : tm := lam (pair centre (contraction (ty_ren S A))).

Definition id_equiv (A : ty) : tm := pair id_fun (id_is_equiv A).

(** * Laws under the three substitutions *)

Lemma tm_dsubst_sq_at sigma A i k :
  tm_dsubst sigma (sq_at A i k)
  = sq_at (ty_dsubst sigma A) (dsubst sigma i) (dsubst sigma k).
Proof.
  unfold sq_at, hcom; cbn [tm_dsubst csubst dsubst].
  now rewrite ty_dsubst_up_shift, !dsubst_up_shift.
Qed.

Lemma tm_ren_sq_at xi A i k :
  tm_ren (up_ren (up_ren xi)) (sq_at A i k)
  = sq_at (ty_ren (up_ren (up_ren xi)) A) i k.
Proof. unfold sq_at, hcom; cbn; now rewrite ty_ren_dshift. Qed.

(** The substitution of terms fixes the two variables of [sq_at] under
    the binders of [contraction]. *)
Lemma tm_subst_sq_at tau A i k :
  tau 0 = var 0 -> tau 1 = var 1 ->
  tm_subst tau (sq_at A i k) = sq_at (ty_subst tau A) i k.
Proof.
  intros H0 H1; unfold sq_at, hcom; cbn [tm_subst ty_subst].
  rewrite ty_subst_dshift; unfold dlift; cbv beta; now rewrite H0, H1.
Qed.

Lemma tm_dsubst_contraction sigma A :
  tm_dsubst sigma (contraction A) = contraction (ty_dsubst sigma A).
Proof.
  unfold contraction; cbn [tm_dsubst]; rewrite !tm_dsubst_sq_at.
  now rewrite !ty_dsubst_up_shift, ty_dsubst_ren.
Qed.

Lemma tm_ren_contraction xi A :
  tm_ren (up_ren xi) (contraction A) = contraction (ty_ren (up_ren xi) A).
Proof.
  unfold contraction; cbn [tm_ren]; rewrite !tm_ren_sq_at.
  now rewrite !ty_ren_dshift, ty_ren_up_shift.
Qed.

Lemma tm_subst_contraction tau A :
  tm_subst (up tau) (contraction A) = contraction (ty_subst (up tau) A).
Proof.
  unfold contraction; cbn [tm_subst]; rewrite !tm_subst_sq_at by reflexivity.
  now rewrite !ty_subst_dshift, ty_subst_up_shift.
Qed.

Lemma ty_dsubst_is_equiv sigma T B f :
  ty_dsubst sigma (is_equiv T B f)
  = is_equiv (ty_dsubst sigma T) (ty_dsubst sigma B) (tm_dsubst sigma f).
Proof.
  unfold is_equiv; cbn [ty_dsubst]; rewrite ty_dsubst_contractible, ty_dsubst_hfiber.
  now rewrite !ty_dsubst_ren, tm_dsubst_ren.
Qed.

Lemma ty_ren_is_equiv xi T B f :
  ty_ren xi (is_equiv T B f)
  = is_equiv (ty_ren xi T) (ty_ren xi B) (tm_ren xi f).
Proof.
  unfold is_equiv; cbn [ty_ren]; rewrite ty_ren_contractible, ty_ren_hfiber.
  now rewrite !ty_ren_up_shift, tm_ren_up_shift.
Qed.

Lemma ty_subst_is_equiv tau T B f :
  ty_subst tau (is_equiv T B f)
  = is_equiv (ty_subst tau T) (ty_subst tau B) (tm_subst tau f).
Proof.
  unfold is_equiv; cbn [ty_subst]; rewrite ty_subst_contractible, ty_subst_hfiber.
  now rewrite !ty_subst_up_shift, tm_subst_up_shift.
Qed.

Lemma tm_dsubst_id_is_equiv sigma A :
  tm_dsubst sigma (id_is_equiv A) = id_is_equiv (ty_dsubst sigma A).
Proof.
  unfold id_is_equiv; cbn [tm_dsubst]; now rewrite tm_dsubst_contraction, ty_dsubst_ren.
Qed.

Lemma tm_ren_id_is_equiv xi A :
  tm_ren xi (id_is_equiv A) = id_is_equiv (ty_ren xi A).
Proof.
  unfold id_is_equiv; cbn [tm_ren]; now rewrite tm_ren_contraction, ty_ren_up_shift.
Qed.

Lemma tm_subst_id_is_equiv tau A :
  tm_subst tau (id_is_equiv A) = id_is_equiv (ty_subst tau A).
Proof.
  unfold id_is_equiv; cbn [tm_subst]; now rewrite tm_subst_contraction, ty_subst_up_shift.
Qed.

Lemma tm_dsubst_id_equiv sigma A :
  tm_dsubst sigma (id_equiv A) = id_equiv (ty_dsubst sigma A).
Proof. unfold id_equiv; cbn [tm_dsubst]; now rewrite tm_dsubst_id_is_equiv. Qed.

Lemma tm_ren_id_equiv xi A :
  tm_ren xi (id_equiv A) = id_equiv (ty_ren xi A).
Proof. unfold id_equiv; cbn [tm_ren]; now rewrite tm_ren_id_is_equiv. Qed.

Lemma tm_subst_id_equiv tau A :
  tm_subst tau (id_equiv A) = id_equiv (ty_subst tau A).
Proof. unfold id_equiv; cbn [tm_subst]; now rewrite tm_subst_id_is_equiv. Qed.
