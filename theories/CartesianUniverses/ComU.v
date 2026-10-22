(** The right side of the composition of C4's universes: the paper's
    Glue type along a system of codes over [α ∨ r = r'], with the
    equivalence [e] that transports the identity's along the line of
    [coe], and their laws under the three substitutions.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.12 (the composition of the universe, p. 450).

    The paper composes in the universe [U] from [r] to [r'] a tube
    [α ↦ z.T] on a base [B] as
    [Glue [α ↦ (T⟨r'/z⟩, (λx.coe^{z:r'→r}_T(x), e)), r = r' ↦ (B, (λx.x, e'))] (B)],
    with [e'] the proof that the identity is an equivalence
    ([IdentityEquiv.v]) and
    [e := coe^{z:r'→r}_{isEquiv(λx.coe^{z:r'→z}_T(x))}(e')]. Here [T] is
    a line of codes [t] along [z], the dimension index 0, as the tube of
    [com] is (Syntax.v), [B] a code [b], and the types are their
    decodings [TEl t] and [TEl b]; the system is a [tsplit], of codes
    and of equivalences, which a code of a Glue type can take though a
    type cannot (Syntax.v).

    System: CartesianUniverses. Layer: syntax.
    Dependencies: CartesianUniverses.IdentityEquiv.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export IdentityEquiv.

(** * The composition of the universe *)

(** [λx.coe^{z:r→r'}_{El t}(x)], for a line of codes [t] along [z],
    the dimension index 0. *)
Definition coe_fun (t : tm) (r r' : dim) : tm :=
  lam (coe (TEl (tm_ren S t)) r r' (var 0)).

(** The paper's [e := coe^{z:r'→r}_{isEquiv(λx.coe^{z:r'→z}_T(x))}(e')]:
    under the outer [z], index 0, the inner coercion's line takes its
    own [z] as index 0 and the outer one as index 1. *)
Definition coe_is_equiv (t : tm) (r r' : dim) : tm :=
  coe (is_equiv (TEl (tm_dshift (tm_dsubst1 r' t))) (TEl t)
         (coe_fun (tm_dsubst (dup dshift) t) (dshift_dim r') (dvar 0)))
    r' r (id_is_equiv (TEl (tm_dsubst1 r' t))).

(** The right side of the paper's equation for [com] in the universe
    (§2.12, p. 450):
    [Glue [α ↦ (T⟨r'/z⟩, (λx.coe^{z:r'→r}_T(x), e)), r = r' ↦ (B, (λx.x, e'))] (B)],
    for a line of codes [t] along [z], the dimension index 0, under
    [α], and a code [b]. *)
Definition com_u (r r' : dim) (a : cof) (t b : tm) : tm :=
  cglue (cor a (ceq r r'))
    (tsplit a (tm_dsubst1 r' t) (ceq r r') b)
    (tsplit a (pair (coe_fun t r' r) (coe_is_equiv t r r')) (ceq r r')
       (id_equiv (TEl b)))
    b.

(** * Laws under the three substitutions *)

Lemma tm_dsubst_coe_fun sigma t r r' :
  tm_dsubst sigma (coe_fun t r r')
  = coe_fun (tm_dsubst (dup sigma) t) (dsubst sigma r) (dsubst sigma r').
Proof. unfold coe_fun, coe; cbn [tm_dsubst ty_dsubst csubst]; now rewrite tm_dsubst_ren. Qed.

Lemma tm_ren_coe_fun xi t r r' :
  tm_ren xi (coe_fun t r r') = coe_fun (tm_ren xi t) r r'.
Proof. unfold coe_fun, coe; cbn [tm_ren ty_ren]; now rewrite tm_ren_up_shift. Qed.

Lemma tm_subst_coe_fun tau t r r' :
  tm_subst tau (coe_fun t r r') = coe_fun (tm_subst (dlift tau) t) r r'.
Proof.
  unfold coe_fun, coe; cbn [tm_subst ty_subst].
  now rewrite (tm_subst_ext _ _ _ (fun n => eq_sym (up_dlift tau n))),
    tm_subst_up_shift.
Qed.

Lemma tm_dsubst_coe_is_equiv sigma t r r' :
  tm_dsubst sigma (coe_is_equiv t r r')
  = coe_is_equiv (tm_dsubst (dup sigma) t) (dsubst sigma r) (dsubst sigma r').
Proof.
  unfold coe_is_equiv, coe; cbn [tm_dsubst ty_dsubst csubst].
  rewrite ty_dsubst_is_equiv, tm_dsubst_id_is_equiv, tm_dsubst_coe_fun;
    cbn [ty_dsubst csubst].
  rewrite tm_dsubst_up_shift, !tm_dsubst_dsubst1, dsubst_up_shift.
  rewrite !tm_dsubst_comp, (tm_dsubst_ext t _ _ (dup_shift_comp sigma)).
  reflexivity.
Qed.

Lemma tm_ren_coe_is_equiv xi t r r' :
  tm_ren xi (coe_is_equiv t r r') = coe_is_equiv (tm_ren xi t) r r'.
Proof.
  unfold coe_is_equiv, coe; cbn [tm_ren ty_ren].
  rewrite ty_ren_is_equiv, tm_ren_id_is_equiv, tm_ren_coe_fun; cbn [ty_ren].
  now rewrite tm_ren_dshift, !tm_ren_dsubst1, <- tm_dsubst_ren.
Qed.

Lemma tm_subst_coe_is_equiv tau t r r' :
  tm_subst tau (coe_is_equiv t r r') = coe_is_equiv (tm_subst (dlift tau) t) r r'.
Proof.
  unfold coe_is_equiv, coe; cbn [tm_subst ty_subst].
  rewrite ty_subst_is_equiv, tm_subst_id_is_equiv, tm_subst_coe_fun; cbn [ty_subst].
  rewrite tm_subst_dshift, !tm_subst_dsubst1, tm_dsubst_subst.
  now rewrite (tm_subst_ext _ _ _ (dlift_dup_shift tau)).
Qed.

Lemma tm_dsubst_com_u sigma r r' a t b :
  tm_dsubst sigma (com_u r r' a t b)
  = com_u (dsubst sigma r) (dsubst sigma r') (csubst sigma a)
      (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
Proof.
  unfold com_u; cbn [tm_dsubst csubst].
  now rewrite tm_dsubst_coe_fun, tm_dsubst_coe_is_equiv, tm_dsubst_id_equiv,
    tm_dsubst_dsubst1.
Qed.

Lemma tm_ren_com_u xi r r' a t b :
  tm_ren xi (com_u r r' a t b) = com_u r r' a (tm_ren xi t) (tm_ren xi b).
Proof.
  unfold com_u; cbn [tm_ren].
  now rewrite tm_ren_coe_fun, tm_ren_coe_is_equiv, tm_ren_id_equiv, tm_ren_dsubst1.
Qed.

Lemma tm_subst_com_u tau r r' a t b :
  tm_subst tau (com_u r r' a t b)
  = com_u r r' a (tm_subst (dlift tau) t) (tm_subst tau b).
Proof.
  unfold com_u; cbn [tm_subst].
  now rewrite tm_subst_coe_fun, tm_subst_coe_is_equiv, tm_subst_id_equiv,
    tm_subst_dsubst1.
Qed.
