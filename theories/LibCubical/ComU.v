(** The right side of the composition of the universes of any rung
    with universes: the paper's Glue type along a system of codes over
    [α ∨ r = r'], with the equivalence [e] that transports the
    identity's along the line of [coe], and their laws under the three
    substitutions. A module type [UniverseSyntax], the names and laws
    the proofs use beyond [IdentitySyntax], and a functor [Make] over it
    and the rung's own [Equivalences], [ComGlue], [ComGlueLaws] and
    [IdentityEquiv] modules; a rung's `RowLaws.v` gives the fields, and
    its `ComU.v` includes [Make] at that row.

    Each proof is the rungs' own, but for one change: where a rung's
    proof computes a substitution with [cbn], or [now] closes a goal by
    computing one, here [comp] rewrites with the computation rules
    until none applies.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.12 (the composition of the universe,
    p. 450); the definitions and lemmas of C4's and C5's [ComU.v], and
    the module types and functors of the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "`ComGlueLaws.v` whole, with
    `ComGlue.v`").

    The paper composes in the universe [U] from [r] to [r'] a tube
    [α ↦ z.T] on a base [B] as
    [Glue [α ↦ (T⟨r'/z⟩, (λx.coe^{z:r'→r}_T(x), e)), r = r' ↦ (B, (λx.x, e'))] (B)],
    with [e'] the proof that the identity is an equivalence
    ([IdentityEquiv.v]) and
    [e := coe^{z':r'→r}_{isEquiv(λx.coe^{z:r'→z'}_T(x))}(e')]. Here [T] is
    a line of codes [t] along [z], the dimension index 0, as the tube of
    [com] is, [B] a code [b], and the types are their decodings [TEl t]
    and [TEl b]; the system is a [tsplit], of codes and of equivalences,
    which a code of a Glue type can take though a type cannot (each
    rung's [Syntax.v]).

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibRen Require Import Renamings.
From Loquat.LibCubical Require Equivalences ComGlue ComGlueLaws IdentityEquiv.

(** The names and laws beyond [IdentitySyntax]: the universe's
    decoding and Glue former, the coercion, and the clauses and laws
    the proofs compute by. *)
Module Type UniverseSyntax.
  Include Loquat.LibCubical.IdentityEquiv.IdentitySyntax.

  Parameter Inline TEl : tm -> ty.
  Parameter Inline cglue : cof -> tm -> tm -> tm -> tm.
  Parameter Inline coe : ty -> dim -> dim -> tm -> tm.
  Parameter Inline dshift : nat -> dim.

  Parameter Inline ty_dsubst_TEl : forall sigma t,
    ty_dsubst sigma (TEl t) = TEl (tm_dsubst sigma t).
  Parameter Inline ty_ren_TEl : forall xi t, ty_ren xi (TEl t) = TEl (tm_ren xi t).
  Parameter Inline ty_subst_TEl : forall tau t,
    ty_subst tau (TEl t) = TEl (tm_subst tau t).
  Parameter Inline tm_dsubst_cglue : forall sigma a t f b,
    tm_dsubst sigma (cglue a t f b)
    = cglue (csubst sigma a) (tm_dsubst sigma t) (tm_dsubst sigma f) (tm_dsubst sigma b).
  Parameter Inline tm_ren_cglue : forall xi a t f b,
    tm_ren xi (cglue a t f b) = cglue a (tm_ren xi t) (tm_ren xi f) (tm_ren xi b).
  Parameter Inline tm_subst_cglue : forall tau a t f b,
    tm_subst tau (cglue a t f b) = cglue a (tm_subst tau t) (tm_subst tau f) (tm_subst tau b).
  Parameter Inline tm_dsubst_coe : forall sigma A r r' b,
    tm_dsubst sigma (coe A r r' b)
    = coe (ty_dsubst (dup sigma) A) (dsubst sigma r) (dsubst sigma r') (tm_dsubst sigma b).
  Parameter Inline tm_ren_coe : forall xi A r r' b,
    tm_ren xi (coe A r r' b) = coe (ty_ren xi A) r r' (tm_ren xi b).
  Parameter Inline tm_subst_coe : forall tau A r r' b,
    tm_subst tau (coe A r r' b) = coe (ty_subst (dlift tau) A) r r' (tm_subst tau b).

  Parameter Inline tm_dsubst_ext : forall t sigma tau,
    (forall n, sigma n = tau n) -> tm_dsubst sigma t = tm_dsubst tau t.
  Parameter Inline tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t.
  Parameter Inline dup_shift_comp : forall sigma n,
    dsubst (dup (dup sigma)) (dup dshift n) = dsubst (dup dshift) (dup sigma n).
  Parameter Inline tm_subst_ext : forall t tau rho,
    (forall n, tau n = rho n) -> tm_subst tau t = tm_subst rho t.
  Parameter Inline up_dlift : forall tau n, up (dlift tau) n = dlift (up tau) n.
  Parameter Inline dlift_dup_shift : forall tau n,
    tm_dsubst (dup dshift) (dlift tau n) = dlift (dlift tau) n.
  Parameter Inline tm_dsubst_subst : forall t sigma tau,
    tm_dsubst sigma (tm_subst tau t)
    = tm_subst (fun n => tm_dsubst sigma (tau n)) (tm_dsubst sigma t).
End UniverseSyntax.

Module Make (Import R : UniverseSyntax)
  (Import E : Loquat.LibCubical.Equivalences.EquivDefs R)
  (Import G : Loquat.LibCubical.ComGlue.GlueDefs R E)
  (Import L : Loquat.LibCubical.ComGlueLaws.LawsDefs R E G)
  (Import I : Loquat.LibCubical.IdentityEquiv.IdentityDefs R E G L).

(** What [cbn] computes in the rungs' proofs: each substitution at
    each former, until none applies. *)
Local Ltac comp :=
  repeat progress rewrite ?dsubst_dvar, ?dup_0, ?up_0,
    ?csubst_ceq, ?csubst_cor, ?ty_dsubst_TEl, ?ty_ren_TEl, ?ty_subst_TEl,
    ?tm_dsubst_var, ?tm_dsubst_pair, ?tm_dsubst_lam, ?tm_dsubst_tsplit,
    ?tm_dsubst_cglue, ?tm_dsubst_coe,
    ?tm_ren_var, ?tm_ren_pair, ?tm_ren_lam, ?tm_ren_tsplit, ?tm_ren_cglue, ?tm_ren_coe,
    ?tm_subst_var, ?tm_subst_pair, ?tm_subst_lam, ?tm_subst_tsplit,
    ?tm_subst_cglue, ?tm_subst_coe.

(** * The composition of the universe *)

(** [λx.coe^{z:r→r'}_{El t}(x)], for a line of codes [t] along [z],
    the dimension index 0. *)
Definition coe_fun (t : tm) (r r' : dim) : tm :=
  lam (coe (TEl (tm_ren S t)) r r' (var 0)).

(** The paper's [e := coe^{z':r'→r}_{isEquiv(λx.coe^{z:r'→z'}_T(x))}(e')]:
    under [z'], index 0, the inner coercion's line takes its own [z]
    as index 0 and [z'] as index 1. *)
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
Proof. unfold coe_fun; comp; rewrite tm_dsubst_ren; reflexivity. Qed.

Lemma tm_ren_coe_fun xi t r r' :
  tm_ren xi (coe_fun t r r') = coe_fun (tm_ren xi t) r r'.
Proof. unfold coe_fun; comp; rewrite tm_ren_up_shift; reflexivity. Qed.

Lemma tm_subst_coe_fun tau t r r' :
  tm_subst tau (coe_fun t r r') = coe_fun (tm_subst (dlift tau) t) r r'.
Proof.
  unfold coe_fun; comp.
  rewrite (tm_subst_ext _ _ _ (fun n => eq_sym (up_dlift tau n))), tm_subst_up_shift.
  reflexivity.
Qed.

Lemma tm_dsubst_coe_is_equiv sigma t r r' :
  tm_dsubst sigma (coe_is_equiv t r r')
  = coe_is_equiv (tm_dsubst (dup sigma) t) (dsubst sigma r) (dsubst sigma r').
Proof.
  unfold coe_is_equiv; comp.
  rewrite ty_dsubst_is_equiv, tm_dsubst_id_is_equiv, tm_dsubst_coe_fun; comp.
  rewrite tm_dsubst_up_shift, !tm_dsubst_dsubst1, dsubst_up_shift.
  rewrite !tm_dsubst_comp, (tm_dsubst_ext t _ _ (dup_shift_comp sigma)).
  reflexivity.
Qed.

Lemma tm_ren_coe_is_equiv xi t r r' :
  tm_ren xi (coe_is_equiv t r r') = coe_is_equiv (tm_ren xi t) r r'.
Proof.
  unfold coe_is_equiv; comp.
  rewrite ty_ren_is_equiv, tm_ren_id_is_equiv, tm_ren_coe_fun; comp.
  rewrite tm_ren_dshift, !tm_ren_dsubst1, <- tm_dsubst_ren; reflexivity.
Qed.

Lemma tm_subst_coe_is_equiv tau t r r' :
  tm_subst tau (coe_is_equiv t r r') = coe_is_equiv (tm_subst (dlift tau) t) r r'.
Proof.
  unfold coe_is_equiv; comp.
  rewrite ty_subst_is_equiv, tm_subst_id_is_equiv, tm_subst_coe_fun; comp.
  rewrite tm_subst_dshift, !tm_subst_dsubst1, tm_dsubst_subst.
  rewrite (tm_subst_ext _ _ _ (dlift_dup_shift tau)); reflexivity.
Qed.

Lemma tm_dsubst_com_u sigma r r' a t b :
  tm_dsubst sigma (com_u r r' a t b)
  = com_u (dsubst sigma r) (dsubst sigma r') (csubst sigma a)
      (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
Proof.
  unfold com_u; comp.
  rewrite tm_dsubst_coe_fun, tm_dsubst_coe_is_equiv, tm_dsubst_id_equiv,
    tm_dsubst_dsubst1; comp; reflexivity.
Qed.

Lemma tm_ren_com_u xi r r' a t b :
  tm_ren xi (com_u r r' a t b) = com_u r r' a (tm_ren xi t) (tm_ren xi b).
Proof.
  unfold com_u; comp.
  rewrite tm_ren_coe_fun, tm_ren_coe_is_equiv, tm_ren_id_equiv, tm_ren_dsubst1;
    comp; reflexivity.
Qed.

Lemma tm_subst_com_u tau r r' a t b :
  tm_subst tau (com_u r r' a t b)
  = com_u r r' a (tm_subst (dlift tau) t) (tm_subst tau b).
Proof.
  unfold com_u; comp.
  rewrite tm_subst_coe_fun, tm_subst_coe_is_equiv, tm_subst_id_equiv,
    tm_subst_dsubst1; comp; reflexivity.
Qed.

End Make.
