(** The right side of the paper's equation for [com] in Glue types,
    built in its steps, over any rung's syntax: the fiber of an element
    of a Glue type, the extension of a partial element of a
    contractible type, weak glue, the incoherent composition, and its
    alignment. A functor over the module type [GlueSyntax], the names
    its definitions use, and the rung's equivalences; a rung's `Row.v`
    binds the names to its own, and its `ComGlue.v` includes [Make] at
    that row and its `Equivalences` module.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 ([contr_extend_partial] and [adjust_com],
    pp. 442–443) and §2.11 (the Kan operation of Glue types,
    pp. 448–449); the definitions of C2's to C5's [ComGlue.v],
    unchanged, and the module types and functor of the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    The paper's line of Glue types is [z : 𝕀 ⊢ Glue (α ↦ (T, f)) (B)];
    here [α], [T], [f] and [B] take [z] as their dimension index 0, as
    the line of [com] does, and the composition goes from [r] to [r']
    (the paper's [s] and [s']), with tube [c ↦ z.t] (the paper's
    [β ↦ z.u]) and base [b] (the paper's [v]). Each step takes the
    cofibration and the equivalence that its [unglue] carries.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical Require Equivalences.

(** The names the definitions use, beyond those of the equivalences. *)
Module Type GlueSyntax.
  Include Loquat.LibCubical.Equivalences.EquivSyntax.
  Parameter Inline dim cof : Type.
  Parameter Inline d0 d1 : dim.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline ceq : dim -> dim -> cof.
  Parameter Inline cor : cof -> cof -> cof.
  Parameter Inline call : cof -> cof.
  Parameter Inline cshift : cof -> cof.
  Parameter Inline csubst1 : dim -> cof -> cof.
  Parameter Inline pair : tm -> tm -> tm.
  Parameter Inline snd : tm -> tm.
  Parameter Inline plam : tm -> tm.
  Parameter Inline papp : tm -> dim -> tm.
  Parameter Inline com : ty -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline tsplit : cof -> tm -> cof -> tm -> tm.
  Parameter Inline glue unglue : cof -> tm -> tm -> tm.
  Parameter Inline tm_dshift : tm -> tm.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline tm_dsubst1 : dim -> tm -> tm.
  Parameter Inline hcom : ty -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline fill : ty -> dim -> cof -> tm -> tm -> tm.
End GlueSyntax.

Module Make (Import R : GlueSyntax)
  (Import E : Loquat.LibCubical.Equivalences.EquivDefs R).

(** * Fibers and contractible types *)

(** The paper's [glue_to_fiber(g) := (g, Λ_.unglue(g))] (p. 448): under
    [α], an element [g] of [Glue (α ↦ (T, f)) (B)] is in the homotopy
    fiber of [f] over [unglue(g)]. *)
Definition glue_to_fiber (a : cof) (f g : tm) : tm :=
  pair g (plam (tm_dshift (unglue a f g))).

(** The paper's [contr_extend_partial(β.x)
    := com^{z:0→1}_A (β ↦ z.snd(c) x z) (fst(c))] (§2.7, p. 442): a
    contraction [c] of [A] extends the partial element [β ↦ x] of [A]
    to a total one. *)
Definition contr_extend (A : ty) (c : tm) (b : cof) (x : tm) : tm :=
  hcom A d0 d1 b (papp (app (tm_dshift (snd c)) (tm_dshift x)) (dvar 0))
    (fst c).

(** * Weak glue *)

(** The paper's [wglue (α ↦ h) (b) (β ↦ g)
    := glue (α ↦ fst(h)) (com^{_:1→0}_B [α ↦ x.snd(h) x, β ↦ _.unglue(g)] (b))]
    (p. 448), for [h] under [α] in the homotopy fiber of [f] over [b]
    and [g] under [β] in the Glue type. *)
Definition wglue (a : cof) (f : tm) (B : ty) (h b : tm) (c : cof) (g : tm)
  : tm :=
  glue a (fst h)
    (hcom B d1 d0 (cor a c)
       (tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0))
          (cshift c) (tm_dshift (unglue a f g)))
       b).

(** * The incoherent composition *)

(** The paper's [icom^{z:s→s'}_G (β ↦ z.u) v
    := wglue (α⟨s'/z⟩ ↦ c) (b') [β ↦ u⟨s'/z⟩, s = s' ↦ v]] (p. 449),
    where [b'] composes the [unglue]s of the tube and the base in [B],
    and [c] extends their fibers by the contraction that [f⟨s'/z⟩]
    gives at [b']. *)
Definition icom_glue (a : cof) (T : ty) (f : tm) (B : ty) (r r' : dim)
  (c : cof) (t b : tm) : tm :=
  let a' := csubst1 r' a in
  let f' := tm_dsubst1 r' f in
  let B' := ty_dsubst1 r' B in
  let b' := com B r r' c (unglue a f t)
              (unglue (csubst1 r a) (tm_dsubst1 r f) b) in
  let d := cor c (ceq r r') in
  let g := tsplit c (tm_dsubst1 r' t) (ceq r r') b in
  let A := hfiber (ty_dsubst1 r' T) B' (equiv_fun f') b' in
  wglue a' f' B' (contr_extend A (app (snd f') b') d (glue_to_fiber a' f' g))
    b' d g.

(** * The aligned composition *)

(** The paper's [com^{z:s→s'}_{Glue [α ↦ (T, f)] (B)} (β ↦ z.t) (b)
    := icom^{z:s→s'}_G [β ↦ z.t, ∀z:𝕀.α ↦ z'.com^{z:s→z'}_T (β ↦ z.t) (b)] (b)]
    (p. 449): [adjust_com] (§2.7, p. 443) applied to the incoherent
    composition, so that where [α] holds along the whole line the
    composition is that of [T]. *)
Definition com_glue (a : cof) (T : ty) (f : tm) (B : ty) (r r' : dim)
  (c : cof) (t b : tm) : tm :=
  icom_glue a T f B r r' (cor c (call a))
    (tsplit (cshift c) t (cshift (call a)) (fill T r c t b)) b.

End Make.

(** The definitions of [Make] at a row, as a module type whose fields
    are manifest, so that a functor over it takes a rung's own
    [ComGlue] module. *)
Module Type GlueDefs (R : GlueSyntax)
  (E : Loquat.LibCubical.Equivalences.EquivDefs R).
  Include Make R E.
End GlueDefs.
