(** The right sides of the Kan equations of C5's Σ, Π, path and
    identity types, of the eliminator of the circle on a composition,
    and of J on an element of an identity type, apart from C5's
    judgments, so that their laws under the three substitutions
    ([ComLaws.v]) come before them. The right side of the equation of
    [com] in Glue types is in [ComGlue.v].

    Source: Written here, following Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science
    31, 2021, published version, §2.8 (Σ types, p. 445), §2.9 (Π types,
    p. 446), §2.10 (path types, p. 447) and §2.16 (identity types,
    pp. 454–455), and Sterling and Angiuli, Normalization for Cubical
    Type Theory, LICS 2021, arXiv 2101.11479v2, Fig. 11 (p. 21), whose
    equation on the model's [fhcom] gives the right side at [hcom_S1];
    C4's [KanEquations.v] (CartesianUniverses), whose definitions the
    first four are, over C5's terms.

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianTarget Require Export Syntax.

(** * The Kan operations of Π and Σ types *)

(** The right side of the paper's equation for [com] in a Σ type
    (p. 445): [(com^{z:r→r'}_A (α ↦ z.fst t)(fst b),
    com^{y:r→r'}_{B⟨y/z⟩[F/x]} (α ↦ z.snd t)(snd b))], where [F] is
    [fill^{z:r→y}_A (α ↦ z.fst t)(fst b)]. The second line's variable
    [y] takes the index 0 of [z]. *)
Definition com_sigma (A B : ty) (r r' : dim) (a : cof) (t b : tm) : tm :=
  pair (com A r r' a (fst t) (fst b))
    (com (ty_subst1 (fill A r a (fst t) (fst b)) B) r r' a (snd t) (snd b)).

(** The right side of the paper's equation for [com] in a Π type
    (p. 446): [λa.com^{y:r→r'}_{B⟨y/z⟩[F/x]}
    (α ↦ y.t⟨y/z⟩ F)(b (coe^{z:r'→r}_A(a)))], where [F] is
    [fill^{z:r'→y}_A (a)], the filler of the coercion of [a] from [r']
    to [y]. Under [λa] the terms are weakened past [a], index 0. *)
Definition com_pi (A B : ty) (r r' : dim) (a : cof) (t b : tm) : tm :=
  let F := fill (ty_ren S A) r' cbot abort (var 0) in
  lam (com (ty_subst (scons F (fun n => var (S n))) B) r r' a
         (app (tm_ren S t) F)
         (app (tm_ren S b) (coe (ty_ren S A) r' r (var 0)))).

(** * The Kan operation of path types *)

(** The right side of the paper's equation for [com] in a path type
    (p. 447):
    [Λx.com^{z:r→r'}_A [α ↦ z.t x, (x = 0) ↦ _.a0, (x = 1) ↦ _.a1] (b x)].
    The endpoints' faces bind [z] here, since [a0] and [a1] lie in the
    type line under [z] and may depend on it. Under [Λx] the dimensions
    are [x] then those of the left side; under the inner [z] they are
    [z], [x], then those of the left side. *)
Definition com_path (A : ty) (a0 a1 : tm) (r r' : dim) (a : cof)
  (t b : tm) : tm :=
  plam (com (ty_dsubst dswap A) (dshift_dim r) (dshift_dim r')
          (cor (cshift a) (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)))
          (tsplit (cshift (cshift a)) (papp (tm_dsubst dins1 t) (dvar 1))
             (cor (ceq (dvar 1) d0) (ceq (dvar 1) d1))
             (tsplit (ceq (dvar 1) d0) (tm_dsubst dins1 a0)
                (ceq (dvar 1) d1) (tm_dsubst dins1 a1)))
          (papp (tm_dshift b) (dvar 0))).

(** * The eliminator of the circle on a composition *)

(** The right side of the equation for [ind_S1] on [hcom_S1] that
    Sterling and Angiuli's Fig. 11 (p. 21) implements on [fhcom], with
    their one family on [i = r ∨ φ] given here as a tube on [α] and a
    base:
    [com^{z:r→r'}_{C(fill^{z}(α ↦ t)(u))} (α ↦ z.ind_S1(C, b, l, t)) (ind_S1(C, b, l, u))],
    where [fill^{z}], their [hcom^{r→z}_{S1}], is the filling of the
    composition in [S1]. Under
    the binder [z], index 0, the motive, [b] and [l] are weakened past
    it. *)
Definition s1ind_com (C : ty) (b l : tm) (r r' : dim) (a : cof) (t u : tm) : tm :=
  com (ty_subst1 (fill TS1 r a t u) (ty_dshift C)) r r' a
    (s1ind (ty_dshift C) (tm_dshift b) (tm_dsubst (dup dshift) l) t)
    (s1ind C b l u).

(** * Identity types *)

(** The paper's [refl_a], [(0 = 0, Λ_.a)] (§2.16, p. 454). *)
Definition trefl (a : tm) : tm := idpair ctop (plam (tm_dshift a)).

(** The paper's [transport_{x.C}((α, p), b)], [com^{z:0→1}_{C[p z/x]}
    (α ↦ _.b)(b)] (p. 454), for the motive [C], binding [x], index 0,
    the cofibration [α] and the path [p]. Under the binder [z], index 0,
    the motive, [p] and [b] are weakened past it. *)
Definition transport (C : ty) (a : cof) (p b : tm) : tm :=
  com (ty_subst1 (papp (tm_dshift p) (dvar 0)) (ty_dshift C)) d0 d1 a
    (tm_dshift b) b.

(** The last two branches of the paper's tube, at a dimension [x]. *)
Definition sgen_inner (x : dim) (a : cof) (p : tm) : tm :=
  tsplit (ceq (dshift_dim x) d1) (papp (tm_dshift p) (dvar 0))
    (cshift a) (tm_dshift (papp p d1)).

(** The paper's tube, [[x = 0 ↦ _.a1, x = 1 ↦ y.p y, α ↦ _.a1]]. *)
Definition sgen_tube (x : dim) (a : cof) (p : tm) : tm :=
  tsplit (ceq (dshift_dim x) d0) (tm_dshift (papp p d1))
    (cor (ceq (dshift_dim x) d1) (cshift a)) (sgen_inner x a p).

(** The paper's [s], [hcom^{1→y}_A [x = 0 ↦ _.a1, x = 1 ↦ y.p y,
    α ↦ _.a1](a1)] (p. 454), where [a1] is the end [p 1] of the path
    [p], at dimensions [x] and [y]. *)
Definition sgen_line (A : ty) (x y : dim) (a : cof) (p : tm) : tm :=
  com (ty_dshift A) d1 y (cor (ceq x d0) (cor (ceq x d1) a)) (sgen_tube x a p) (papp p d1).

(** The paper's [s] with [y] at index 0 and [x] at index 1, followed by
    the dimensions of [A], [α] and [p]. *)
Definition scontr_line (A : ty) (a : cof) (p : tm) : tm :=
  sgen_line (ty_dshift (ty_dshift A)) (dvar 1) (dvar 0) (cshift (cshift a))
    (tm_dshift (tm_dshift p)).

(** The path of the paper's [scontr(a0, (α, p))], [Λx.(s⟨0/y⟩,
    ((x = 0 ∨ α), Λy.s))] (p. 454), from [(a1, refl_{a1})] to
    [(a0, (α, p))] in the singleton type [Σx:A. Id_A(x, a1)]. *)
Definition scontr_path (A : ty) (a : cof) (p : tm) : tm :=
  plam (pair (tm_dsubst1 d0 (scontr_line A a p))
          (idpair (cor (ceq (dvar 0) d0) (cshift a)) (plam (scontr_line A a p)))).

(** The paper's [scontr(a0, (α, p))], [(α, scontr_path)]. *)
Definition scontr (A : ty) (a : cof) (p : tm) : tm := idpair a (scontr_path A a p).

(** The right side of the paper's equation for J (p. 454),
    [J_{u.C}((α, p), c) ≡ transport_{u.C}(scontr(a0, (α, p)), c)]. *)
Definition idJ_pair (A C : ty) (c : tm) (a : cof) (p : tm) : tm :=
  transport C a (scontr_path A a p) c.

(** The right side of the paper's equation for [com] in an identity
    type (p. 455), [((α ∧ αt⟨r'/z⟩) ∨ (r = r' ∧ αb),
    com^{z:r→r'}_{Path_{_.A}(a0, a1)} (α ↦ z.t)(b))], for the tube
    [z.(αt, t)] and the base [(αb, b)]. The line of the path type is
    [A] weakened past its own binder. *)
Definition com_id (A : ty) (a0 a1 : tm) (r r' : dim) (a : cof)
  (ct : cof) (t : tm) (cb : cof) (b : tm) : tm :=
  idpair (cor (cand a (csubst1 r' ct)) (cand (ceq r r') cb))
    (com (TPath (ty_dshift A) a0 a1) r r' a t b).
