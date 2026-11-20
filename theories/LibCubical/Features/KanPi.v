(** Kan composition in a Π type, a module of the feature pilot for Kan
    composition and Π together: the right side of the equation for
    [com] at [TPi A B], which the typing rules state.

    Source: Written here, following C5's [KanEquations.v]
    (CartesianTarget), whose [com_pi] this is, after Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.9 (Π types, p. 446). Part
    (p4) of the reuse plan, version (ii): one module type per former.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export Kan Pi.

(** [λa.com^{y:r→r'}_{B⟨y/z⟩[F/x]} (α ↦ y.t⟨y/z⟩ F)(b (coe^{z:r'→r}_A(a)))],
    where [F] fills the coercion of [a] from [r'] to [y]; under [λa]
    the terms are weakened past [a], index 0. *)
Module KanPiDefs (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import K : KanSyntax I B)
    (Import KD : KanDefsT I D B K) (Import P : PiSyntax I B).
  Definition com_pi (A B0 : ty) (r r' : dim) (a : cof) (t b : tm) : tm :=
    let F := fill (ty_ren S A) r' cbot abort (var 0) in
    lam (com (ty_subst (scons F (fun n => var (S n))) B0) r r' a
           (app (tm_ren S t) F)
           (app (tm_ren S b) (coe (ty_ren S A) r' r (var 0)))).
End KanPiDefs.

Module Type KanPiDefsT (I : Interval) (D : IntervalDefsT I) (B : Base I)
    (BD : BaseDefsT I D B) (K : KanSyntax I B) (KD : KanDefsT I D B K) (P : PiSyntax I B).
  Include KanPiDefs I D B BD K KD P.
End KanPiDefsT.
