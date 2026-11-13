(** Equivalences, the types that Glue types take their equivalences
    from: contractibility, homotopy fibers and Voevodsky's
    equivalences, over any rung's syntax. A functor over the module
    type [EquivSyntax], the names its definitions use; a rung's
    `Row.v` binds them to its own, and its `Equivalences.v` includes
    [Make] at that row. The fields are [Parameter Inline], so that the
    included definitions name the rung's own constructors.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (pp. 442–443), and Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 2 (p. 4), whose [isContr] and [Equiv] these are;
    the definitions of C2's to C5's [Equivalences.v], unchanged, and the
    module type and functor of the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: syntax.

    License: MIT. *)

(** The names the definitions use. *)
Module Type EquivSyntax.
  Parameter Inline ty tm : Type.
  Parameter Inline TSigma TPi : ty -> ty -> ty.
  Parameter Inline TPath : ty -> tm -> tm -> ty.
  Parameter Inline var : nat -> tm.
  Parameter Inline app : tm -> tm -> tm.
  Parameter Inline fst : tm -> tm.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline ty_dshift : ty -> ty.
End EquivSyntax.

Module Make (Import R : EquivSyntax).

(** * Equivalences *)

(** The paper's [Contractible(A) := Σx:A.Πy:A.Path_A(x, y)] (§2.7,
    p. 442); a path in a type that does not depend on the path's
    dimension has that type weakened by one dimension. *)
Definition contractible (A : ty) : ty :=
  TSigma A (TPi (ty_ren S A) (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0))).

(** The paper's [HFiber(f, b) := Σt:T.Path_B(f(t), b)] (§2.7, p. 443),
    for [f : T → B] and [b : B]. *)
Definition hfiber (T B : ty) (f b : tm) : ty :=
  TSigma T (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S f) (var 0)) (tm_ren S b)).

(** Voevodsky's equivalences, as the paper defines them (§2.7, p. 443):
    a function [f : T → B] with [Πb:B.Contractible(HFiber(f, b))],
    paired with that proof, as Sterling and Angiuli's [Equiv] is (arXiv
    2101.11479v2, Fig. 2, p. 4). Under the two binders [f] is index 1
    and [b] index 0. *)
Definition equiv (T B : ty) : ty :=
  TSigma (TPi T (ty_ren S B))
    (TPi (ty_ren S B)
       (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)))).

(** The function of an equivalence, which the paper coerces to
    implicitly. *)
Definition equiv_fun (f : tm) : tm := fst f.

End Make.

(** The definitions of [Make] at a row [R], as a module type whose
    fields are manifest, so that a functor over it takes a rung's own
    [Equivalences] module and speaks of the rung's constants. *)
Module Type EquivDefs (R : EquivSyntax).
  Include Make R.
End EquivDefs.
