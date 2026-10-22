(** Equivalences in C4, the types that Glue types take their
    equivalences from: contractibility, homotopy fibers and Voevodsky's
    equivalences, as types of C4's syntax.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (pp. 442–443), and Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 2 (p. 4), whose [isContr] and [Equiv] these are;
    C3's [Equivalences.v] (CartesianCircle), restated over C4's terms.

    System: CartesianUniverses. Layer: syntax.
    Dependencies: CartesianUniverses.Syntax.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export Syntax.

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
