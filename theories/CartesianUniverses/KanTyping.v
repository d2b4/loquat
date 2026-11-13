(** The premises of C4's Kan operation and the parts of the Kan
    equation of path types: the premises of [com] as one predicate,
    stable under substitution of dimensions; the cofibration, tube and
    base of the [com] under [Λx] in [com_path]; and the typing of the
    line and the tube, which is an endpoint where [x] is one.

    Source: Written here, following C3's KanTyping.v (CartesianCircle),
    and through it C2's (CartesianGlue) and C1c's (CartesianPiSigma),
    whose statements and proofs hold unchanged over C4's judgments, for
    the equation of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
    and Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.10 (p. 447), written there without premises: by the
    paper's convention (§2.5, p. 441) it has typing premises for each
    meta-variable, which make both sides typed, where [Typing.v]'s rule
    takes the typing of its left side only, so the typing of the right
    side's parts is proved here.
    The definitions and lemmas are LibCubical.KanTyping's, taken at
    this rung's row of the typing of compositions ([RowKanTyping.v]) by
    the functor of LibCubical's [KanTypingRow.v], which also defines
    [kan_ok], [com_path_cof] and [com_path_tube].

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export KanSystems DimConv.
From Loquat.CartesianUniverses Require RowKanTyping.
From Loquat.LibCubical Require KanTypingRow.

Include Loquat.LibCubical.KanTypingRow.Make (Loquat.CartesianUniverses.RowKanTyping.R).

(** The base of the [com] under [Λx] in [com_path], whose cofibration
    and tube [Make] defines. *)
Definition com_path_base (b : tm) : tm := papp (tm_dshift b) (dvar 0).

Lemma com_path_parts A a0 a1 r r' a t b :
  com_path A a0 a1 r r' a t b
  = plam (com (ty_dsubst dswap A) (dshift_dim r) (dshift_dim r')
            (com_path_cof a) (com_path_tube a0 a1 a t) (com_path_base b)).
Proof. reflexivity. Qed.

(** Prove an equation between two substitutions of dimensions in one
    type or term, pointwise. *)
Ltac dext :=
  unfold ty_dsubst1, tm_dsubst1, ty_dshift, tm_dshift;
  rewrite ?ty_dsubst_comp, ?tm_dsubst_comp;
  first [apply ty_dsubst_ext | apply tm_dsubst_ext];
  intros [|[|?]]; cbn; rewrite ?dsubst_comp; try reflexivity;
  first [apply dsubst_ext; intros [|?]; reflexivity
        | etransitivity; [symmetry; apply dsubst_id | apply dsubst_ext; intros [|?]; reflexivity]
        | etransitivity; [| apply dsubst_id]; apply dsubst_ext; intros [|?]; reflexivity].
