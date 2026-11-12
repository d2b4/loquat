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
    The proofs are LibCubical.KanTyping's, taken at this row's
    judgments.

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify Stages.
From Loquat.CartesianUniverses Require Export KanSystems DimConv.
From Loquat.LibCubical Require KanTyping.
Import ListNotations.

(** * The premises of the Kan operation *)

(** [kan_ok φ Γ A r r' α t b]: the premises of [T_com], by which
    [com A r r' α t b] has type [A⟨r'/z⟩]. *)
Definition kan_ok (phi : list cof) (Gamma : list ty) (A : ty) (r r' : dim)
  (a : cof) (t b : tm) : Prop :=
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
  has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
  has_ty phi Gamma b (ty_dsubst1 r A) /\
  tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A).

(** * The parts of [com_path] *)

(** The cofibration, tube and base of the [com] under [Λx] in
    [com_path]. *)
Definition com_path_cof (a : cof) : cof :=
  cor (cshift a) (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)).

Definition com_path_tube (a0 a1 : tm) (a : cof) (t : tm) : tm :=
  tsplit (cshift (cshift a)) (papp (tm_dsubst dins1 t) (dvar 1))
    (cor (ceq (dvar 1) d0) (ceq (dvar 1) d1))
    (tsplit (ceq (dvar 1) d0) (tm_dsubst dins1 a0)
       (ceq (dvar 1) d1) (tm_dsubst dins1 a1)).

Definition com_path_base (b : tm) : tm := papp (tm_dshift b) (dvar 0).

Lemma com_path_parts A a0 a1 r r' a t b :
  com_path A a0 a1 r r' a t b
  = plam (com (ty_dsubst dswap A) (dshift_dim r) (dshift_dim r')
            (com_path_cof a) (com_path_tube a0 a1 a t) (com_path_base b)).
Proof. reflexivity. Qed.

(** The lemmas below are LibCubical.KanTyping's, taken at C1a's and
    this row's syntax, judgments, definitions and rules: [gen x]
    applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar d0 d1 dsubst dscons dshift dup dins1
  dswap dpin1 csubst cshift cshift_ctx ceq cor entails entails_unifier
  ty tm ty_dsubst tm_dsubst ty_dshift ty_dsubst1 tm_dsubst1 dshift_ctx
  TPath papp tsplit com wf_ty has_ty ty_eq tm_eq kan_ok com_path_cof
  com_path_tube
  (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
  csubst_ext csubst_comp map_csubst_id csubst_up_shift cshift_ctx_dsubst
  dins1_dswap dins1_dpin1 unifier_pin1
  (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ => eq_refl)
  (fun _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ _ _ => eq_refl) (fun _ => eq_refl)
  (fun _ _ _ _ => eq_refl)
  ty_dsubst_ext ty_dsubst_comp dctx_id dshift_ctx_dsubst ty_dsubst_dsubst1
  tm_dsubst_dsubst1
  (proj1 (proj2 judg_dsubst)) (proj1 (proj2 (proj2 judg_dsubst)))
  (proj2 (proj2 (proj2 (proj2 judg_dsubst)))) T_com TE_sym ty_eq_dsubst_conv
  wf_ty_incl wf_path_inv split3_typed split3_ends).

Definition has_ty_kan := gen LibCubical.KanTyping.has_ty_kan.
Definition kan_ok_dsubst := gen LibCubical.KanTyping.kan_ok_dsubst.

(** * Substitutions of dimensions *)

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

Definition ctx_dsubst_shift1 := gen LibCubical.KanTyping.ctx_dsubst_shift1.
Definition ctx_dsubst_shift2 := gen LibCubical.KanTyping.ctx_dsubst_shift2.

(** The contexts under two binders of dimensions are fixed by a
    substitution that fixes the indices from 2 on. *)
Definition ctx_dsubst_fix2 := gen LibCubical.KanTyping.ctx_dsubst_fix2.

(** * Typing the tube *)

Definition ctx_dsubst_ins1 := gen LibCubical.KanTyping.ctx_dsubst_ins1.

(** Where [x] is an endpoint [c], the type of the endpoint at [c],
    under [z] and [x], is the line [A']. *)
Definition ty_eq_com_path_end := gen LibCubical.KanTyping.ty_eq_com_path_end.

(** The parts of [com_path] that its line and tube give, under [z] and
    [x]: the line [A'], and the tube, which is an endpoint where [x] is
    one. *)
Definition com_path_tube_typed := gen LibCubical.KanTyping.com_path_tube_typed.
