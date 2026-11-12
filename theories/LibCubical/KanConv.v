(** The premises of the cubical rows' Kan operation along an equal line,
    generic over the terms and the judgments. It has its own section, so
    that it takes only what its proof uses, not every hypothesis of
    [KanTyping.v]'s.

    Source: Written here, for the shared cubical library; the statement
    and the proof are those of C3's GluingComAtGlue.v and C4's GluingKan.v
    (CartesianCircle, CartesianUniverses), for the premises of the Kan
    operation of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.7 (p. 442), which notes that [com] respects judgmental
    equality in its type argument.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** The lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section KanConv.

(** C1a's dimensions and cofibrations, the row's syntax and judgments, and
    the row's premises of [com]. *)
Variables (dim cof ty tm : Type)
  (cshift : cof -> cof) (cshift_ctx : list cof -> list cof)
  (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
  (dshift_ctx : list ty -> list ty)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop).

(** The row's computations and definitions, which it proves by [eq_refl]. *)
Hypotheses
  (cshift_ctx_nil : cshift_ctx [] = [])
  (kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A))).

(** The row's rules and the lemmas of its judgments that the proof uses. *)
Hypotheses
  (T_conv : forall phi Gamma t A B,
    has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B)
  (E_conv : forall phi Gamma t u A B,
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B)
  (ty_eq_wf_ty : forall phi Gamma A B,
    ty_eq phi Gamma A B -> wf_ty phi Gamma A /\ wf_ty phi Gamma B)
  (ty_eq_cons : forall a Gamma A B, ty_eq [] Gamma A B -> ty_eq [a] Gamma A B)
  (ty_eq_dsubst1 : forall phi Gamma A B r,
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A B ->
    ty_eq phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r B)).

(** The premises of a composition along a line hold along an equal line. *)
Lemma kan_ok_conv Delta A A' r r' a t b :
  kan_ok [] Delta A r r' a t b -> ty_eq [] (dshift_ctx Delta) A A' -> kan_ok [] Delta A' r r' a t b.
Proof.
  rewrite !kan_ok_def, cshift_ctx_nil; intros (HA & Ht & Hb & Htb) E.
  assert (Er : ty_eq [] Delta (ty_dsubst1 r A) (ty_dsubst1 r A'))
    by (apply ty_eq_dsubst1; rewrite cshift_ctx_nil; exact E).
  split; [exact (proj2 (ty_eq_wf_ty _ _ _ _ E)) |].
  split; [exact (T_conv _ _ _ _ _ Ht (ty_eq_cons _ _ _ _ E)) |].
  split; [exact (T_conv _ _ _ _ _ Hb Er) |].
  exact (E_conv _ _ _ _ _ _ Htb (ty_eq_cons _ _ _ _ Er)).
Qed.

End KanConv.
