(** The semantic rules of C4's completeness model for the universes and
    the decoding (C4's Norm, part (n3d8e3), docs/plans/c4-norm.md): the
    relation at a universe [TU j] is [urel j (teq j)], the universes are
    types, and terms equal at a universe decode to equal types
    (Typing.v's [W_U], [W_El] and [TE_El]; NbeSemJudg.v states the
    judgments).

    Source: Written here. C3 (CartesianCircle) has no universes; the
    rule of the decoding is NbeDecode.v's [teq_decode_urel], whose
    [unat] the relation at a universe asks (NbePer.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemJudg, CartesianUniverses.NbeDecode, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianUniverses Require Export NbeSemJudg NbeDecode.
Import ListNotations.

(** * The relation at a universe *)

(** Computations are related at the universe [TU j] exactly when
    [urel] relates them at [j], which is what [uels] gives at [TU j] at
    every level above [j]. *)
Lemma cper_univ_iff j rho delta c c' : cper (TU j) rho delta c c' <-> urel j (teq j) c c'.
Proof.
  split.
  - intros (l & R & D & H); inversion D; subst.
    match goal with Hj : j < l, E : releq R (uels l j) |- _ => apply (uels_lt l j Hj), E, H end.
  - intros H; exists (S j), (uels (S j) j); split; [apply teq_univ; [lia | apply releq_refl] |].
    apply (uels_lt (S j) j); [lia | exact H].
Qed.

(** * The rules *)

(** The universe [TU l] is a type, at the level [S l]. *)
Lemma csem_univ phi Gamma l : csem_ctx phi Gamma -> csem_wf_ty phi Gamma (TU l).
Proof.
  intros HG; split; [exact HG |]; exists (S l); intros; cbn.
  exists (uels (S l) l); apply teq_univ; [lia | apply releq_refl].
Qed.

(** Terms equal at the universe [TU l] decode to equal types, at the
    level [l]. *)
Lemma csem_el_lvl phi Gamma a a' l : csem_tm_eq phi Gamma a a' (TU l) ->
  csem_ty_lvl phi Gamma l (TEl a) (TEl a').
Proof.
  intros (_ & H) delta tau rho tau' rho' Hs G G' E; cbn.
  apply teq_decode_urel; [exact G | exact G' |].
  apply (proj1 (cper_univ_iff _ rho delta _ _)), (H _ _ _ _ _ Hs G G' E).
Qed.

Corollary csem_el phi Gamma a a' l : csem_tm_eq phi Gamma a a' (TU l) ->
  csem_ty_eq phi Gamma (TEl a) (TEl a').
Proof. intros H; split; [exact (proj1 (proj1 H)) | exists l; exact (csem_el_lvl _ _ _ _ _ H)]. Qed.

Corollary csem_wf_el phi Gamma a l : csem_has_ty phi Gamma a (TU l) -> csem_wf_ty phi Gamma (TEl a).
Proof. apply csem_el. Qed.

(** * Examples *)

(** The decoding of a variable of type [TU 0] is a type. *)
Example csem_el_var : csem_wf_ty [] [TU 0] (TEl (var 0)).
Proof.
  assert (HG : csem_ctx [] [TU 0]) by (apply csem_ctx_cons; [exact I | apply csem_univ; exact I]).
  apply (csem_wf_el _ _ _ 0), csem_var; [exact HG |].
  exact (in_here [] (TU 0)).
Qed.
