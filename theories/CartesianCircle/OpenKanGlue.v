(** Computability of C3's Kan operation at Glue types, for open terms,
    given it at smaller types: [com] is [com_glue], the incoherent
    composition of a tube widened by [∀z.α], where the line is [T] all
    along and the tube is [T]'s filler, computable by [com] at [T]
    (OpenWeakGlue.v's [ocomp_icom_glue]); and so, by induction on the
    size of the line, [com] at every type.

    Source: Written here, following C2's OpenKanGlue.v
    (CartesianGlue), whose statements and proofs hold over C3's
    judgments, for the equation of [com] in Glue types of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.11
    (p. 449), through its [adjust_com] (§2.7, p. 443), with the
    computability predicates of Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §3; and [ocomp_com], C1c's
    (CartesianPiSigma's OpenKanPi.v), with the cases of Glue types and,
    here, of the circle (OpenKan.v's [kan_comp_s1]) added. The proofs
    but [ocomp_com]'s are LibCubical.OpenKanGlue's, taken at C1a's and
    this row's syntax, judgments and computability.

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenWeakGlue, CartesianCircle.Induction,
    CartesianInterval.Stability, CartesianInterval.KanGlueSubst,
    LibCubical.OpenKanGlue, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability KanGlueSubst.
From Loquat.CartesianCircle Require Export OpenWeakGlue.
From Loquat.CartesianCircle Require Import Induction.
From Loquat.LibCubical Require OpenKanGlue.
Import ListNotations.

(** The lemmas below but [ocomp_com], an induction over this row's
    types, are proved by LibCubical.OpenKanGlue's, taken at C1a's and
    this row's syntax, judgments, computability and rules: [gen x]
    applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar dsubst dscons dshift dup cor call csubst csubst1 cshift
  cshift_ctx entails cof_le ty tm TGlue com tsplit fill equiv icom_glue com_glue ty_dsubst
  tm_dsubst ty_dsubst1 tm_dsubst1 dshift_ctx ty_size wf_ctx wf_ty has_ty ty_eq tm_eq kan_ok
  ocompty ocomp ocomp_on kan_comp
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ _ _ _ _ => eq_refl)
  (fun _ _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ _ _ _ _ _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ _ _ => eq_refl)
  (fun _ _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  csubst_comp csubst_up_shift entails_subst E_all_elim cof_le_cut dsubst_dup_split
  csubst_dup_split csubst_cshift_call entails_all_nil cof_le_add_nil
  dctx_id dctx_comp dctx_dshift dctx_dscons_dshift dshift_ctx_dsubst ty_dsubst_comp
  tm_dsubst_comp ty_dsubst_ext tm_dsubst_ext ty_dsubst_dsubst1 tm_dsubst_fill fill_dsubst1
  ty_size_pos ty_size_dsubst
  TE_sym TE_glue_face E_sym E_com_glue (proj1 (proj2 judg_cof_le))
  (proj1 (proj2 (proj2 judg_cof_le))) (proj2 (proj2 (proj2 (proj2 judg_cof_le))))
  has_ty_cof_cut wf_ty_wf_ctx wf_ctx_dsubst kan_ok_dsubst kan_ok_glue_line kan_ok_com_glue
  has_ty_kan
  ocompty_glue ocompty_wf ocompty_dsubst ocomp_dsubst ocomp_on_dsubst ocomp_conv ocomp_tm_eq
  ocomp_glue_face ocomp_on_split ocomp_icom_glue).

(** * The filler of the line [T] *)

(** The premises of [com] without a hypothesis that holds. *)
Lemma kan_ok_cut x Gamma A r r' a t b :
  entails [] x -> kan_ok [x] Gamma A r r' a t b -> kan_ok [] Gamma A r r' a t b.
Proof. apply (gen LibCubical.OpenKanGlue.kan_ok_cut). Qed.

(** Where [∀z.α] holds at a stage, the filler of [T] is computable in
    the Glue type: there it is a [com] in an instance of the line [T],
    from [r] to the stage's fresh dimension, and the Glue type is [T]. *)
Lemma ocomp_on_glue_fill Gamma a T f B r r' c t b :
  (forall sigma, kan_comp (ty_dsubst sigma T)) -> wf_ctx [] Gamma ->
  kan_ok [] Gamma (TGlue a T f B) r r' c t b ->
  ocompty (dshift_ctx Gamma) (TGlue a T f B) ->
  ocomp_on (cshift c) (dshift_ctx Gamma) (TGlue a T f B) t ->
  ocomp Gamma (ty_dsubst1 r (TGlue a T f B)) b ->
  ocomp_on (cshift (call a)) (dshift_ctx Gamma) (TGlue a T f B) (fill T r c t b).
Proof. apply (gen LibCubical.OpenKanGlue.ocomp_on_glue_fill). Qed.

(** * [com] at a Glue type *)

Theorem kan_comp_glue a T f B :
  (forall C, ty_size C < ty_size (TGlue a T f B) -> kan_comp C) -> kan_comp (TGlue a T f B).
Proof. apply (gen LibCubical.OpenKanGlue.kan_comp_glue). Qed.

(** * [com] at every type *)

(** By induction on the size of the line, from the cases of each type
    former. *)
Theorem ocomp_com Gamma A r r' a t b :
  wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
  ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
  ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b).
Proof.
  revert Gamma r r' a t b; change (kan_comp A).
  induction A as [[| A B | A B | B a0 a1 | a T f B |] IH] using ty_size_ind.
  - exact kan_comp_bool.
  - exact (kan_comp_pi A B IH).
  - exact (kan_comp_sigma A B IH).
  - exact (kan_comp_path B a0 a1 IH).
  - exact (kan_comp_glue a T f B IH).
  - exact kan_comp_s1.
Qed.
