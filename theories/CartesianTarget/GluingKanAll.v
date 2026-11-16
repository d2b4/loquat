(** The Kan predicate at every valid closure at every level
    ([gkan_all]), by induction on the level: a composition's premises
    glue its line at its generic stage, and the induction on that
    derivation (GluingKanMotiveInd.v's [glu_kan_motv]) gives the motive
    over valid lines there, given the predicate at the levels below,
    which a universe's case asks; the line, valid and equal to itself
    there ([gp_self]), is then Kan. So the rule [T_com] holds in the
    gluing family with no hypothesis on its line ([gsem_T_com]), by
    GluingComRule.v's [gsem_com_of_kan]. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingKanAll.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Wf_nat.
From Loquat.CartesianTarget Require Export GluingKanMotiveInd GluingComRule.

(** * At every level *)

(** The predicate at every valid closure at every level. *)
Theorem gkan_all l : forall A rho delta, cereg rho -> gkanv l A rho delta.
Proof.
  induction l as [l IH] using lt_wf_ind; intros A rho delta G V Delta A' r r' a t b T B H.
  destruct (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dshift (dvar 0)) as (P & Q & Dg & _).
  refine (glu_kan_motv _ _ _ _ _ _ _ Dg (cereg_shift _ _ G) IH A rho delta G V _ _ _ _ _ _ _ _ _ _ H).
  exact (gp_self _ _ _ _ _ _ _ _ _ _ _ _ _ H dshift (dvar 0)).
Qed.

(** * The rule *)

(** The rule [T_com] in the gluing family. *)
Theorem gsem_T_com phi Gamma A r r' a t b :
  has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
  gsem_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  gsem_tm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  gsem_tm phi Gamma b (ty_dsubst1 r A) ->
  gsem_tm phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
Proof.
  intros Hc IA It Ib; apply (gsem_com_of_kan _ _ _ _ _ _ _ _ Hc IA It Ib).
  intros l Delta tau rho delta (_ & _ & _ & G & _); exact (gkan_all l A rho delta G).
Qed.

(** * Examples *)

(** A composition along a line of a universe, which the predicate at the level below makes Kan. *)
Example gsem_com_univ phi Gamma j r r' a t b :
  has_ty phi Gamma (com (TU j) r r' a t b) (TU j) ->
  gsem_ty (cshift_ctx phi) (dshift_ctx Gamma) (TU j) ->
  gsem_tm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (TU j) ->
  gsem_tm phi Gamma b (TU j) ->
  gsem_tm phi Gamma (com (TU j) r r' a t b) (TU j).
Proof. intros Hc IA It Ib; exact (gsem_T_com phi Gamma (TU j) r r' a t b Hc IA It Ib). Qed.
