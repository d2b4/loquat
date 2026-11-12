(** Computability of C2's Kan operation at path types, for open terms,
    given it at smaller types: [com] is [com_path], whose applications
    to a dimension are [com]s in the line of the path type, with the
    tube of the left side applied on [α] and the endpoints on [x = 0]
    and [x = 1].

    Source: Written here, following C1c's OpenKanPath.v
    (CartesianPiSigma), whose statements hold unchanged over C2's
    judgments, and C1b's OpenKan.v (CartesianPaths), whose case of path
    types C1c's file restates over its terms as a lemma with the
    predicate at smaller types as hypothesis, after Huber, Canonicity
    for Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.19 (1)
    (p. 23), here its case Pa-C (p. 26). The proofs are
    LibCubical.OpenKanPath's, taken at C1a's and this row's syntax,
    judgments and computability. Its [kan_comp_path] states the first
    conclusion of Theorem 4.19 (1), the composition computable, from any
    [r] to any [r'] where the theorem's goes from [i0] to [i1]; the
    second, the composition forced equal to its reduct, is not stated.

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision KanPathSubst.
From Loquat.CartesianGlue Require Export OpenKan.
From Loquat.LibCubical Require OpenKanPath.
Import ListNotations.

(** * The tube of [com_path] *)

Lemma dctx_ins1 theta Gamma :
  dctx (fun n => dsubst theta (dins1 n)) (dshift_ctx Gamma)
  = dctx theta (dshift_ctx (dshift_ctx Gamma)).
Proof. rewrite <- (proj2 (ctx_dsubst_ins1 [] Gamma)), dctx_comp; reflexivity. Qed.

(** The theorems below are proved by LibCubical.OpenKanPath's, taken at
    C1a's and this row's syntax, judgments, computability, definitions
    and rules: [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar d0 d1 dsubst dscons dup dshift_dim dins1 dswap
  csubst cshift cshift_ctx ceq cor entails cof_le
  ty tm TPath papp plam tsplit com com_path ty_dsubst tm_dsubst tm_dshift ty_dsubst1
  tm_dsubst1 dshift_ctx ty_size wf_ctx wf_ty has_ty tm_eq kan_ok ocompty ocomp ocomp_on
  kan_comp com_path_cof com_path_tube com_path_base
  (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ => eq_refl)
  eq_refl (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ _ => eq_refl)
  (fun _ _ _ _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ _ _ _ _ _ => eq_refl)
  (fun _ _ _ _ => eq_refl) (fun _ => eq_refl)
  csubst_up_shift dsubst_shift_dim entails_nil_or entails_nil_eq (fun _ _ H => H)
  dswap_ins1 dup_ins1_dswap dscons_ins1_dswap cshift_ins1 dup_dup_dscons dup_dup_dswap
  dscons_shift_dup_dswap
  ty_dsubst_ext ty_dsubst_comp tm_dsubst_comp dctx_id tm_dsubst_id dctx_dscons_dshift
  dshift_ctx_dsubst dctx_ins1 tm_dsubst1_shift ty_size_dsubst tm_dsubst_com_path
  com_path_parts
  T_papp E_sym E_split_l E_path_beta E_com_path has_ty_kan has_ty_com_path kan_ok_dsubst
  kan_ok_path_body com_path_tube_typed has_ty_cof_cut tm_eq_cof_le
  (proj1 (proj2 (proj2 judg_dsubst))) (proj2 (proj2 (proj2 (proj2 judg_dsubst))))
  wf_ctx_dsubst
  ocompty_path ocomp_path ocompty_dsubst ocomp_dsubst ocomp_on_dsubst ocomp_tm_eq).

Lemma com_path_tube_ocomp Gamma B a0 a1 a t :
  wf_ty [] (dshift_ctx Gamma) (TPath B a0 a1) ->
  has_ty [cshift a] (dshift_ctx Gamma) t (TPath B a0 a1) ->
  ocompty (dshift_ctx Gamma) (TPath B a0 a1) ->
  ocomp_on (cshift a) (dshift_ctx Gamma) (TPath B a0 a1) t ->
  ocomp_on (cshift (com_path_cof a)) (dshift_ctx (dshift_ctx Gamma)) (ty_dsubst dswap B)
    (com_path_tube a0 a1 a t).
Proof. apply (gen LibCubical.OpenKanPath.com_path_tube_ocomp). Qed.

(** * [com] at a path type *)

Theorem kan_comp_path B a0 a1 :
  (forall A, ty_size A < ty_size (TPath B a0 a1) -> kan_comp A) -> kan_comp (TPath B a0 a1).
Proof. apply (gen LibCubical.OpenKanPath.kan_comp_path). Qed.
