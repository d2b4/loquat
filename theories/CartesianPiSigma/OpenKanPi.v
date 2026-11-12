(** Computability of C1c's Kan operation at Π types, for open terms,
    given it at smaller types: [com] is [com_pi], a λ whose body,
    applied to a computable argument [u], is a [com] in the codomain at
    the filler of the coercion of [u], with the tube and the base
    applied to that filler and to the coercion of [u] to [r]. Coercion
    is a [com] with the empty tube, so it is computable when [com] is.
    With the cases of [bool], paths and Σ, [com] is computable at every
    type, by induction on the size of the line.

    Source: Written here, for the equation of [com] in Π types of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.9 (p. 446),
    after Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Theorem 4.19 (1), case Pi-C (p. 25), and C1b's [ocomp_com]
    (CartesianPaths, OpenKan.v) for the induction. The proofs of the Π
    case are LibCubical.OpenKanPi's, taken at C1a's and this row's
    syntax, judgments and computability. Its [kan_comp_pi] states the
    first conclusion of Theorem 4.19 (1), the composition computable,
    from any [r] to any [r'] where the theorem's goes from [i0] to [i1];
    the second, the composition forced equal to its reduct, is not
    stated.

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianPiSigma Require Export OpenKanPath OpenKanSigma.
From Loquat.LibCubical Require OpenKanPi.
Import ListNotations.

(** The theorems below are proved by LibCubical.OpenKanPi's, taken at
    C1a's and this row's syntax, judgments, computability, definitions
    and rules: [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar dsubst dscons dshift dup csubst cshift cbot ceq
  entails ty tm TPi app abort com com_pi coe fill ty_dsubst tm_dsubst ty_ren tm_ren
  ty_dsubst1 tm_dsubst1 ty_subst1 dshift_ctx ty_size wf_ctx wf_ty has_ty ty_eq tm_eq kan_ok
  ren_ok ocompty ocomp ocompfam ocomp_on kan_comp
  (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ => eq_refl)
  eq_refl (fun _ _ _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ _ _ _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ => eq_refl)
  csubst_up_shift Entailment.E_refl Semantics.consistent
  ty_dsubst_ext ty_dsubst_comp ty_dsubst_id dctx_id dctx_dscons_dshift dshift_ctx_dsubst
  ty_dsubst1_dup ty_dsubst_subst1 ty_dsubst1_subst1 ty_ren_id tm_ren_id ty_ren_ext
  ty_dsubst_ren tm_dsubst_ren ty_ren_dsubst1 ty_size_dsubst ty_size_subst1 ty_size_ren
  fill_dsubst1 tm_dsubst_com_pi tm_ren_com_pi
  T_app E_sym E_com_refl E_com_pi has_ty_kan has_ty_com_pi com_pi_app (kan_ok_coe [])
  kan_ok_pi_app kan_ok_dsubst kan_ok_ren ren_ok_id ren_ok_dsubst ren_ok_dshift
  (wf_ctx_dshift []) wf_ctx_dsubst
  ocompty_pi ocomp_pi ocompty_wf ocomp_typed ocompfam_stage ocompty_dsubst ocomp_dsubst
  ocomp_on_dsubst ocompty_ren ocomp_ren ocomp_app ocomp_conv ocomp_tm_eq ocomp_fill).

(** * Coercion *)

(** No stage satisfies the empty cofibration. *)
Lemma ocomp_on_cbot Gamma A t : ocomp_on cbot Gamma A t.
Proof. apply (gen LibCubical.OpenKanPi.ocomp_on_cbot). Qed.

Lemma ocomp_coe Gamma A r r' u :
  kan_comp A -> wf_ctx [] Gamma -> ocompty (dshift_ctx Gamma) A ->
  ocomp Gamma (ty_dsubst1 r A) u -> ocomp Gamma (ty_dsubst1 r' A) (coe A r r' u).
Proof. apply (gen LibCubical.OpenKanPi.ocomp_coe). Qed.

(** * Application and renaming *)

(** Application at the stage itself. *)
Lemma ocomp_app_here Gamma A B u a :
  wf_ctx [] Gamma -> ocomp Gamma (TPi A B) u -> ocomp Gamma A a ->
  ocomp Gamma (ty_subst1 a B) (app u a).
Proof. apply (gen LibCubical.OpenKanPi.ocomp_app_here). Qed.

Lemma ocomp_on_ren xi a Gamma Delta A t :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  ocomp_on a Gamma A t -> ocomp_on a Delta (ty_ren xi A) (tm_ren xi t).
Proof. apply (gen LibCubical.OpenKanPi.ocomp_on_ren). Qed.

(** * [com_pi] applied, at one stage *)

Lemma com_pi_app_ocomp Gamma A B r r' a t b u :
  (forall C, ty_size C < ty_size (TPi A B) -> kan_comp C) ->
  wf_ctx [] Gamma -> kan_ok [] Gamma (TPi A B) r r' a t b ->
  ocompty (dshift_ctx Gamma) (TPi A B) ->
  ocomp_on (cshift a) (dshift_ctx Gamma) (TPi A B) t ->
  ocomp Gamma (ty_dsubst1 r (TPi A B)) b ->
  ocomp Gamma (ty_dsubst1 r' A) u ->
  ocomp Gamma (ty_subst1 u (ty_dsubst1 r' B)) (app (com_pi A B r r' a t b) u).
Proof. apply (gen LibCubical.OpenKanPi.com_pi_app_ocomp). Qed.

(** * [com] at a Π type *)

Theorem kan_comp_pi A B :
  (forall C, ty_size C < ty_size (TPi A B) -> kan_comp C) -> kan_comp (TPi A B).
Proof. apply (gen LibCubical.OpenKanPi.kan_comp_pi). Qed.

(** * Computability of [com] *)

(** By induction on the size of the line, from the cases of each type
    former. *)
Theorem ocomp_com Gamma A r r' a t b :
  wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
  ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
  ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b).
Proof.
  revert Gamma r r' a t b; change (kan_comp A).
  induction A as [[| A B | A B | B a0 a1] IH] using ty_size_ind.
  - exact kan_comp_bool.
  - exact (kan_comp_pi A B IH).
  - exact (kan_comp_sigma A B IH).
  - exact (kan_comp_path B a0 a1 IH).
Qed.
