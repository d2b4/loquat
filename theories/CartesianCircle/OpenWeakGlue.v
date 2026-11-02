(** Computability of weak glue and of the incoherent composition of
    C3's Glue types: [wglue (α ↦ h) (b) (β ↦ g)] is computable when [h]
    is computable in the fiber where [α] holds, [b] is computable, and
    [g] is computable in the Glue type where [β] holds; and the
    incoherent composition [icom_glue] of a computable tube and base is
    computable, given [com] at the types smaller than the Glue type.

    Source: Written here, following C2's OpenWeakGlue.v
    (CartesianGlue), whose statements and proofs hold unchanged over
    C3's judgments, for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 ([wglue] and [icom],
    pp. 448–449), with the computability predicates of Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §3. The
    proofs are LibCubical.OpenWeakGlue's and LibCubical.OpenIcomGlue's,
    taken at C1a's and this row's syntax, judgments and computability.

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenFiber, CartesianCircle.ComGlueTyping,
    CartesianCircle.ComGlueLaws, CartesianInterval.Stability,
    CartesianInterval.Decision, LibCubical.OpenWeakGlue,
    LibCubical.OpenIcomGlue, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability Decision.
From Loquat.CartesianCircle Require Export OpenFiber ComGlueTyping.
From Loquat.CartesianCircle Require Import ComGlueLaws.
From Loquat.LibCubical Require OpenWeakGlue OpenIcomGlue.
Import ListNotations.

(** The theorems below are proved by LibCubical.OpenWeakGlue's and
    LibCubical.OpenIcomGlue's, taken at C1a's and this row's syntax,
    judgments, computability, definitions and rules: [genw x] applies
    the first library's [x] to them, and [geni x], below, the second's,
    which takes this file's lemmas of weak glue. *)

Local Notation genw x := (x dim cof dvar d0 d1 dsubst dscons dshift cor csubst cshift entails
  ty tm TSigma TPath TGlue var app fst snd papp com glue unglue tsplit equiv equiv_fun hfiber
  glue_to_fiber wglue ty_dsubst tm_dsubst ty_ren tm_ren ty_subst1 ty_dsubst1 ty_dshift
  tm_dshift dshift_ctx wf_ctx wf_ty has_ty tm_eq kan_ok ocompty ocomp ocomp_on kan_comp
  (fun _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
  (fun _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  (fun _ => eq_refl)
  csubst_comp dctx_id dctx_comp dctx_dshift ty_dsubst_id tm_dsubst_id ty_dsubst_comp
  tm_dsubst_comp ty_dsubst_equiv ty_dsubst1_shift ty_dsubst_dscons_dshift ty_dsubst_hfiber
  hfiber_path_ty
  T_fst (proj1 (proj2 (proj2 judg_dsubst))) (wf_glue_inv [])
  (fun _ _ _ _ _ _ _ H => proj1 (proj2 H)) (kan_ok_wglue []) (wglue_fun_eq [])
  ocompty_wf ocompty_dsubst ocompty_glue ocomp_proj ocomp_path ocomp_glue_intro
  ocomp_unglue_any ocomp_on_split ocomp_on_dsubst).

(** * Two systems of a weakened line *)

(** [unglue] of a term computable where [c] holds. *)
Lemma ocomp_on_unglue c Gamma a T f B g :
  ocompty Gamma (TGlue a T f B) -> ocomp_on c Gamma (TGlue a T f B) g ->
  ocomp_on c Gamma B (unglue a f g).
Proof. apply (genw LibCubical.OpenWeakGlue.ocomp_on_unglue). Qed.

(** A path computable where [a] holds, applied to the fresh dimension
    of the weakened line. *)
Lemma ocomp_on_papp_shift a Gamma A p :
  (forall rho, entails [] (csubst rho a) -> exists x y,
     ocomp (dctx rho Gamma) (TPath (ty_dshift (ty_dsubst rho A)) x y) (tm_dsubst rho p)) ->
  ocomp_on (cshift a) (dshift_ctx Gamma) (ty_dshift A) (papp (tm_dshift p) (dvar 0)).
Proof. apply (genw LibCubical.OpenWeakGlue.ocomp_on_papp_shift). Qed.

(** * Weak glue *)

Theorem ocomp_wglue Gamma a T f B h b c g :
  kan_comp (ty_dshift B) -> ocompty Gamma (TGlue a T f B) ->
  has_ty [a] Gamma h (hfiber T B (equiv_fun f) b) -> has_ty [] Gamma b B ->
  has_ty [c] Gamma g (TGlue a T f B) -> tm_eq [c] Gamma (unglue a f g) b B ->
  tm_eq [c; a] Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
  ocomp_on a Gamma (hfiber T B (equiv_fun f) b) h -> ocomp Gamma B b ->
  ocomp_on c Gamma (TGlue a T f B) g ->
  ocomp Gamma (TGlue a T f B) (wglue a f B h b c g).
Proof. apply (genw LibCubical.OpenWeakGlue.ocomp_wglue). Qed.

Local Notation geni x := (x dim cof dvar dsubst dscons dshift ceq cor csubst csubst1 cshift
  entails sat ty tm TPi TGlue app snd com unglue tsplit contractible equiv equiv_fun hfiber
  glue_to_fiber contr_extend wglue icom_glue ty_dsubst tm_dsubst ty_ren ty_dsubst1 tm_dsubst1
  ty_dshift dshift_ctx ty_size wf_ctx wf_ty has_ty tm_eq kan_ok ocompty ocomp ocomp_on kan_comp
  (fun _ _ _ _ _ _ _ _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ _ _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  (fun _ => eq_refl)
  csubst_comp csubst1_shift E_hyp entails_nil_eq entails_weaken entails_subst sat_nil sat_cons
  dctx_id dctx_comp dctx_dscons_dshift ty_dsubst_id ty_dsubst_comp tm_dsubst_comp
  ty_dsubst_ext ty_size_dsubst (fun _ _ _ _ _ => eq_refl) ty_dsubst_hfiber
  tm_dsubst_glue_to_fiber tm_dsubst_contr_extend
  (icom_glue_parts []) (has_ty_kan []) (wf_glue_inv []) hfiber_wf wf_ty_incl has_ty_incl
  (fun _ _ _ _ _ H => T_fst _ _ _ _ _ H) has_ty_contr_extend has_ty_equiv_contr
  (proj1 (proj2 (proj2 judg_dsubst))) (proj1 (proj2 (proj2 judg_cof_le))) tm_eq_inst
  wf_ctx_dsubst
  ocompty_wf ocompty_dsubst ocomp_dsubst ocompty_glue ocomp_unglue_any
  (fun _ _ _ _ H => proj1 (ocomp_proj _ _ _ _ H)) ocomp_on_split ocomp_on_dsubst
  ocomp_on_unglue ocompty_hfiber kan_comp_hfiber ocomp_equiv_contr ocomp_contr_extend
  ocomp_glue_to_fiber ocomp_wglue).

(** * The incoherent composition *)

(** By [ocomp_wglue]: the [com] [b'] of the [unglue]s is a [com] in
    [B]; the tube [g] is the tube at [r'] or the base; where [α] holds
    at [r'], [g]'s fiber is computable, and so is its extension by the
    contraction that the equivalence at [r'] gives, by [com] in the
    fiber. *)
Theorem ocomp_icom_glue Gamma a T f B r r' c t b :
  (forall C, ty_size C < ty_size (TGlue a T f B) -> kan_comp C) ->
  wf_ctx [] Gamma -> kan_ok [] Gamma (TGlue a T f B) r r' c t b ->
  ocompty (dshift_ctx Gamma) (TGlue a T f B) ->
  ocomp_on (cshift c) (dshift_ctx Gamma) (TGlue a T f B) t ->
  ocomp Gamma (ty_dsubst1 r (TGlue a T f B)) b ->
  ocomp Gamma (ty_dsubst1 r' (TGlue a T f B)) (icom_glue a T f B r r' c t b).
Proof. apply (geni LibCubical.OpenIcomGlue.ocomp_icom_glue). Qed.
