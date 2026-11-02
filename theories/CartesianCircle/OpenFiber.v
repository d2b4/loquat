(** Computability of the parts of C3's Kan equation of Glue types that
    do not compose in a Glue type: a system [tsplit] of terms computable
    on its faces is computable on their union; the homotopy fiber of a
    computable function over a computable element is a computable type,
    in which [com] is computable when it is in the fiber's components;
    [contr_extend] by a computable contraction of a partial element
    computable where it is defined is computable; where the cofibration
    holds, [glue_to_fiber] of a computable element of a Glue type is;
    and the second component of a computable equivalence at a
    computable element is a computable contraction of its fiber.

    Source: Written here, following C2's OpenFiber.v (CartesianGlue),
    whose statements and proofs hold unchanged over C3's judgments,
    for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 ([HFiber] and
    [contr_extend_partial], pp. 442–443) and §2.11 ([glue_to_fiber],
    p. 448), with the computability predicates of Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, §3 (Cases Si-C and Pa-C,
    pp. 7–8). The paper's [HFiber(f, b)] is a Σ type whose second
    component, a path type in [B], is no smaller than the Glue type
    over [B], so [com] in it is taken from [com] at its components
    (OpenKanSigma.v's [kan_comp_sigma_parts]) rather than from [com] at
    smaller types. The proofs are LibCubical.OpenFiber's and
    LibCubical.OpenContr's, taken at C1a's and this row's syntax,
    judgments and computability.

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenIntro, CartesianCircle.OpenKanPi,
    CartesianCircle.OpenGlueRules, CartesianCircle.FiberTyping,
    CartesianCircle.ComGlueLaws, CartesianCircle.Injectivity,
    CartesianCircle.Functionality,
    CartesianInterval.Decision, LibCubical.OpenFiber, LibCubical.OpenContr,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export OpenIntro OpenKanPi OpenGlueRules FiberTyping.
From Loquat.CartesianCircle Require Import ComGlueLaws Injectivity Functionality.
From Loquat.LibCubical Require OpenFiber OpenContr.
Import ListNotations.

(** The theorems below are proved by LibCubical.OpenFiber's and
    LibCubical.OpenContr's, taken at C1a's and this row's syntax,
    judgments, computability, definitions and rules: [gen x] applies
    the first library's [x] to them, and [genc x] the second's. The
    second components of [ty_dsubst_hfiber] and [ty_ren_hfiber] give
    the laws of the fiber's path type. *)

Local Notation gen x := (x dim cof dvar d0 d1 dsubst dscons dshift csubst entails
  ty tm TPi TSigma TPath TGlue var app pair plam unglue equiv equiv_fun hfiber glue_to_fiber
  ty_dsubst tm_dsubst ty_ren tm_ren ty_subst1 ty_dsubst1 ty_dshift tm_dshift ty_size
  wf_ctx wf_ty has_ty ty_eq tm_eq ren_ok ocompty ocomp ocompfam kan_comp
  (fun _ _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl)
  csubst_id dctx_id ty_dsubst_id tm_dsubst_id ty_dsubst_ren ty_ren_up_shift ty_subst1_shift
  ty_dsubst1_shift ty_dsubst_dscons_dshift tm_dsubst_dscons_dshift hfiber_path_ty
  (fun sigma B F v =>
     f_equal (fun X => match X with TSigma _ P => P | _ => X end) (ty_dsubst_hfiber sigma B B F v))
  (fun xi B F v =>
     f_equal (fun X => match X with TSigma _ P => P | _ => X end) (ty_ren_hfiber xi B B F v))
  ty_size_pos ty_size_dsubst ty_size_ren
  (fun Gamma => W_path [] Gamma) (fun Gamma A H => proj1 (proj2 judg_dsubst) _ _ _ H dshift)
  (hfiber_wf []) (wf_sigma_inv []) (ty_eq_subst1_arg []) (wf_glue_inv [])
  (glue_to_fiber_parts [])
  ocompty_wf ocomp_typed ocompty_path ocompty_sigma ocompty_glue ocompty_dsubst ocomp_dsubst
  ocompty_ren ocomp_ren ocomp_app_here ocomp_pair ocomp_plam
  (fun _ _ _ _ H => proj1 (ocomp_proj _ _ _ _ H)) ocomp_glue_face ocomp_unglue_any
  kan_comp_sigma_parts).

Local Notation genc x := (x dim cof dvar d0 d1 dsubst dscons dshift cor csubst cshift entails
  ty tm TPi TSigma TPath var app fst snd papp com tsplit contractible hfiber equiv equiv_fun
  contr_extend ty_dsubst tm_dsubst ty_ren ty_subst up scons ty_subst1 ty_dsubst1 ty_dshift
  tm_dshift dshift_ctx wf_ctx wf_ty has_ty tm_eq kan_ok ocompty ocomp ocomp_on kan_comp
  (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ => eq_refl)
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  (fun _ => eq_refl)
  csubst_comp entails_nil_or dctx_id dctx_comp dctx_dshift ty_dsubst_id tm_dsubst_id
  ty_dsubst_comp tm_dsubst_comp ty_subst1_shift ty_dsubst1_shift ty_dsubst_dscons_dshift
  ty_dsubst_contractible contr_path_ty equiv_contr_ty
  E_sym E_split_l E_split_r has_ty_cof_cut (proj1 (proj2 (proj2 judg_dsubst))) wf_ctx_dsubst
  kan_ok_contr_extend
  ocompty_wf ocomp_typed ocompty_dsubst ocomp_dsubst ocomp_tm_eq ocomp_proj ocomp_app_here
  ocomp_path).

(** * Systems *)

(** At a stage where [a ∨ b] holds, one of [a] and [b] holds, by the
    disjunction property, and [tsplit] is the term of that face. *)
Lemma ocomp_on_split Gamma A a t b u :
  ocompty Gamma A -> has_ty [cor a b] Gamma (tsplit a t b u) A ->
  ocomp_on a Gamma A t -> ocomp_on b Gamma A u ->
  ocomp_on (cor a b) Gamma A (tsplit a t b u).
Proof. apply (genc LibCubical.OpenContr.ocomp_on_split). Qed.

(** * The fiber type *)

(** The path component of the fiber at a computable element. *)
Lemma ocompty_fiber_path Delta T B F a v :
  ocompty Delta B -> ocomp Delta (TPi T (ty_ren S B)) F -> ocomp Delta T a ->
  ocomp Delta B v -> ocompty Delta (TPath (ty_dshift B) (app F a) v).
Proof. apply (gen LibCubical.OpenFiber.ocompty_fiber_path). Qed.

(** The family of the fiber at the stage itself. *)
Lemma hfiber_fam_here Delta T B F v :
  ocompty Delta T -> ocompty Delta B -> ocomp Delta (TPi T (ty_ren S B)) F ->
  ocomp Delta B v ->
  ocompty Delta T /\
  (forall a, ocomp Delta T a ->
     ocompty Delta (ty_subst1 a
       (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)))) /\
  (forall a a', ocomp Delta T a -> ocomp Delta T a' -> tm_eq [] Delta a a' T ->
     ty_eq [] Delta
       (ty_subst1 a (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)))
       (ty_subst1 a' (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)))).
Proof. apply (gen LibCubical.OpenFiber.hfiber_fam_here). Qed.

(** The fiber of a computable function over a computable element is a
    computable type. *)
Theorem ocompty_hfiber Delta T B F v :
  ocompty Delta T -> ocompty Delta B -> ocomp Delta (TPi T (ty_ren S B)) F ->
  ocomp Delta B v -> ocompty Delta (hfiber T B F v).
Proof. apply (gen LibCubical.OpenFiber.ocompty_hfiber). Qed.

(** [com] in the fiber, constant along the line, from [com] at the
    types no larger than its components. *)
Theorem kan_comp_hfiber T B F v :
  (forall C, ty_size C <= ty_size T + ty_size B -> kan_comp C) ->
  kan_comp (ty_dshift (hfiber T B F v)).
Proof. apply (gen LibCubical.OpenFiber.kan_comp_hfiber). Qed.

(** * Contractions *)

(** A computable contraction joins its centre to any computable
    element by a computable path. *)
Lemma ocomp_contr_path Delta A c x :
  wf_ctx [] Delta -> ocomp Delta (contractible A) c -> ocomp Delta A x ->
  ocomp Delta (TPath (ty_dshift A) (fst c) x) (app (snd c) x).
Proof. apply (genc LibCubical.OpenContr.ocomp_contr_path). Qed.

(** The second component of a computable equivalence at a computable
    element contracts the fiber over it. *)
Lemma ocomp_equiv_contr Delta T B f v :
  wf_ctx [] Delta -> ocomp Delta (equiv T B) f -> ocomp Delta B v ->
  ocomp Delta (contractible (hfiber T B (equiv_fun f) v)) (app (snd f) v).
Proof. apply (genc LibCubical.OpenContr.ocomp_equiv_contr). Qed.

(** [contr_extend] is a [com] in the constant line of [A], whose tube
    is computable where [b] holds, by the contraction's paths, and
    whose base is the contraction's centre. *)
Theorem ocomp_contr_extend Gamma A c b x :
  kan_comp (ty_dshift A) -> ocompty Gamma A -> ocomp Gamma (contractible A) c ->
  has_ty [b] Gamma x A -> ocomp_on b Gamma A x -> ocomp Gamma A (contr_extend A c b x).
Proof. apply (genc LibCubical.OpenContr.ocomp_contr_extend). Qed.

(** * The fiber of an element of a Glue type *)

(** Where the cofibration holds, [glue_to_fiber a f g] of a computable
    [g] whose [unglue] is [v] is computable in the fiber over [v]. *)
Theorem ocomp_glue_to_fiber Gamma a T f B g v :
  ocompty Gamma (TGlue a T f B) -> entails [] a -> ocomp Gamma (TGlue a T f B) g ->
  ocomp Gamma B v -> tm_eq [] Gamma (unglue a f g) v B ->
  ocomp Gamma (hfiber T B (equiv_fun f) v) (glue_to_fiber a f g).
Proof. apply (gen LibCubical.OpenFiber.ocomp_glue_to_fiber). Qed.
