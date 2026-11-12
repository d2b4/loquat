(** The clause of C3's fundamental lemma of open terms for an equality
    of types, for binders, Π and Σ types: computability at every
    instance and computable substitution ([ofund_ty]) passes along a
    binder's type to an equal one, and between two Π or two Σ types
    whose parts are equal and pass it.

    In C1c the computability of a type passes to any type equal to it,
    by induction on their sizes through the inversion of type equality
    (C1c's OpenTypeConv.v). In C3 this needs the fundamental lemma: a
    Glue type on a cofibration that holds equals its partial type, but
    is computable only if its base is, and an arbitrary well-formed
    base is computable only by the fundamental lemma. So the
    fundamental lemma carries the equivalence of the two sides'
    computability along the derivation of an equality, rule by rule,
    and this file proves its cases for Π and Σ types.

    Source: Written here, following C2's OpenTypeEq.v (CartesianGlue),
    whose statements and proofs hold unchanged over C3's judgments;
    through it, beside Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, Theorem 4.3 (Soundness, p. 17), whose [Γ ⊨ A = B] is
    proved with the other judgments by induction on the derivation (p.
    28), as here; but [Γ ⊨ A = B] (Definition 4.1, p. 16) relates the
    images of [A] and [B] under two substitutions forced equal, where
    the clauses here are unary: the fundamental lemma's clause for an
    equation is the computability of each side (OpenFundamental.v),
    and these lemmas pass it between the two; and C1c's
    OpenFundamental.v, whose cases of the
    formation of Π and Σ types these follow. The proofs are
    LibCubical.OpenTypeEq's, taken at this row's syntax, judgments and
    computability.

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenInstances OpenConversion Presupposition.
From Loquat.CartesianCircle Require Import Injectivity.
From Loquat.LibCubical Require OpenTypeEq.
Import ListNotations.

(** The lemmas below are proved by LibCubical.OpenTypeEq's, taken at
    C1a's and this row's syntax, judgments, computability, definitions
    and rules: [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof sat ty tm TPi TSigma ty_dsubst ty_ren ty_subst ty_subst1
  up scons in_ctx wf_ctx wf_ty ty_eq subst_ok ocompty ocomp osub ocompfam ofund_ty
  (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  in_here ty_subst_ren ty_subst_ext ty_subst1_up
  W_pi W_sigma TE_sym ty_eq_wf_ty wf_ty_wf_ctx wf_ty_binder ocompty_pi ocompty_sigma
  ocomp_conv osub_ok osub_scons osub_tail wf_ty_os ty_eq_os ocompfam_here ocompfam_inst).

(** * A binder's type *)

(** A computable substitution for a context extended by [A'] is one for
    the context extended by a type [A] equal to it. *)
Lemma osub_binder phi Gamma A A' rho tau Delta :
  ty_eq phi Gamma A' A -> sat rho phi ->
  osub tau (dctx rho (A' :: Gamma)) Delta -> osub tau (dctx rho (A :: Gamma)) Delta.
Proof. apply (gen LibCubical.OpenTypeEq.osub_binder). Qed.

(** The computability of a type under a binder passes to a binder of an
    equal type. *)
Lemma ofund_ty_binder phi Gamma A A' B :
  ty_eq phi Gamma A' A ->
  ofund_ty phi (A :: Gamma) B -> ofund_ty phi (A' :: Gamma) B.
Proof. apply (gen LibCubical.OpenTypeEq.ofund_ty_binder). Qed.

(** * The parts of a family *)

(** A computable family gives a computable domain and a computable
    family at every computable substitution of the extended context. *)
Lemma ofund_fam_parts phi Gamma A B :
  (forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
     ocompfam Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst (up tau) (ty_dsubst rho B))) ->
  ofund_ty phi Gamma A /\ ofund_ty phi (A :: Gamma) B.
Proof. apply (gen LibCubical.OpenTypeEq.ofund_fam_parts). Qed.

Lemma ofund_ty_pi_parts phi Gamma A B :
  ofund_ty phi Gamma (TPi A B) -> ofund_ty phi Gamma A /\ ofund_ty phi (A :: Gamma) B.
Proof. apply (gen LibCubical.OpenTypeEq.ofund_ty_pi_parts). Qed.

Lemma ofund_ty_sigma_parts phi Gamma A B :
  ofund_ty phi Gamma (TSigma A B) -> ofund_ty phi Gamma A /\ ofund_ty phi (A :: Gamma) B.
Proof. apply (gen LibCubical.OpenTypeEq.ofund_ty_sigma_parts). Qed.

(** * Formation *)

(** The cases of the formation of Π and Σ types, as in C1c's
    OpenFundamental.v. *)
Lemma ofund_ty_pi phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  ofund_ty phi Gamma A -> ofund_ty phi (A :: Gamma) B -> ofund_ty phi Gamma (TPi A B).
Proof. apply (gen LibCubical.OpenTypeEq.ofund_ty_pi). Qed.

Lemma ofund_ty_sigma phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  ofund_ty phi Gamma A -> ofund_ty phi (A :: Gamma) B -> ofund_ty phi Gamma (TSigma A B).
Proof. apply (gen LibCubical.OpenTypeEq.ofund_ty_sigma). Qed.

(** * Equal Π and Σ types *)

(** Two Π types whose domains and families are equal, each pair
    passing computability both ways, pass it both ways. *)
Theorem ofund_ty_pi_eq phi Gamma A A' B B' :
  ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
  (ofund_ty phi Gamma A <-> ofund_ty phi Gamma A') ->
  (ofund_ty phi (A :: Gamma) B <-> ofund_ty phi (A :: Gamma) B') ->
  ofund_ty phi Gamma (TPi A B) <-> ofund_ty phi Gamma (TPi A' B').
Proof. apply (gen LibCubical.OpenTypeEq.ofund_ty_pi_eq). Qed.

Theorem ofund_ty_sigma_eq phi Gamma A A' B B' :
  ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
  (ofund_ty phi Gamma A <-> ofund_ty phi Gamma A') ->
  (ofund_ty phi (A :: Gamma) B <-> ofund_ty phi (A :: Gamma) B') ->
  ofund_ty phi Gamma (TSigma A B) <-> ofund_ty phi Gamma (TSigma A' B').
Proof. apply (gen LibCubical.OpenTypeEq.ofund_ty_sigma_eq). Qed.

(** * Examples *)

(** [bool] is computable in any context, and so is [bool → bool]. *)
Example ofund_ty_bool_arrow : ofund_ty [] [] (TPi TBool TBool).
Proof.
  assert (Hb : forall Gamma, ofund_ty [] Gamma TBool)
    by (intros Gamma rho tau Delta _ Hos; exact (ocompty_bool_wf _ (proj1 Hos))).
  assert (HB : wf_ty [] [] TBool) by apply W_bool, C_nil.
  apply ofund_ty_pi;
    [exact HB | apply W_bool, C_cons; [apply C_nil | exact HB] | apply Hb | apply Hb].
Qed.
