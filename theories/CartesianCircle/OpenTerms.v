(** The term clause of C3's fundamental lemma of open terms, rule by
    rule, for the formation of booleans and path types, variables,
    booleans, conversion and systems: computability at every instance
    and computable substitution ([ofund_tm], [ofund_ty]) of the
    conclusion from that of the premises; and the closure of [ofund_tm]
    under equality of terms, which gives the clause for an equality of
    terms from either side. OpenTermsPiSigma.v has the rules of Π, Σ,
    paths and [com], OpenTermsGlue.v those of Glue.

    Source: Written here, following C2's OpenTerms.v (CartesianGlue),
    whose statements and proofs hold unchanged over C3's judgments;
    through it, following C1c's OpenFundamental.v (CartesianPiSigma),
    whose cases of the typing rules these are, and through it Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.3
    (Soundness, p. 17), whose [Γ ⊨ a : A] includes the computability of
    [A] (Remark 4.2 (5), p. 17). The proofs are
    LibCubical.OpenTerms's and LibCubical.OpenTermsBool's, taken at
    C1a's and this row's syntax, judgments and computability.

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenTypeEqGlue, CartesianCircle.OpenIf,
    CartesianInterval.Semantics, CartesianInterval.Decision,
    LibCubical.OpenTerms, LibCubical.OpenTermsBool, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Semantics Decision.
From Loquat.CartesianCircle Require Export OpenTypeEqGlue OpenIf.
From Loquat.LibCubical Require OpenTerms OpenTermsBool.
Import ListNotations.

(** The theorems below are proved by LibCubical.OpenTerms's and
    LibCubical.OpenTermsBool's, taken at C1a's and this row's syntax,
    judgments, computability, definitions and rules: [gen x] applies
    the first library's [x] to them, and [genb x] the second's. *)

Local Notation gen x := (x dim cof d0 d1 dsubst dscons dup csubst cshift_ctx cbot cor
  entails sat ty tm var tsplit TPath ty_dsubst tm_dsubst ty_subst tm_subst ty_dsubst1
  dshift_ctx dlift in_ctx wf_ctx wf_ty has_ty ty_eq tm_eq subst_ok ocompty ocomp osub
  ofund_ty ofund_tm
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ _ _ _ => eq_refl) (fun _ _ _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  Semantics.consistent Decision.entails_nil_or sat_entails sat_cons
  ty_dsubst_dsubst1 ty_subst_dsubst1 ty_binder_inst binder_inst in_ctx_dsubst
  W_path E_sym E_split_l E_split_r tm_eq_has_ty wf_ty_os ty_eq_os tm_eq_os has_ty_os
  osub_ok ocompty_path ocomp_conv ocomp_tm_eq).

Local Notation genb x := (x dim cof dsubst sat ty tm var TBool ttrue tfalse tif
  ty_dsubst tm_dsubst tm_ren ty_subst tm_subst ty_subst1 up scons (nf_tm SBool) in_ctx
  wf_ctx wf_ty has_ty tm_eq subst_ok ocompty ocomp osub ofund_ty ofund_tm
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ _ _ => eq_refl)
  (fun _ _ _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  sat_comp dctx_comp ty_dsubst_comp ty_dsubst_subst ty_subst_ext tm_dsubst_ren
  ty_dsubst_subst1 ty_subst_subst1 ty_subst1_up
  nf_true nf_false T_true T_false E_refl wf_ctx_dsubst wf_ty_os osub_ok osub_up osub_scons
  osub_dsubst ocompty_bool_wf ocomp_bool ocomp_if).

(** * Formation *)

Lemma ofund_ty_bool phi Gamma : ofund_ty phi Gamma TBool.
Proof. apply (genb LibCubical.OpenTermsBool.ofund_ty_bool). Qed.

Lemma ofund_ty_path phi Gamma A a0 a1 :
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  has_ty phi Gamma a0 (ty_dsubst1 d0 A) -> has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
  ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  ofund_tm phi Gamma a0 (ty_dsubst1 d0 A) -> ofund_tm phi Gamma a1 (ty_dsubst1 d1 A) ->
  ofund_ty phi Gamma (TPath A a0 a1).
Proof. apply (gen LibCubical.OpenTerms.ofund_ty_path). Qed.

(** * Variables, booleans and conversion *)

Lemma ofund_tm_var phi Gamma n A :
  in_ctx Gamma n A -> ofund_ty phi Gamma A -> ofund_tm phi Gamma (var n) A.
Proof. apply (gen LibCubical.OpenTerms.ofund_tm_var). Qed.

Lemma ofund_tm_true phi Gamma : ofund_tm phi Gamma ttrue TBool.
Proof. apply (genb LibCubical.OpenTermsBool.ofund_tm_true). Qed.

Lemma ofund_tm_false phi Gamma : ofund_tm phi Gamma tfalse TBool.
Proof. apply (genb LibCubical.OpenTermsBool.ofund_tm_false). Qed.

Lemma ofund_tm_conv phi Gamma t A B :
  ty_eq phi Gamma A B -> ofund_ty phi Gamma B -> ofund_tm phi Gamma t A -> ofund_tm phi Gamma t B.
Proof. apply (gen LibCubical.OpenTerms.ofund_tm_conv). Qed.

(** The term clause passes along an equality of terms. *)
Lemma ofund_tm_eq phi Gamma t u A :
  tm_eq phi Gamma t u A -> ofund_tm phi Gamma t A -> ofund_tm phi Gamma u A.
Proof. apply (gen LibCubical.OpenTerms.ofund_tm_eq). Qed.

Lemma ofund_tm_if phi Gamma C u v1 v2 :
  wf_ty phi (TBool :: Gamma) C -> ofund_ty phi (TBool :: Gamma) C ->
  ofund_tm phi Gamma u TBool -> ofund_tm phi Gamma v1 (ty_subst1 ttrue C) ->
  ofund_tm phi Gamma v2 (ty_subst1 tfalse C) ->
  ofund_tm phi Gamma (tif C u v1 v2) (ty_subst1 u C).
Proof. apply (genb LibCubical.OpenTermsBool.ofund_tm_if). Qed.

(** * Cofibrations *)

Lemma ofund_tm_abort phi Gamma A : entails phi cbot -> ofund_tm phi Gamma abort A.
Proof. apply (gen LibCubical.OpenTerms.ofund_tm_abort). Qed.

Lemma ofund_tm_split phi Gamma A a t b u :
  entails phi (cor a b) -> has_ty phi Gamma (tsplit a t b u) A ->
  ofund_ty phi Gamma A -> ofund_tm (a :: phi) Gamma t A -> ofund_tm (b :: phi) Gamma u A ->
  ofund_tm phi Gamma (tsplit a t b u) A.
Proof. apply (gen LibCubical.OpenTerms.ofund_tm_split). Qed.

(** * Examples *)

(** [if true then false else true] is computable at [bool] under no
    hypotheses. *)
Example ofund_tm_if_bool : ofund_tm [] [] (tif TBool ttrue tfalse ttrue) TBool.
Proof.
  apply (ofund_tm_if _ _ TBool ttrue); [apply W_bool, C_cons; [apply C_nil | apply W_bool, C_nil] |
    apply ofund_ty_bool | apply ofund_tm_true | apply ofund_tm_false | apply ofund_tm_true].
Qed.
