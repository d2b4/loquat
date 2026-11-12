(** The term clause of C3's fundamental lemma of open terms for the
    rules of Glue types: computability at every instance and computable
    substitution of a Glue type, of [glue] and of [unglue], from that
    of the premises; with the premises judged under the type's
    cofibration taken to an instance and substitution, under the
    cofibration's instance.

    Source: Written here, following C2's OpenTermsGlue.v
    (CartesianGlue), whose statements and proofs hold unchanged over
    C3's judgments; through it, beside Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness, p. 17),
    whose [Γ ⊨ J] relates the images under two substitutions forced
    equal (Definition 4.1, p. 16), where the clauses here are unary, at
    one computable substitution, and OpenTerms.v, whose cases these complete; each rule is answered by
    the computability of its former, in OpenTypeEqGlue.v and
    OpenGlueRules.v. The proofs are LibCubical.OpenTermsGlue's, taken
    at C1a's and this row's syntax, judgments and computability.

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability.
From Loquat.CartesianCircle Require Export OpenTermsPiSigma.
From Loquat.CartesianCircle Require Import IdentityEquiv.
From Loquat.LibCubical Require OpenTermsGlue.
Import ListNotations.

(** The theorems below are proved by LibCubical.OpenTermsGlue's,
    taken at C1a's and this row's syntax, judgments, computability,
    definitions and rules: [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar dsubst csubst entails cof_le sat
  ty tm TGlue equiv app equiv_fun glue unglue ty_dsubst tm_dsubst ty_subst tm_subst
  wf_ctx wf_ty has_ty tm_eq subst_ok ocompty ocomp osub ofund_ty ofund_tm
  (fun _ _ _ _ _ => eq_refl) (fun _ _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  (fun _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ _ => eq_refl)
  csubst_comp Instances.sat_le sat_cons sat_comp cof_le_cons
  dctx_id ty_dsubst_id ty_dsubst_comp tm_dsubst_comp ty_dsubst_subst tm_dsubst_subst
  ty_dsubst_equiv ty_subst_equiv
  W_glue wf_ctx_cof_weaken
  (proj1 (proj2 (proj2 judg_dsubst))) (proj2 (proj2 (proj2 (proj2 judg_dsubst))))
  (proj1 (proj2 (proj2 judg_cof_le))) (proj2 (proj2 (proj2 (proj2 judg_cof_le))))
  (proj1 (proj2 (proj2 judg_subst))) (proj2 (proj2 (proj2 (proj2 judg_subst))))
  subst_ok_cof wf_ty_os
  (fun _ _ _ H => proj1 H) osub_ok osub_dstage ofund_ty_stage ocompty_glue ocompty_dsubst
  ocomp_glue_intro ocomp_unglue_any).

(** * Formation *)

Lemma ofund_ty_glue phi Gamma a T f B :
  wf_ty phi Gamma B -> wf_ty (a :: phi) Gamma T -> has_ty (a :: phi) Gamma f (equiv T B) ->
  ofund_ty phi Gamma B -> ofund_ty (a :: phi) Gamma T -> ofund_tm (a :: phi) Gamma f (equiv T B) ->
  ofund_ty phi Gamma (TGlue a T f B).
Proof. apply (gen LibCubical.OpenTermsGlue.ofund_ty_glue). Qed.

(** * Introduction and elimination *)

Lemma ofund_tm_glue phi Gamma a T f B t u :
  wf_ty phi Gamma (TGlue a T f B) -> has_ty (a :: phi) Gamma t T ->
  tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
  ofund_ty phi Gamma (TGlue a T f B) -> ofund_tm phi Gamma u B -> ofund_tm (a :: phi) Gamma t T ->
  ofund_tm phi Gamma (glue a t u) (TGlue a T f B).
Proof. apply (gen LibCubical.OpenTermsGlue.ofund_tm_glue). Qed.

Lemma ofund_tm_unglue phi Gamma a T f B g :
  has_ty (a :: phi) Gamma f (equiv T B) -> ofund_tm phi Gamma g (TGlue a T f B) ->
  ofund_tm phi Gamma (unglue a f g) B.
Proof. apply (gen LibCubical.OpenTermsGlue.ofund_tm_unglue). Qed.

(** * Examples *)

(** Ungluing a computable element of the Glue type of [bool] along the
    identity equivalence gives a computable boolean. *)
Example ofund_tm_unglue_id a g :
  ofund_tm [] [] g (TGlue a TBool id_equiv TBool) ->
  ofund_tm [] [] (unglue a id_equiv g) TBool.
Proof.
  destruct (wf_glue_inv _ _ _ _ _ _ (glue_id_typed [] a)) as (_ & _ & Hf).
  exact (ofund_tm_unglue _ _ _ _ _ _ _ Hf).
Qed.
