(** Computability of the introduction and elimination of C3's Glue
    types, for open terms: [unglue] of a computable element of a
    computable Glue type is computable, through the function of the
    type's equivalence where the cofibration holds; and [glue] of
    computable parts is computable, its [unglue] reducing to the part
    in the base.

    Source: Written here, following C2's OpenGlueRules.v
    (CartesianGlue), whose statements and proofs hold unchanged over
    C3's judgments, for Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Lemma 4.16 (3) and (5) (pp. 21–22),
    of which it proves computability only: (3)'s first conclusion at
    the type's own equivalence, without its boundary [φ ↦ w.1 u] or its
    second conclusion, and (5)(a) at one [glue] term, without (5)(b)
    and (5)(c), which the row's judgmental rules state. It is
    stated for C3's computability of open terms (OpenComputability.v),
    and proved stage by stage with Reflection.v's [reflect]. The proofs
    are LibCubical.OpenGlueRules's, taken at this row's syntax,
    judgments and computability.

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export Reflection.
From Loquat.LibCubical Require OpenGlueRules.
Import ListNotations.

(** The theorems below are proved by LibCubical.OpenGlueRules's, taken
    at C1a's and this row's syntax, judgments, computability and rules:
    [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar csubst entails ty tm TGlue equiv app equiv_fun glue
  unglue ty_dsubst tm_dsubst ty_ren tm_ren ren_ok wf_ctx wf_ty has_ty ty_eq tm_eq ocompty
  ocomp neutral_at
  (fun _ _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl)
  entails_dec dctx_id ty_dsubst_id ty_dsubst_equiv
  T_conv T_glue T_unglue TE_glue_face Typing.E_refl E_sym E_trans E_conv E_glue_face E_unglue
  E_unglue_face E_unglue_beta
  wf_ctx_cof_weaken wf_ctx_dsubst wf_ty_dsubst has_ty_dsubst
  (proj1 (proj2 (proj2 judg_dsubst))) (proj2 (proj2 (proj2 (proj2 judg_dsubst))))
  wf_ty_ren has_ty_ren tm_eq_ren
  ocompty_glue ocomp_glue reflect ocomp_typed ocomp_dsubst ocompty_ren ocomp_ren ocomp_tm_eq
  ocomp_unglue ocomp_glue_face ocomp_equiv_app has_ty_unglue_ann).

(** * [unglue] *)

(** At a stage where the cofibration holds, [unglue] is the function
    of the equivalence, computable at a computable equivalence; where
    it fails, [unglue] is computable by the clause of [ocomp] at Glue
    types. *)
Theorem ocomp_unglue_any Gamma a T f B u :
  ocompty Gamma (TGlue a T f B) -> ocomp Gamma (TGlue a T f B) u ->
  has_ty [a] Gamma f (equiv T B) -> ocomp Gamma B (unglue a f u).
Proof. apply (gen LibCubical.OpenGlueRules.ocomp_unglue_any). Qed.

(** * [glue] *)

(** [glue a t b] is computable when [t] is where [a] holds, [b] is,
    and [f] takes [t] to [b] where [a] holds: where [a] holds it equals
    [t], and its [unglue] at any annotation equals [b]. *)
Theorem ocomp_glue_intro Gamma a T f B t b :
  ocompty Gamma (TGlue a T f B) -> has_ty [a] Gamma t T ->
  tm_eq [a] Gamma (app (equiv_fun f) t) b B ->
  (forall rho, entails [] (csubst rho a) ->
   ocomp (dctx rho Gamma) (ty_dsubst rho T) (tm_dsubst rho t)) ->
  ocomp Gamma B b -> ocomp Gamma (TGlue a T f B) (glue a t b).
Proof. apply (gen LibCubical.OpenGlueRules.ocomp_glue_intro). Qed.
