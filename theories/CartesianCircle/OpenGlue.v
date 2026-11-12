(** Laws of C3's computability predicates for open terms at Glue
    types (OpenComputability.v), for closure under judgmental equality
    (OpenConversion.v) and reflection (Reflection.v): a Glue type whose
    cofibration holds has the computable elements of its [T]; an
    annotation of [unglue] survives a substitution of dimensions and
    moves along an equality of Glue types; [unglue] at an annotation is
    typed and congruent; and the function of a computable equivalence
    sends computable elements to computable ones.

    Source: Written here, following C2's OpenGlue.v (CartesianGlue),
    whose statements hold over C3's judgments, with the circle's case
    where a type is taken apart by its head, and Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, §3, Case Gl-C (p. 8) and
    rule Gl-E (p. 7), from which they differ as C2's do: an annotation
    of [unglue] is judgmentally equal to the type's, with a
    cofibration entailing and entailed by the type's, where Case
    Gl-C's is an equivalence forced equal to the type's at the same
    cofibration; and an equality of Glue types ([glue_eq]) compares
    cofibrations up to mutual entailment and partial types where the
    cofibration holds, where Gl-E has one cofibration and asks the
    Glue types forced equal there.
    The proofs but [whd_cases]'s are LibCubical.OpenGlue's, taken at
    C1a's and this row's syntax, judgments and computability.

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenStability Restriction GlueTyping.
From Loquat.CartesianInterval Require Export Instances.
From Loquat.LibCubical Require OpenGlue.
Import ListNotations.

(** The lemmas below but [whd_cases], which takes this row's types
    apart, are proved by LibCubical.OpenGlue's, taken at C1a's and this
    row's syntax, judgments, computability and rules: [gen x] applies
    the library's [x] to them. *)

Local Notation gen x := (x dim cof csubst entails cof_le ty tm TPi TGlue equiv app equiv_fun
  unglue ty_dsubst tm_dsubst ty_ren tm_ren up_ren S ty_subst1 ren_ok wf_ctx wf_ty has_ty ty_eq
  tm_eq ocomp
  entails_subst entails_le cof_le_refl cof_le_swap ty_dsubst_equiv ty_ren_equiv ty_ren_id
  tm_ren_id ty_ren_up_id ty_subst1_shift ren_ok_id
  T_conv T_unglue TE_refl TE_sym TE_glue Typing.E_refl E_sym E_trans E_conv E_unglue
  E_unglue_face
  wf_ctx_cof_weaken wf_glue_inv (proj1 (proj2 (proj2 judg_dsubst)))
  (proj1 (proj2 (proj2 (proj2 judg_dsubst)))) (proj2 (proj2 (proj2 (proj2 judg_dsubst))))
  (proj1 (proj2 (proj2 judg_cof_le))) (proj1 (proj2 (proj2 (proj2 judg_cof_le))))
  (proj2 (proj2 (proj2 (proj2 judg_cof_le)))) ty_eq_ren tm_eq_ren
  ocomp_glue ocomp_dsubst ocomp_app (fun _ _ _ _ H => proj1 (ocomp_proj _ _ _ _ H))).

(** * Glue types *)

(** Where its cofibration holds, a Glue type has the elements of its
    [T]. *)
Lemma ocomp_glue_holds Gamma a T f B u :
  entails [] a -> has_ty [] Gamma u (TGlue a T f B) -> ocomp Gamma T u ->
  ocomp Gamma (TGlue a T f B) u.
Proof. apply (gen LibCubical.OpenGlue.ocomp_glue_holds). Qed.

(** A type is a Glue type whose cofibration holds, or is its own head. *)
Lemma whd_cases A :
  (exists a T f B, A = TGlue a T f B /\ entails [] a) \/ whd [] A = A.
Proof.
  destruct A as [| | | | a T f B |]; try (now right).
  destruct (Decision.entails_dec [] a) as [Ha | Ha];
    [left; now exists a, T, f, B | right; now apply whd_glue_out].
Qed.

(** An annotation of [unglue] moved along an equality of Glue types, at
    a stage and a renaming. *)
Lemma glue_ann_move Gamma Delta a T f B a' T' f' B' rho xi a'' f'' :
  glue_eq [] Gamma a T f B a' T' f' B' ->
  ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
  glue_ann Delta (csubst rho a') (ty_ren xi (ty_dsubst rho T'))
    (tm_ren xi (tm_dsubst rho f')) (ty_ren xi (ty_dsubst rho B')) a'' f'' ->
  glue_ann Delta (csubst rho a) (ty_ren xi (ty_dsubst rho T))
    (tm_ren xi (tm_dsubst rho f)) (ty_ren xi (ty_dsubst rho B)) a'' f''.
Proof. apply (gen LibCubical.OpenGlue.glue_ann_move). Qed.

(** An annotation after a substitution of dimensions. *)
Lemma glue_ann_dsubst sigma Delta a T f B a' f' :
  glue_ann Delta a T f B a' f' ->
  glue_ann (dctx sigma Delta) (csubst sigma a) (ty_dsubst sigma T) (tm_dsubst sigma f)
    (ty_dsubst sigma B) (csubst sigma a') (tm_dsubst sigma f').
Proof. apply (gen LibCubical.OpenGlue.glue_ann_dsubst). Qed.

(** [unglue] at an annotation equal to the type's is typed, and
    congruent. *)
Lemma has_ty_unglue_ann Delta a T f B a' f' g :
  wf_ty [] Delta (TGlue a T f B) -> glue_ann Delta a T f B a' f' ->
  has_ty [] Delta g (TGlue a T f B) -> has_ty [] Delta (unglue a' f' g) B.
Proof. apply (gen LibCubical.OpenGlue.has_ty_unglue_ann). Qed.

Lemma tm_eq_unglue_ann Delta a T f B a' f' g g' :
  glue_ann Delta a T f B a' f' -> has_ty [] Delta g (TGlue a T f B) ->
  tm_eq [] Delta g g' (TGlue a T f B) ->
  tm_eq [] Delta (unglue a' f' g) (unglue a' f' g') B.
Proof. apply (gen LibCubical.OpenGlue.tm_eq_unglue_ann). Qed.

(** Where the cofibration holds, [unglue] at an annotation is the
    function of the type's equivalence. *)
Lemma tm_eq_unglue_face Delta a T f B a' f' g :
  glue_ann Delta a T f B a' f' -> has_ty [] Delta g (TGlue a T f B) -> entails [] a ->
  tm_eq [] Delta (unglue a' f' g) (app (equiv_fun f) g) B.
Proof. apply (gen LibCubical.OpenGlue.tm_eq_unglue_face). Qed.

(** * Equivalences *)

(** The function of a computable equivalence applied to a computable
    element. *)
Lemma ocomp_equiv_app Delta T B F g :
  ocomp Delta (equiv T B) F -> wf_ctx [] Delta -> ocomp Delta T g ->
  ocomp Delta B (app (equiv_fun F) g).
Proof. apply (gen LibCubical.OpenGlue.ocomp_equiv_app). Qed.
