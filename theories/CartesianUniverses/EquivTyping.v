(** Equal types of equivalences in C4: [contractible], [hfiber] and
    [equiv] of equal types are equal, and a homotopy fiber of a typed
    function at a typed point is a type; with the context that a
    judgment presupposes, and weakening of an equality of types by a
    term variable and by a dimension. For the typing of the identity
    equivalence (IdentityTyping.v).

    Source: Written here, for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 (pp. 442–443); the
    context presupposed as in C1c's [Presupposition.v]
    (CartesianPiSigma); C3's [EquivTyping.v] (CartesianCircle), whose
    statements and proofs hold unchanged over C4's judgments.

    The proofs of the lemmas on equivalences are
    LibCubical.EquivTyping's, taken at this row's judgments.

    System: CartesianUniverses. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses.Substitution, LibCubical.EquivTyping,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export Substitution.
From Loquat.LibCubical Require EquivTyping.
Import ListNotations.

(** * Contexts and weakening *)

Lemma judg_wf_ctx :
  (forall phi Gamma, wf_ctx phi Gamma -> wf_ctx phi Gamma) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> wf_ctx phi Gamma) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> wf_ctx phi Gamma) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> wf_ctx phi Gamma).
Proof. apply judg_mut; intros; auto using C_nil, C_cons. Qed.

Corollary wf_ty_wf_ctx phi Gamma A : wf_ty phi Gamma A -> wf_ctx phi Gamma.
Proof. apply judg_wf_ctx. Qed.

Lemma ty_eq_weaken phi Gamma A B C :
  wf_ctx phi (C :: Gamma) -> ty_eq phi Gamma A B ->
  ty_eq phi (C :: Gamma) (ty_ren S A) (ty_ren S B).
Proof. intros HC H; exact (ty_eq_ren _ _ _ _ _ _ (ren_ok_shift _ _) HC H). Qed.

Lemma ty_eq_dshift phi Gamma A B :
  ty_eq phi Gamma A B ->
  ty_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A) (ty_dshift B).
Proof. intros H; exact (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H dshift). Qed.

(** The lemmas below are proved by LibCubical.EquivTyping's, taken at
    C1a's and this row's syntax, judgments, definitions and rules:
    [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof d0 d1 cshift_ctx ty tm ty_dsubst1 ty_dshift
  dshift_ctx ty_ren tm_ren ty_subst1 TPi TSigma TPath var app contractible
  hfiber equiv in_ctx wf_ctx wf_ty has_ty ty_eq tm_eq
  (fun _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ => eq_refl)
  (fun _ _ => eq_refl)
  ty_dsubst1_shift ty_ren_comp ty_ren_ext ty_subst1_var0_shift
  in_here in_there C_cons W_pi W_sigma W_path T_var T_app TE_pi TE_sigma
  TE_path Typing.E_refl
  wf_ty_wf_ctx (fun phi Gamma A H => proj1 (proj2 judg_dsubst) phi Gamma A H dshift)
  wf_ty_weaken has_ty_weaken ty_eq_weaken ty_eq_dshift).

(** * Equal types of equivalences *)

Lemma contractible_eq phi Gamma X X' :
  wf_ty phi Gamma X -> ty_eq phi Gamma X X' ->
  ty_eq phi Gamma (contractible X) (contractible X').
Proof. apply (gen LibCubical.EquivTyping.contractible_eq). Qed.

(** The two ends of the path of a homotopy fiber, typed. *)
Lemma hfiber_ends phi Gamma T B f b :
  wf_ty phi Gamma T -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi (T :: Gamma) (app (tm_ren S f) (var 0)) (ty_ren S B) /\
  has_ty phi (T :: Gamma) (tm_ren S b) (ty_ren S B).
Proof. apply (gen LibCubical.EquivTyping.hfiber_ends). Qed.

Lemma hfiber_wf phi Gamma T B f b :
  wf_ty phi Gamma T -> wf_ty phi Gamma B ->
  has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  wf_ty phi Gamma (hfiber T B f b).
Proof. apply (gen LibCubical.EquivTyping.hfiber_wf). Qed.

Lemma hfiber_eq phi Gamma T T' B B' f b :
  wf_ty phi Gamma T -> ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' ->
  has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  ty_eq phi Gamma (hfiber T B f b) (hfiber T' B' f b).
Proof. apply (gen LibCubical.EquivTyping.hfiber_eq). Qed.

Lemma equiv_eq phi Gamma T T' B B' :
  wf_ty phi Gamma T -> wf_ty phi Gamma B ->
  ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' ->
  ty_eq phi Gamma (equiv T B) (equiv T' B').
Proof. apply (gen LibCubical.EquivTyping.equiv_eq). Qed.
