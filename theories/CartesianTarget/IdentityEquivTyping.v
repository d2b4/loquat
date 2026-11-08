(** The identity equivalence of any type of C5, typed: [contractible]
    and [equiv] well-formed, and the identity equivalence [id_equiv A]
    of [IdentityEquiv.v] in [equiv A A], which the typing of [com_u]
    (ComU.v) needs at any type.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (contractible types, homotopy fibers and
    equivalences, pp. 442–443); C3's [IdentityEquiv.v] (CartesianCircle),
    whose typing at [bool] these lemmas state at any type.

    C4's [IdentityEquivTyping.v] (CartesianUniverses) holds unchanged over C5's
    judgments.

    The proofs are LibCubical.IdentityEquivTyping's, taken at this row's judgments; the
    row keeps the laws of its syntax that the library takes.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Export IdentityTyping.
From Loquat.CartesianTarget Require Import Inversion.
From Loquat.LibCubical Require IdentityEquivTyping.

(** * Laws of this row's syntax, which the library takes *)

(** The contraction's type is the family of [contractible] at the centre. *)
Lemma contraction_type_eq A :
  TPi (fibX A) (TPath (ty_dshift (ty_ren S (fibX A))) (pair (var 1) (plam (var 1))) (var 0))
  = ty_subst1 centre (TPi (ty_ren S (fibX A))
      (TPath (ty_dshift (ty_ren S (ty_ren S (fibX A)))) (var 1) (var 0))).
Proof.
  unfold ty_subst1; cbn [ty_subst tm_subst]; rewrite ty_subst_dshift, ty_subst_up_shift.
  fold (ty_subst1 centre (ty_ren S (fibX A))); now rewrite ty_subst1_shift.
Qed.

(** The type of the proof that the identity is an equivalence is the family of [equiv] at the
    identity. *)
Lemma is_equiv_id_eq A :
  is_equiv A A id_fun = ty_subst1 id_fun (is_equiv (ty_ren S A) (ty_ren S A) (var 0)).
Proof.
  unfold ty_subst1, is_equiv; cbn [ty_subst].
  rewrite ty_subst_contractible, ty_subst_hfiber, !ty_subst_up_shift.
  fold (ty_subst1 id_fun (ty_ren S A)); now rewrite ty_subst1_shift.
Qed.

Lemma ty_ren_pi2 T B :
  ty_ren S (ty_ren S (TPi T (ty_ren S B))) =
  TPi (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S (ty_ren S B))).
Proof. cbn; f_equal; rewrite !ty_ren_comp; now apply ty_ren_ext. Qed.

Lemma equiv_snd_id A :
  ty_subst1 id_fun (TPi (ty_ren S A)
    (contractible (hfiber (ty_ren S (ty_ren S A)) (ty_ren S (ty_ren S A)) (var 1) (var 0))))
  = is_equiv A A id_fun.
Proof. symmetry; exact (is_equiv_id_eq A). Qed.

(** The lemmas below are LibCubical.IdentityEquivTyping's, taken at
    C1a's and this row's syntax, judgments, definitions, rules and
    lemmas: [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof d0 d1 cshift_ctx
  ty tm ty_dsubst1 ty_dshift dshift_ctx ty_ren ty_subst1 TPi TSigma TPath
  contractible hfiber equiv is_equiv var lam plam pair id_fun centre contraction
  id_is_equiv id_equiv in_ctx wf_ctx wf_ty has_ty
  (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
  (fun _ => eq_refl)
  ty_dsubst1_shift ty_ren_pi2 contraction_type_eq equiv_snd_id
  in_here in_there C_cons W_pi W_sigma W_path T_var T_lam T_pair
  wf_ty_wf_ctx wf_ty_weaken wf_ty_dshift wf_sigma_inv hfiber_wf
  id_fun_typed fibX_wf centre_typed contraction_typed).

Lemma contractible_wf phi Gamma X : wf_ty phi Gamma X -> wf_ty phi Gamma (contractible X).
Proof. apply (gen LibCubical.IdentityEquivTyping.contractible_wf). Qed.

Lemma id_is_equiv_body_typed phi Gamma A :
  wf_ty phi Gamma A ->
  has_ty phi (A :: Gamma) (pair centre (contraction (ty_ren S A))) (contractible (fibX A)).
Proof. apply (gen LibCubical.IdentityEquivTyping.id_is_equiv_body_typed). Qed.

Lemma id_is_equiv_typed phi Gamma A :
  wf_ty phi Gamma A -> has_ty phi Gamma (id_is_equiv A) (is_equiv A A id_fun).
Proof. apply (gen LibCubical.IdentityEquivTyping.id_is_equiv_typed). Qed.

Lemma equiv_wf phi Gamma T B :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> wf_ty phi Gamma (equiv T B).
Proof. apply (gen LibCubical.IdentityEquivTyping.equiv_wf). Qed.

Lemma id_equiv_typed phi Gamma A :
  wf_ty phi Gamma A -> has_ty phi Gamma (id_equiv A) (equiv A A).
Proof. apply (gen LibCubical.IdentityEquivTyping.id_equiv_typed). Qed.
