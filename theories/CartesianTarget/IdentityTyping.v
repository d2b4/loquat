(** The centre and the contraction of each homotopy fiber of the
    identity of any type of C5, typed, which the identity equivalence
    ([IdentityEquivTyping.v]) and the typing of [com_u] (ComU.v) need;
    and the laws of the identity equivalence's types that the row of
    [IdentityEquivTyping.v] takes.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (contractible types, homotopy fibers and
    equivalences, pp. 442–443); C3's [IdentityFibers.v] (CartesianCircle),
    whose typing at [bool] these lemmas state at any type.

    C4's [IdentityTyping.v] (CartesianUniverses) holds unchanged over C5's
    judgments.

    The proofs are LibCubical.IdentityTyping's, taken at this row's judgments; the
    row keeps the laws of its syntax that the library takes.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Export IdentitySquare.
From Loquat.CartesianTarget Require Import Inversion.
From Loquat.LibCubical Require IdentityTyping.

(** The homotopy fiber of the identity of [A] over the point [b], term
    index 0, in [A :: Γ]. *)
Definition fibX (A : ty) : ty := hfiber (ty_ren S A) (ty_ren S A) id_fun (var 0).

(** The homotopy fiber of the identity of [A] over [b], whose element
    has [A] for its first component's type. *)
Definition fiberTy (A : ty) (b : tm) : ty :=
  TSigma A (TPath (ty_dshift (ty_ren S A)) (app id_fun (var 0)) (tm_ren S b)).

Lemma tm_subst1_shift u t : tm_subst1 u (tm_ren S t) = t.
Proof.
  unfold tm_subst1; rewrite tm_subst_ren; transitivity (tm_subst var t);
    [now apply tm_subst_ext | apply tm_subst_id].
Qed.

Lemma fiberTy_subst1 u A b :
  ty_subst1 u (TPath (ty_dshift (ty_ren S A)) (app id_fun (var 0)) (tm_ren S b))
  = TPath (ty_dshift A) (app id_fun u) b.
Proof.
  unfold ty_subst1; cbn [ty_subst tm_subst id_fun]; rewrite ty_subst_dshift.
  f_equal; [f_equal; apply ty_subst1_shift | apply tm_subst1_shift].
Qed.

Lemma fibX_dshift A :
  ty_dshift (ty_ren S (fibX A)) = fiberTy (ty_dshift (ty_ren S (ty_ren S A))) (var 1).
Proof.
  unfold fibX, hfiber, fiberTy, ty_dshift;
    cbn [ty_ren tm_ren ty_dsubst tm_dsubst id_fun up_ren].
  rewrite !ty_dsubst_ren, ty_ren_up_shift, !ty_dsubst_comp; f_equal.
Qed.

Lemma fibX_ren A : ty_ren S (fibX A) = fiberTy (ty_ren S (ty_ren S A)) (var 1).
Proof.
  unfold fibX, hfiber, fiberTy; cbn [ty_ren tm_ren id_fun up_ren].
  now rewrite ty_ren_dshift, ty_ren_up_shift.
Qed.

(** The body of the contraction at an end [r] of its dimension [i]. *)
Lemma pair_sq_dsubst1 r A :
  tm_dsubst1 r (pair (sq_at (ty_dshift A) (dvar 0) d0)
    (plam (sq_at (ty_dshift (ty_dshift A)) (dvar 1) (dvar 0))))
  = pair (sq_at A r d0) (plam (sq_at (ty_dshift A) (dshift_dim r) (dvar 0))).
Proof.
  unfold tm_dsubst1; cbn [tm_dsubst]; rewrite !tm_dsubst_sq_at, ty_dsubst_up_shift.
  fold (ty_dsubst1 r (ty_dshift A)); now rewrite ty_dsubst1_shift.
Qed.

Lemma hfiber_centre A :
  hfiber (ty_ren S A) (ty_ren S A) id_fun (var 0) = fiberTy (ty_ren S A) (var 0).
Proof. reflexivity. Qed.

(** The lemmas below are LibCubical.IdentityTyping's, taken at C1a's
    and this row's syntax, judgments, definitions, rules and lemmas:
    [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar d0 d1 dshift_dim cshift_ctx
  ty tm ty_dsubst1 tm_dsubst1 ty_dshift tm_dshift dshift_ctx ty_ren tm_ren ty_subst1
  TPi TSigma TPath hfiber var lam snd fst plam app pair papp id_fun centre contraction sq_at
  in_ctx wf_ctx wf_ty has_ty ty_eq tm_eq
  eq_refl eq_refl eq_refl eq_refl (fun _ => eq_refl) eq_refl (fun _ => eq_refl) eq_refl
  ty_subst1_shift ty_dsubst1_shift hfiber_centre fiberTy_subst1 fibX_dshift fibX_ren
  pair_sq_dsubst1
  in_here in_there C_cons W_path T_var T_lam T_pair T_fst T_snd T_plam TE_refl TE_path
  Typing.E_refl E_sym E_trans E_conv E_app E_pair E_plam E_pair_eta E_path_eta
  wf_ty_wf_ctx wf_ty_weaken has_ty_weaken wf_ty_dshift
  (fun phi Gamma n A H => has_ty_dshift phi Gamma (var n) A H)
  wf_sigma_inv hfiber_wf has_ty_at tm_eq_at id_fun_typed id_fun_beta fib_ctx_dshift
  sq_at_typed sq_at_i0 sq_at_i1 sq_at_fst plam_sq_typed).

Lemma fib_ctx_fib phi Gamma A :
  wf_ty phi Gamma A -> fib_ctx phi (fibX A :: A :: Gamma) (ty_ren S (ty_ren S A)).
Proof. apply (gen LibCubical.IdentityTyping.fib_ctx_fib). Qed.

Lemma fibX_wf phi Gamma A : wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) (fibX A).
Proof. apply (gen LibCubical.IdentityTyping.fibX_wf). Qed.

Lemma centre_typed phi Gamma A :
  wf_ty phi Gamma A -> has_ty phi (A :: Gamma) centre (fibX A).
Proof. apply (gen LibCubical.IdentityTyping.centre_typed). Qed.

(** The pair [(q i, Λk.q' i k)], an element of the fiber over [b]. *)
Lemma pair_sq_typed psi Delta A i :
  fib_ctx psi Delta A -> wf_ty psi Delta (fiberTy A (var 1)) ->
  has_ty psi Delta
    (pair (sq_at A i d0) (plam (sq_at (ty_dshift A) (dshift_dim i) (dvar 0))))
    (fiberTy A (var 1)).
Proof. apply (gen LibCubical.IdentityTyping.pair_sq_typed). Qed.

(** The contraction's path, with its body and its two ends. *)
Lemma contraction_path_wf phi Gamma A :
  wf_ty phi Gamma A ->
  wf_ty phi (fibX A :: A :: Gamma)
    (TPath (ty_dshift (ty_ren S (fibX A))) (pair (var 1) (plam (var 1))) (var 0)).
Proof. apply (gen LibCubical.IdentityTyping.contraction_path_wf). Qed.

Local Notation sq_pair A :=
  (pair (sq_at (ty_dshift (ty_ren S (ty_ren S A))) (dvar 0) d0)
     (plam (sq_at (ty_dshift (ty_dshift (ty_ren S (ty_ren S A)))) (dvar 1) (dvar 0)))).

Lemma contraction_body_typed phi Gamma A :
  wf_ty phi Gamma A ->
  has_ty (cshift_ctx phi) (dshift_ctx (fibX A :: A :: Gamma)) (sq_pair A) (ty_dshift (ty_ren S (fibX A))).
Proof. apply (gen LibCubical.IdentityTyping.contraction_body_typed). Qed.

(** At [i = 0], the centre. *)
Lemma contraction_end0 phi Gamma A :
  wf_ty phi Gamma A ->
  tm_eq phi (fibX A :: A :: Gamma) (tm_dsubst1 d0 (sq_pair A)) (pair (var 1) (plam (var 1)))
    (ty_dsubst1 d0 (ty_dshift (ty_ren S (fibX A)))).
Proof. apply (gen LibCubical.IdentityTyping.contraction_end0). Qed.

(** At [i = 1], the element [y], by η for pairs and for paths. *)
Lemma contraction_end1 phi Gamma A :
  wf_ty phi Gamma A ->
  tm_eq phi (fibX A :: A :: Gamma) (tm_dsubst1 d1 (sq_pair A)) (var 0)
    (ty_dsubst1 d1 (ty_dshift (ty_ren S (fibX A)))).
Proof. apply (gen LibCubical.IdentityTyping.contraction_end1). Qed.

Lemma contraction_typed phi Gamma A :
  wf_ty phi Gamma A ->
  has_ty phi (A :: Gamma) (contraction (ty_ren S A))
    (TPi (fibX A)
       (TPath (ty_dshift (ty_ren S (fibX A))) (pair (var 1) (plam (var 1))) (var 0))).
Proof. apply (gen LibCubical.IdentityTyping.contraction_typed). Qed.

(** * Laws of the identity equivalence's types

    The laws that the row of `IdentityEquivTyping.v`
    ([RowIdentityEquivTyping.v]) takes for LibCubical's
    [IdentityEquivTypingRow.v]. *)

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
