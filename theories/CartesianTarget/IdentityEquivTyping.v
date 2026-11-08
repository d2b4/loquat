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

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Export IdentityTyping.

Lemma contractible_wf phi Gamma X : wf_ty phi Gamma X -> wf_ty phi Gamma (contractible X).
Proof.
  intros HX; pose proof (wf_ty_wf_ctx _ _ _ HX) as HG.
  assert (HG1 : wf_ctx phi (X :: Gamma)) by now apply C_cons.
  assert (HSX : wf_ty phi (X :: Gamma) (ty_ren S X)) by now apply wf_ty_weaken.
  assert (HG2 : wf_ctx phi (ty_ren S X :: X :: Gamma)) by now apply C_cons.
  unfold contractible; apply W_sigma; [exact HX |]; apply W_pi; [exact HSX |].
  apply W_path.
  - refine (proj1 (proj2 judg_dsubst) _ _ _ _ dshift).
    apply wf_ty_weaken; [| exact HG2]; now apply wf_ty_weaken.
  - rewrite ty_dsubst1_shift; apply T_var; [exact HG2 | apply in_there, in_here].
  - rewrite ty_dsubst1_shift; apply T_var; [exact HG2 | apply in_here].
Qed.

(** The contraction's type is the family of [contractible] at the centre. *)
Lemma contraction_type_eq A :
  TPi (fibX A) (TPath (ty_dshift (ty_ren S (fibX A))) (pair (var 1) (plam (var 1))) (var 0))
  = ty_subst1 centre (TPi (ty_ren S (fibX A))
      (TPath (ty_dshift (ty_ren S (ty_ren S (fibX A)))) (var 1) (var 0))).
Proof.
  unfold ty_subst1; cbn [ty_subst tm_subst]; rewrite ty_subst_dshift, ty_subst_up_shift.
  fold (ty_subst1 centre (ty_ren S (fibX A))); now rewrite ty_subst1_shift.
Qed.

Lemma id_is_equiv_body_typed phi Gamma A :
  wf_ty phi Gamma A ->
  has_ty phi (A :: Gamma) (pair centre (contraction (ty_ren S A))) (contractible (fibX A)).
Proof.
  intros HA; pose proof (fibX_wf _ _ _ HA) as HX.
  pose proof (contractible_wf _ _ _ HX) as HC; unfold contractible in HC.
  inversion HC as [| | ? ? ? ? _ HP | | | | | | | | | | ]; subst.
  unfold contractible; apply T_pair; [exact HX | exact HP | now apply centre_typed |].
  rewrite <- contraction_type_eq; now apply contraction_typed.
Qed.

Lemma id_is_equiv_typed phi Gamma A :
  wf_ty phi Gamma A -> has_ty phi Gamma (id_is_equiv A) (is_equiv A A id_fun).
Proof.
  intros HA; pose proof (fibX_wf _ _ _ HA) as HX.
  unfold id_is_equiv, is_equiv; apply T_lam; [exact HA | exact (contractible_wf _ _ _ HX) |].
  exact (id_is_equiv_body_typed _ _ _ HA).
Qed.

Lemma equiv_wf phi Gamma T B :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> wf_ty phi Gamma (equiv T B).
Proof.
  intros HT HB; pose proof (wf_ty_wf_ctx _ _ _ HT) as HG.
  assert (HG1 : wf_ctx phi (T :: Gamma)) by now apply C_cons.
  assert (HP : wf_ty phi Gamma (TPi T (ty_ren S B)))
    by (apply W_pi; [exact HT | now apply wf_ty_weaken]).
  assert (HG2 : wf_ctx phi (TPi T (ty_ren S B) :: Gamma)) by now apply C_cons.
  assert (HSB2 : wf_ty phi (TPi T (ty_ren S B) :: Gamma) (ty_ren S B))
    by now apply wf_ty_weaken.
  assert (HG3 : wf_ctx phi (ty_ren S B :: TPi T (ty_ren S B) :: Gamma))
    by now apply C_cons.
  assert (Hf : has_ty phi (ty_ren S B :: TPi T (ty_ren S B) :: Gamma) (var 1)
    (TPi (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S (ty_ren S B))))).
  { apply T_var; [exact HG3 |].
    replace (TPi (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S (ty_ren S B))))
      with (ty_ren S (ty_ren S (TPi T (ty_ren S B)))); [repeat constructor |].
    cbn; f_equal; rewrite !ty_ren_comp; now apply ty_ren_ext. }
  unfold equiv; apply W_sigma; [exact HP |]; apply W_pi; [exact HSB2 |].
  apply contractible_wf, hfiber_wf;
    [| | exact Hf | apply T_var; [exact HG3 | constructor]];
    repeat (apply wf_ty_weaken; [| assumption]); assumption.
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

Lemma id_equiv_typed phi Gamma A :
  wf_ty phi Gamma A -> has_ty phi Gamma (id_equiv A) (equiv A A).
Proof.
  intros HA; pose proof (equiv_wf _ _ _ _ HA HA) as HE; unfold equiv in HE |- *.
  inversion HE as [| | ? ? ? ? HP HF | | | | | | | | | | ]; subst.
  unfold id_equiv; apply T_pair; [exact HP | exact HF | now apply id_fun_typed |].
  eapply has_ty_at; [now apply id_is_equiv_typed | exact (is_equiv_id_eq A)].
Qed.

