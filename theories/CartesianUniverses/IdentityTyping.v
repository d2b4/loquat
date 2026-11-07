(** The identity equivalence of any type of C4, typed: the centre of
    each homotopy fiber of the identity and the contraction of the
    fiber onto it, and the identity equivalence [id_equiv A] of
    [IdentityEquiv.v] in [equiv A A], which the typing of [com_u]
    (ComU.v) needs at any type.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (contractible types, homotopy fibers and
    equivalences, pp. 442–443); C3's [IdentityFibers.v] and
    [IdentityEquiv.v] (CartesianCircle), whose typing at [bool] these
    lemmas state at any type.

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export IdentitySquare.
Import ListNotations.

(** * The centre and the contraction *)

(** The homotopy fiber of the identity of [A] over the point [b], term
    index 0, in [A :: Γ]. *)
Definition fibX (A : ty) : ty := hfiber (ty_ren S A) (ty_ren S A) id_fun (var 0).

Lemma fib_ctx_fib phi Gamma A :
  wf_ty phi Gamma A -> fib_ctx phi (fibX A :: A :: Gamma) (ty_ren S (ty_ren S A)).
Proof.
  intros HA.
  assert (HG1 : wf_ctx phi (A :: Gamma))
    by (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA) | exact HA]).
  assert (HA1 : wf_ty phi (A :: Gamma) (ty_ren S A)) by now apply wf_ty_weaken.
  assert (HX : wf_ty phi (A :: Gamma) (fibX A)).
  { apply hfiber_wf; [exact HA1 | exact HA1 | now apply id_fun_typed |].
    apply T_var; [exact HG1 | apply in_here]. }
  assert (HG2 : wf_ctx phi (fibX A :: A :: Gamma)) by now apply C_cons.
  assert (Hy : has_ty phi (fibX A :: A :: Gamma) (var 0) (ty_ren S (fibX A)))
    by (apply T_var; [exact HG2 | apply in_here]).
  repeat split.
  - now apply wf_ty_weaken.
  - apply T_var; [exact HG2 | apply in_there, in_here].
  - exact (T_fst _ _ _ _ _ Hy).
  - eapply has_ty_at; [exact (T_snd _ _ _ _ _ Hy) |].
    unfold ty_subst1; cbn [ty_ren tm_ren ty_subst tm_subst id_fun up_ren scons].
    rewrite ty_ren_dshift, ty_subst_dshift, ty_ren_up_shift.
    f_equal; f_equal; apply ty_subst1_shift.
Qed.

Lemma fibX_wf phi Gamma A : wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) (fibX A).
Proof.
  intros HA.
  assert (HG1 : wf_ctx phi (A :: Gamma))
    by (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA) | exact HA]).
  apply hfiber_wf; [now apply wf_ty_weaken | now apply wf_ty_weaken
    | now apply id_fun_typed, wf_ty_weaken | apply T_var; [exact HG1 | apply in_here]].
Qed.

Lemma centre_typed phi Gamma A :
  wf_ty phi Gamma A -> has_ty phi (A :: Gamma) centre (fibX A).
Proof.
  intros HA.
  assert (HG1 : wf_ctx phi (A :: Gamma))
    by (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA) | exact HA]).
  assert (H0 : has_ty phi (A :: Gamma) (var 0) (ty_ren S A))
    by (apply T_var; [exact HG1 | apply in_here]).
  pose proof (fibX_wf _ _ _ HA) as HX; unfold fibX, hfiber in HX |- *.
  inversion HX as [| | ? ? ? ? HA1 HP | | | | | ]; subst.
  unfold centre; apply T_pair; [exact HA1 | exact HP | exact H0 |].
  unfold ty_subst1; cbn [ty_subst tm_subst id_fun tm_ren scons up_ren].
  rewrite ty_subst_dshift.
  change (ty_subst (scons (var 0) var) (ty_ren S (ty_ren S A)))
    with (ty_subst1 (var 0) (ty_ren S (ty_ren S A))).
  rewrite ty_subst1_shift; cbn; apply T_plam.
  - exact (wf_ty_dshift _ _ _ HA1).
  - exact (has_ty_dshift _ _ _ _ H0).
  - rewrite ty_dsubst1_shift; cbn; apply E_sym, id_fun_beta; assumption.
  - rewrite ty_dsubst1_shift; cbn; now apply Typing.E_refl.
Qed.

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

(** The pair [(q i, Λk.q' i k)], an element of the fiber over [b]. *)
Lemma pair_sq_typed psi Delta A i :
  fib_ctx psi Delta A -> wf_ty psi Delta (fiberTy A (var 1)) ->
  has_ty psi Delta
    (pair (sq_at A i d0) (plam (sq_at (ty_dshift A) (dshift_dim i) (dvar 0))))
    (fiberTy A (var 1)).
Proof.
  intros HF HW; pose proof HF as (HA & _ & _ & _).
  unfold fiberTy in HW |- *; inversion HW as [| | ? ? ? ? _ HP | | | | | ]; subst.
  apply T_pair; [exact HA | exact HP | now apply sq_at_typed |].
  rewrite fiberTy_subst1; now apply plam_sq_typed.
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

(** The contraction's path, with its body and its two ends. *)
Lemma contraction_path_wf phi Gamma A :
  wf_ty phi Gamma A ->
  wf_ty phi (fibX A :: A :: Gamma)
    (TPath (ty_dshift (ty_ren S (fibX A))) (pair (var 1) (plam (var 1))) (var 0)).
Proof.
  intros HA.
  pose proof (fibX_wf _ _ _ HA) as HX.
  assert (HG2 : wf_ctx phi (fibX A :: A :: Gamma))
    by (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HX) | exact HX]).
  assert (HX2 : wf_ty phi (fibX A :: A :: Gamma) (ty_ren S (fibX A)))
    by now apply wf_ty_weaken.
  assert (Hv : has_ty phi (fibX A :: A :: Gamma) (var 0) (ty_ren S (fibX A)))
    by (apply T_var; [exact HG2 | apply in_here]).
  apply W_path; rewrite ?ty_dsubst1_shift; [exact (wf_ty_dshift _ _ _ HX2) | | exact Hv].
  exact (has_ty_weaken _ _ _ _ _ (centre_typed _ _ _ HA) HG2).
Qed.

Local Notation sq_pair A :=
  (pair (sq_at (ty_dshift (ty_ren S (ty_ren S A))) (dvar 0) d0)
     (plam (sq_at (ty_dshift (ty_dshift (ty_ren S (ty_ren S A)))) (dvar 1) (dvar 0)))).

Lemma contraction_body_typed phi Gamma A :
  wf_ty phi Gamma A ->
  has_ty (cshift_ctx phi) (dshift_ctx (fibX A :: A :: Gamma)) (sq_pair A) (ty_dshift (ty_ren S (fibX A))).
Proof.
  intros HA.
  pose proof (fib_ctx_dshift _ _ _ (fib_ctx_fib _ _ _ HA)) as HF'.
  pose proof (fibX_wf _ _ _ HA) as HX.
  assert (HX2 : wf_ty phi (fibX A :: A :: Gamma) (ty_ren S (fibX A))).
  { apply wf_ty_weaken; [exact HX | apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HX) | exact HX]]. }
  rewrite fibX_dshift; apply pair_sq_typed; [exact HF' |].
  rewrite <- fibX_dshift; exact (wf_ty_dshift _ _ _ HX2).
Qed.

(** At [i = 0], the centre. *)
Lemma contraction_end0 phi Gamma A :
  wf_ty phi Gamma A ->
  tm_eq phi (fibX A :: A :: Gamma) (tm_dsubst1 d0 (sq_pair A)) (pair (var 1) (plam (var 1)))
    (ty_dsubst1 d0 (ty_dshift (ty_ren S (fibX A)))).
Proof.
  intros HA.
  pose proof (fib_ctx_fib _ _ _ HA) as HF; pose proof (fib_ctx_dshift _ _ _ HF) as HF'.
  pose proof (fibX_wf _ _ _ HA) as HX.
  assert (HX2 : wf_ty phi (fibX A :: A :: Gamma) (ty_ren S (fibX A))).
  { apply wf_ty_weaken; [exact HX | apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HX) | exact HX]]. }
  pose proof HX2 as HW; rewrite fibX_ren in HW; unfold fiberTy in HW.
  inversion HW as [| | ? ? ? ? HA2 HP | | | | | ]; subst.
  rewrite pair_sq_dsubst1, ty_dsubst1_shift, fibX_ren.
  apply E_pair; [exact HA2 | exact HP | now apply sq_at_i0 |].
  rewrite fiberTy_subst1; apply E_plam; [exact (plam_sq_typed _ _ _ d0 HF) |].
  now apply sq_at_i0.
Qed.

(** At [i = 1], the element [y], by η for pairs and for paths. *)
Lemma contraction_end1 phi Gamma A :
  wf_ty phi Gamma A ->
  tm_eq phi (fibX A :: A :: Gamma) (tm_dsubst1 d1 (sq_pair A)) (var 0)
    (ty_dsubst1 d1 (ty_dshift (ty_ren S (fibX A)))).
Proof.
  intros HA.
  pose proof (fib_ctx_fib _ _ _ HA) as HF; pose proof (fib_ctx_dshift _ _ _ HF) as HF'.
  pose proof (fibX_wf _ _ _ HA) as HX.
  assert (HG2 : wf_ctx phi (fibX A :: A :: Gamma))
    by (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HX) | exact HX]).
  assert (HX2 : wf_ty phi (fibX A :: A :: Gamma) (ty_ren S (fibX A)))
    by now apply wf_ty_weaken.
  assert (Hv : has_ty phi (fibX A :: A :: Gamma) (var 0) (ty_ren S (fibX A)))
    by (apply T_var; [exact HG2 | apply in_here]).
  pose proof HX2 as HW; rewrite fibX_ren in HW; unfold fiberTy in HW.
  inversion HW as [| | ? ? ? ? HA2 HP | | | | | ]; subst.
  rewrite pair_sq_dsubst1, ty_dsubst1_shift; rewrite fibX_ren in Hv |- *.
  eapply E_trans; [| apply E_sym, E_pair_eta, Hv].
  apply E_pair; [exact HA2 | exact HP | now apply sq_at_fst |].
  rewrite fiberTy_subst1; pose proof HF as (_ & Hb & _ & Hy).
  pose proof HF' as (HA2d & _ & _ & _).
  eapply E_trans;
    [apply E_plam; [exact (plam_sq_typed _ _ _ d1 HF) | now apply sq_at_i1] |].
  apply E_sym; eapply E_conv; [exact (E_path_eta _ _ _ _ _ _ Hy) |].
  apply TE_path; [now apply TE_refl | rewrite ty_dsubst1_shift
    | rewrite ty_dsubst1_shift; now apply Typing.E_refl].
  eapply tm_eq_at; [apply (E_app _ _ (ty_ren S (ty_ren S A))
    (ty_ren S (ty_ren S (ty_ren S A))));
    [apply Typing.E_refl, id_fun_typed, HA2 | apply E_sym, sq_at_fst, HF]
    | apply ty_subst1_shift].
Qed.

Lemma contraction_typed phi Gamma A :
  wf_ty phi Gamma A ->
  has_ty phi (A :: Gamma) (contraction (ty_ren S A))
    (TPi (fibX A)
       (TPath (ty_dshift (ty_ren S (fibX A))) (pair (var 1) (plam (var 1))) (var 0))).
Proof.
  intros HA.
  pose proof (fibX_wf _ _ _ HA) as HX.
  assert (HX2 : wf_ty phi (fibX A :: A :: Gamma) (ty_ren S (fibX A))).
  { apply wf_ty_weaken; [exact HX | apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HX) | exact HX]]. }
  unfold contraction; apply T_lam; [exact HX | exact (contraction_path_wf _ _ _ HA) | apply T_plam].
  - exact (wf_ty_dshift _ _ _ HX2).
  - exact (contraction_body_typed _ _ _ HA).
  - exact (contraction_end0 _ _ _ HA).
  - exact (contraction_end1 _ _ _ HA).
Qed.

(** * The identity equivalence *)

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
  inversion HC as [| | ? ? ? ? _ HP | | | | | ]; subst.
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
  inversion HE as [| | ? ? ? ? HP HF | | | | | ]; subst.
  unfold id_equiv; apply T_pair; [exact HP | exact HF | now apply id_fun_typed |].
  eapply has_ty_at; [now apply id_is_equiv_typed | exact (is_equiv_id_eq A)].
Qed.

