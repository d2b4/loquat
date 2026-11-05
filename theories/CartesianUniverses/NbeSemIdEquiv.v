(** The identity equivalence of a decoding in C4's completeness model
    (C4's Norm, part (n3d8h2c2a), docs/plans/c4-norm.md): where [c] is
    of a universe at every substitution of dimensions ([cuniv_tm],
    NbeKanValid.v), the centre and the contraction of the fibers of the
    identity of [TEl c] are semantically typed, and so
    [id_is_equiv (TEl c)] is of type [is_equiv (TEl c) (TEl c) id_fun]
    ([csem_id_is_equiv]) and [id_equiv (TEl c)] of type
    [equiv (TEl c) (TEl c)] ([csem_id_equiv]). In the context [TU j],
    at two codes related at [TU j], the two identity equivalences are
    related ([cper_id_equiv]), and so are their proofs
    ([cper_id_is_equiv]): [com_u]'s equivalence along a trivial
    direction is the first, and [coe_is_equiv] coerces from the second.

    Source: Written here, following IdentityTyping.v's [centre_typed],
    [contraction_typed] and [id_is_equiv_typed], with the semantic
    rules, for the paper's [e'] (Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science
    31, 2021, published version, §2.12, p. 450), read in the
    completeness model of NbeSemJudg.v. C3 (CartesianCircle) has no
    universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemIdSquare,
    CartesianUniverses.NbeSemPathLam, CartesianUniverses.NbeSemPath,
    CartesianUniverses.NbeSemSigma, CartesianUniverses.NbeSemPi,
    CartesianUniverses.NbeSemEl, CartesianUniverses.SyntaxLaws,
    CartesianUniverses.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeSemIdSquare.
From Loquat.CartesianUniverses Require Import NbeSemPathLam NbeSemPath NbeSemSigma NbeSemPi NbeSemEl
  SyntaxLaws SubstLaws.
Import ListNotations.

(** * The centre and the contraction *)

Lemma csem_centre phi Gamma c : cuniv_tm phi Gamma c -> csem_has_ty phi (TEl c :: Gamma) centre (fibX (TEl c)).
Proof.
  intros H; pose proof (cuniv_wk _ _ _ _ (cuniv_csv _ _ _ H) H) as H1.
  assert (H0 : csem_has_ty phi (TEl c :: Gamma) (var 0) (ty_ren S (TEl c)))
    by (apply csem_var; [exact (cuniv_ctx _ _ _ H1) | apply in_here]).
  unfold centre, fibX, hfiber; apply csem_pair; [exact (cuniv_wf _ _ _ H1) | | exact H0 |].
  - exact (csem_hfiber_fam _ _ _ _ _ _ id_fun (var 0) (cuniv_csv _ _ _ H1) (cuniv_csv _ _ _ H1)
      (csem_id_fun _ _ _ H1) H0).
  - change (app (tm_ren S id_fun) (var 0)) with (app id_fun (var 0)).
    rewrite fiberTy_subst1; apply csem_plam.
    + pose proof (cuniv_ctx _ _ _ (cuniv_dshift _ _ _ H1)) as G1.
      rewrite <- ty_ren_dshift; apply csem_var; [exact G1 | apply in_here].
    + rewrite ty_dsubst1_shift; exact (csem_tm_sym _ _ _ _ _ (csem_id_fun_beta _ _ _ _ H1 H0)).
    + rewrite ty_dsubst1_shift; exact H0.
Qed.

Lemma csem_contraction phi Gamma c : cuniv_tm phi Gamma c ->
  csem_has_ty phi (TEl c :: Gamma) (contraction (ty_ren S (TEl c)))
    (TPi (fibX (TEl c)) (TPath (ty_dshift (ty_ren S (fibX (TEl c)))) (pair (var 1) (plam (var 1))) (var 0))).
Proof.
  intros H; pose proof (cfib_fib _ _ _ H) as HF; pose proof (cfib_dshift _ _ _ HF) as HF'.
  pose proof (proj1 HF) as H2.
  destruct (cfib_id _ _ _ HF) as (Hb & Hf & Hs).
  assert (Hy : csem_has_ty phi (fibX (TEl c) :: TEl c :: Gamma) (var 0) (ty_ren S (fibX (TEl c))))
    by (apply csem_var; [exact (cfib_ctx _ _ _ HF) | apply in_here]).
  rewrite fibX_ren in Hy.
  unfold contraction; apply csem_lam; [exact (csem_fibX _ _ _ H) |]; apply csem_plam.
  - rewrite fibX_dshift; exact (csem_pair_sq _ _ _ (dvar 0) HF').
  - (* At [i = 0], the centre. *)
    rewrite pair_sq_dsubst1, ty_dsubst1_shift, fibX_ren; unfold fiberTy.
    apply csem_pair; [exact (cuniv_wf _ _ _ H2) | exact (csem_fiberTy_fam _ _ _ HF)
      | exact (csem_sq_at_i0 _ _ _ _ HF) |].
    rewrite fiberTy_subst1; apply csem_plam_cong; [exact (csem_plam_sq _ _ _ d0 HF) |].
    exact (csem_sq_at_i0 _ _ _ (dvar 0) HF').
  - (* At [i = 1], the element [y], by η for pairs and for paths. *)
    rewrite pair_sq_dsubst1, ty_dsubst1_shift, fibX_ren.
    eapply csem_tm_trans; [| exact (csem_tm_sym _ _ _ _ _ (csem_pair_eta _ _ _ _ _ Hy))].
    unfold fiberTy; apply csem_pair; [exact (cuniv_wf _ _ _ H2) | exact (csem_fiberTy_fam _ _ _ HF)
      | exact (csem_sq_at_fst _ _ _ HF) |].
    rewrite fiberTy_subst1.
    eapply csem_tm_trans;
      [apply csem_plam_cong; [exact (csem_plam_sq _ _ _ d1 HF) | exact (csem_sq_at_i1 _ _ _ (dvar 0) HF')] |].
    apply csem_tm_sym; eapply csem_tm_conv; [exact (csem_path_eta _ _ _ _ _ _ Hs) |].
    apply csem_ty_path; [exact (cuniv_wf _ _ _ (cuniv_dshift _ _ _ H2)) | | rewrite ty_dsubst1_shift; exact Hb].
    rewrite ty_dsubst1_shift; pose proof (csem_sq_at_fst _ _ _ HF) as Q.
    eapply csem_tm_trans; [exact (csem_id_fun_beta _ _ _ _ H2 Hf) |].
    eapply csem_tm_trans; [exact (csem_tm_sym _ _ _ _ _ Q) |].
    exact (csem_tm_sym _ _ _ _ _ (csem_id_fun_beta _ _ _ _ H2 (csem_sq_at _ _ _ _ _ HF))).
Qed.

(** * The identity equivalence *)

(** [e'], the proof that the identity of a decoding is an
    equivalence. *)
Theorem csem_id_is_equiv phi Gamma c : cuniv_tm phi Gamma c ->
  csem_has_ty phi Gamma (id_is_equiv (TEl c)) (is_equiv (TEl c) (TEl c) id_fun).
Proof.
  intros H; unfold id_is_equiv, is_equiv; apply csem_lam; [exact (cuniv_wf _ _ _ H) |].
  change (hfiber (ty_ren S (TEl c)) (ty_ren S (TEl c)) (tm_ren S id_fun) (var 0)) with (fibX (TEl c)).
  unfold contractible; apply csem_pair;
    [exact (csem_fibX _ _ _ H) | exact (csem_contr_fam _ _ _ _ (csv_fibX _ _ _ H)) | exact (csem_centre _ _ _ H) |].
  eapply csem_tm_at; [exact (csem_contraction _ _ _ H) |].
  unfold ty_subst1; cbn [ty_subst tm_subst]; rewrite ty_subst_dshift, ty_subst_up_shift.
  fold (ty_subst1 centre (ty_ren S (fibX (TEl c)))); now rewrite ty_subst1_shift.
Qed.

(** The identity equivalence of a decoding. *)
Theorem csem_id_equiv phi Gamma c : cuniv_tm phi Gamma c ->
  csem_has_ty phi Gamma (id_equiv (TEl c)) (equiv (TEl c) (TEl c)).
Proof.
  intros H; pose proof (cuniv_csv _ _ _ H) as HA; unfold id_equiv, equiv.
  pose proof (csem_id_fun _ _ _ H) as Hf.
  apply csem_pair; [exact (proj1 Hf) | exact (csem_equiv_fam _ _ _ _ _ _ HA HA) | exact Hf |].
  eapply csem_tm_at; [exact (csem_id_is_equiv _ _ _ H) |].
  change (TPi (ty_ren S (TEl c)) (contractible (hfiber (ty_ren S (ty_ren S (TEl c)))
    (ty_ren S (ty_ren S (TEl c))) (var 1) (var 0)))) with (is_equiv (ty_ren S (TEl c)) (ty_ren S (TEl c)) (var 0)).
  unfold ty_subst1; rewrite ty_subst_is_equiv; fold (ty_subst1 id_fun (ty_ren S (TEl c))).
  rewrite ty_subst1_shift; reflexivity.
Qed.

(** * At related codes *)

(** A term semantically of a type in the context [TU j], at two codes
    related at [TU j]. *)
Lemma csem_univ_inst j t A b b' rho rho' delta : csem_has_ty [] [TU j] t A -> cereg rho -> cereg rho' ->
  cper (TU j) rho delta (ceval b rho delta) (ceval b' rho' delta) ->
  cper (ty_subst (scons b var) A) rho delta (ceval (tm_subst (scons b var) t) rho delta)
    (ceval (tm_subst (scons b' var) t) rho' delta).
Proof.
  intros (_ & H) G G' Hb; apply H; [intros a [] | exact G | exact G' |].
  split; [exact I | exact Hb].
Qed.

Lemma cuniv_var0 j : cuniv_tm [] [TU j] (var 0).
Proof.
  exists j; intros zeta; apply csem_var; [| apply in_here].
  exact (csem_ctx_cons _ _ _ (csem_ctx_nil _) (csem_univ _ _ _ (csem_ctx_nil _))).
Qed.

(** The identity equivalences of two codes related at [TU j] are
    related at the type of equivalences of the left one's decoding, and
    so are their proofs that the identity is an equivalence. *)
Theorem cper_id_is_equiv j b b' rho rho' delta : cereg rho -> cereg rho' ->
  cper (TU j) rho delta (ceval b rho delta) (ceval b' rho' delta) ->
  cper (is_equiv (TEl b) (TEl b) id_fun) rho delta (ceval (id_is_equiv (TEl b)) rho delta)
    (ceval (id_is_equiv (TEl b')) rho' delta).
Proof.
  intros G G' Hb; pose proof (csem_univ_inst _ _ _ _ _ _ _ _ (csem_id_is_equiv _ _ _ (cuniv_var0 j)) G G' Hb) as H.
  rewrite ty_subst_is_equiv, !tm_subst_id_is_equiv in H; exact H.
Qed.

Theorem cper_id_equiv j b b' rho rho' delta : cereg rho -> cereg rho' ->
  cper (TU j) rho delta (ceval b rho delta) (ceval b' rho' delta) ->
  cper (equiv (TEl b) (TEl b)) rho delta (ceval (id_equiv (TEl b)) rho delta)
    (ceval (id_equiv (TEl b')) rho' delta).
Proof.
  intros G G' Hb; pose proof (csem_univ_inst _ _ _ _ _ _ _ _ (csem_id_equiv _ _ _ (cuniv_var0 j)) G G' Hb) as H.
  unfold id_equiv in H |- *; cbn [tm_subst] in H; rewrite ty_subst_equiv, !tm_subst_id_is_equiv in H; exact H.
Qed.

(** * Examples *)

(** The identity equivalence of the decoding of a variable of a
    universe, and the fiber's context over it. *)
Example csem_id_equiv_var j : csem_has_ty [] [TU j] (id_equiv (TEl (var 0))) (equiv (TEl (var 0)) (TEl (var 0))).
Proof. exact (csem_id_equiv _ _ _ (cuniv_var0 j)). Qed.

Example cfib_var j : cfib [] [fibX (TEl (var 0)); TEl (var 0); TU j] (var 2).
Proof. exact (cfib_fib _ _ _ (cuniv_var0 j)). Qed.
