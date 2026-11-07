(** The identity equivalence of a decoding in the semantic judgments of C4's gluing family
    (GluingSemantic.v): over a variable of a universe, the centre of the identity's fiber, its
    contraction (GluingIdSquare.v), the proof that the identity is an equivalence and the identity
    equivalence are glued, given the Kan predicate at the universe's level ([gsem_id_equiv]). Part
    (n4e6b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeSemIdEquiv.v, the same terms in the completeness model.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingIdSquare.
From Loquat.CartesianUniverses Require Import GluingKan GluingUniv GluingEquivTy GluingPiSigma GluingPathRules GluingSigmaRules Presupposition.
Import ListNotations.

Section Id.
Variables (j : nat) (phi : list cof) (Gamma : list ty) (n : nat).
Hypotheses (GK : forall X rho delta, cereg rho -> gkan j X rho delta)
  (HC : in_ctx Gamma n (TU j)) (HG : wf_ctx phi Gamma).

Local Notation A := (TEl (var n)).

Let Tc : has_ty phi Gamma (var n) (TU j) := T_var _ _ _ _ HG HC.
Let HA : wf_ty phi Gamma A := W_El _ _ _ _ Tc.
Let IA : gsem_ty phi Gamma A := gsem_W_El _ _ _ _ Tc (gsem_var _ _ _ _ HC).
Let HG1 : wf_ctx phi (A :: Gamma) := C_cons _ _ _ HG HA.
Let HA1 : wf_ty phi (A :: Gamma) (ty_ren S A) := wf_ty_weaken _ _ _ _ HA HG1.
Let IA1 : gsem_ty phi (A :: Gamma) (ty_ren S A) := gsem_ty_wk _ _ _ _ HA IA.
Let T0 : has_ty phi (A :: Gamma) (var 0) (ty_ren S A) := T_var _ _ _ _ HG1 (in_here _ _).
Let I0 : gsem_tm phi (A :: Gamma) (var 0) (ty_ren S A) := gsem_var _ _ _ _ (in_here _ _).
Let HX : wf_ty phi (A :: Gamma) (fibX A) := fibX_wf _ _ _ HA.
Let IF : gsem_tm phi (A :: Gamma) id_fun (TPi (ty_ren S A) (ty_ren S (ty_ren S A))) :=
  gsem_id_fun phi (A :: Gamma) (S n) HA1 IA1.

(** The fiber over the variable. *)
Let IX : gsem_ty phi (A :: Gamma) (fibX A) :=
  gsem_W_hfiber _ _ _ _ _ _ HA1 HA1 (id_fun_typed _ _ _ HA1) T0 IA1 IA1 IF I0.

(** The centre. *)
Lemma gsem_centre : gsem_tm phi (A :: Gamma) centre (fibX A).
Proof.
  pose proof (centre_typed _ _ _ HA) as _.
  pose proof HX as WX; unfold fibX, hfiber in WX |- *; destruct (wf_sigma_inv _ _ _ _ WX) as (_ & HP).
  unfold centre; apply gsem_T_pair; [exact HA1 | exact HP | exact T0 | | exact IA1
    | exact (gsem_hfiber_fam _ _ _ _ id_fun (var 0) HA1 HA1 (id_fun_typed _ _ _ HA1) T0 IA1 IF I0) | exact I0 |];
    change (tm_ren S id_fun) with id_fun; rewrite fiberTy_subst1.
  - apply T_plam; [exact (wf_ty_dshift _ _ _ HA1) | exact (has_ty_dshift _ _ _ _ T0) | |].
    + rewrite ty_dsubst1_shift; exact (E_sym _ _ _ _ _ (id_fun_beta _ _ _ _ HA1 T0)).
    + rewrite ty_dsubst1_shift; exact (Typing.E_refl _ _ _ _ T0).
  - apply gsem_T_plam; [exact (wf_ty_dshift _ _ _ HA1) | exact (has_ty_dshift _ _ _ _ T0) | | | |].
    + rewrite ty_dsubst1_shift; exact (E_sym _ _ _ _ _ (id_fun_beta _ _ _ _ HA1 T0)).
    + rewrite ty_dsubst1_shift; exact (Typing.E_refl _ _ _ _ T0).
    + exact (gsem_ty_dshift _ _ _ HA1 IA1).
    + exact (gsem_tm_dshift _ _ _ _ T0 I0).
Qed.

(** The context of a fiber. *)
Let HG2 : wf_ctx phi (fibX A :: A :: Gamma) := C_cons _ _ _ HG1 HX.
Let HX2 : wf_ty phi (fibX A :: A :: Gamma) (ty_ren S (fibX A)) := wf_ty_weaken _ _ _ _ HX HG2.
Let IX2 : gsem_ty phi (fibX A :: A :: Gamma) (ty_ren S (fibX A)) := gsem_ty_wk _ _ _ _ HX IX.
Let Tv : has_ty phi (fibX A :: A :: Gamma) (var 0) (ty_ren S (fibX A)) := T_var _ _ _ _ HG2 (in_here _ _).
Let Iv : gsem_tm phi (fibX A :: A :: Gamma) (var 0) (ty_ren S (fibX A)) := gsem_var _ _ _ _ (in_here _ _).

Lemma gidf_fib : gidf j phi (fibX A :: A :: Gamma) (S (S n)).
Proof.
  pose proof Tv as Tv1; pose proof Iv as Iv1; rewrite fibX_ren in Tv1, Iv1; unfold fiberTy in Tv1, Iv1.
  constructor.
  - exact (fib_ctx_fib _ _ _ HA).
  - exact (in_there _ _ _ _ (in_there _ _ _ _ HC)).
  - exact (gsem_var _ _ _ _ (in_there _ _ _ _ (in_here _ _))).
  - exact (gsem_T_fst _ _ _ _ _ Tv1 Iv1).
  - pose proof (gsem_T_snd _ _ _ _ _ Tv1 Iv1) as H; rewrite fiberTy_subst1 in H; exact H.
Qed.

(** The contraction. *)
Lemma gsem_contraction :
  gsem_tm phi (A :: Gamma) (contraction (ty_ren S A))
    (TPi (fibX A) (TPath (ty_dshift (ty_ren S (fibX A))) (pair (var 1) (plam (var 1))) (var 0))).
Proof.
  pose proof (contraction_path_wf _ _ _ HA) as WP.
  pose proof (contraction_body_typed _ _ _ HA) as Tb.
  pose proof (contraction_end0 _ _ _ HA) as E0.
  pose proof (contraction_end1 _ _ _ HA) as E1.
  pose proof (wf_ty_dshift _ _ _ HX2) as WD.
  pose proof (gsem_ty_dshift _ _ _ HX2 IX2) as ID.
  unfold contraction; apply gsem_T_lam; [exact HX | exact (T_plam _ _ _ _ _ _ WD Tb E0 E1) | exact IX | |].
  - refine (gsem_W_path _ _ _ _ _ WP ID _ _); rewrite ty_dsubst1_shift.
    + exact (gsem_tm_wk _ _ _ _ _ (centre_typed _ _ _ HA) gsem_centre).
    + exact Iv.
  - apply gsem_T_plam; [exact WD | exact Tb | exact E0 | exact E1 | exact ID |].
    rewrite fibX_dshift.
    refine (gsem_pair_sq j GK _ _ _ (dvar 0) (gidf_dshift _ _ _ _ gidf_fib) _).
    rewrite fibX_dshift in WD; exact WD.
Qed.

(** The proof that the identity is an equivalence. *)
Theorem gsem_id_is_equiv : gsem_tm phi Gamma (id_is_equiv A) (is_equiv A A id_fun).
Proof.
  pose proof (contractible_wf _ _ _ HX) as HC1.
  pose proof (gsem_W_contractible _ _ _ HX IX) as IC.
  unfold id_is_equiv, is_equiv; apply gsem_T_lam; [exact HA | exact (id_is_equiv_body_typed _ _ _ HA) | exact IA | exact IC |].
  pose proof HC1 as WC; unfold contractible in WC; destruct (wf_sigma_inv _ _ _ _ WC) as (_ & HP).
  change (hfiber (ty_ren S A) (ty_ren S A) (tm_ren S id_fun) (var 0)) with (fibX A).
  unfold contractible; apply gsem_T_pair;
    [exact HX | exact HP | exact (centre_typed _ _ _ HA) | | exact IX | exact (gsem_contr_fam _ _ _ HX IX) | exact gsem_centre |];
    rewrite <- contraction_type_eq; [exact (contraction_typed _ _ _ HA) | exact gsem_contraction].
Qed.

(** The identity equivalence. *)
Theorem gsem_id_equiv : gsem_tm phi Gamma (id_equiv A) (equiv A A).
Proof.
  pose proof (equiv_wf _ _ _ _ HA HA) as HE; unfold equiv in HE |- *.
  destruct (wf_sigma_inv _ _ _ _ HE) as (HP & HF).
  unfold id_equiv; refine (gsem_T_pair _ _ _ _ _ _ HP HF (id_fun_typed _ _ _ HA) _
    (gsem_W_pi _ _ _ _ HP IA (gsem_ty_wk _ _ _ _ HA IA)) (gsem_equiv_fam _ _ _ _ HA HA IA IA) (gsem_id_fun _ _ _ HA IA) _).
  - exact (eq_rect _ (fun X => has_ty phi Gamma (id_is_equiv A) X) (id_is_equiv_typed _ _ _ HA) _ (is_equiv_id_eq A)).
  - exact (eq_rect _ (fun X => gsem_tm phi Gamma (id_is_equiv A) X) gsem_id_is_equiv _ (is_equiv_id_eq A)).
Qed.

End Id.

(** * Examples *)

(** At the first variable of a universe. *)
Example gsem_id_equiv_var j : (forall X rho delta, cereg rho -> gkan j X rho delta) ->
  gsem_tm [] [TU j] (id_equiv (TEl (var 0))) (equiv (TEl (var 0)) (TEl (var 0))).
Proof.
  intros GK; refine (gsem_id_equiv j [] [TU j] 0 GK (in_here _ _) _).
  exact (C_cons _ _ _ (C_nil _) (W_U _ _ _ (C_nil _))).
Qed.

(** The context of a fiber over the first variable of a universe. *)
Example gidf_fib_var0 j : gidf j [] [fibX (TEl (var 0)); TEl (var 0); TU j] 2.
Proof. exact (gidf_fib j [] [TU j] 0 (in_here _ _) (C_cons _ _ _ (C_nil _) (W_U _ _ _ (C_nil _)))). Qed.
