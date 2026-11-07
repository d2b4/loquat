(** The square of the identity's contraction in the semantic judgments of C4's gluing family
    (GluingSemantic.v): over a decoding of a variable of a universe, in a context with a fiber's point
    and element ([gidf]), the composition [sq_at] is glued, by the rule of composition
    (GluingComRule.v) given the Kan predicate at the universe's level, and so are the path and the
    pair it makes. Part of (n4e6b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeSemIdSquare.v, the same terms in the completeness model.
    Departure: the type is a decoding of a variable, stable under weakening and a fresh dimension,
    since the rule of composition asks a line's level, which [gsem_ty] hides.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Entailment.
From Loquat.CartesianUniverses Require Export GluingComRule GluingCof.
From Loquat.CartesianUniverses Require Import GluingKan GluingUniv GluingEquivTy GluingPathRules GluingSigmaRules Presupposition.
Import ListNotations.

(** * The context of a fiber *)

Section Sq.
Variable (j : nat).
Hypothesis GK : forall X rho delta, cereg rho -> gkanv j X rho delta.

Record gidf (psi : list cof) (Delta : list ty) (n : nat) : Prop := {
  gf_ctx : fib_ctx psi Delta (TEl (var n));
  gf_code : in_ctx Delta n (TU j);
  gf_b : gsem_tm psi Delta (var 1) (TEl (var n));
  gf_f : gsem_tm psi Delta (fst (var 0)) (TEl (var n));
  gf_y : gsem_tm psi Delta (snd (var 0)) (TPath (ty_dshift (TEl (var n))) (app id_fun (fst (var 0))) (var 1))
}.

Lemma gidf_wf psi Delta n : gidf psi Delta n -> wf_ctx psi Delta.
Proof. intros H; pose proof (gf_ctx _ _ _ H) as (HA & _); exact (wf_ty_wf_ctx _ _ _ HA). Qed.

Lemma gidf_cof a psi Delta n : gidf psi Delta n -> gidf (a :: psi) Delta n.
Proof.
  intros H; pose proof (gidf_wf _ _ _ H) as HG; constructor.
  - exact (fib_ctx_cof _ _ _ _ (gf_ctx _ _ _ H)).
  - exact (gf_code _ _ _ H).
  - exact (gsem_tm_cof _ _ _ _ _ HG (gf_b _ _ _ H)).
  - exact (gsem_tm_cof _ _ _ _ _ HG (gf_f _ _ _ H)).
  - exact (gsem_tm_cof _ _ _ _ _ HG (gf_y _ _ _ H)).
Qed.

Lemma gidf_dshift psi Delta n : gidf psi Delta n -> gidf (cshift_ctx psi) (dshift_ctx Delta) n.
Proof.
  intros H; pose proof (gf_ctx _ _ _ H) as HF; pose proof HF as (_ & Hb & Hf & Hy); constructor.
  - exact (fib_ctx_dshift _ _ _ HF).
  - rewrite <- dctx_dshift; exact (in_ctx_dsubst _ _ _ _ (gf_code _ _ _ H)).
  - exact (gsem_tm_dshift _ _ _ _ Hb (gf_b _ _ _ H)).
  - exact (gsem_tm_dshift _ _ _ _ Hf (gf_f _ _ _ H)).
  - exact (gsem_tm_dshift _ _ _ _ Hy (gf_y _ _ _ H)).
Qed.

(** The decoding, in the semantic judgments and in the model. *)
Lemma gidf_var psi Delta n : gidf psi Delta n -> has_ty psi Delta (var n) (TU j).
Proof. intros H; exact (T_var _ _ _ _ (gidf_wf _ _ _ H) (gf_code _ _ _ H)). Qed.

Lemma gidf_ty psi Delta n : gidf psi Delta n -> gsem_ty psi Delta (TEl (var n)).
Proof. intros H; exact (gsem_W_El _ _ _ _ (gidf_var _ _ _ H) (gsem_var _ _ _ _ (gf_code _ _ _ H))). Qed.

(** * The square *)

Theorem gsem_sq_at psi Delta n i k : gidf psi Delta n -> gsem_tm psi Delta (sq_at (TEl (var n)) i k) (TEl (var n)).
Proof.
  intros H; pose proof (gidf_dshift _ _ _ H) as H1.
  pose proof (sq_at_typed _ _ _ i k (gf_ctx _ _ _ H)) as Tc.
  pose proof (gidf_var _ _ _ H1) as Tv.
  unfold sq_at, hcom in Tc |- *.
  pose proof (com_inv _ _ _ _ _ _ _ _ _ Tc) as (_ & Tt & _).
  refine (gsem_com_at j _ _ _ _ _ _ _ _ Tc (gsem_el_at _ _ _ _ Tv (gsem_var _ _ _ _ (gf_code _ _ _ H1)))
    (csem_el_lvl _ _ _ _ _ (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Tv))) _ (gf_b _ _ _ H)
    (fun _ _ _ _ Hg => GK _ _ _ (proj1 (proj2 (proj2 (proj2 Hg)))))).
  pose proof (gidf_cof (cshift (cor (ceq i d0) (ceq i d1))) _ _ _ H1) as H2.
  apply gsem_T_split; [exact Tt | exact (entails_head _ _) | exact (gidf_ty _ _ _ H2) | |].
  - exact (gf_b _ _ _ (gidf_cof _ _ _ _ H2)).
  - pose proof (gidf_cof (ceq (dshift_dim i) d1) _ _ _ H2) as H3.
    pose proof (gf_ctx _ _ _ H3) as (_ & _ & _ & Hy).
    exact (gsem_T_papp _ _ _ _ _ _ (dvar 0) Hy (gf_y _ _ _ H3)).
Qed.

(** The path from the identity at the square's end to the point. *)
Theorem gsem_plam_sq psi Delta n i : gidf psi Delta n ->
  gsem_tm psi Delta (plam (sq_at (ty_dshift (TEl (var n))) (dshift_dim i) (dvar 0)))
    (TPath (ty_dshift (TEl (var n))) (app id_fun (sq_at (TEl (var n)) i d0)) (var 1)).
Proof.
  intros H; pose proof (gf_ctx _ _ _ H) as HF; pose proof HF as (HA & _ & _ & _).
  pose proof (gidf_dshift _ _ _ H) as H1.
  apply gsem_T_plam.
  - exact (wf_ty_dshift _ _ _ HA).
  - exact (sq_at_typed _ _ _ _ _ (fib_ctx_dshift _ _ _ HF)).
  - rewrite tm_dsubst1_sq_at_shift, ty_dsubst1_shift.
    exact (E_sym _ _ _ _ _ (id_fun_beta _ _ _ _ HA (sq_at_typed _ _ _ _ _ HF))).
  - rewrite tm_dsubst1_sq_at_shift, ty_dsubst1_shift; exact (sq_at_k1 _ _ _ _ HF).
  - exact (gidf_ty _ _ _ H1).
  - exact (gsem_sq_at _ _ _ _ _ H1).
Qed.

(** The identity's function. *)
Lemma gsem_id_fun psi Delta n : wf_ty psi Delta (TEl (var n)) -> gsem_ty psi Delta (TEl (var n)) ->
  gsem_tm psi Delta id_fun (TPi (TEl (var n)) (ty_ren S (TEl (var n)))).
Proof.
  intros WA IA; apply gsem_T_lam; [exact WA | | exact IA | exact (gsem_ty_wk _ _ _ _ WA IA) | exact (gsem_var _ _ _ _ (in_here _ _))].
  exact (T_var _ _ _ _ (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ WA) WA) (in_here _ _)).
Qed.

(** The family of the fiber over the point. *)
Lemma gsem_fiber_fam psi Delta n : gidf psi Delta n ->
  gsem_ty psi (TEl (var n) :: Delta) (TPath (ty_dshift (ty_ren S (TEl (var n)))) (app id_fun (var 0)) (tm_ren S (var 1))).
Proof.
  intros H; pose proof (gf_ctx _ _ _ H) as HF; pose proof HF as (HA & Hb & _).
  exact (gsem_hfiber_fam _ _ _ _ id_fun (var 1) HA HA (id_fun_typed _ _ _ HA) Hb (gidf_ty _ _ _ H)
    (gsem_id_fun _ _ _ HA (gidf_ty _ _ _ H)) (gf_b _ _ _ H)).
Qed.

(** The pair of the square's end and the path. *)
Theorem gsem_pair_sq psi Delta n i : gidf psi Delta n ->
  gsem_tm psi Delta (pair (sq_at (TEl (var n)) i d0) (plam (sq_at (ty_dshift (TEl (var n))) (dshift_dim i) (dvar 0))))
    (fiberTy (TEl (var n)) (var 1)).
Proof.
  intros H; pose proof (gf_ctx _ _ _ H) as HF; pose proof HF as (HA & Hb & _).
  pose proof (hfiber_wf _ _ _ _ _ _ HA HA (id_fun_typed _ _ _ HA) Hb) as HW.
  unfold hfiber in HW; unfold fiberTy; destruct (wf_sigma_inv _ _ _ _ HW) as (_ & HP).
  apply gsem_T_pair; [exact HA | exact HP | exact (sq_at_typed _ _ _ _ _ HF) | | exact (gidf_ty _ _ _ H) | exact (gsem_fiber_fam _ _ _ H) | exact (gsem_sq_at _ _ _ _ _ H) |].
  - rewrite fiberTy_subst1; exact (plam_sq_typed _ _ _ _ HF).
  - rewrite fiberTy_subst1; exact (gsem_plam_sq _ _ _ _ H).
Qed.

End Sq.

(** * Examples *)

(** The square at the end where its tube is the point. *)
Example gsem_sq_at_d0 j psi Delta n k : (forall X rho delta, cereg rho -> gkanv j X rho delta) ->
  gidf j psi Delta n -> gsem_tm psi Delta (sq_at (TEl (var n)) d0 k) (TEl (var n)).
Proof. intros GK H; exact (gsem_sq_at j GK _ _ _ _ _ H). Qed.
