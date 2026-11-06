(** The contraction of an equivalence in C4's gluing family (Gluing.v), at a point: given
    [gequiv_point] (GluingEquivPoint.v), the contractibility of the fiber over the point is glued as a
    type ([gty_contr_point]), and the equivalence's second component at the point is glued and tied
    there ([gl_equiv_contr], [gtie_equiv_contr]). Part (n4e5c4b) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingFiberAt.v (CartesianCircle), [glued_equiv_contr_eval].
    Departure: C3 reads the second component at the type's shape; here the family's closure is moved
    to the fiber's by the model's [cteq_fam_contr], and the tie, which C3 has no notion of, comes from
    the relation a Glue type's parts hold of the whole equivalence ([gequiv_tie]).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingEquivPoint.
From Loquat.CartesianUniverses Require Import GluingTeq Presupposition.
Import ListNotations.

Section Contr.
Variables (l : nat) (T B : ty) (f v : tm) (Tc Bc : ty) (Fc Vc : tm) (E0 : cenv) (D0 : stage) (Gamma : list ty).
Hypotheses (Gr : cereg E0) (H : gequiv_point l T B f v Tc Bc Fc Vc E0 D0 Gamma).

Let Te : has_ty [] Gamma f (equiv T B) := gl_typed _ _ _ _ _ _ _ _ (gep_f _ _ _ _ _ _ _ _ _ _ _ _ H).
Let Tv : has_ty [] Gamma v B := gl_typed _ _ _ _ _ _ _ _ (gep_v _ _ _ _ _ _ _ _ _ _ _ _ H).

Let reach_contr E1 E1' D1 : kreach E0 E0 D0 E1 E1' D1 ->
  cteq l (hfiber Tc Bc (equiv_fun Fc) Vc) E1 D1 (hfiber Tc Bc (equiv_fun Fc) Vc) E1' D1.
Proof. exact (cteq_fiber_point _ _ _ _ _ _ _ _ _ _ _ _ Gr H E1 E1' D1). Qed.

(** * The type *)

Theorem gcontr_point : exists P Q, glu l (contractible (hfiber Tc Bc (equiv_fun Fc) Vc)) E0 D0 P Q /\
  P Gamma (contractible (hfiber T B (equiv_fun f) v)).
Proof.
  destruct (cteq_contractible _ _ _ _ _ _ Gr Gr reach_contr) as (R & D).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ D Gr Gr) as (P & Q & Dg).
  exists P, Q; split; [exact Dg |].
  destruct (gty_rel_fiber_point _ _ _ _ _ _ _ _ _ _ _ _ Gr H) as (R1 & R2).
  exact (gcontr_of _ _ _ _ _ _ Gr (has_ty_wf_ty _ _ _ _ (has_ty_equiv_contr _ _ _ _ _ _ Te Tv))
    (gty_fiber_point _ _ _ _ _ _ _ _ _ _ _ _ Gr H) R1 R2
    (fun xi s => reach_contr _ _ _ (kreach_ren1 _ _ _ _ _)) _ _ Dg).
Qed.

End Contr.

Theorem gty_contr_point l T B f v Tc Bc Fc Vc E0 D0 Gamma : cereg E0 -> gequiv_point l T B f v Tc Bc Fc Vc E0 D0 Gamma ->
  gty l (contractible (hfiber Tc Bc (equiv_fun Fc) Vc)) E0 D0 Gamma (contractible (hfiber T B (equiv_fun f) v)).
Proof.
  intros G H sigma.
  destruct (gcontr_point _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift sigma _ G) (gep_stage _ _ _ _ _ _ _ _ _ _ _ _ sigma G H)) as (P & Q & D & Hp).
  exists P, Q; split; [exact D | rewrite ty_dsubst_contractible, ty_dsubst_hfiber; exact Hp].
Qed.

(** * The second component at the point *)

Section Point.
Variables (l : nat) (T B : ty) (f v : tm) (Tc Bc : ty) (Fc Vc : tm) (E0 : cenv) (D0 : stage) (Gamma : list ty).
Hypotheses (Gr : cereg E0) (H : gequiv_point l T B f v Tc Bc Fc Vc E0 D0 Gamma).

Local Notation F := (ceval Fc E0 D0).
Local Notation V := (ceval Vc E0 D0).

Let RF : creg F := creg_eval _ _ _ Gr.
Let RV : creg V := creg_eval _ _ _ Gr.
Let Te : has_ty [] Gamma f (equiv T B) := gl_typed _ _ _ _ _ _ _ _ (gep_f _ _ _ _ _ _ _ _ _ _ _ _ H).
Let Tv : has_ty [] Gamma v B := gl_typed _ _ _ _ _ _ _ _ (gep_v _ _ _ _ _ _ _ _ _ _ _ _ H).
Let Yt : gtie Gamma (equiv T B) f F := proj2 (gep_tie _ _ _ _ _ _ _ _ _ _ _ _ H).

(** What the application evaluates to. *)
Let CA : ccof (ceval (app (snd Fc) Vc) E0 D0) (capp (csnd F) V).
Proof.
  eapply ccof_trans; [apply ccof_eval_app, Gr |].
  apply ccof_app; [apply creg_eval, Gr | apply creg_snd, RF | apply creg_eval, Gr | exact RV |
    apply ccof_eval_snd, Gr | apply ccof_refl].
Qed.

(** The contraction of the fiber over the point, in the model. *)
Theorem cper_contr_point : cper (contractible (hfiber Tc Bc (equiv_fun Fc) Vc)) E0 D0 (ceval (app (snd Fc) Vc) E0 D0)
  (ceval (app (snd Fc) Vc) E0 D0).
Proof.
  exact (cper_equiv_contr _ _ _ _ _ _ _ _ _ _ Gr Gr
    (fun E1 D1 K => gep_reach_T _ _ _ _ _ _ _ _ _ _ _ _ Gr H E1 E1 D1 K)
    (fun E1 D1 K => gep_reach_B _ _ _ _ _ _ _ _ _ _ _ _ Gr H E1 E1 D1 K)
    (gep_per _ _ _ _ _ _ _ _ _ _ _ _ H) (gep_v_per _ _ _ _ _ _ _ _ _ _ _ _ H)).
Qed.

Theorem gl_equiv_contr : gl l (contractible (hfiber Tc Bc (equiv_fun Fc) Vc)) E0 D0 Gamma
  (contractible (hfiber T B (equiv_fun f) v)) (app (snd f) v) (ceval (app (snd Fc) Vc) E0 D0).
Proof.
  pose proof (gep_v_per _ _ _ _ _ _ _ _ _ _ _ _ H) as PV.
  pose proof (cereg_ccons _ _ RV (cereg_ccons _ _ (creg_fst _ RF) Gr)) as G2.
  destruct (gl_snd_app _ _ _ _ _ _ _ _ _ _ _ _ _ Gr RF (has_ty_wf_ctx _ _ _ _ Te)
    (gep_reach_B _ _ _ _ _ _ _ _ _ _ _ _ Gr H _ _ _ (kreach_refl _ _ _)) PV (gep_f _ _ _ _ _ _ _ _ _ _ _ _ H) Yt
    (gep_v _ _ _ _ _ _ _ _ _ _ _ _ H) (gep_v_tie _ _ _ _ _ _ _ _ _ _ _ _ H)) as (T3 & H2).
  pose proof (fun E1 D1 K => gep_reach_T _ _ _ _ _ _ _ _ _ _ _ _ Gr H E1 E1 D1 K) as RT.
  pose proof (fun E1 D1 K => gep_reach_B _ _ _ _ _ _ _ _ _ _ _ _ Gr H E1 E1 D1 K) as RB.
  pose proof (cteq_fam_contr _ _ _ _ _ _ _ Gr RT RB (gep_fun_per _ _ _ _ _ _ _ _ _ _ _ _ Gr H) PV) as HC.
  pose proof (cper_l_ccof _ _ _ _ _ _ Gr (creg_app _ _ (creg_snd _ RF) RV) CA cper_contr_point) as Pm.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G2 Gr HC Pm H2) as H3; rewrite Nat.max_id in H3.
  exact (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr (gty_contr_point _ _ _ _ _ _ _ _ _ _ _ _ Gr H) H3).
Qed.

Theorem gtie_equiv_contr : gtie Gamma (contractible (hfiber T B (equiv_fun f) v)) (app (snd f) v)
  (ceval (app (snd Fc) Vc) E0 D0).
Proof.
  pose proof Te as Te0; pose proof Yt as Yt0; pose proof (has_ty_wf_ty _ _ _ _ Te0) as WE.
  unfold equiv in Te0, Yt0, WE.
  destruct (wf_sigma_inv _ _ _ _ WE) as (_ & WP).
  pose proof (gtie_snd _ _ _ _ _ _ WP (T_fst _ _ _ _ _ Te0) (TE_refl _ _ _ WE) RF Yt0) as Y1.
  pose proof (T_snd _ _ _ _ _ Te0) as Ts.
  rewrite ty_subst1_pi_shift in Y1, Ts.
  pose proof (has_ty_wf_ty _ _ _ _ Ts) as WF1.
  destruct (wf_pi_inv _ _ _ _ WF1) as (_ & WQ).
  pose proof (gtie_app _ _ _ _ _ _ _ _ WQ Tv (TE_refl _ _ _ WF1) (creg_snd _ RF) RV Y1 (gep_v_tie _ _ _ _ _ _ _ _ _ _ _ _ H)) as Y2.
  rewrite equiv_contr_ty in Y2.
  exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ Gr) (ccof_sym _ _ CA) Y2).
Qed.

End Point.

(** * Examples *)

(** At the booleans, the contraction is glued at the fiber's contractibility. *)
Example gl_equiv_contr_bool l T B f v Fc Vc E0 D0 Gamma : cereg E0 ->
  gequiv_point l T B f v TBool TBool Fc Vc E0 D0 Gamma ->
  gl l (contractible (hfiber TBool TBool (equiv_fun Fc) Vc)) E0 D0 Gamma
    (contractible (hfiber T B (equiv_fun f) v)) (app (snd f) v) (ceval (app (snd Fc) Vc) E0 D0).
Proof. exact (fun G H => gl_equiv_contr _ _ _ _ _ _ _ _ _ _ _ _ G H). Qed.
