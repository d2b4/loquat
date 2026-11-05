(** The second component of [com_u]'s equivalence (ComU.v) at the
    family of the type of equivalences, in C4's completeness model
    (C4's Norm, part (n3d8h2c2d2a), docs/plans/c4-norm.md): where the
    cofibration [α] of a composition in a universe holds,
    [coe_is_equiv t r r'] is related to the other side's at the type of
    proofs that [coe_fun t r' r] is an equivalence from the tube at
    [r'] to the tube at [r] ([cper_coe_is_equiv_at]), which is the
    line's type of NbeKanCoeIsEquiv.v's [cper_coe_is_equiv_line] read
    at [r] ([is_equiv_line_at]); and so at the family of
    [equiv (TEl P) (TEl b)], for the part [P] and the base [b], at
    every function related to [coe_fun t r' r]
    ([cper_coe_is_equiv_fam], as any computations related at that
    type, [cper_is_equiv_fam]), since there the tube at [r'] is related
    at [TU j] to the part ([cper_univ_part]) and the tube at [r] to the
    base ([cper_univ_base]), and NbeIsEquivEq.v's [cteq_is_equiv]
    equates the types from their parts.

    Source: Written here, following NbeKanCoeIsEquiv.v's
    [cper_id_src]. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanCoeIsEquiv,
    CartesianInterval.InstanceLaws, CartesianUniverses.EvalSimilar,
    CartesianUniverses.NbeIsEquivEq, CartesianUniverses.NbeNeApp,
    CartesianUniverses.ComU, CartesianUniverses.NbeSplit, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanCoeIsEquiv.
From Loquat.CartesianUniverses Require Import EvalSimilar NbeIsEquivEq NbeNeApp ComU NbeSplit.
Import ListNotations.

(** The line's type at [r], as a type at the stage. *)
Lemma is_equiv_line_at r r' t :
  ty_dsubst (dscons r dvar) (is_equiv (TEl (tm_dshift (tm_dsubst1 r' t))) (TEl t)
    (coe_fun (tm_dsubst (dup dshift) t) (dshift_dim r') (dvar 0)))
  = is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r t)) (coe_fun t r' r).
Proof.
  rewrite ty_dsubst_is_equiv, tm_dsubst_coe_fun; cbn [ty_dsubst].
  change (tm_dsubst (dscons r dvar) (tm_dshift (tm_dsubst1 r' t))) with (tm_dsubst1 r (tm_dshift (tm_dsubst1 r' t))).
  rewrite tm_dsubst1_shift, tm_dsubst_comp; unfold dshift_dim; rewrite dsubst_comp.
  f_equal; f_equal; [rewrite <- (tm_dsubst_id t) at 2; apply tm_dsubst_ext; intros [| n]; reflexivity |
    apply dsubst_id].
Qed.

Section Snd.

Variables (j : nat) (r r1 r' r1' : dim) (a : cof) (t t' b : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').
Hypotheses (Er : dsubst delta r = dsubst delta r1) (Er' : dsubst delta r' = dsubst delta r1').
Hypothesis Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
  cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ctube t rho delta sigma x) (ctube t' rho' delta sigma x).
Hypothesis Htb : forall sigma, Semantics.sat (dcomp sigma delta) a ->
  cper (TU j) (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
    (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) (comp_shift sigma (ceval b rho delta)).
Hypothesis Ha : Semantics.sat delta a.

Local Notation P := (tsplit a (tm_dsubst1 r' t) (ceq r r') b).

(** Where [α] holds, the tube at [r'] is related at [TU j] to the
    part, and the tube at [r] to the base. *)
Lemma cper_univ_part : cper (TU j) rho delta (ceval (tm_dsubst1 r' t) rho delta) (ceval P rho delta).
Proof.
  pose proof (cereg_shift dvar _ G) as G0.
  pose proof (cper_refl _ _ _ _ _ G0 (cper_univ_src j r' r1' a t t' rho rho' delta G G' Er' Ht Ha dvar)) as H.
  apply (cper_univ_move _ (cenv_shift dvar rho) (dcomp dvar delta)).
  apply (cper_r_ccof _ _ _ _ (ceval (tm_dsubst1 r' t) rho delta)); [exact G0 | exact (creg_eval _ _ _ G) |
    exact (ccof_sym _ _ (ccof_split_l _ _ _ _ rho delta G (sat_entails_nil _ _ Ha))) |].
  refine (cper_r_eq _ _ _ _ _ _ G0 (creg_eval _ _ _ G) (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G) (dcomp_id_l delta)) _).
  exact (cper_l_eq _ _ _ _ _ _ G0 (creg_eval _ _ _ G) (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G) (dcomp_id_l delta)) H).
Qed.

Lemma cper_univ_base : cper (TU j) rho delta (ceval (tm_dsubst1 r t) rho delta) (ceval b rho delta).
Proof.
  pose proof (cereg_shift dvar _ G) as G0.
  pose proof (Htb dvar (sat_later _ _ _ Ha)) as H.
  apply (cper_univ_move _ (cenv_shift dvar rho) (dscons (dsubst (dcomp dvar delta) r) (dcomp dvar delta))).
  refine (cper_r_eq _ _ _ _ _ _ G0 (creg_eval _ _ _ G) (comp_eq_shift_dvar _ (creg_eval _ _ _ G)) _).
  unfold tm_dsubst1.
  refine (cper_l_sim _ _ _ _ _ _ G0 (creg_eval _ _ _ G) (fun m => eval_dsubst_sim m t _ _ _) _).
  refine (cper_l_eq _ _ _ _ _ _ G0 (creg_eval _ _ _ G)
    (comp_eq_eval t _ _ (dscons (dsubst (dcomp dvar delta) r) (dcomp dvar delta)) _ (ceenv_shift_dvar _ G) _) H).
  intros [| n]; cbn; unfold dcomp; [rewrite <- dsubst_comp |]; apply dsubst_id.
Qed.

(** Where [α] holds, the coercions of the identity equivalences are
    related at the type of proofs that [coe_fun t r' r] is an
    equivalence, at the stage. *)
Theorem cper_coe_is_equiv_at :
  cper (is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r t)) (coe_fun t r' r)) rho delta
    (ceval (coe_is_equiv t r r') rho delta) (ceval (coe_is_equiv t' r1 r1') rho' delta).
Proof.
  rewrite <- is_equiv_line_at.
  apply (proj2 (cper_ty_dsubst_seq _ (dscons r dvar) rho delta (dscons (dsubst delta r) delta) _ _ G
    ltac:(intros [| n]; reflexivity))).
  exact (cper_coe_is_equiv_line j r r1 r' r1' a t t' rho rho' delta G G' Er Er' Ht Ha).
Qed.

(** Where [α] holds, computations related at the type of proofs that
    [coe_fun t r' r] is an equivalence are related at the family of
    the type of equivalences from the part to the base, at every
    function related to [coe_fun t r' r]. *)
Lemma cper_is_equiv_fam f0 c c' :
  cper (TPi (TEl P) (ty_ren S (TEl b))) rho delta f0 (ceval (coe_fun t r' r) rho delta) ->
  cper (is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r t)) (coe_fun t r' r)) rho delta c c' ->
  cper (is_equiv (ty_ren S (TEl P)) (ty_ren S (TEl b)) (var 0)) (ccons f0 rho) delta c c'.
Proof.
  intros Hf0 Hc; destruct (cper_reg _ _ _ _ _ Hf0) as (Rf & _).
  pose proof (cereg_ccons _ _ Rf G) as Gc.
  pose proof cper_univ_part as U1; pose proof cper_univ_base as U2.
  pose proof (cper_r_sim _ _ _ _ _ _ G (creg_eval _ _ _ Gc) (csim_ren_cons P f0 rho delta) U1) as U1'.
  pose proof (cper_r_sim _ _ _ _ _ _ G (creg_eval _ _ _ Gc) (csim_ren_cons b f0 rho delta) U2) as U2'.
  assert (Hf : cper (TPi (TEl (tm_dsubst1 r' t)) (ty_ren S (TEl (tm_dsubst1 r t)))) rho delta
                 (ceval (coe_fun t r' r) rho delta) (ceval (var 0) (ccons f0 rho) delta)).
  { apply (cper_r_ccof _ _ _ _ f0); [exact G | exact (creg_eval _ _ _ Gc) | exact (ccof_sym _ _ (ccof_var 0 _ _ Gc)) |].
    pose proof (cteq_fun_reached j (TEl P) (TEl b) (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r t)) rho rho delta G G
      (kreach_cteq_el _ _ _ _ _ _ G G (cper_sym _ _ _ _ _ G U1))
      (kreach_cteq_el _ _ _ _ _ _ G G (cper_sym _ _ _ _ _ G U2))) as T.
    exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G G T) (cper_sym _ _ _ _ _ G Hf0)). }
  pose proof (cteq_is_equiv j (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r t)) (coe_fun t r' r) (TEl (tm_ren S P))
    (TEl (tm_ren S b)) (var 0) rho (ccons f0 rho) delta G Gc (kreach_cteq_el _ _ _ _ _ _ G Gc U1')
    (kreach_cteq_el _ _ _ _ _ _ G Gc U2') Hf) as T.
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G Gc T) Hc).
Qed.

(** So where [α] holds, the coercions of the identity equivalences are
    related at the family of the type of equivalences from the part to
    the base, at every function related to [coe_fun t r' r]. *)
Theorem cper_coe_is_equiv_fam f0 :
  cper (TPi (TEl P) (ty_ren S (TEl b))) rho delta f0 (ceval (coe_fun t r' r) rho delta) ->
  cper (is_equiv (ty_ren S (TEl P)) (ty_ren S (TEl b)) (var 0)) (ccons f0 rho) delta
    (ceval (coe_is_equiv t r r') rho delta) (ceval (coe_is_equiv t' r1 r1') rho' delta).
Proof. intros Hf0; exact (cper_is_equiv_fam f0 _ _ Hf0 cper_coe_is_equiv_at). Qed.

End Snd.
