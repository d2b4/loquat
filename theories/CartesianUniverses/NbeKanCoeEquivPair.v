(** [com_u]'s equivalence where its cofibration holds, in C4's
    completeness model (C4's Norm, part (n3d8h2c2d2b),
    docs/plans/c4-norm.md): under NbeKanUHyps.v's bundle, where the
    cofibration [α] of a composition in a universe holds, the parts
    [P] and [P'] of the two [com_u] codes are related at [TU j]
    ([cper_univ_parts]), so the types of equivalences from the parts to
    the bases are equal at [j] ([cteq_equiv_parts_bases], as the
    types of equivalences between any codes related at [TU j]
    ([cteq_equiv_el]), from NbeSemEquiv.v's [csem_ty_equiv] over two code variables, lowered
    by NbeEquivLower.v's [tself_equiv_lower] and [cteq_equiv_parts]);
    the two [coe_fun]s are related at the type of functions from the
    part to the base ([cper_coe_fun_pi], applied by NbeKanUHyps.v's
    [cuhyps_fun] at every renaming and later stage); the pairs of
    [coe_fun] and [coe_is_equiv] are related at the type of
    equivalences ([cper_coe_equiv_pair], by NbeKanSigmaLaws.v's
    [cper_sigma_intro] with NbeKanCoeEquivSnd.v's
    [cper_coe_is_equiv_fam] at the second components); and so are the
    splits that [cuhyps_equiv] (NbeKanUCong.v) asks of, read on their
    first branch ([cuhyps_equiv_tube]).

    Source: Written here, following NbeSemSigma.v's [csem_pair] for
    the clauses at Σ. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanCoeEquivSnd,
    CartesianInterval.InstanceLaws, CartesianUniverses.NbeEquivLower,
    CartesianUniverses.NbeSemIdFiber, CartesianUniverses.NbeSplit,
    CartesianUniverses.NbeNeApp, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanCoeEquivSnd.
From Loquat.CartesianUniverses Require Import NbeEquivLower NbeSemIdFiber NbeSplit NbeNeApp.
Import ListNotations.

(** Where its cofibration holds, the first projection of [com_u]'s
    split equivalence is the coercion's function. *)
Lemma ccof_fst_split c q q1 t0 b0 E D : cereg E -> Semantics.sat D c ->
  ccof (cfst (ceval (tsplit c (pair (coe_fun t0 q1 q) (coe_is_equiv t0 q q1)) (ceq q q1) (id_equiv (TEl b0))) E D))
    (ceval (coe_fun t0 q1 q) E D).
Proof.
  intros GE Hc; refine (ccof_trans _ _ _ (ccof_fst _ _ (creg_eval _ _ _ GE) (creg_eval _ _ _ GE)
    (ccof_split_l _ _ _ _ _ _ GE (sat_entails_nil _ _ Hc))) _).
  exact (ccof_fst_pair _ _ _ _ GE).
Qed.

(** The types of equivalences between the decodings of codes related
    at [TU j] are equal at [j]. *)
Lemma cteq_equiv_el j X X' Y Y' rho rho' delta : cereg rho -> cereg rho' ->
  cper (TU j) rho delta (ceval X rho delta) (ceval X' rho' delta) ->
  cper (TU j) rho delta (ceval Y rho delta) (ceval Y' rho' delta) ->
  cteq j (equiv (TEl X) (TEl Y)) rho delta (equiv (TEl X') (TEl Y')) rho' delta.
Proof.
  intros G G' UP UB.
  assert (KP := kreach_cteq_el _ _ _ _ _ _ G G' UP).
  assert (KB := kreach_cteq_el _ _ _ _ _ _ G G' UB).
  assert (Sl : forall Z Z' F1 F1' d1, cereg F1 -> cereg F1' -> cteq j Z F1 d1 Z' F1' d1 -> tself j Z F1 d1)
    by (intros Z Z' F1 F1' d1 G1 G1' (R1 & D1); exact (tself_l _ _ _ _ _ _ _ _ G1 G1' D1)).
  assert (GK : forall xi sigma E0, cereg E0 -> cereg (cenv_ren xi (cenv_shift sigma E0)))
    by (intros; apply cereg_ren, cereg_shift; assumption).
  apply cteq_equiv_parts; [exact G | exact G' | exact (KP _ _ _ (kreach_refl _ _ _))
    | intros xi sigma; exact (KP _ _ _ (kreach_ren1 _ _ _ xi sigma)) | exact (KB _ _ _ (kreach_refl _ _ _))
    | intros xi sigma; exact (KB _ _ _ (kreach_ren1 _ _ _ xi sigma)) |].
  (* the type of equivalences equal to itself at some level, over two
     code variables *)
  destruct (cuniv_codes j) as (C1 & C0).
  destruct (csem_ty_equiv _ _ _ _ _ _ (cuniv_csv _ _ _ C1) (cuniv_csv _ _ _ C0)) as (_ & l & E).
  assert (T : cteq l (equiv (TEl X) (TEl Y)) rho delta (equiv (TEl X) (TEl Y)) rho delta).
  { pose proof (E delta (scons Y (scons X var)) rho (scons Y (scons X var)) rho ltac:(intros e []) G G) as T.
    rewrite ty_subst_equiv in T; cbn [ty_subst] in T; apply T.
    split; [split; [exact I | exact (cper_refl _ _ _ _ _ G UP)] | exact (cper_refl _ _ _ _ _ G UB)]. }
  destruct T as (R0 & D0).
  apply (tself_equiv_lower l _ _ _ _ _ G); [exact (Sl _ _ _ _ _ G G' (KP _ _ _ (kreach_refl _ _ _))) | |
    exact (Sl _ _ _ _ _ G G' (KB _ _ _ (kreach_refl _ _ _))) | | exact (tself_l _ _ _ _ _ _ _ _ G G D0)];
    intros xi sigma; refine (Sl _ _ _ _ _ (GK _ _ _ G) (GK _ _ _ G') _); [apply KP | apply KB]; apply kreach_ren1.
Qed.

Section Parts.

Variables (j : nat) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').
Hypothesis H : cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta.
Hypothesis Ha : Semantics.sat delta a.

Local Notation P := (tsplit a (tm_dsubst1 r' t) (ceq r r') b).
Local Notation P' := (tsplit a' (tm_dsubst1 r1' t') (ceq r1 r1') b').

Lemma cuhyps_sat_r : Semantics.sat delta a'.
Proof.
  destruct H as (_ & _ & Ea & _).
  exact (proj1 (Semantics.sat_ext _ _ a' (dcomp_id_l delta)) (proj1 (Ea dvar) (sat_later dvar _ _ Ha))).
Qed.

(** The two parts, and the two bases, are related at [TU j]. *)
Lemma cper_univ_parts : cper (TU j) rho delta (ceval P rho delta) (ceval P' rho' delta).
Proof.
  destruct H as (Er & Er' & Ea & Hb & Ht & Htb & K).
  pose proof (cper_univ_part j r r' r1' a t t' b rho rho' delta G G' Er' Ht Ha) as U.
  pose proof (cper_univ_src j r' r1' a t t' rho rho' delta G G' Er' Ht Ha dvar) as S0.
  apply (cper_univ_move _ _ _ rho delta) in S0.
  apply (cper_l_eq _ _ _ _ _ _ G (creg_eval _ _ _ G)
           (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G) (dcomp_id_l delta))) in S0.
  apply (cper_r_eq _ _ _ _ _ _ G (creg_eval _ _ _ G')
           (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G') (dcomp_id_l delta))) in S0.
  refine (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G')
            (ccof_sym _ _ (ccof_split_l _ _ _ _ _ _ G' (sat_entails_nil _ _ cuhyps_sat_r))) _).
  exact (cper_trans _ _ _ _ _ _ G (cper_sym _ _ _ _ _ G U) S0).
Qed.

Lemma cper_univ_bases : cper (TU j) rho delta (ceval b rho delta) (ceval b' rho' delta).
Proof. destruct H as (_ & _ & _ & Hb & _); exact (cper_univ_move _ _ _ _ _ _ _ Hb). Qed.

(** The types of equivalences from the parts to the bases are equal
    at [j]. *)
Theorem cteq_equiv_parts_bases :
  cteq j (equiv (TEl P) (TEl b)) rho delta (equiv (TEl P') (TEl b')) rho' delta.
Proof. exact (cteq_equiv_el _ _ _ _ _ _ _ _ G G' cper_univ_parts cper_univ_bases). Qed.

(** The two coercions' functions are related at the type of functions
    from the part to the base. *)
Theorem cper_coe_fun_pi :
  cper (TPi (TEl P) (ty_ren S (TEl b))) rho delta (ceval (coe_fun t r' r) rho delta)
    (ceval (coe_fun t' r1' r1) rho' delta).
Proof.
  pose proof (cper_refl _ _ _ _ _ G cper_univ_parts) as UP; pose proof (cper_refl _ _ _ _ _ G cper_univ_bases) as UB.
  destruct (cteq_fun_reached _ _ _ _ _ _ _ _ G G (kreach_cteq_el _ _ _ _ _ _ G G UP)
              (kreach_cteq_el _ _ _ _ _ _ G G UB)) as (R & D).
  apply (proj2 (cper_pi_iff _ _ _ _ _ _ _ _ G D)).
  split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
  intros xi sigma x x' Hx.
  assert (GE : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
  assert (GE' : cereg (cenv_ren xi (cenv_shift sigma rho'))) by (apply cereg_ren, cereg_shift, G').
  destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
  pose proof (sat_later sigma _ _ Ha) as Hs; pose proof (sat_later sigma _ _ cuhyps_sat_r) as Hs'.
  pose proof (cuhyps_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' xi sigma H) as Hm.
  pose proof (cuhyps_fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ GE GE' x x' Hm ltac:(left; exact Hs) Hx) as C.
  apply (proj2 (cper_ty_ren _ _ _ _ _ _ (cereg_ccons _ _ Rx GE))).
  refine (cper_ccof _ _ _ _ _ _ _ GE (creg_app _ _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G))) Rx)
    (creg_app _ _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G'))) Rx') _ _ C);
    (apply ccof_app; [apply creg_fst, creg_eval; assumption | apply creg_ren, creg_shift, creg_eval; assumption
      | assumption | assumption | | apply ccof_refl]).
  - exact (ccof_trans _ _ _ (ccof_fst_split _ _ _ _ _ _ _ GE Hs)
             (ccof_comp_eq _ _ (comp_eq_sym _ _ (comp_eq_eval_kripke _ _ _ _ _ G)))).
  - exact (ccof_trans _ _ _ (ccof_fst_split _ _ _ _ _ _ _ GE' Hs')
             (ccof_comp_eq _ _ (comp_eq_sym _ _ (comp_eq_eval_kripke _ _ _ _ _ G')))).
Qed.

End Parts.

Section Pair.

Variables (j : nat) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').
Hypothesis H : cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta.
Hypothesis Ha : Semantics.sat delta a.

Local Notation P := (tsplit a (tm_dsubst1 r' t) (ceq r r') b).
Local Notation P' := (tsplit a' (tm_dsubst1 r1' t') (ceq r1 r1') b').

(** Where [α] holds, the pairs of the coercions' functions and their
    proofs are related at the type of equivalences from the part to
    the base. *)
Theorem cper_coe_equiv_pair :
  cper (equiv (TEl P) (TEl b)) rho delta (ceval (pair (coe_fun t r' r) (coe_is_equiv t r r')) rho delta)
    (ceval (pair (coe_fun t' r1' r1) (coe_is_equiv t' r1 r1')) rho' delta).
Proof.
  assert (GK : forall xi sigma E0, cereg E0 -> cereg (cenv_ren xi (cenv_shift sigma E0)))
    by (intros; apply cereg_ren, cereg_shift; assumption).
  (* the coercions' functions, and their proofs at the family, at every
     renaming and later stage *)
  assert (Fn : forall xi sigma,
    cper (TPi (TEl P) (ty_ren S (TEl b))) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
      (ceval (coe_fun t r' r) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
      (ceval (coe_fun t' r1' r1) (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta)))
    by (intros xi sigma; exact (cper_coe_fun_pi _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GK _ _ _ G) (GK _ _ _ G')
                                  (cuhyps_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' xi sigma H) (sat_later sigma _ _ Ha))).
  assert (Fam : forall xi sigma f0,
    cper (TPi (TEl P) (ty_ren S (TEl b))) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) f0
      (ceval (coe_fun t r' r) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) ->
    cper (is_equiv (ty_ren S (TEl P)) (ty_ren S (TEl b)) (var 0)) (ccons f0 (cenv_ren xi (cenv_shift sigma rho)))
      (dcomp sigma delta) (ceval (coe_is_equiv t r r') (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
      (ceval (coe_is_equiv t' r1 r1') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta))).
  { intros xi sigma f0.
    destruct (cuhyps_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' xi sigma H) as (Er & Er' & _ & _ & Ht & Htb & _).
    exact (cper_coe_is_equiv_fam _ _ _ _ _ _ _ _ _ _ _ _ (GK _ _ _ G) (GK _ _ _ G') Er Er' Ht Htb
             (sat_later sigma _ _ Ha) f0). }
  set (c := ceval (pair (coe_fun t r' r) (coe_is_equiv t r r')) rho delta).
  set (c' := ceval (pair (coe_fun t' r1' r1) (coe_is_equiv t' r1 r1')) rho' delta).
  assert (Rc : creg c) by apply creg_eval, G.
  assert (Rc' : creg c') by apply creg_eval, G'.
  pose proof (cper_coe_fun_pi _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Ha) as F0.
  destruct (cteq_equiv_parts_bases _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Ha) as (R0 & D0).
  unfold equiv; apply (cper_sigma_intro j); [exact G | exact (tself_l _ _ _ _ _ _ _ _ G G' D0) | exact Rc
    | exact Rc' | | | | | |].
  - intros xi sigma m A1 B1 rho1 delta1 e Hd; exfalso; exact (ceval_pair_ne _ _ _ _ _ _ _ _ _ _ Hd).
  - intros xi sigma m A1 B1 rho1 delta1 e Hd; exfalso; exact (ceval_pair_ne _ _ _ _ _ _ _ _ _ _ Hd).
  - intros xi sigma x Hx; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & _).
    assert (Gx : cereg (ccons x (cenv_ren xi (cenv_shift sigma rho)))) by exact (cereg_ccons _ _ Rx (GK _ _ _ G)).
    apply (cper_snd_at_pair _ _ _ _ _ _ _ _ _ _ Gx G Rx).
    apply (cper_fst_pair _ _ _ _ _ _ _ _ _ _ (GK _ _ _ G) G) in Hx.
    exact (cper_refl _ _ _ _ _ Gx (Fam xi sigma x Hx)).
  - intros xi sigma x Hx; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & _).
    assert (Gx : cereg (ccons x (cenv_ren xi (cenv_shift sigma rho)))) by exact (cereg_ccons _ _ Rx (GK _ _ _ G)).
    apply (cper_snd_at_pair _ _ _ _ _ _ _ _ _ _ Gx G' Rx).
    apply (cper_fst_pair _ _ _ _ _ _ _ _ _ _ (GK _ _ _ G) G') in Hx.
    pose proof (cper_trans _ _ _ _ _ _ (GK _ _ _ G) Hx (cper_sym _ _ _ _ _ (GK _ _ _ G) (Fn xi sigma))) as Hx1.
    exact (cper_refl_r _ _ _ _ _ Gx (Fam xi sigma x Hx1)).
  - exact (cper_ccof _ _ _ _ _ _ _ G (creg_fst _ Rc) (creg_fst _ Rc')
             (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G)) (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G')) F0).
  - assert (Hf : cper (TPi (TEl P) (ty_ren S (TEl b))) rho delta (cfst c) (ceval (coe_fun t r' r) rho delta))
      by exact (cper_ccof _ _ _ _ _ _ _ G (creg_fst _ Rc) (creg_eval _ _ _ G)
                  (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G)) (ccof_refl _) (cper_refl _ _ _ _ _ G F0)).
    destruct H as (Er & Er' & _ & _ & Ht & Htb & _).
    pose proof (cper_coe_is_equiv_fam _ _ _ _ _ _ _ _ _ _ _ _ G G' Er Er' Ht Htb Ha _ Hf) as S0.
    exact (cper_ccof _ _ _ _ _ _ _ (cereg_ccons _ _ (creg_fst _ Rc) G) (creg_snd _ Rc) (creg_snd _ Rc')
             (ccof_sym _ _ (ccof_snd_pair _ _ _ _ G)) (ccof_sym _ _ (ccof_snd_pair _ _ _ _ G')) S0).
Qed.

(** So where [α] holds, the equivalences of the two [com_u] codes are
    related at the type of equivalences from the part to the base, and
    the two types of equivalences are equal at [j]: [cuhyps_equiv] at
    the stage. *)
Corollary cuhyps_equiv_tube :
  cteq j (equiv (TEl P) (TEl b)) rho delta (equiv (TEl P') (TEl b')) rho' delta /\
  cper (equiv (TEl P) (TEl b)) rho delta
    (ceval (tsplit a (pair (coe_fun t r' r) (coe_is_equiv t r r')) (ceq r r') (id_equiv (TEl b))) rho delta)
    (ceval (tsplit a' (pair (coe_fun t' r1' r1) (coe_is_equiv t' r1 r1')) (ceq r1 r1') (id_equiv (TEl b'))) rho' delta).
Proof.
  split; [exact (cteq_equiv_parts_bases _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Ha) |].
  exact (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
           (ccof_sym _ _ (ccof_split_l _ _ _ _ _ _ G (sat_entails_nil _ _ Ha)))
           (ccof_sym _ _ (ccof_split_l _ _ _ _ _ _ G' (sat_entails_nil _ _ (cuhyps_sat_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Ha))))
           cper_coe_equiv_pair).
Qed.

End Pair.
