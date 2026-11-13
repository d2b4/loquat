(** The payload of a composition at a sum related to the right side's
    composition at the part, in C5's completeness model. Against a
    composition at [TSum A' B'], where the base and the tube read
    injections into the part [bp], the Kan predicate at the parts at
    every later stage, applied to the premises NbeSumPrem.v's
    [ckan_prem_sum_part] gives there ([sum_out_kan]), relates the
    composition at the part to the right side's, to the payload of the
    tube on the cofibration ([sum_out_kt]) and to the payload of the
    base along a trivial direction ([sum_out_kb]), through the right
    side's premises at the sum; at the composition's own stage, through
    the stage [dcomp dvar delta] ([sum_out_own]). These are
    NbeSumOut.v's hypotheses, so the payload is related to the right
    side's composition at the part ([cper_sum_out_part]). A part of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanEl.v, its Kan predicate
    at the abstraction of a decoding read at the decoding.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeSumPrem NbeKanIcomPrem NbeRbSum NbeSemDsubst SyntaxLaws.
From Loquat.CartesianTarget Require Export NbeSumOut.

(** * The Kan predicate at the parts, read at the sum *)

Section OutPart.

Variables (l : nat) (bp : bool) (A B A' B' : ty) (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TSum A B) (TSum A' B') rho rho' delta r r1 r' r1' a a' t t' b b')
  (Hw : cpart bp (ceval b rho delta))
  (Hf : forall sigma x, Semantics.sat (dcomp sigma delta) a -> cpart bp (ctube t rho delta sigma x)).

Let Y := spart bp A B.
Let Y' := spart bp A' B'.
Let D1 := dscons (dsubst delta r') delta.
Let T d0 := com (part_ty d0 Y) (dsubst d0 r) (dsubst d0 r') (csubst d0 a) (papp (var 1) (dvar 0)) (var 0).
Let T' d0 := com (part_ty d0 Y') (dsubst d0 r1) (dsubst d0 r1') (csubst d0 a') (papp (var 1) (dvar 0)) (var 0).
Let Cs sigma := ceval (T (dcomp sigma delta)) (part_env b t (cenv_shift sigma rho) (dcomp sigma delta)) dvar.
Let Ds sigma := dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta).

Hypothesis K : forall sigma, ckan_at l (part_ty (dcomp sigma delta) Y) (part_ty (dcomp sigma delta) Y')
  (part_env b t (cenv_shift sigma rho) (dcomp sigma delta))
  (part_env b' t' (cenv_shift sigma rho') (dcomp sigma delta)) dvar.

(** The base keeps its head, as computations related at a sum do. *)
Lemma sum_out_cstab : cstab (ceval b rho delta).
Proof.
  destruct P as (_ & _ & _ & _ & PB & _).
  exact (cper_sum_cstab _ _ _ _ _ _ G PB).
Qed.

(** At a later stage, under the shifted environment, the base and the
    tube read injections into the part. *)
Lemma sum_out_hw sigma : cpart bp (ceval b (cenv_shift sigma rho) (dcomp sigma delta)).
Proof.
  refine (cpart_ext _ _ _ (comp_eq_shift_eval sigma b rho delta G) _).
  destruct (sum_out_cstab sigma) as (Sl & Sr & _); destruct bp; [apply Sl, Hw | apply Sr, Hw].
Qed.

Lemma sum_out_hf sigma s x : Semantics.sat (dcomp s (dcomp sigma delta)) a ->
  cpart bp (ctube t (cenv_shift sigma rho) (dcomp sigma delta) s x).
Proof.
  intros Hs; apply sat_later_iff in Hs.
  exact (cpart_ext _ _ _ (comp_eq_ctube_later _ _ _ _ _ _ G) (Hf _ x Hs)).
Qed.

(** A relation at the part under its payloads, at the identity stage, is
    one at the part of the sum at the stage. *)
Lemma sum_out_conv sigma y u v :
  cper (part_ty (dcomp sigma delta) Y) (part_env b t (cenv_shift sigma rho) (dcomp sigma delta)) (dscons y dvar) u v ->
  cper Y (cenv_shift sigma rho) (dscons y (dcomp sigma delta)) u v.
Proof.
  intros H.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (GE : cereg (part_env b t (cenv_shift sigma rho) (dcomp sigma delta))) by (apply cereg_part_env, Gs).
  apply (cper_eenv _ _ _ _ _ _ _ GE (cereg_shift _ _ GE) (ceenv_sym _ _ (ceenv_shift_dvar _ GE))
    (seq_sym _ _ (seq_dvar_cons _ _))) in H.
  apply (proj1 (sp_cper_iff _ _ _ _ _ _ _ Gs _ _ _ _)) in H.
  exact (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ Gs) Gs (ceenv_shift_dvar _ Gs) (seq_dvar_cons _ _) H).
Qed.

(** The Kan predicate at the parts at a later stage, read at the part of
    the sum. *)
Lemma sum_out_kan sigma :
  cper Y (cenv_shift sigma rho) (Ds sigma) (Cs sigma)
    (ceval (T' (dcomp sigma delta)) (part_env b' t' (cenv_shift sigma rho') (dcomp sigma delta)) dvar) /\
  (Semantics.sat (dcomp sigma delta) a -> cper Y (cenv_shift sigma rho) (Ds sigma) (Cs sigma)
    (ceval (papp (var 1) (dvar 0)) (part_env b' t' (cenv_shift sigma rho') (dcomp sigma delta))
       (dscons (dsubst (dcomp sigma delta) r') dvar))) /\
  (dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
   cper Y (cenv_shift sigma rho) (Ds sigma) (Cs sigma)
    (ceval (var 0) (part_env b' t' (cenv_shift sigma rho') (dcomp sigma delta)) dvar)).
Proof.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  destruct (ckan_prem_sum_part l bp A B A' B' _ _ _ r r1 r' r1' a a' t t' b b' Gs Gs' PS
    (sum_out_hw sigma) (sum_out_hf sigma)) as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  destruct (K sigma _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (C1 & C2 & C3).
  clear E1 E2 E3 E4 E5 E6 E7 PS.
  rewrite !dsubst_id in C1, C2, C3; rewrite !dsubst_id in C3.
  split; [exact (sum_out_conv _ _ _ _ C1) | split].
  - intros Ha; apply sum_out_conv, C2.
    apply Semantics.sat_csubst; refine (proj1 (Semantics.sat_ext _ _ _ _) Ha); intros i; unfold dcomp.
    rewrite dsubst_id; reflexivity.
  - intros Hr; apply sum_out_conv, C3; exact Hr.
Qed.

(** A relation at the stage [dcomp dvar delta] between compositions at
    parts is one at the composition's own stage. *)
Lemma sum_out_own X0 s0 s0' a0 b0 t0 E0 X0' s1 s1' a1 b1 t1 E1 : cereg E0 -> cereg E1 ->
  cper Y (cenv_shift dvar rho) (Ds dvar)
    (ceval (com (part_ty (dcomp dvar delta) X0) (dsubst (dcomp dvar delta) s0) (dsubst (dcomp dvar delta) s0')
       (csubst (dcomp dvar delta) a0) (papp (var 1) (dvar 0)) (var 0))
       (part_env b0 t0 (cenv_shift dvar E0) (dcomp dvar delta)) dvar)
    (ceval (com (part_ty (dcomp dvar delta) X0') (dsubst (dcomp dvar delta) s1) (dsubst (dcomp dvar delta) s1')
       (csubst (dcomp dvar delta) a1) (papp (var 1) (dvar 0)) (var 0))
       (part_env b1 t1 (cenv_shift dvar E1) (dcomp dvar delta)) dvar) ->
  cper Y rho D1
    (ceval (com (part_ty delta X0) (dsubst delta s0) (dsubst delta s0')
       (csubst delta a0) (papp (var 1) (dvar 0)) (var 0)) (part_env b0 t0 E0 delta) dvar)
    (ceval (com (part_ty delta X0') (dsubst delta s1) (dsubst delta s1')
       (csubst delta a1) (papp (var 1) (dvar 0)) (var 0)) (part_env b1 t1 E1 delta) dvar).
Proof.
  intros G0 G1 H.
  rewrite <- (part_com_dsubst X0 s0 s0' a0 delta dvar), <- (part_com_dsubst X0' s1 s1' a1 delta dvar),
    !tm_dsubst_id in H.
  assert (Q : seq (Ds dvar) D1).
  { unfold Ds, D1; rewrite (dsubst_seq _ _ r' (dcomp_id_l delta)); exact (dscons_seq _ _ _ (dcomp_id_l _)). }
  refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) Q _ _
    (creg_eval _ _ _ (cereg_part_env _ _ _ _ G0)) (creg_eval _ _ _ (cereg_part_env _ _ _ _ G1)) H).
  - apply comp_eq_eval; [| apply seq_refl].
    exact (ceenv_trans _ _ _ (part_env_later _ _ _ _ _ G0) (ceenv_shift_dvar _ (cereg_part_env _ _ _ _ G0))).
  - apply comp_eq_eval; [| apply seq_refl].
    exact (ceenv_trans _ _ _ (part_env_later _ _ _ _ _ G1) (ceenv_shift_dvar _ (cereg_part_env _ _ _ _ G1))).
Qed.

(** On the cofibration, the composition at the part is related to the
    payload of the tube at the target ... *)
Lemma sum_out_kt sigma : Semantics.sat (dcomp sigma delta) a ->
  cper Y (cenv_shift sigma rho) (Ds sigma) (Cs sigma) (cout (ceval t (cenv_shift sigma rho) (Ds sigma))).
Proof.
  intros Ha; pose proof (proj1 (proj2 (sum_out_kan sigma)) Ha) as C2.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  destruct (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as (_ & _ & _ & _ & _ & PT & _).
  set (d := dcomp sigma delta) in *; set (y := dsubst d r') in *.
  assert (Hs : Semantics.sat (dcomp dvar d) a)
    by exact (proj1 (Semantics.sat_ext _ _ _ (seq_sym _ _ (dcomp_id_l d))) Ha).
  destruct (cper_sum_part bp _ _ _ _ _ _ (cereg_shift _ _ Gs) (PT dvar y Hs) (sum_out_hf sigma dvar y Hs))
    as (_ & H).
  clear PT.
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ Gs) Gs (ceenv_shift_dvar _ Gs)
    (dscons_seq _ _ _ (dcomp_id_l _))) in H.
  set (Ep' := part_env b' t' (cenv_shift sigma rho') d) in *.
  assert (GE' : cereg Ep') by (apply cereg_part_env, Gs').
  apply (cper_l_eq _ _ _ _ (cout (ceval t (cenv_shift sigma rho) (Ds sigma))) _ Gs
    (creg_out _ (creg_eval _ _ _ Gs))
    (comp_eq_out _ _ (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ Gs) (dscons_seq _ _ _ (dcomp_id_l _))))) in H.
  apply (cper_r_ccof _ _ _ _ _ _ Gs (creg_eval _ _ _ (cereg_shift _ _ GE'))
    (part_tube_cof b' t' _ d dvar y Gs')) in H.
  apply (cper_r_eq _ _ _ _ _ (ceval (papp (var 1) (dvar 0)) Ep' (dscons y dvar)) Gs (creg_eval _ _ _ GE')
    (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ GE') (dscons_seq _ _ _ (dcomp_id_l _)))) in H.
  exact (cper_trans _ _ _ _ _ _ Gs C2 (cper_sym _ _ _ _ _ Gs H)).
Qed.

(** ... and along a trivial direction to the payload of the base. *)
Lemma sum_out_kb sigma : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
  cper Y (cenv_shift sigma rho) (Ds sigma) (Cs sigma) (cout (ceval b (cenv_shift sigma rho) (dcomp sigma delta))).
Proof.
  intros Hr; pose proof (proj2 (proj2 (sum_out_kan sigma)) Hr) as C3.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  destruct (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as (_ & _ & _ & _ & PB & _).
  destruct (cper_sum_part bp _ _ _ _ _ _ Gs PB (sum_out_hw sigma)) as (_ & H); clear PB.
  rewrite Hr in H.
  assert (GE' : cereg (part_env b' t' (cenv_shift sigma rho') (dcomp sigma delta)))
    by (apply cereg_part_env, Gs').
  apply (cper_r_ccof _ _ _ _ _ _ Gs (creg_eval _ _ _ GE') (ccof_sym _ _ (ccof_var 0 _ dvar GE'))) in H.
  exact (cper_trans _ _ _ _ _ _ Gs C3 (cper_sym _ _ _ _ _ Gs H)).
Qed.

(** * The payload related to the right side's composition at the part *)

Theorem cper_sum_out_part : cper Y rho D1 (cout (ceval (com (TSum A B) r r' a t b) rho delta))
  (ceval (T' delta) (part_env b' t' rho' delta) dvar).
Proof.
  pose proof (sum_out_own Y r r' a b t rho Y' r1 r1' a' b' t' rho' G G' (proj1 (sum_out_kan dvar))) as K1.
  pose proof (cper_trans _ _ _ _ _ _ G K1 (cper_sym _ _ _ _ _ G K1)) as K0.
  exact (cper_trans _ _ _ _ _ _ G
    (cper_sum_out bp A B r r' a t b rho delta G sum_out_cstab Hw Hf K0 sum_out_kt sum_out_kb) K1).
Qed.

End OutPart.
