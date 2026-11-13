(** The path of a composition at an identity type related to the right
    side's composition at the path type, in C5's completeness model.
    Against a composition at [TId A' a0' a1'], where the base and the
    tube read pairs, the Kan predicate at the path types at every later
    stage, applied to the premises NbeIdPrem.v's [ckan_prem_id_path]
    gives there ([id_out_kan]), relates the composition at the path
    type to the right side's, to the path of the tube on the
    cofibration ([id_out_kt]) and to the path of the base along a
    trivial direction ([id_out_kb]), through the right side's premises
    at the identity type; at the composition's own stage, through the
    stage [dcomp dvar delta] ([id_out_own]). These are NbeIdOut.v's
    hypotheses, so the path is related to the right side's composition
    at the path type ([cper_id_out_path]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSumOutPart.v, the payload
    of a composition at a sum related to the right side's composition
    at the part, with a pair's path in place of an injection's payload.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeComId NbeIdPrem NbeKanIcomPrem NbeSemDsubst SyntaxLaws.
From Loquat.CartesianTarget Require Export NbeIdOut.

(** * The Kan predicate at the path types, read at the identity type *)

Section OutPart.

Variables (l : nat) (A A' : ty) (a0 a1 a0' a1' : tm) (rho rho' : cenv) (delta : stage)
  (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm) (cb : cof).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TId A a0 a1) (TId A' a0' a1') rho rho' delta r r1 r' r1' a a' t t' b b')
  (Hw : cidp (ceval b rho delta) cb)
  (Hf : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     exists cf, cidp (ctube t rho delta sigma x) cf).

Let Y := TPath (ty_dshift A) a0 a1.
Let D1 := dscons (dsubst delta r') delta.
Let T d0 := com (id_line d0 A a0 a1) (dsubst d0 r) (dsubst d0 r') (csubst d0 a)
  (papp (var 1) (dvar 0)) (var 0).
Let T' d0 := com (id_line d0 A' a0' a1') (dsubst d0 r1) (dsubst d0 r1') (csubst d0 a')
  (papp (var 1) (dvar 0)) (var 0).
Let Cs sigma := ceval (T (dcomp sigma delta)) (id_env b t (cenv_shift sigma rho) (dcomp sigma delta)) dvar.
Let Ds sigma := dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta).

Hypothesis K : forall sigma,
  ckan_at l (id_line (dcomp sigma delta) A a0 a1) (id_line (dcomp sigma delta) A' a0' a1')
    (id_env b t (cenv_shift sigma rho) (dcomp sigma delta))
    (id_env b' t' (cenv_shift sigma rho') (dcomp sigma delta)) dvar.

(** The base keeps its head, as computations related at an identity
    type do. *)
Lemma id_out_cstab : cstab (ceval b rho delta).
Proof.
  destruct P as (_ & _ & _ & _ & PB & _).
  exact (cper_id_cstab _ _ _ _ _ _ _ G PB).
Qed.

(** At a later stage, under the shifted environment, the base and the
    tube read pairs. *)
Lemma id_out_hw sigma : exists cf, cidp (ceval b (cenv_shift sigma rho) (dcomp sigma delta)) cf.
Proof.
  destruct (id_out_cstab sigma) as (_ & _ & Sp); destruct (Sp cb Hw) as (cf & Hc & _).
  exists cf; exact (cidp_ext _ _ _ (comp_eq_shift_eval sigma b rho delta G) Hc).
Qed.

Lemma id_out_hf sigma s x : Semantics.sat (dcomp s (dcomp sigma delta)) a ->
  exists cf, cidp (ctube t (cenv_shift sigma rho) (dcomp sigma delta) s x) cf.
Proof.
  intros Hs; apply sat_later_iff in Hs; destruct (Hf _ x Hs) as (cf & Hc).
  exists cf; exact (cidp_ext _ _ _ (comp_eq_ctube_later _ _ _ _ _ _ G) Hc).
Qed.

(** A relation at the path type under its paths, at the identity stage,
    is one at the path type at the stage. *)
Lemma id_out_conv sigma y u v :
  cper (id_line (dcomp sigma delta) A a0 a1) (id_env b t (cenv_shift sigma rho) (dcomp sigma delta))
    (dscons y dvar) u v ->
  cper Y (cenv_shift sigma rho) (dscons y (dcomp sigma delta)) u v.
Proof.
  intros H.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (GE : cereg (id_env b t (cenv_shift sigma rho) (dcomp sigma delta))) by (apply cereg_id_env, Gs).
  apply (cper_eenv _ _ _ _ _ _ _ GE (cereg_shift _ _ GE) (ceenv_sym _ _ (ceenv_shift_dvar _ GE))
    (seq_sym _ _ (seq_dvar_cons _ _))) in H.
  apply (proj1 (ip_cper_iff _ _ _ _ _ _ _ Gs _ _ _ _)) in H.
  exact (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ Gs) Gs (ceenv_shift_dvar _ Gs) (seq_dvar_cons _ _) H).
Qed.

(** The Kan predicate at the path types at a later stage, read at the
    path type of the identity type. *)
Lemma id_out_kan sigma :
  cper Y (cenv_shift sigma rho) (Ds sigma) (Cs sigma)
    (ceval (T' (dcomp sigma delta)) (id_env b' t' (cenv_shift sigma rho') (dcomp sigma delta)) dvar) /\
  (Semantics.sat (dcomp sigma delta) a -> cper Y (cenv_shift sigma rho) (Ds sigma) (Cs sigma)
    (ceval (papp (var 1) (dvar 0)) (id_env b' t' (cenv_shift sigma rho') (dcomp sigma delta))
       (dscons (dsubst (dcomp sigma delta) r') dvar))) /\
  (dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
   cper Y (cenv_shift sigma rho) (Ds sigma) (Cs sigma)
    (ceval (var 0) (id_env b' t' (cenv_shift sigma rho') (dcomp sigma delta)) dvar)).
Proof.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  destruct (id_out_hw sigma) as (cf & Hc).
  destruct (ckan_prem_id_path l A A' a0 a1 a0' a1' _ _ _ r r1 r' r1' a a' t t' b b' cf Gs Gs' PS
    Hc (id_out_hf sigma)) as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  destruct (K sigma _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (C1 & C2 & C3).
  clear E1 E2 E3 E4 E5 E6 E7 PS.
  rewrite !dsubst_id in C1, C2, C3; rewrite !dsubst_id in C3.
  split; [exact (id_out_conv _ _ _ _ C1) | split].
  - intros Ha; apply id_out_conv, C2.
    apply Semantics.sat_csubst; refine (proj1 (Semantics.sat_ext _ _ _ _) Ha); intros i; unfold dcomp.
    rewrite dsubst_id; reflexivity.
  - intros Hr; apply id_out_conv, C3; exact Hr.
Qed.

(** A relation at the stage [dcomp dvar delta] between compositions at
    path types is one at the composition's own stage. *)
Lemma id_out_own A0 p0 q0 s0 s0' e0 b0 t0 E0 A1 p1 q1 s1 s1' e1 b1 t1 E1 : cereg E0 -> cereg E1 ->
  cper Y (cenv_shift dvar rho) (Ds dvar)
    (ceval (com (id_line (dcomp dvar delta) A0 p0 q0) (dsubst (dcomp dvar delta) s0)
       (dsubst (dcomp dvar delta) s0') (csubst (dcomp dvar delta) e0) (papp (var 1) (dvar 0)) (var 0))
       (id_env b0 t0 (cenv_shift dvar E0) (dcomp dvar delta)) dvar)
    (ceval (com (id_line (dcomp dvar delta) A1 p1 q1) (dsubst (dcomp dvar delta) s1)
       (dsubst (dcomp dvar delta) s1') (csubst (dcomp dvar delta) e1) (papp (var 1) (dvar 0)) (var 0))
       (id_env b1 t1 (cenv_shift dvar E1) (dcomp dvar delta)) dvar) ->
  cper Y rho D1
    (ceval (com (id_line delta A0 p0 q0) (dsubst delta s0) (dsubst delta s0')
       (csubst delta e0) (papp (var 1) (dvar 0)) (var 0)) (id_env b0 t0 E0 delta) dvar)
    (ceval (com (id_line delta A1 p1 q1) (dsubst delta s1) (dsubst delta s1')
       (csubst delta e1) (papp (var 1) (dvar 0)) (var 0)) (id_env b1 t1 E1 delta) dvar).
Proof.
  intros G0 G1 H.
  rewrite <- (id_com_dsubst A0 p0 q0 s0 s0' e0 delta dvar), <- (id_com_dsubst A1 p1 q1 s1 s1' e1 delta dvar),
    !tm_dsubst_id in H.
  assert (Q : seq (Ds dvar) D1).
  { unfold Ds, D1; rewrite (dsubst_seq _ _ r' (dcomp_id_l delta)); exact (dscons_seq _ _ _ (dcomp_id_l _)). }
  refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) Q _ _
    (creg_eval _ _ _ (cereg_id_env _ _ _ _ G0)) (creg_eval _ _ _ (cereg_id_env _ _ _ _ G1)) H).
  - apply comp_eq_eval; [| apply seq_refl].
    exact (ceenv_trans _ _ _ (id_env_later _ _ _ _ _ G0) (ceenv_shift_dvar _ (cereg_id_env _ _ _ _ G0))).
  - apply comp_eq_eval; [| apply seq_refl].
    exact (ceenv_trans _ _ _ (id_env_later _ _ _ _ _ G1) (ceenv_shift_dvar _ (cereg_id_env _ _ _ _ G1))).
Qed.

(** On the cofibration, the composition at the path type is related to
    the path of the tube at the target ... *)
Lemma id_out_kt sigma : Semantics.sat (dcomp sigma delta) a ->
  cper Y (cenv_shift sigma rho) (Ds sigma) (Cs sigma) (cidpath (ceval t (cenv_shift sigma rho) (Ds sigma))).
Proof.
  intros Ha; pose proof (proj1 (proj2 (id_out_kan sigma)) Ha) as C2.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  destruct (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as (_ & _ & _ & _ & _ & PT & _).
  set (d := dcomp sigma delta) in *; set (y := dsubst d r') in *.
  assert (Hs : Semantics.sat (dcomp dvar d) a)
    by exact (proj1 (Semantics.sat_ext _ _ _ (seq_sym _ _ (dcomp_id_l d))) Ha).
  destruct (id_out_hf sigma dvar y Hs) as (cf & Hc).
  destruct (cper_id_path _ _ _ _ _ _ _ _ (cereg_shift _ _ Gs) (PT dvar y Hs) Hc) as (_ & H).
  clear PT.
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ Gs) Gs (ceenv_shift_dvar _ Gs)
    (dscons_seq _ _ _ (dcomp_id_l _))) in H.
  set (Ep' := id_env b' t' (cenv_shift sigma rho') d) in *.
  assert (GE' : cereg Ep') by (apply cereg_id_env, Gs').
  apply (cper_l_eq _ _ _ _ (cidpath (ceval t (cenv_shift sigma rho) (Ds sigma))) _ Gs
    (creg_idpath _ (creg_eval _ _ _ Gs))
    (comp_eq_idpath _ _ (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ Gs) (dscons_seq _ _ _ (dcomp_id_l _)))))
    in H.
  apply (cper_r_ccof _ _ _ _ _ _ Gs (creg_eval _ _ _ (cereg_shift _ _ GE'))
    (id_tube_cof b' t' _ d dvar y Gs')) in H.
  apply (cper_r_eq _ _ _ _ _ (ceval (papp (var 1) (dvar 0)) Ep' (dscons y dvar)) Gs (creg_eval _ _ _ GE')
    (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ GE') (dscons_seq _ _ _ (dcomp_id_l _)))) in H.
  exact (cper_trans _ _ _ _ _ _ Gs C2 (cper_sym _ _ _ _ _ Gs H)).
Qed.

(** ... and along a trivial direction to the path of the base. *)
Lemma id_out_kb sigma : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
  cper Y (cenv_shift sigma rho) (Ds sigma) (Cs sigma)
    (cidpath (ceval b (cenv_shift sigma rho) (dcomp sigma delta))).
Proof.
  intros Hr; pose proof (proj2 (proj2 (id_out_kan sigma)) Hr) as C3.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  destruct (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as (_ & _ & _ & _ & PB & _).
  destruct (id_out_hw sigma) as (cf & Hc).
  destruct (cper_id_path _ _ _ _ _ _ _ _ Gs PB Hc) as (_ & H); clear PB.
  rewrite Hr in H.
  assert (GE' : cereg (id_env b' t' (cenv_shift sigma rho') (dcomp sigma delta)))
    by (apply cereg_id_env, Gs').
  apply (cper_r_ccof _ _ _ _ _ _ Gs (creg_eval _ _ _ GE') (ccof_sym _ _ (ccof_var 0 _ dvar GE'))) in H.
  exact (cper_trans _ _ _ _ _ _ Gs C3 (cper_sym _ _ _ _ _ Gs H)).
Qed.

(** * The path related to the right side's composition at the path type *)

Theorem cper_id_out_path : cper Y rho D1 (cidpath (ceval (com (TId A a0 a1) r r' a t b) rho delta))
  (ceval (T' delta) (id_env b' t' rho' delta) dvar).
Proof.
  pose proof (id_out_own A a0 a1 r r' a b t rho A' a0' a1' r1 r1' a' b' t' rho' G G'
    (proj1 (id_out_kan dvar))) as K1.
  pose proof (cper_trans _ _ _ _ _ _ G K1 (cper_sym _ _ _ _ _ G K1)) as K0.
  exact (cper_trans _ _ _ _ _ _ G
    (cper_id_out A a0 a1 r r' a t b rho delta cb G id_out_cstab Hw Hf K0 id_out_kt id_out_kb) K1).
Qed.

End OutPart.
