(** The premises of composition at the path type of an identity type in
    C5's completeness model. Off its cofibration and along a direction
    not trivial at a stage [d], where its base and its tube at every
    consistent clause read pairs, composition at [TId A a0 a1] reads the
    pair of [vidcof]'s cofibration and the composition at
    [id_line d A a0 a1] under the paths of the base and of the tube as
    a line (Evaluation.v's [vcom_id], NbeComId.v's [rcof_com_id_pair]).
    Where the premises of composition at [TId A a0 a1] against
    [TId A' a0' a1'] hold at [d] (NbeKan.v's [ckan_prem]), and the base
    and the tube at every stage that satisfies the cofibration read
    pairs, the premises of the two compositions at the path types hold
    at the identity stage, under their environments [id_env]
    (NbeIdPart.v), against each other ([ckan_prem_id_path]). A part of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSumPrem.v, the premises of
    composition at a part of a sum, with a pair's path in place of an
    injection's payload.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeComId NbeSumPrem NbeModelInstance NbeSemPath.
From Loquat.CartesianTarget Require Export NbeIdPart.

(** * The premises at the path type *)

Section IdPrem.

Variables (l : nat) (A A' : ty) (a0 a1 a0' a1' : tm) (E0 E0' : cenv) (d : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm) (cb : cof).
Hypotheses (G : cereg E0) (G' : cereg E0')
  (P : ckan_prem l (TId A a0 a1) (TId A' a0' a1') E0 E0' d r r1 r' r1' a a' t t' b b')
  (Hw : cidp (ceval b E0 d) cb)
  (Hf : forall sigma x, Semantics.sat (dcomp sigma d) a -> exists cf, cidp (ctube t E0 d sigma x) cf).

Let Ep := id_env b t E0 d.
Let Ep' := id_env b' t' E0' d.
Let X := id_line d A a0 a1.
Let X' := id_line d A' a0' a1'.
Let Y := TPath (ty_dshift A) a0 a1.

(** At a point of the line, [X] relates what the path type relates at
    the point of [d]. *)
Lemma ip_cper_iff sigma x u v :
  cper X (cenv_shift sigma Ep) (dscons x (dcomp sigma dvar)) u v <->
  cper Y (cenv_shift sigma E0) (dscons x (dcomp sigma d)) u v.
Proof. exact (id_cper_iff _ _ _ _ _ _ _ _ _ _ _ (creg_id_b b E0 d G) (creg_id_t t E0 d G) G). Qed.

Lemma ip_line sigma x : cteq l X (cenv_shift sigma Ep) (dscons x (dcomp sigma dvar))
  X' (cenv_shift sigma Ep') (dscons x (dcomp sigma dvar)).
Proof.
  destruct P as (_ & _ & _ & PL & _).
  apply (id_cteq_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (creg_id_b b E0 d G) (creg_id_t t E0 d G) G
    (creg_id_b b' E0' d G') (creg_id_t t' E0' d G') G').
  exact (cteq_id_path _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') (PL sigma x)).
Qed.

Lemma ip_base : cper X Ep (dscons (dsubst dvar (dsubst d r)) dvar)
  (ceval (var 0) Ep dvar) (ceval (var 0) Ep' dvar).
Proof.
  destruct P as (_ & _ & _ & _ & PB & _).
  destruct (cper_id_path _ _ _ _ _ _ _ _ G PB Hw) as (_ & H).
  assert (G0 : cereg (cenv_shift dvar E0)) by (apply cereg_shift, G).
  pose proof (proj2 (ip_cper_iff dvar _ _ _) (cper_eenv _ _ _ _ _ _ _ G G0
    (ceenv_sym _ _ (ceenv_shift_dvar _ G)) (seq_sym _ _ (seq_dvar_cons _ d)) H)) as H1.
  assert (GE : cereg Ep) by (apply cereg_id_env, G).
  assert (GE' : cereg Ep') by (apply cereg_id_env, G').
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ GE) GE (ceenv_shift_dvar _ GE) (seq_dvar_cons _ _)) in H1.
  rewrite dsubst_id.
  apply (cper_l_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (ccof_sym _ _ (ccof_var 0 Ep dvar GE))).
  exact (cper_r_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE') (ccof_sym _ _ (ccof_var 0 Ep' dvar GE')) H1).
Qed.

(** The tube premises at the path type. *)
Lemma ip_tube sigma x : Semantics.sat (dcomp sigma dvar) (csubst d a) ->
  cper X (cenv_shift sigma Ep) (dscons x (dcomp sigma dvar))
    (ctube (papp (var 1) (dvar 0)) Ep dvar sigma x) (ctube (papp (var 1) (dvar 0)) Ep' dvar sigma x).
Proof.
  intros Hs; apply (sp_sat d) in Hs.
  destruct P as (_ & _ & _ & _ & _ & PT & _).
  assert (GS : cereg (cenv_shift sigma Ep)) by (apply cereg_shift, cereg_id_env, G).
  assert (GS' : cereg (cenv_shift sigma Ep')) by (apply cereg_shift, cereg_id_env, G').
  destruct (Hf sigma x Hs) as (cf & Hc).
  destruct (cper_id_path _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (PT sigma x Hs) Hc) as (_ & H).
  apply (proj2 (ip_cper_iff _ _ _ _)) in H.
  apply (cper_l_ccof _ _ _ _ _ _ GS (creg_eval _ _ _ GS) (id_tube_cof _ _ _ _ _ _ G)) in H.
  exact (cper_r_ccof _ _ _ _ _ _ GS (creg_eval _ _ _ GS') (id_tube_cof _ _ _ _ _ _ G') H).
Qed.

Lemma ip_tube_base sigma : Semantics.sat (dcomp sigma dvar) (csubst d a) ->
  cper X (cenv_shift sigma Ep) (dscons (dsubst (dcomp sigma dvar) (dsubst d r)) (dcomp sigma dvar))
    (ctube (papp (var 1) (dvar 0)) Ep dvar sigma (dsubst (dcomp sigma dvar) (dsubst d r)))
    (comp_shift sigma (ceval (var 0) Ep dvar)).
Proof.
  intros Hs; apply (sp_sat d) in Hs; rewrite (sp_dim d).
  destruct P as (_ & _ & _ & _ & _ & _ & PTB).
  assert (GE : cereg Ep) by (apply cereg_id_env, G).
  assert (GS : cereg (cenv_shift sigma Ep)) by (apply cereg_shift, GE).
  destruct (Hf sigma (dsubst (dcomp sigma d) r) Hs) as (cf & Hc).
  destruct (cper_id_path _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (PTB sigma Hs) Hc) as (_ & H).
  apply (proj2 (ip_cper_iff _ _ _ _)) in H.
  apply (cper_l_ccof _ _ _ _ _ _ GS (creg_eval _ _ _ GS) (id_tube_cof _ _ _ _ _ _ G)) in H.
  exact (cper_r_ccof _ _ _ _ _ _ GS (creg_shift _ _ (creg_eval _ _ _ GE))
    (ccof_sym _ _ (id_base_cof _ _ _ _ _ G)) H).
Qed.

(** Where the base and the tube at every stage that satisfies the
    cofibration read pairs, the premises of composition at
    [TId A a0 a1] against [TId A' a0' a1'] at [d] give those of the
    compositions at the path types under the paths, at the identity
    stage. *)
Theorem ckan_prem_id_path : ckan_prem l X X' Ep Ep' dvar
  (dsubst d r) (dsubst d r1) (dsubst d r') (dsubst d r1') (csubst d a) (csubst d a')
  (papp (var 1) (dvar 0)) (papp (var 1) (dvar 0)) (var 0) (var 0).
Proof.
  pose proof P as (P1 & P2 & P3 & _).
  split; [rewrite !dsubst_id; exact P1 |].
  split; [rewrite !dsubst_id; exact P2 |].
  split; [intros sigma; rewrite !(sp_sat d); exact (P3 sigma) |].
  split; [exact ip_line |].
  split; [exact ip_base |].
  split; [exact ip_tube | exact ip_tube_base].
Qed.

End IdPrem.
