(** The premises of composition at a part of a sum in C5's completeness
    model. Off its cofibration and along a direction not trivial at a
    stage [d], where its base and its tube at every consistent clause
    read injections into the part [b], composition at [TSum A B] reads
    the injection of the composition at [part_ty d (spart b A B)] under
    the payloads of the base and of the tube as a path (Evaluation.v's
    [vcom_sum], NbeComSum.v's [rcof_com_sum_part]). Where the premises
    of composition at [TSum A B] against [TSum A' B'] hold at [d]
    (NbeKan.v's [ckan_prem]), and the base and the tube at every stage
    that satisfies the cofibration read injections into [b], the
    premises of the two compositions at the part hold at the identity
    stage, under their environments [part_env] (NbeSumPart.v), against
    each other ([ckan_prem_sum_part]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeElPrem.v, the premises of
    composition at the abstraction of a decoding.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeSemPath NbeModelInstance NbeRbSum.
From Loquat.CartesianTarget Require Export NbeSumPart.

(** * The premises at the part *)

Section SumPrem.

Variables (l : nat) (bp : bool) (A B A' B' : ty) (E0 E0' : cenv) (d : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm).
Hypotheses (G : cereg E0) (G' : cereg E0')
  (P : ckan_prem l (TSum A B) (TSum A' B') E0 E0' d r r1 r' r1' a a' t t' b b')
  (Hw : cpart bp (ceval b E0 d))
  (Hf : forall sigma x, Semantics.sat (dcomp sigma d) a -> cpart bp (ctube t E0 d sigma x)).

Let Ep := part_env b t E0 d.
Let Ep' := part_env b' t' E0' d.
Let X := part_ty d (spart bp A B).
Let X' := part_ty d (spart bp A' B').

Lemma sp_sat sigma e : Semantics.sat (dcomp sigma dvar) (csubst d e) <-> Semantics.sat (dcomp sigma d) e.
Proof.
  rewrite Semantics.sat_csubst; apply Semantics.sat_ext; intros n.
  unfold dcomp at 2; rewrite dsubst_dcomp, dsubst_id; reflexivity.
Qed.

Lemma sp_dim sigma s : dsubst (dcomp sigma dvar) (dsubst d s) = dsubst (dcomp sigma d) s.
Proof. rewrite !dsubst_dcomp, dsubst_id; reflexivity. Qed.

(** At a point of the line, the part relates what the part of the sum
    relates at the point of [d]. *)
Lemma sp_cper_iff sigma x u v :
  cper X (cenv_shift sigma Ep) (dscons x (dcomp sigma dvar)) u v <->
  cper (spart bp A B) (cenv_shift sigma E0) (dscons x (dcomp sigma d)) u v.
Proof. exact (part_cper_iff _ _ _ _ _ _ _ _ _ (creg_part_b b E0 d G) (creg_part_t t E0 d G) G). Qed.

Lemma sp_line sigma x : cteq l X (cenv_shift sigma Ep) (dscons x (dcomp sigma dvar))
  X' (cenv_shift sigma Ep') (dscons x (dcomp sigma dvar)).
Proof.
  destruct P as (_ & _ & _ & PL & _).
  apply (part_cteq_iff _ _ _ _ _ _ _ _ _ _ _ _ (creg_part_b b E0 d G) (creg_part_t t E0 d G) G
    (creg_part_b b' E0' d G') (creg_part_t t' E0' d G') G').
  exact (cteq_sum_part _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') (PL sigma x)).
Qed.

Lemma sp_base : cper X Ep (dscons (dsubst dvar (dsubst d r)) dvar)
  (ceval (var 0) Ep dvar) (ceval (var 0) Ep' dvar).
Proof.
  destruct P as (_ & _ & _ & _ & PB & _).
  destruct (cper_sum_part bp _ _ _ _ _ _ G PB Hw) as (_ & H).
  assert (G0 : cereg (cenv_shift dvar E0)) by (apply cereg_shift, G).
  pose proof (proj2 (sp_cper_iff dvar _ _ _) (cper_eenv _ _ _ _ _ _ _ G G0
    (ceenv_sym _ _ (ceenv_shift_dvar _ G)) (seq_sym _ _ (seq_dvar_cons _ d)) H)) as H1.
  assert (GE : cereg Ep) by (apply cereg_part_env, G).
  assert (GE' : cereg Ep') by (apply cereg_part_env, G').
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ GE) GE (ceenv_shift_dvar _ GE) (seq_dvar_cons _ _)) in H1.
  rewrite dsubst_id.
  apply (cper_l_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (ccof_sym _ _ (ccof_var 0 Ep dvar GE))).
  exact (cper_r_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE') (ccof_sym _ _ (ccof_var 0 Ep' dvar GE')) H1).
Qed.

(** The tube premises at the part. *)
Lemma sp_tube sigma x : Semantics.sat (dcomp sigma dvar) (csubst d a) ->
  cper X (cenv_shift sigma Ep) (dscons x (dcomp sigma dvar))
    (ctube (papp (var 1) (dvar 0)) Ep dvar sigma x) (ctube (papp (var 1) (dvar 0)) Ep' dvar sigma x).
Proof.
  intros Hs; apply sp_sat in Hs.
  destruct P as (_ & _ & _ & _ & _ & PT & _).
  assert (GS : cereg (cenv_shift sigma Ep)) by (apply cereg_shift, cereg_part_env, G).
  assert (GS' : cereg (cenv_shift sigma Ep')) by (apply cereg_shift, cereg_part_env, G').
  destruct (cper_sum_part bp _ _ _ _ _ _ (cereg_shift _ _ G) (PT sigma x Hs) (Hf sigma x Hs)) as (_ & H).
  apply (proj2 (sp_cper_iff _ _ _ _)) in H.
  apply (cper_l_ccof _ _ _ _ _ _ GS (creg_eval _ _ _ GS) (part_tube_cof _ _ _ _ _ _ G)) in H.
  exact (cper_r_ccof _ _ _ _ _ _ GS (creg_eval _ _ _ GS') (part_tube_cof _ _ _ _ _ _ G') H).
Qed.

Lemma sp_tube_base sigma : Semantics.sat (dcomp sigma dvar) (csubst d a) ->
  cper X (cenv_shift sigma Ep) (dscons (dsubst (dcomp sigma dvar) (dsubst d r)) (dcomp sigma dvar))
    (ctube (papp (var 1) (dvar 0)) Ep dvar sigma (dsubst (dcomp sigma dvar) (dsubst d r)))
    (comp_shift sigma (ceval (var 0) Ep dvar)).
Proof.
  intros Hs; apply sp_sat in Hs; rewrite sp_dim.
  destruct P as (_ & _ & _ & _ & _ & _ & PTB).
  assert (GE : cereg Ep) by (apply cereg_part_env, G).
  assert (GS : cereg (cenv_shift sigma Ep)) by (apply cereg_shift, GE).
  destruct (cper_sum_part bp _ _ _ _ _ _ (cereg_shift _ _ G) (PTB sigma Hs) (Hf sigma _ Hs)) as (_ & H).
  apply (proj2 (sp_cper_iff _ _ _ _)) in H.
  apply (cper_l_ccof _ _ _ _ _ _ GS (creg_eval _ _ _ GS) (part_tube_cof _ _ _ _ _ _ G)) in H.
  exact (cper_r_ccof _ _ _ _ _ _ GS (creg_shift _ _ (creg_eval _ _ _ GE))
    (ccof_sym _ _ (part_base_cof _ _ _ _ _ G)) H).
Qed.

(** Where the base and the tube at every stage that satisfies the
    cofibration read injections into the part [bp], the premises of
    composition at [TSum A B] against [TSum A' B'] at [d] give those of
    the compositions at the parts under the payloads, at the identity
    stage. *)
Theorem ckan_prem_sum_part : ckan_prem l X X' Ep Ep' dvar
  (dsubst d r) (dsubst d r1) (dsubst d r') (dsubst d r1') (csubst d a) (csubst d a')
  (papp (var 1) (dvar 0)) (papp (var 1) (dvar 0)) (var 0) (var 0).
Proof.
  pose proof P as (P1 & P2 & P3 & _).
  split; [rewrite !dsubst_id; exact P1 |].
  split; [rewrite !dsubst_id; exact P2 |].
  split; [intros sigma; rewrite !sp_sat; exact (P3 sigma) |].
  split; [exact sp_line |].
  split; [exact sp_base |].
  split; [exact sp_tube | exact sp_tube_base].
Qed.

End SumPrem.
