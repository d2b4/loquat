(** The composition at the path type of an identity type at a later
    stage in C5's completeness model. The composition at [id_line] that
    [vcom_id] reads at a later stage [s ∘ d] is the one at [d]
    substituted by [s] ([id_com_dsubst]), and the paths of the base and
    of the tube at the later stage are those at [d] shifted by [s]
    ([id_env_later]). So the later composition is similar to the one at
    [d] under the later paths read at [s] ([id_com_later_sim]), which is
    the shift of the one at [d] ([id_com_later_eq]), and it is related
    wherever that shift is, on either side ([cper_id_later],
    [cper_id_later_l]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSumPartLater.v, the
    composition at a part of a sum at a later stage, with a pair's path
    in place of an injection's payload.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeComId NbeShiftLaws NbeSimClo NbeSubstWk ContextLaws.
From Loquat.CartesianTarget Require Import NbeSumPartLater.
From Loquat.CartesianTarget Require Export NbeIdPart.

(** * The composition at the path type at a later stage *)

Section Later.

Variables (A : ty) (a0 a1 : tm) (r r' : dim) (a : cof) (b t : tm) (E0 : cenv) (d s : stage).
Hypothesis (G : cereg E0).

(** The composition at the path type at a stage [d0]. *)
Let T d0 := com (id_line d0 A a0 a1) (dsubst d0 r) (dsubst d0 r') (csubst d0 a)
  (papp (var 1) (dvar 0)) (var 0).

Lemma id_com_dsubst : tm_dsubst s (T d) = T (dcomp s d).
Proof. unfold T; rewrite !id_line_part; exact (part_com_dsubst _ _ _ _ _ _). Qed.

(** The paths at the later stage are those at [d] shifted by [s]. *)
Lemma id_env_later : ceenv (id_env b t (cenv_shift s E0) (dcomp s d)) (cenv_shift s (id_env b t E0 d)).
Proof.
  intros [| [| k]]; cbn.
  - change (comp_shift s (cidpath (ceval b E0 d))) with (cidpath (comp_shift s (ceval b E0 d))).
    apply comp_eq_idpath, comp_eq_sym, comp_eq_shift_eval, G.
  - set (Tc := ceval t (cenv_shift dshift E0) (dup d)).
    assert (RT : creg Tc) by (apply creg_eval, cereg_shift, G).
    change (cenv_shift s (id_env b t E0 d) 1) with (comp_shift s (cvtube (cidpath Tc))).
    refine (comp_eq_trans _ _ _ _ (comp_eq_cvtube_shift s _ (creg_idpath _ RT))).
    assert (E : comp_eq (cidpath (ceval t (cenv_shift dshift (cenv_shift s E0)) (dup (dcomp s d))))
                  (comp_shift (dup s) (cidpath Tc))).
    { change (comp_shift (dup s) (cidpath Tc)) with (cidpath (comp_shift (dup s) Tc)).
      apply comp_eq_idpath, comp_eq_sym.
      apply (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ (cereg_shift _ _ G))), comp_eq_eval.
      - eapply ceenv_trans; [apply ceenv_shift_comp, G |]; apply ceenv_sym.
        eapply ceenv_trans; [apply ceenv_shift_comp, G |].
        apply ceenv_shift_seq; [exact G |]; intros i; reflexivity.
      - apply dcomp_dup_dup_seq. }
    intros m sigma; apply req_path; intros x; apply E.
  - apply comp_eq_refl.
Qed.

(** The composition at the path type at the later stage is similar to
    the composition at [d], under the later paths, read at [s]. *)
Lemma id_com_later_sim :
  csim (ceval (T (dcomp s d)) (id_env b t (cenv_shift s E0) (dcomp s d)) dvar)
    (ceval (T d) (id_env b t (cenv_shift s E0) (dcomp s d)) s).
Proof.
  apply csim_eval; intros m; exists (fun n => n), s; rewrite tm_ren_id, id_com_dsubst.
  split; [reflexivity | split; [apply dcomp_id_l | apply env_sim_refl]].
Qed.

(** The composition at [d] under the later paths, read at [s], is the
    composition at [d] shifted by [s]. *)
Lemma id_com_later_eq :
  comp_eq (comp_shift s (ceval (T d) (id_env b t E0 d) dvar))
    (ceval (T d) (id_env b t (cenv_shift s E0) (dcomp s d)) s).
Proof.
  pose proof (cereg_id_env b t E0 d G) as GE.
  apply (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE)), comp_eq_eval.
  - exact (ceenv_sym _ _ id_env_later).
  - apply dcomp_id_r.
Qed.

(** So the later composition is related wherever the shift of the
    composition at [d] is, on the right ... *)
Corollary cper_id_later Y rho0 delta0 c : cereg rho0 ->
  cper Y rho0 delta0 c (comp_shift s (ceval (T d) (id_env b t E0 d) dvar)) ->
  cper Y rho0 delta0 c (ceval (T (dcomp s d)) (id_env b t (cenv_shift s E0) (dcomp s d)) dvar).
Proof.
  intros G0 H; pose proof (cereg_id_env b t _ (dcomp s d) (cereg_shift s _ G)) as GL.
  destruct (cper_reg _ _ _ _ _ H) as (Rc & _).
  refine (cper_r_sim _ _ _ _ _ _ G0 (creg_eval _ _ _ GL) id_com_later_sim _).
  exact (cper_ext _ _ _ _ _ _ _ G0 (comp_eq_refl _) id_com_later_eq Rc (creg_eval _ _ _ GL) H).
Qed.

(** ... and on the left. *)
Corollary cper_id_later_l Y rho0 delta0 c : cereg rho0 ->
  cper Y rho0 delta0 (comp_shift s (ceval (T d) (id_env b t E0 d) dvar)) c ->
  cper Y rho0 delta0 (ceval (T (dcomp s d)) (id_env b t (cenv_shift s E0) (dcomp s d)) dvar) c.
Proof.
  intros G0 H; apply (cper_sym _ _ _ _ _ G0), cper_id_later, (cper_sym _ _ _ _ _ G0), H; exact G0.
Qed.

End Later.
