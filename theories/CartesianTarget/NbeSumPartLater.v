(** The composition at a part of a sum at a later stage, in C5's
    completeness model. At a stage [d], [vcom_sum] composes at
    [part_ty d X] under the payloads of the base and of the tube
    (NbeSumPart.v's [part_env]); at a later stage [s ∘ d] it composes at
    [part_ty (s ∘ d) X] under the payloads there. The term of the later
    composition is the earlier one substituted by [s]
    ([part_com_dsubst]), and the payloads at the later stage are those
    at [d] shifted by [s] ([part_env_later]), so the later composition
    is similar to the earlier one read at [s] ([part_com_later_sim])
    and related wherever the earlier one's shift is ([cper_part_later],
    [cper_part_later_l]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeElPrem.v's
    [csim_com_dsubst], the right side's composition at a decoding read
    at the identity stage.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeShiftLaws NbeSimClo NbeSubstWk ContextLaws.
From Loquat.CartesianTarget Require Export NbeSumPart.

(** * The path of a shifted line *)

(** The path along the line of a computation shifted by [dup s] is the
    path along the line of the computation, shifted by [s]. *)
Lemma comp_eq_cvtube_shift s c : creg c ->
  comp_eq (cvtube (comp_shift (dup s) c)) (comp_shift s (cvtube c)).
Proof.
  intros (_ & Rc) m sigma; apply req_path; intros x.
  apply rrel_req, (Rc m), (seq_sim_cons x sigma (dcomp sigma s) s (seq_refl _)).
Qed.

(** * The composition at a part at a later stage *)

Section Later.

Variables (X : ty) (r r' : dim) (a : cof) (b t : tm) (E0 : cenv) (d s : stage).
Hypothesis (G : cereg E0).

(** The composition at the part at a stage [d0]. *)
Let T d0 := com (part_ty d0 X) (dsubst d0 r) (dsubst d0 r') (csubst d0 a) (papp (var 1) (dvar 0)) (var 0).

Lemma part_com_dsubst : tm_dsubst s (T d) = T (dcomp s d).
Proof.
  unfold T, part_ty; cbn [tm_dsubst]; rewrite !dsubst_dcomp, csubst_comp.
  rewrite (ty_sim_dsubst (dup s) (dup (dcomp s d)) (fun k => S (S k)) (dup d) X (dcomp_dup_dup_seq s d)).
  reflexivity.
Qed.

(** The payloads at the later stage are those at [d] shifted by [s]. *)
Lemma part_env_later : ceenv (part_env b t (cenv_shift s E0) (dcomp s d)) (cenv_shift s (part_env b t E0 d)).
Proof.
  intros [| [| k]]; cbn.
  - change (comp_shift s (cout (ceval b E0 d))) with (cout (comp_shift s (ceval b E0 d))).
    apply comp_eq_out, comp_eq_sym, comp_eq_shift_eval, G.
  - set (Tc := ceval t (cenv_shift dshift E0) (dup d)).
    assert (RT : creg Tc) by (apply creg_eval, cereg_shift, G).
    change (cenv_shift s (part_env b t E0 d) 1) with (comp_shift s (cvtube (cout Tc))).
    refine (comp_eq_trans _ _ _ _ (comp_eq_cvtube_shift s _ (creg_out _ RT))).
    assert (E : comp_eq (cout (ceval t (cenv_shift dshift (cenv_shift s E0)) (dup (dcomp s d))))
                  (comp_shift (dup s) (cout Tc))).
    { change (comp_shift (dup s) (cout Tc)) with (cout (comp_shift (dup s) Tc)).
      apply comp_eq_out, comp_eq_sym.
      apply (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ (cereg_shift _ _ G))), comp_eq_eval.
      - eapply ceenv_trans; [apply ceenv_shift_comp, G |]; apply ceenv_sym.
        eapply ceenv_trans; [apply ceenv_shift_comp, G |].
        apply ceenv_shift_seq; [exact G |]; intros i; reflexivity.
      - apply dcomp_dup_dup_seq. }
    intros m sigma; apply req_path; intros x; apply E.
  - apply comp_eq_refl.
Qed.

(** The composition at the part at the later stage is similar to the
    composition at [d], under the later payloads, read at [s]. *)
Lemma part_com_later_sim :
  csim (ceval (T (dcomp s d)) (part_env b t (cenv_shift s E0) (dcomp s d)) dvar)
    (ceval (T d) (part_env b t (cenv_shift s E0) (dcomp s d)) s).
Proof.
  apply csim_eval; intros m; exists (fun n => n), s; rewrite tm_ren_id, part_com_dsubst.
  split; [reflexivity | split; [apply dcomp_id_l | apply env_sim_refl]].
Qed.

(** The composition at [d] under the later payloads, read at [s], is
    the composition at [d] shifted by [s]. *)
Lemma part_com_later_eq :
  comp_eq (comp_shift s (ceval (T d) (part_env b t E0 d) dvar))
    (ceval (T d) (part_env b t (cenv_shift s E0) (dcomp s d)) s).
Proof.
  pose proof (cereg_part_env b t E0 d G) as GE.
  apply (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE)), comp_eq_eval.
  - exact (ceenv_sym _ _ part_env_later).
  - apply dcomp_id_r.
Qed.

(** So the later composition is related wherever the shift of the
    composition at [d] is, on the right ... *)
Corollary cper_part_later Y rho0 delta0 c : cereg rho0 ->
  cper Y rho0 delta0 c (comp_shift s (ceval (T d) (part_env b t E0 d) dvar)) ->
  cper Y rho0 delta0 c (ceval (T (dcomp s d)) (part_env b t (cenv_shift s E0) (dcomp s d)) dvar).
Proof.
  intros G0 H; pose proof (cereg_part_env b t _ (dcomp s d) (cereg_shift s _ G)) as GL.
  destruct (cper_reg _ _ _ _ _ H) as (Rc & _).
  refine (cper_r_sim _ _ _ _ _ _ G0 (creg_eval _ _ _ GL) part_com_later_sim _).
  exact (cper_ext _ _ _ _ _ _ _ G0 (comp_eq_refl _) part_com_later_eq Rc (creg_eval _ _ _ GL) H).
Qed.

(** ... and on the left. *)
Corollary cper_part_later_l Y rho0 delta0 c : cereg rho0 ->
  cper Y rho0 delta0 (comp_shift s (ceval (T d) (part_env b t E0 d) dvar)) c ->
  cper Y rho0 delta0 (ceval (T (dcomp s d)) (part_env b t (cenv_shift s E0) (dcomp s d)) dvar) c.
Proof.
  intros G0 H; apply (cper_sym _ _ _ _ _ G0), cper_part_later, (cper_sym _ _ _ _ _ G0), H; exact G0.
Qed.

End Later.
