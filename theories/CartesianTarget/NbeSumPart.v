(** Parts of a sum in C5's completeness model, for the composition at
    a part (NbeSumPrem.v). Related computations at a sum, one an
    injection into a part, are both injections into it with payloads
    related at the part ([cper_sum_part]), and equal sums have equal
    parts ([cteq_sum_part]). The part that [vcom_sum] composes at a
    stage [d], renamed past the payloads of the base and of the tube and
    substituted by [d], relates at a point what the part relates at the
    point of [d] ([part_cper_iff], [part_cteq_iff]). Under those
    payloads before the environment ([part_env]), the tube at the part
    reads the payload of the tube ([part_tube_cof]), and the base the
    payload of the base ([part_base_cof]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeElPrem.v, its abstraction
    of a decoding, whose environment begins, as the part's does, with
    the base and the tube as a path.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeSumGlue NbeSemPath NbeSlotCof NbeKanPiLaws.
From Loquat.CartesianTarget Require Export NbeKanSumLaws.

(** * Parts of related computations at a sum *)

(** Related computations at a sum, the right one an injection into the
    part [b], are both injections into it with payloads related at the
    part. *)
Lemma cper_sum_part_r b A B E D u v : cereg E -> cper (TSum A B) E D u v -> cpart b v ->
  cpart b u /\ cper (spart b A B) E D (cout u) (cout v).
Proof.
  intros G P Hv.
  destruct (cper_reg _ _ _ _ _ P) as (Ru & Rv).
  destruct (cper_sum_elim _ _ _ _ _ _ G P) as (S & _).
  pose proof (comp_eq_ren_id_dvar u Ru) as Eu; pose proof (comp_eq_ren_id_dvar v Rv) as Ev.
  assert (Mu : cmono (cren (fun n => n) (comp_shift dvar u))) by apply creg_ren, creg_shift, Ru.
  assert (Mv : cmono (cren (fun n => n) (comp_shift dvar v))) by apply creg_ren, creg_shift, Rv.
  destruct (sum_at_part b _ _ _ _ (S (fun n => n) dvar) Mu Mv (cpart_ext _ _ _ (comp_eq_sym _ _ Ev) Hv))
    as (Hu & H).
  split; [exact (cpart_ext _ _ _ Eu Hu) |].
  assert (GE : ceenv (cenv_ren (fun n => n) (cenv_shift dvar E)) E)
    by exact (ceenv_trans _ _ _ (ceenv_ren_id _) (ceenv_shift_dvar _ G)).
  assert (Gx : cereg (cenv_ren (fun n => n) (cenv_shift dvar E))) by apply cereg_ren, cereg_shift, G.
  assert (H' : cper (spart b A B) (cenv_ren (fun n => n) (cenv_shift dvar E)) (dcomp dvar D)
    (cout (cren (fun n => n) (comp_shift dvar u))) (cout (cren (fun n => n) (comp_shift dvar v))))
    by (destruct b; exact H).
  apply (cper_eenv _ _ _ _ _ _ _ Gx G GE (dcomp_id_l D)) in H'.
  exact (cper_ext _ _ _ _ _ _ _ G (comp_eq_out _ _ Eu) (comp_eq_out _ _ Ev)
    (creg_out _ Ru) (creg_out _ Rv) H').
Qed.

(** Likewise with the left one an injection into the part. *)
Corollary cper_sum_part b A B E D u v : cereg E -> cper (TSum A B) E D u v -> cpart b u ->
  cpart b v /\ cper (spart b A B) E D (cout u) (cout v).
Proof.
  intros G P Hu.
  destruct (cper_sum_part_r b _ _ _ _ _ _ G (cper_sym _ _ _ _ _ G P) Hu) as (Hv & H).
  split; [exact Hv | exact (cper_sym _ _ _ _ _ G H)].
Qed.

(** Equal sums have equal parts. *)
Lemma cteq_sum_part l b A B A' B' E D E' D' : cereg E -> cereg E' ->
  cteq l (TSum A B) E D (TSum A' B') E' D' -> cteq l (spart b A B) E D (spart b A' B') E' D'.
Proof.
  intros G G' (R & Dr).
  destruct (teq_sum_part l (uels l) b _ _ _ _ _ _ _ _ _ Dr) as (RX & DX).
  pose proof (DX (fun n => n) dvar) as D0.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ _ _ G G' _ (dcomp_id_l D) _ (dcomp_id_l D') (ex_intro _ _ D0)).
  - apply cereg_ren, cereg_shift, G.
  - apply cereg_ren, cereg_shift, G'.
  - exact (ceenv_trans _ _ _ (ceenv_ren_id _) (ceenv_shift_dvar _ G)).
  - exact (ceenv_trans _ _ _ (ceenv_ren_id _) (ceenv_shift_dvar _ G')).
Qed.

(** * A part renamed past two payloads and substituted by a stage *)

Lemma seq_part d sigma x : seq (dcomp (dscons x (dcomp sigma dvar)) (dup d)) (dscons x (dcomp sigma d)).
Proof.
  exact (seq_sim_cons x _ _ d (seq_trans _ _ _ (dcomp_assoc _ _ _)
    (dcomp_seq _ _ _ _ (seq_refl _) (dcomp_id_l _)))).
Qed.

(** At a point of the line, the part renamed past the two payloads and
    substituted by [d] relates what the part relates at the point of
    [d]. *)
Lemma part_cper_iff Y u v E d sigma x c c' : creg u -> creg v -> cereg E ->
  cper (part_ty d Y) (cenv_shift sigma (ccons u (ccons v E))) (dscons x (dcomp sigma dvar)) c c' <->
  cper Y (cenv_shift sigma E) (dscons x (dcomp sigma d)) c c'.
Proof.
  intros Ru Rv G; unfold part_ty.
  rewrite (cper_ty_ren _ _ _ _ _ _ (cereg_shift _ _ (cereg_ccons _ _ Ru (cereg_ccons _ _ Rv G)))).
  exact (cper_ty_dsubst_seq _ _ _ _ _ _ _ (cereg_shift _ _ G) (seq_part d sigma x)).
Qed.

(** Likewise, the two parts are equal at a point of the line where the
    parts are equal at the point of [d]. *)
Lemma part_cteq_iff l Y Y' u v E u' v' E' d sigma x : creg u -> creg v -> cereg E ->
  creg u' -> creg v' -> cereg E' ->
  cteq l (part_ty d Y) (cenv_shift sigma (ccons u (ccons v E))) (dscons x (dcomp sigma dvar))
    (part_ty d Y') (cenv_shift sigma (ccons u' (ccons v' E'))) (dscons x (dcomp sigma dvar)) <->
  cteq l Y (cenv_shift sigma E) (dscons x (dcomp sigma d)) Y' (cenv_shift sigma E') (dscons x (dcomp sigma d)).
Proof.
  intros Ru Rv G Ru' Rv' G'; unfold part_ty.
  rewrite (cteq_ty_ren _ _ _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_ccons _ _ Ru (cereg_ccons _ _ Rv G)))
    (cereg_shift _ _ (cereg_ccons _ _ Ru' (cereg_ccons _ _ Rv' G')))).
  exact (cteq_ty_dsubst_seq _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') (seq_part d sigma x)).
Qed.

(** * The environment of the composition at a part *)

(** The payloads of the base and of the tube as a path, before the
    environment, at a stage [d]. *)
Definition part_env (b t : tm) (E0 : cenv) (d : stage) : cenv :=
  ccons (cout (ceval b E0 d)) (ccons (cvtube (cout (ceval t (cenv_shift dshift E0) (dup d)))) E0).

Lemma creg_part_b b E0 d : cereg E0 -> creg (cout (ceval b E0 d)).
Proof. intros G; apply creg_out, creg_eval, G. Qed.

Lemma creg_part_t t E0 d : cereg E0 -> creg (cvtube (cout (ceval t (cenv_shift dshift E0) (dup d)))).
Proof. intros G; apply creg_cvtube, creg_out, creg_eval, cereg_shift, G. Qed.

Lemma cereg_part_env b t E0 d : cereg E0 -> cereg (part_env b t E0 d).
Proof. intros G; exact (cereg_ccons _ _ (creg_part_b b E0 d G) (cereg_ccons _ _ (creg_part_t t E0 d G) G)). Qed.

(** The tube at the part, the path of the tube's payloads along the
    line, reads at a point as the tube's payload there. *)
Lemma part_tube_cof b t E0 d sigma x : cereg E0 ->
  ccof (cout (ctube t E0 d sigma x)) (ctube (papp (var 1) (dvar 0)) (part_env b t E0 d) dvar sigma x).
Proof.
  intros G; assert (GS : cereg (cenv_shift sigma (part_env b t E0 d))) by apply cereg_shift, cereg_part_env, G.
  apply ccof_sym; unfold ctube.
  apply (ccof_trans _ _ _ (ccof_eval_papp _ _ _ _ GS)); cbn [dsubst dscons].
  apply (ccof_trans _ (cpapp (comp_shift sigma (cvtube (cout (ceval t (cenv_shift dshift E0) (dup d))))) x)).
  { apply ccof_papp; [apply creg_eval, GS | apply creg_shift, creg_part_t, G | apply (ccof_var 1 _ _ GS)]. }
  apply (ccof_trans _ _ _ (ccof_papp_vtube _ _ _ (creg_out _ (creg_eval _ _ _ (cereg_shift _ _ G))))).
  apply ccof_comp_eq.
  apply (comp_eq_trans _ (cout (comp_shift (dscons x sigma) (ceval t (cenv_shift dshift E0) (dup d)))));
    [intros m s; apply req_refl |].
  apply comp_eq_out.
  apply (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ (cereg_shift _ _ G))), comp_eq_eval.
  - exact (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) (ceenv_shift_seq _ _ _ G (dshift_seq x sigma))).
  - exact (seq_sim_cons _ _ _ _ (seq_refl _)).
Qed.

(** The base at the part reads, at a stage, the payload of the base
    there. *)
Lemma part_base_cof b t E0 d sigma : cereg E0 ->
  ccof (comp_shift sigma (ceval (var 0) (part_env b t E0 d) dvar)) (comp_shift sigma (cout (ceval b E0 d))).
Proof.
  intros G; pose proof (cereg_part_env b t E0 d G) as GE.
  apply (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_shift_eval _ _ _ _ GE))).
  exact (ccof_var 0 _ _ (cereg_shift _ _ GE)).
Qed.
