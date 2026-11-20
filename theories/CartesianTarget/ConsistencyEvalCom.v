(** Steps of the invariant of C5's evaluator below a bound, for C5's
    consistency (part (c3b) of docs/plans/c5-cons.md): from the
    statements of ConsistencyEvalStmt.v at a fuel [n] ([nb_at n]), those
    at [n + 1] of the compositions at a code, at a sum and at an
    identity type. A composition that computes evaluates a composition
    of the payloads, at a type one higher under its direction, under
    the base and the tube read as a path; a stuck one is a neutral
    composition whose type, tube and base are read back at [n], the
    tube at each clause's unifier one higher (ConsistencyStuck.v's
    [rsys_nb]).

    Source: Written here, following C5's EvalStageExt.v, whose cases of
    these functions it takes.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Import SyntaxLaws Evaluation ConsistencyBound
  ConsistencyClauses ConsistencyReadings ConsistencyStuck ConsistencyEvalSyntax ConsistencyEvalStmt
  ConsistencyEvalSmall ConsistencyEvalElim.

(** * Stuck compositions *)

(** A readback at a clause's unifier of a stuck composition's tube is
    below [k] one higher. *)
Lemma tube_read_nb n k A rho d a T :
  nb_readback n -> ty_nb (S k) (ty_dsubst (dup d) A) -> enb k rho -> cof_nb k a -> vnb (S k) T ->
  forall C t, In C (nf (cshift (ccanon a))) -> clause_ok C = true ->
  readback n A (venv (face_mgu C) (venv dshift rho)) (dcomp (face_mgu C) (dup d))
    (vshift (face_mgu C) T) = Some t -> tm_nb (S k) t.
Proof.
  intros Hrb hA hr ha hT C t hC _ e.
  pose proof (face_mgu_nb (S k) C (stuck_clauses_nb k a ha C hC)) as hs.
  refine (Hrb _ _ _ _ _ _ (ty_nb_dcomp _ _ _ _ _ hA hs) _ (vnb_shift _ _ _ _ hT hs) e).
  apply (enb_venv (S k)); [| exact hs]; apply (enb_venv k); [exact hr | apply stage_nb_dshift].
Qed.

(** Case on each readback and system in the goal. *)
Ltac nb_reads_sys :=
  repeat match goal with
  | |- context [readback_ty ?n ?C ?r ?d] =>
      let E := fresh "E" in destruct (readback_ty n C r d) eqn:E; [| exact I]
  | |- context [rsys ?Cs ?f] =>
      let E := fresh "Es" in destruct (rsys Cs f) eqn:E; [| exact I]
  | |- context [readback ?n ?C ?r ?d ?v] =>
      let E := fresh "E" in destruct (readback n C r d v) eqn:E; [| exact I]
  end.

(** The tube and base of a stuck composition at [X] below [k]. *)
Ltac nb_com_rest n k X rho d r a T w hX hr hrd ha hT hw :=
  match goal with
  | Es : rsys _ _ = Some ?x |- tm_nb _ ?x =>
      exact (rsys_nb (S k) _ _ _ (stuck_clauses_nb k a ha)
               (tube_read_nb n k X rho d a T ltac:(assumption) hX hr ha hT) Es)
  | E : readback n X rho (dscons r d) w = Some ?x |- tm_nb _ ?x =>
      refine (_ (ty_nb_inst k X d r hX hrd)); intros hX';
      match goal with Hrb : nb_readback n |- _ => exact (Hrb _ _ _ _ _ _ hX' hr hw E) end
  end.

(** The types of compositions below a bound when their parts are. *)
Lemma ty_nb_sum_ty k A B : ty_nb k A -> ty_nb k B -> ty_nb k (TSum A B).
Proof. unfold ty_nb, gnb; simpl; intros -> ->; reflexivity. Qed.

Lemma ty_nb_id_ty k A t0 t1 :
  ty_nb k A -> tm_nb k t0 -> tm_nb k t1 -> ty_nb k (TId A t0 t1).
Proof. unfold ty_nb, tm_nb, gnb; simpl; intros -> -> ->; reflexivity. Qed.

Lemma ty_nb_path_ty k A t0 t1 :
  ty_nb (S k) A -> tm_nb k t0 -> tm_nb k t1 -> ty_nb k (TPath A t0 t1).
Proof.
  intros hA h0 h1; pose proof (ty_nb_under k A hA) as h.
  unfold ty_nb, tm_nb, gnb in *; simpl; rewrite h, h0, h1; reflexivity.
Qed.

(** * The steps *)

Theorem nb_com_el_step n : nb_at n -> nb_com_el (S n).
Proof.
  intros H; nb_destruct H; intros ca c rho d r r' a T w k hca hc hr hrd hrd' ha hT hw; simpl.
  destruct ca as [e | | | | | | | A rho' delta' | | | |]; try exact I; try reflexivity.
  - simpl in hca.
    assert (hC : ty_nb (S k) (ty_dsubst (dup d) (TEl c))).
    { unfold ty_nb, tm_nb, gnb in *; simpl; rewrite hc; reflexivity. }
    destruct (rsys _ _) as [Ts |] eqn:Es; [| exact I].
    destruct (readback n (TEl c) rho (dscons r d) w) as [b |] eqn:Eb; [| exact I].
    apply Hre; [apply ty_nb_inst; assumption | exact hr |].
    apply tm_nb_com; try assumption.
    + unfold ty_nb, tm_nb, gnb in *; simpl; pose proof (tm_nb_unlift e (S k) hca) as h.
      unfold tm_nb, gnb in h; rewrite h; reflexivity.
    + apply cof_nb_ccanon, ha.
    + refine (rsys_nb (S k) _ _ Ts (stuck_clauses_nb k a ha) _ Es).
      exact (tube_read_nb n k (TEl c) rho d a T Hrb hC hr ha hT).
    + exact (Hrb _ _ _ _ _ _ (ty_nb_inst k _ d r hC hrd) hr hw Eb).
  - destruct hca as (hA & hr'); change (enb (S k) rho') in hr'.
    apply vnb_at, Hev.
    + apply enb_econs; [exact hw |]; apply enb_econs; [apply vnb_tube, hT |].
      intros j; apply vnb_tube, Hev; [exact hr' |].
      rewrite tm_dsubst_id; apply ty_parts_nth_nb, hA.
    + rewrite tm_dsubst_id; apply tm_nb_com; try assumption; try reflexivity.
      apply ty_nb_abs; [simpl; lia | exact hA].
Qed.

Theorem nb_com_sum_step n : nb_at n -> nb_com_sum (S n).
Proof.
  intros H; nb_destruct H; intros A B rho d r r' a T w k hS hr hrd hrd' ha hT hw; simpl.
  pose proof hS as hS'; nb_parts hS'.
  change (ty_nb (S k) (ty_dsubst (dup d) B)) in H; change (ty_nb (S k) (ty_dsubst (dup d) A)) in H0.
  assert (hr1 : enb (S k) (venv dshift rho))
    by (apply (enb_venv k); [exact hr | apply stage_nb_dshift]).
  pose proof (vnb_at k w hw) as hw0.
  destruct (w dvar); try exact I.
  all: try (destruct (clauses_forall _ _ _); [simpl; apply vnb_at, Hev;
    [apply enb_econs;
       [apply vnb_out, hw | apply enb_econs; [apply vnb_tube, vnb_out, hT | exact hr]]
    | rewrite tm_dsubst_id; apply tm_nb_com; try assumption; try reflexivity;
      apply ty_nb_part_ty; assumption] |]).
  all: nb_reads_sys.
  all: cbn [rnb]; split; [apply ty_nb_inst; assumption | split; [exact hr |]].
  all: apply tm_nb_com; try assumption; [| apply cof_nb_ccanon, ha | | ].
  all: try (match goal with |- ty_nb _ (TSum ?x ?y) =>
    match goal with E : readback_ty _ _ _ _ = Some x, E' : readback_ty _ _ _ _ = Some y |- _ =>
      apply ty_nb_sum_ty; [exact (Hrt _ _ _ _ _ H0 hr1 E) | exact (Hrt _ _ _ _ _ H hr1 E')]
    end end).
  all: nb_com_rest n k (TSum A B) rho d r a T w hS hr hrd ha hT hw.
Qed.

Theorem nb_com_id_step n : nb_at n -> nb_com_id (S n).
Proof.
  intros H; nb_destruct H; intros A a0 a1 rho d r r' a T w k hI hr hrd hrd' ha hT hw; simpl.
  pose proof hI as hI'; nb_parts hI'.
  change (tm_nb (S k) (tm_dsubst (dup d) a1)) in H.
  change (tm_nb (S k) (tm_dsubst (dup d) a0)) in H0.
  change (ty_nb (S k) (ty_dsubst (dup d) A)) in H1.
  assert (hr1 : enb (S k) (venv dshift rho))
    by (apply (enb_venv k); [exact hr | apply stage_nb_dshift]).
  pose proof (vnb_at k w hw) as hw0.
  destruct (w dvar) as [| | | | | | | | | | cb x |]; try exact I.
  all: try (destruct (clauses_forall _ _ _); [cbn [rnb]; split;
    [apply cof_nb_vidcof; try assumption; [exact (stuck_clauses_nb k a ha) | exact (proj1 hw0)]
    | apply vnb_at, Hev;
      [apply enb_econs;
         [apply vnb_idpath, hw | apply enb_econs; [apply vnb_tube, vnb_idpath, hT | exact hr]]
      | rewrite tm_dsubst_id; apply tm_nb_com; try assumption; try reflexivity;
        apply ty_nb_path_ty; [| apply tm_nb_part_tm; assumption ..];
        exact (ty_nb_subst (S k) (S (S k)) _ dshift (ty_nb_part_ty k d A H1)
                 (stage_nb_dshift (S k)))]]
    |]).
  all: nb_reads_sys.
  all: cbn [rnb]; split; [apply ty_nb_inst; assumption | split; [exact hr |]].
  all: apply tm_nb_com; try assumption; [| apply cof_nb_ccanon, ha | | ].
  all: try (match goal with |- ty_nb _ (TId ?x ?y ?z) =>
    match goal with E : readback_ty _ _ _ _ = Some x, E0 : readback _ _ _ _ _ = Some y,
                    E1 : readback _ _ _ _ _ = Some z |- _ =>
      apply ty_nb_id_ty; [exact (Hrt _ _ _ _ _ H1 hr1 E)
                         | exact (Hrb _ _ _ _ _ _ H1 hr1 (Hev _ _ _ _ hr1 H0) E0)
                         | exact (Hrb _ _ _ _ _ _ H1 hr1 (Hev _ _ _ _ hr1 H) E1)]
    end end).
  all: nb_com_rest n k (TId A a0 a1) rho d r a T w hI hr hrd ha hT hw.
Qed.
