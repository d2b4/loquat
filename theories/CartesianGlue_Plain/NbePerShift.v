(** The relations of C2-Plain's completeness model (NbePer.v) are
    Kripke under stages: shifting a closure and its computations by a
    stage [τ] keeps [cper] and [cteq].

    Source: Written here, following C2's NbePerShift.v and
    NbePerShiftGlue.v (CartesianGlue) for the fragment. C2-Plain's
    [unglue] evaluates the function of its equivalence in its
    environment, so its shift is evaluation's naturality
    (EvalStage.v). The clauses that relate the open terms of two
    equivalences move to the shifted closures as C2's clause of their
    functions does, at the composite stage.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbePerExt, CartesianGlue_Plain.EvalStage,
    CartesianInterval.Decision, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianGlue_Plain Require Import EvalStage.
From Loquat.CartesianGlue_Plain Require Export NbePerExt.
Import ListNotations.

(** * Cofibrations and heads at later stages *)

Lemma decide_dcomp a tau delta :
  decide [] (csubst delta a) = true -> decide [] (csubst (dcomp tau delta) a) = true.
Proof.
  intros H; apply decide_complete.
  change (csubst (dcomp tau delta) a) with (csubst (fun n => dsubst tau (delta n)) a).
  rewrite <- csubst_comp; exact (entails_subst [] _ (decide_sound _ _ H) tau).
Qed.

Lemma decide_assoc a sigma tau delta :
  decide [] (csubst (dcomp sigma (dcomp tau delta)) a)
  = decide [] (csubst (dcomp (dcomp sigma tau) delta) a).
Proof. f_equal; apply csubst_seq, seq_sym, dcomp_assoc. Qed.

Lemma ty_head_dcomp A tau delta :
  ty_head A (dcomp tau delta) = ty_head (ty_head A delta) (dcomp tau delta).
Proof.
  induction A; try reflexivity; cbn [ty_head].
  destruct (decide [] (csubst delta c)) eqn:E; [rewrite (decide_dcomp _ _ _ E); exact IHA1 |].
  reflexivity.
Qed.

(** * Evaluation and [unglue] under shifting *)

Lemma comp_eq_eval_shift t rho delta tau :
  cereg rho ->
  comp_eq (comp_shift tau (ceval t rho delta)) (ceval t (cenv_shift tau rho) (dcomp tau delta)).
Proof.
  intros H m s; apply rrel_req, (eval_nat m t (cat rho m) delta tau (fun k => proj2 (H k) m)), seq_refl.
Qed.

Lemma vunglue_at_nat n a e rho delta tau g : erel rho rho -> vrel g g ->
  vrel (vshift tau (vunglue_at n a e rho delta g))
    (vunglue_at n a e (venv tau rho) (dcomp tau delta) (vshift tau g)).
Proof.
  intros Hr G; destruct n as [| n]; [intros ? ? _; reflexivity |].
  intros sigma sigma' Hs; unfold vshift; simpl.
  assert (Hd : seq (dcomp (dcomp sigma tau) delta) (dcomp sigma' (dcomp tau delta)))
    by (apply seq_sym, seq_dcomp_assoc; [apply seq_sym, Hs | apply seq_refl]).
  rewrite (csubst_seq _ _ a Hd); destruct (decide _ _).
  - destruct e as [| | | | | | t1 t2 | | | | | | | | |]; try reflexivity.
    destruct t1; try reflexivity.
    apply (proj1 (eval_vrel n)); [| exact Hd | apply seq_refl].
    apply erel_econs; [| apply erel_venv_comp; assumption].
    intros s s' Hs'; apply G, seq_dcomp_assoc; [exact Hs' | exact Hs].
  - apply rrel_unglue, G, dcomp_seq; [exact Hs | apply seq_refl].
Qed.

Lemma comp_eq_unglue_shift a e rho delta c tau : cereg rho -> creg c ->
  comp_eq (comp_shift tau (cunglue a e rho delta c))
    (cunglue a e (cenv_shift tau rho) (dcomp tau delta) (comp_shift tau c)).
Proof.
  intros G Rc m s; unfold comp_shift, cunglue.
  apply rrel_req, (vunglue_at_nat m a e (cat rho m) delta tau);
    [intros k; apply G | apply Rc | apply seq_refl].
Qed.

(** * Shifting by a stage *)

Lemma cnf_seq c sigma sigma' t : creg c -> seq sigma sigma' -> cnf c sigma t -> cnf c sigma' t.
Proof.
  intros (_ & Hc) Hs (m & Hm); exists m; intros m' Hl.
  rewrite <- (Hm m' Hl); symmetry; apply rnfo_rrel, Hc, Hs.
Qed.

Lemma cbool_shift tau c : creg c -> cbool c -> cbool (comp_shift tau c).
Proof.
  intros R (B & S); split; [intros m sigma; apply B |].
  intros sigma s t Ht H.
  exact (cnf_seq _ _ _ _ R (seq_sym _ _ (dcomp_assoc s sigma tau)) (S _ s _ Ht H)).
Qed.

Theorem cper_shift A : forall rho delta c c' tau, cereg rho -> cper A rho delta c c' ->
  cper A (cenv_shift tau rho) (dcomp tau delta) (comp_shift tau c) (comp_shift tau c').
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT e B IHB];
    intros rho delta c c' tau Gr (Rc & Rc' & H);
    (split; [apply creg_shift, Rc | split; [apply creg_shift, Rc' |]]); try contradiction.
  - destruct H as (S & S' & H).
    split; [apply cbool_shift; assumption | split; [apply cbool_shift; assumption |]].
    intros sigma; exact (H (dcomp sigma tau)).
  - cbn [cper] in H |- *.
    destruct (decide [] (csubst delta a)) eqn:Ed;
      [rewrite (decide_dcomp _ _ _ Ed); exact (IHT _ _ _ _ tau Gr H) |].
    destruct H as (H1 & H2).
    destruct (decide [] (csubst (dcomp tau delta) a)) eqn:Et; [exact (H2 tau Et) |]; split.
    + refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ Gr) (ceenv_refl _)
        (seq_refl _) (comp_eq_unglue_shift _ _ _ _ _ _ Gr Rc)
        (comp_eq_unglue_shift _ _ _ _ _ _ Gr Rc') _ _ (IHB _ _ _ _ tau Gr H1)); cregs.
    + intros sigma Hs; rewrite decide_assoc in Hs.
      exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ (cereg_shift _ _ Gr))
        (ceenv_sym _ _ (ceenv_shift_comp sigma tau rho Gr)) (dcomp_assoc sigma tau delta)
        (comp_eq_sym _ _ (comp_eq_shift_comp sigma tau c Rc))
        (comp_eq_sym _ _ (comp_eq_shift_comp sigma tau c' Rc'))
        (creg_shift _ _ (creg_shift _ _ Rc)) (creg_shift _ _ (creg_shift _ _ Rc'))
        (H2 (dcomp sigma tau) Hs)).
Qed.

(** * Equality of closures under shifting *)

(** The side conditions of moving a closure shifted by [σ] after [τ]
    to the composite, and back. *)
Local Ltac side := first
  [ solve [cregs] | apply comp_eq_refl | apply dcomp_assoc | apply seq_sym, dcomp_assoc
  | apply dcomp_seq; [apply seq_refl | first [apply dcomp_assoc | apply seq_sym, dcomp_assoc]]
  | apply ceenv_shift_comp; assumption | apply ceenv_sym, ceenv_shift_comp; assumption
  | apply ceenv_ren; side | apply ceenv_shift; side
  | apply comp_eq_apply; side ].

(** Two Glue closures off their cofibrations, shifted by [τ] to a stage
    off them, are equal: each clause at the shifted closures is a clause
    at the composite stage, or the clause at [τ] itself. *)
Lemma gteq_shift_off a T e B rho delta a2 T2 e2 B2 rho' delta' tau :
  cereg rho -> cereg rho' -> decide [] (csubst (dcomp tau delta) a) = false ->
  gteq a T e B rho delta a2 T2 e2 B2 rho' delta' ->
  gteq a T e B (cenv_shift tau rho) (dcomp tau delta) a2 T2 e2 B2
    (cenv_shift tau rho') (dcomp tau delta').
Proof.
  intros Gr Gr' Dt (Q & D & B0 & Bs & Ts & Tss & BTx & F & Gi & I & Is).
  assert (DA : forall s sigma, decide [] (csubst (dcomp s (dcomp sigma (dcomp tau delta))) a)
                               = decide [] (csubst (dcomp s (dcomp (dcomp sigma tau) delta)) a))
    by (intros s sigma; f_equal; apply csubst_seq, dcomp_seq;
        [apply seq_refl | apply seq_sym, dcomp_assoc]).
  pose proof (fun sigma => decide_assoc a sigma tau delta) as DB.
  split; [exact Q |].
  split; [intros sigma; rewrite !decide_assoc; apply D |].
  split; [exact (Bs tau) |].
  split; [intros sigma;
    refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Bs (dcomp sigma tau))); side |].
  split; [exact (Tss tau) |].
  split; [intros sigma s Hs; rewrite DA in Hs;
    refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Tss (dcomp sigma tau) s Hs)); side |].
  split; [intros xi sigma Hs; rewrite DB in Hs; destruct (BTx xi (dcomp sigma tau) Hs) as (Bx & Tx);
    unfold cenv_at in *; split;
    [refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bx)
    | refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tx)]; side |].
  split; [| split; [| split]].
  - intros xi sigma Hs x x' Hx; rewrite DB in Hs; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
    unfold cenv_at in *.
    assert (Hx0 : cper T (cenv_ren xi (cenv_shift (dcomp sigma tau) rho))
                    (dcomp (dcomp sigma tau) delta) x x')
      by (refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx); side).
    refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (F _ _ Hs x x' Hx0)); side.
  - intros xi sigma Hs y y' Hy; rewrite DB in Hs; destruct (cper_reg _ _ _ _ _ Hy) as (Ry & Ry').
    unfold cenv_at in *.
    assert (Hy0 : cper B (cenv_ren xi (cenv_shift (dcomp sigma tau) rho))
                    (dcomp (dcomp sigma tau) delta) y y')
      by (refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hy); side).
    refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Gi _ _ Hs y y' Hy0)); side.
  - exact (Is tau Dt).
  - intros sigma Hs; rewrite DB in Hs.
    refine (ich_glue_ext a T e B (cper_ext T) (cper_ext B)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Is _ Hs)); side.
Qed.

Theorem cteq_shift A : forall rho delta A' rho' delta' tau,
  cereg rho -> cereg rho' -> cteq A rho delta A' rho' delta' ->
  cteq A (cenv_shift tau rho) (dcomp tau delta) A' (cenv_shift tau rho') (dcomp tau delta').
Proof.
  induction A as [| A _ B _ | A _ B _ | A _ a0 a1 | a T IHT e B _];
    intros rho delta A' rho' delta' tau Gr Gr' H.
  (* The right closure is read at its head, which at the later stage is
     the head of its head. *)
  all: apply cteq_head_r in H; apply cteq_head_r; rewrite ty_head_dcomp;
    apply (cteq_head_r _ _ _ (ty_head A' delta'));
    pose proof (ty_head_idem A' delta') as Ih; revert H Ih;
    generalize (ty_head A' delta') as A1; clear A'; intros A' H Ih.
  5: { (* On its cofibration a Glue closure is its [T]; off it, the
          shifted closure is on it, by [T], or off it. *)
    destruct (decide [] (csubst delta a)) eqn:D.
    - assert (HT : cteq T rho delta A' rho' delta')
        by (cbn [cteq] in H; rewrite D in H; destruct (ty_head A' delta'); exact H).
      cbn [cteq]; rewrite (decide_dcomp _ _ _ D);
        destruct (ty_head A' (dcomp tau delta')); exact (IHT _ _ _ _ _ tau Gr Gr' HT).
    - destruct A' as [| | | | a2 T2 e2 B2];
        try (cbn [cteq ty_head] in H; rewrite D in H; contradiction H).
      pose proof (ty_head_off _ _ _ _ _ _ Ih) as D2.
      apply cteq_glue_off in H; [| exact D | exact D2].
      destruct (decide [] (csubst (dcomp tau delta) a)) eqn:Dt.
      + destruct H as (_ & H1 & _ & _ & Ts & _).
        assert (D2t : decide [] (csubst (dcomp tau delta') a2) = true)
          by (rewrite <- H1; exact Dt).
        cbn [cteq ty_head]; rewrite D2t, Dt.
        destruct (ty_head T2 (dcomp tau delta')); apply cteq_head_r; cbn [ty_head]; rewrite D2t;
          apply (cteq_head_r _ _ _ T2); exact (Ts tau Dt).
      + apply cteq_glue_off; [exact Dt | rewrite <- (proj1 (proj2 H)); exact Dt |].
        exact (gteq_shift_off _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr' Dt H). }
  all: destruct A' as [| | | | a' T' e' B'];
    cbn [cteq] in H |- *; rewrite ?Ih in H; cbn [ty_head] in H |- *; try contradiction;
    exact I.
Qed.
