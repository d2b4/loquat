(** Glue types under shifting by a stage, toward NbePerShift.v: a
    cofibration that holds at a stage holds at every later one, so the
    head of a type at a later stage is the head of its head; [unglue]
    commutes with shifting up to [comp_eq]; and the clauses of two Glue
    closures off their cofibrations hold at the closures shifted by a
    stage off them too.

    Source: Written here, following C2's NbePerShiftGlue.v
    (CartesianGlue), unchanged, and through it C1c's NbePerShift.v
    (CartesianPiSigma), whose shifting of [cteq]'s Kripke conjuncts to
    the composite stage this does for the clauses of Glue types of
    NbePer.v; the stability of cofibrations is CartesianInterval's
    Stability.v's [entails_subst] read through Decision.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbePerExt, CartesianCircle.EvalStage,
    CartesianInterval.Decision, CartesianInterval.Stability,
    CartesianInterval.InstanceLaws, CartesianInterval.StageDecisions,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stability InstanceLaws StageDecisions.
From Loquat.CartesianCircle Require Import EvalStage.
From Loquat.CartesianCircle Require Export NbePerExt.

Import ListNotations.

(** * Cofibrations and heads at later stages *)

Lemma ty_head_dcomp A tau delta : ty_head A (dcomp tau delta) = ty_head (ty_head A delta) (dcomp tau delta).
Proof.
  induction A; try reflexivity; cbn [ty_head].
  destruct (decide [] (csubst delta c)) eqn:E; [rewrite (decide_dcomp _ _ _ E); exact IHA1 |].
  reflexivity.
Qed.

(** * [unglue] under shifting *)

Lemma comp_eq_eval_shift t rho delta tau :
  cereg rho ->
  comp_eq (comp_shift tau (ceval t rho delta)) (ceval t (cenv_shift tau rho) (dcomp tau delta)).
Proof.
  intros H m s; apply rrel_req, (eval_nat m t (cat rho m) delta tau (fun k => proj2 (H k) m)), seq_refl.
Qed.

Lemma vunglue_at_nat n a rho rho' delta tau wf g : vrel wf wf -> vrel g g ->
  vrel (vshift tau (vunglue_at n a rho delta wf g))
    (vunglue_at n a rho' (dcomp tau delta) (vshift tau wf) (vshift tau g)).
Proof.
  intros W G; destruct n as [| n]; [intros ? ? _; reflexivity |].
  intros sigma sigma' Hs; unfold vshift; simpl.
  rewrite (csubst_seq _ (dcomp sigma' (dcomp tau delta)) a); [| apply dcomp_assoc_seq, Hs].
  destruct (decide _ _).
  - apply (proj1 (proj2 (proj2 (eval_vrel n)))); [apply rrel_fst, W, dcomp_seq; [exact Hs | apply seq_refl] |].
    apply vrel_shift_nat; [exact G | | exact Hs].
    intros s s' Hs'; apply G, dcomp_seq; [exact Hs' | apply seq_refl].
  - apply rrel_unglue, G, dcomp_seq; [exact Hs | apply seq_refl].
Qed.

Lemma comp_eq_unglue_shift a rho delta f c tau : cereg rho -> creg c ->
  comp_eq (comp_shift tau (cunglue a rho delta (ceval f rho delta) c))
    (cunglue a (cenv_shift tau rho) (dcomp tau delta) (ceval f (cenv_shift tau rho) (dcomp tau delta))
       (comp_shift tau c)).
Proof.
  intros G Rc; eapply comp_eq_trans.
  2: apply comp_eq_unglue; [apply seq_refl | apply comp_eq_eval_shift, G | apply comp_eq_refl].
  intros m s; unfold comp_shift, cunglue.
  apply rrel_req, (vunglue_at_nat m a (cat rho m) (cat (cenv_shift tau rho) m));
    [apply (creg_eval f rho delta G) | apply Rc | apply seq_refl].
Qed.

(** [unglue] along an equivalence evaluated in equal closures. *)
Lemma comp_eq_unglue_eval a f rho rho' delta delta' c : ceenv rho rho' -> seq delta delta' ->
  comp_eq (cunglue a rho delta (ceval f rho delta) c) (cunglue a rho' delta' (ceval f rho' delta') c).
Proof.
  intros E S; apply comp_eq_unglue; [exact S | apply comp_eq_eval; assumption | apply comp_eq_refl].
Qed.

(** * Glue closures off their cofibrations *)

(** Regularity of environments built from regular ones. *)
Ltac cregs := repeat first
  [ assumption | apply cereg_ren | apply cereg_shift | apply cereg_ccons | apply cereg_cne ].

(** Moving a closure shifted by [σ] after [τ] to the composite, and
    back, given the composites [C] and [C'] of its environments. *)
Local Ltac comp_ok C C' := first
  [ apply ceenv_shift, ceenv_sym, C | apply ceenv_shift, ceenv_sym, C'
  | apply ceenv_sym, C | apply ceenv_sym, C' | apply C | apply C'
  | apply ceenv_shift, C | apply ceenv_shift, C'
  | apply dcomp_assoc | apply seq_sym, dcomp_assoc
  | apply dcomp_seq; [apply seq_refl | apply dcomp_assoc]
  | apply dcomp_seq; [apply seq_refl | apply seq_sym, dcomp_assoc] ].

(** The side conditions of [cper_ext] along such a move. *)
Local Ltac ext_ok C C' := first
  [ solve [cregs] | comp_ok C C' | apply comp_eq_refl
  | apply comp_eq_unglue_eval; comp_ok C C'
  | apply comp_eq_app; [apply comp_eq_fst, comp_eq_eval; comp_ok C C' | apply comp_eq_refl]
  | solve [auto 7 using creg_unglue, creg_eval, creg_app, creg_fst, creg_shift, cereg_shift] ].

(** Two Glue closures off their cofibrations, shifted by [τ] to a stage
    off them, are equal: each clause at the shifted closures is a clause
    at the composite stage, or the clause at [τ] itself. *)
Lemma cteq_shift_glue a T f B rho delta a2 T2 f2 B2 rho' delta' tau :
  cereg rho -> cereg rho' -> decide [] (csubst delta a) = false ->
  decide [] (csubst delta' a2) = false -> decide [] (csubst (dcomp tau delta) a) = false ->
  cteq (TGlue a T f B) rho delta (TGlue a2 T2 f2 B2) rho' delta' ->
  cteq (TGlue a T f B) (cenv_shift tau rho) (dcomp tau delta) (TGlue a2 T2 f2 B2)
    (cenv_shift tau rho') (dcomp tau delta').
Proof.
  intros Gr Gr' D D2 Dt H; cbn [cteq ty_head] in H |- *; rewrite D2, D in H.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
  assert (Dt2 : decide [] (csubst (dcomp tau delta') a2) = false) by (rewrite <- H1; exact Dt).
  rewrite Dt2, Dt.
  pose proof (fun sigma => ceenv_shift_comp sigma tau rho Gr) as C.
  pose proof (fun sigma => ceenv_shift_comp sigma tau rho' Gr') as C'.
  assert (DA : forall s sigma, decide [] (csubst (dcomp s (dcomp sigma (dcomp tau delta))) a)
                               = decide [] (csubst (dcomp s (dcomp (dcomp sigma tau) delta)) a))
    by (intros s sigma; f_equal; apply csubst_seq, dcomp_seq;
        [apply seq_refl | apply seq_sym, dcomp_assoc]).
  pose proof (fun sigma => decide_assoc a sigma tau delta) as DB.
  split; [intros sigma; rewrite !decide_assoc; apply H1 |].
  split; [exact (H3 tau) |].
  split; [intros sigma;
    refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H3 (dcomp sigma tau))); cregs;
    comp_ok C C' |].
  split; [exact (H5 tau) |].
  split; [intros sigma s Hs; rewrite DA in Hs;
    refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H5 (dcomp sigma tau) s Hs)); cregs;
    comp_ok C C' |].
  split.
  { intros sigma Hs x x' Hx; rewrite DB in Hs; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
    assert (Hx0 : cper T (cenv_shift (dcomp sigma tau) rho) (dcomp (dcomp sigma tau) delta) x x')
      by (refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx); ext_ok C C').
    refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H6 _ Hs x x' Hx0)); ext_ok C C'. }
  split; [intros c c'; exact (H9 tau c c' Dt) |].
  split; [intros c c'; exact (H10 tau c c' Dt) |].
  (* The interchanges at later stages, with their premises moved back,
     and the readbacks of the equivalences at the composite stages. *)
  (split; [| split]); [| | intros xi sigma Hs; rewrite DB in Hs;
    destruct (H11 xi (dcomp sigma tau) Hs) as (t & Q1 & Q2); exists t;
    split; (refine (crbe_ext _ _ _ _ _ _ _ _ _ _ _ (_ : crbe _ _ _ _ _)); [| | | eassumption]);
    try (apply ceenv_ren, ceenv_sym; first [apply C | apply C']);
    try (apply comp_eq_eval; [apply ceenv_ren, ceenv_sym; first [apply C | apply C'] |]);
    first [apply dcomp_assoc | apply seq_sym, dcomp_assoc]];
  intros sigma c c' Hs Rc Rc' Hu Ht; rewrite DB in Hs;
    [refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H9 _ c c' Hs Rc Rc' _ _))
    |refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H10 _ c c' Hs Rc Rc' _ _))];
    try (refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hu));
    try (intros s Hs'; rewrite <- DA in Hs';
         refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Ht s Hs')));
    ext_ok C C'.
Qed.
