(** C3's relations [cper] and [cteq] (NbePer.v) are closed under
    shifting by a stage, at regular environments: shifting commutes
    with evaluation up to the pointwise equality [req] (EvalStage.v),
    a neutral reading of the shifted computation is one of the
    computation at the composite stage, and the conjuncts of [cteq]
    that are Kripke in stages give those of the shifted closures. A
    Glue type on its cofibration is its [T], which stays so at later
    stages; off it, the cases are in NbePerShiftGlue.v. Equality of
    closures, read at the head of the right closure, is proved by
    induction on the left type, for a Glue closure on its cofibration.

    Source: Written here, following C2's NbePerShift.v (CartesianGlue),
    with the case of the circle by NbeS1Order.v's [cs1_shift_comp], and
    through it C1c's NbePerShift.v (CartesianPiSigma), with the cases of
    Glue types. C1c's file follows
    Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.4 (p. 46), whose PERs are on values that are syntax, so
    need no such law; here values are functions of stages, which
    compose only up to pointwise equality, so the law goes through the
    extensionality of NbePerExt.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbePerShiftGlue,
    CartesianCircle.NbeS1Order, CartesianInterval.Decision,
    CartesianInterval.InstanceLaws, CartesianInterval.StageDecisions,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianCircle Require Export NbePerShiftGlue NbeS1Order.

Import ListNotations.

(** * Shifting by a stage *)

Theorem cper_shift A : forall rho delta c c' tau, cereg rho -> cper A rho delta c c' ->
  cper A (cenv_shift tau rho) (dcomp tau delta) (comp_shift tau c) (comp_shift tau c').
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB |];
    intros rho delta c c' tau Gr (Rc & Rc' & H);
    (split; [apply creg_shift, Rc | split; [apply creg_shift, Rc' |]]).
  - destruct H as (S & S' & H).
    split; [apply cbool_shift; assumption | split; [apply cbool_shift; assumption |]].
    intros sigma; exact (H (dcomp sigma tau)).
  - (* Shifting by [σ] after [τ] is shifting by their composite. *)
    intros xi sigma a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    assert (G1 : cereg (cenv_ren xi (cenv_shift sigma (cenv_shift tau rho))))
      by (apply cereg_ren, cereg_shift, cereg_shift, Gr).
    assert (G2 : cereg (cenv_ren xi (cenv_shift (dcomp sigma tau) rho)))
      by (apply cereg_ren, cereg_shift, Gr).
    pose proof (ceenv_ren xi _ _ (ceenv_shift_comp sigma tau rho Gr)) as E.
    pose proof (cper_ext _ _ _ _ _ _ _ _ _ G1 G2 E (seq_sym _ _ (dcomp_assoc sigma tau delta))
      (comp_eq_refl a) (comp_eq_refl a') Ra Ra' Ha) as Ha0.
    exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra G2) (cereg_ccons _ _ Ra G1)
      (ceenv_ccons _ _ _ _ (comp_eq_refl a) (ceenv_sym _ _ E)) (dcomp_assoc sigma tau delta)
      (comp_eq_app _ _ _ _ (comp_eq_ren _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp sigma tau c Rc)))
        (comp_eq_refl a))
      (comp_eq_app _ _ _ _ (comp_eq_ren _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp sigma tau c' Rc')))
        (comp_eq_refl a'))
      (creg_app _ _ (creg_ren _ _ (creg_shift _ _ (creg_shift _ _ Rc))) Ra)
      (creg_app _ _ (creg_ren _ _ (creg_shift _ _ (creg_shift _ _ Rc'))) Ra')
      (H xi (dcomp sigma tau) a a' Ha0)).
  - destruct H as (H1 & H2 & N). split; [exact (IHA _ _ _ _ tau Gr H1) |].
    split.
    { assert (Gf : cereg (ccons (cfst c) rho))
        by (apply cereg_ccons; [apply creg_fst, Rc | exact Gr]).
      refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gf) _ _ (seq_refl _)
        (comp_eq_shift_snd _ _ Rc) (comp_eq_shift_snd _ _ Rc')
        (creg_snd _ (creg_shift _ _ Rc)) (creg_snd _ (creg_shift _ _ Rc'))
        (IHB _ _ _ _ tau Gf H2)).
      - apply cereg_ccons; [apply creg_fst, creg_shift, Rc | apply cereg_shift, Gr].
      - intros [| k]; apply comp_eq_refl. }
    (* The shifted computation read at [σ] is the computation read at
       the composite stage. *)
    intros dd xi sigma m A1 B1 rho1 delta1 e Hdd Hm a a' Ha.
    assert (Hx : exists cc, (cc = c \/ cc = c') /\ dd = comp_shift tau cc /\ creg cc)
      by (destruct Hdd as [-> | ->];
          [exists c; exact (conj (or_introl eq_refl) (conj eq_refl Rc))
          | exists c'; exact (conj (or_intror eq_refl) (conj eq_refl Rc'))]).
    destruct Hx as (cc & Hcc & -> & Rcc).
    destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    assert (G1 : cereg (cenv_ren xi (cenv_shift sigma (cenv_shift tau rho))))
      by (apply cereg_ren, cereg_shift, cereg_shift, Gr).
    assert (G2 : cereg (cenv_ren xi (cenv_shift (dcomp sigma tau) rho)))
      by (apply cereg_ren, cereg_shift, Gr).
    pose proof (ceenv_ren xi _ _ (ceenv_shift_comp sigma tau rho Gr)) as E.
    pose proof (cper_ext _ _ _ _ _ _ _ _ _ G1 G2 E (seq_sym _ _ (dcomp_assoc sigma tau delta))
      (comp_eq_refl a) (comp_eq_refl a') Ra Ra' Ha) as Ha0.
    assert (Gn : cereg (ccons a' (cenv_ren xi (cne_env cc (dcomp sigma tau)))))
      by (apply cereg_ccons; [exact Ra' | apply cereg_ren, cereg_cne, Rcc]).
    exact (cteq_ext _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra G2) (cereg_ccons _ _ Ra G1) Gn Gn
      (ceenv_ccons _ _ _ _ (comp_eq_refl a) (ceenv_sym _ _ E)) (dcomp_assoc sigma tau delta)
      (ceenv_refl _) (seq_refl _) (N cc xi (dcomp sigma tau) m A1 B1 rho1 delta1 e Hcc Hm a a' Ha0)).
  - destruct H as (P & E0 & E0' & E1 & E1').
    assert (D : forall r,
      seq (dcomp tau (dscons r delta)) (dscons (dsubst tau r) (dcomp tau delta)))
      by (intros r [| n]; reflexivity).
    (* An endpoint, shifted by [τ], is the endpoint of the shifted type. *)
    assert (Q : forall t c r, creg c ->
      cper A rho (dscons r delta) (cpapp c r) (ceval t rho delta) ->
      cper A (cenv_shift tau rho) (dscons (dsubst tau r) (dcomp tau delta))
        (cpapp (comp_shift tau c) (dsubst tau r))
        (ceval t (cenv_shift tau rho) (dcomp tau delta))).
    { intros t c0 r R0 E.
      assert (C : comp_eq (comp_shift tau (cpapp c0 r)) (cpapp (comp_shift tau c0) (dsubst tau r)))
        by (intros m s; unfold comp_shift, cpapp, vshift; rewrite dsubst_dcomp; apply req_refl).
      exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ Gr)
        (ceenv_refl _) (D r) C (comp_eq_eval_shift _ _ _ _ Gr)
        (creg_papp _ _ (creg_shift _ _ R0)) (creg_eval _ _ _ (cereg_shift _ _ Gr))
        (IHA _ _ _ _ tau Gr E)). }
    split; [| split; [apply (Q _ _ d0 Rc E0) | split; [apply (Q _ _ d0 Rc' E0')
      | split; [apply (Q _ _ d1 Rc E1) | apply (Q _ _ d1 Rc' E1')]]]].
    intros sigma r.
    exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr)
      (cereg_shift _ _ (cereg_shift _ _ Gr))
      (ceenv_sym _ _ (ceenv_shift_comp sigma tau rho Gr))
      (dscons_seq _ _ _ (dcomp_assoc sigma tau delta))
      (comp_eq_papp _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp sigma tau c Rc)))
      (comp_eq_papp _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp sigma tau c' Rc')))
      (creg_papp _ _ (creg_shift _ _ (creg_shift _ _ Rc)))
      (creg_papp _ _ (creg_shift _ _ (creg_shift _ _ Rc'))) (P (dcomp sigma tau) r)).
  - (* A Glue type: on its cofibration at [τ], by its [T]; off it, by
       [unglue] shifted and the composite stages. *)
    cbn [cper] in H |- *.
    destruct (decide [] (csubst delta a)) eqn:Ed;
      [rewrite (decide_dcomp _ _ _ Ed); exact (IHT _ _ _ _ tau Gr H) |].
    destruct H as (H1 & H2).
    destruct (decide [] (csubst (dcomp tau delta) a)) eqn:Et; [exact (H2 tau Et) |]; split.
    + refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ Gr) (ceenv_refl _)
        (seq_refl _) (comp_eq_unglue_shift _ _ _ _ _ _ Gr Rc) (comp_eq_unglue_shift _ _ _ _ _ _ Gr Rc')
        _ _ (IHB _ _ _ _ tau Gr H1));
        auto using creg_unglue, creg_eval, cereg_shift, creg_shift.
    + intros sigma Hs; rewrite decide_assoc in Hs.
      exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ (cereg_shift _ _ Gr))
        (ceenv_sym _ _ (ceenv_shift_comp sigma tau rho Gr)) (dcomp_assoc sigma tau delta)
        (comp_eq_sym _ _ (comp_eq_shift_comp sigma tau c Rc))
        (comp_eq_sym _ _ (comp_eq_shift_comp sigma tau c' Rc'))
        (creg_shift _ _ (creg_shift _ _ Rc)) (creg_shift _ _ (creg_shift _ _ Rc'))
        (H2 (dcomp sigma tau) Hs)).
  - (* cper at the circle *)
    intros sigma; exact (cs1_shift_comp _ _ _ _ Rc Rc' (H (dcomp sigma tau))).
Qed.

(** * Shifting by the identity stage, renaming by the identity *)

Lemma ceenv_shift_id rho : cereg rho -> ceenv (cenv_shift dvar rho) rho.
Proof. intros H k m s; apply rrel_req, (proj2 (H k)), dcomp_id_r. Qed.

Lemma ceenv_ren_id rho : ceenv (cenv_ren (fun n => n) rho) rho.
Proof. intros k m s; apply rd_ren_id. Qed.

(** * Equality of closures under shifting *)

(** Moving a closure shifted by [σ] after [τ] to the composite, and
    back. *)
Local Ltac comp_ok := first
  [ apply ceenv_ren, ceenv_shift_comp; assumption
  | apply ceenv_ren, ceenv_sym, ceenv_shift_comp; assumption
  | apply dcomp_assoc | apply seq_sym, dcomp_assoc
  | apply ceenv_ccons; [apply comp_eq_refl | comp_ok] ].

Theorem cteq_shift A : forall rho delta A' rho' delta' tau,
  cereg rho -> cereg rho' -> cteq A rho delta A' rho' delta' ->
  cteq A (cenv_shift tau rho) (dcomp tau delta) A' (cenv_shift tau rho') (dcomp tau delta').
Proof.
  induction A as [| A _ B _ | A _ B _ | A _ a0 a1 | a T IHT f B _ |];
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
    - destruct A' as [| | | | a2 T2 f2 B2 |];
        try (cbn [cteq ty_head] in H; rewrite D in H; contradiction H).
      pose proof (ty_head_off _ _ _ _ _ _ Ih) as D2.
      destruct (decide [] (csubst (dcomp tau delta) a)) eqn:Dt;
        [| exact (cteq_shift_glue _ _ _ _ _ _ _ _ _ _ _ _ tau Gr Gr' D D2 Dt H)].
      pose proof H as H'; cbn [cteq ty_head] in H'; rewrite D2, D in H'.
      destruct H' as (H1 & _ & _ & H4 & _).
      assert (D2t : decide [] (csubst (dcomp tau delta') a2) = true) by (rewrite <- H1; exact Dt).
      cbn [cteq ty_head]; rewrite D2t, Dt.
      destruct (ty_head T2 (dcomp tau delta')); apply cteq_head_r; cbn [ty_head]; rewrite D2t;
        apply (cteq_head_r _ _ _ T2); exact (H4 tau Dt). }
  (* The Kripke conjuncts at the composite stage. *)
  all: assert (K1 : forall A A' xi sigma,
    (forall xi sigma, cteq A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')) ->
    cteq A (cenv_ren xi (cenv_shift sigma (cenv_shift tau rho))) (dcomp sigma (dcomp tau delta))
      A' (cenv_ren xi (cenv_shift sigma (cenv_shift tau rho'))) (dcomp sigma (dcomp tau delta')))
    by (intros A0 A0' xi sigma H1;
        refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H1 xi (dcomp sigma tau))); cregs;
        comp_ok).
  all: assert (K2 : forall A B B' xi sigma a a',
    (forall xi sigma a a',
       cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
       cteq B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
         B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta')) ->
    cper A (cenv_ren xi (cenv_shift sigma (cenv_shift tau rho))) (dcomp sigma (dcomp tau delta))
      a a' ->
    cteq B (ccons a (cenv_ren xi (cenv_shift sigma (cenv_shift tau rho))))
      (dcomp sigma (dcomp tau delta))
      B' (ccons a' (cenv_ren xi (cenv_shift sigma (cenv_shift tau rho'))))
      (dcomp sigma (dcomp tau delta')))
    by (intros A0 B0 B0' xi sigma a a' H2 Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra');
        assert (Ha0 : cper A0 (cenv_ren xi (cenv_shift (dcomp sigma tau) rho))
                        (dcomp (dcomp sigma tau) delta) a a')
          by (refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha); cregs; comp_ok
              || apply comp_eq_refl);
        refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H2 xi (dcomp sigma tau) a a' Ha0));
        cregs; comp_ok).
  all: destruct A' as [| A' B' | A' B' | A' a0' a1' | a' T' f' B' |];
    cbn [cteq] in H |- *; rewrite ?Ih in H; cbn [ty_head] in H |- *; try contradiction;
    try exact I.
  - destruct H as (H1 & H2); split.
    + intros xi sigma; apply K1, H1.
    + intros xi sigma a a'; apply K2, H2.
  - destruct H as (_ & _ & H3 & H4); split; [| split; [| split]].
    + refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H3 (fun n => n) tau)); cregs;
        first [apply ceenv_ren_id | apply seq_refl].
    + intros a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
      assert (Ha0 : cper A (cenv_ren (fun n => n) (cenv_shift tau rho)) (dcomp tau delta) a a')
        by (refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha); cregs;
            first [apply ceenv_sym, ceenv_ren_id | apply seq_refl | apply comp_eq_refl]).
      refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H4 (fun n => n) tau a a' Ha0)); cregs;
        first [apply seq_refl | apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren_id]].
    + intros xi sigma; apply K1, H3.
    + intros xi sigma a a'; apply K2, H4.
  - destruct H as (H1 & H2 & H3 & H4 & H5).
    (* The endpoints of the shifted closure are the shifted endpoints. *)
    assert (Q : forall t t' r, cper A rho (dscons r delta) (ceval t rho delta) (ceval t' rho' delta') ->
      cper A (cenv_shift tau rho) (dscons (dsubst tau r) (dcomp tau delta))
        (ceval t (cenv_shift tau rho) (dcomp tau delta))
        (ceval t' (cenv_shift tau rho') (dcomp tau delta'))).
    { intros t t' r E.
      assert (D : seq (dcomp tau (dscons r delta)) (dscons (dsubst tau r) (dcomp tau delta)))
        by (intros [| n]; reflexivity).
      exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ Gr)
        (ceenv_refl _) D (comp_eq_eval_shift _ _ _ _ Gr) (comp_eq_eval_shift _ _ _ _ Gr')
        (creg_eval _ _ _ (cereg_shift _ _ Gr)) (creg_eval _ _ _ (cereg_shift _ _ Gr'))
        (cper_shift _ _ _ _ _ tau Gr E)). }
    split; [| split; [| split; [| split]]].
    + intros sigma r.
      refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H1 (dcomp sigma tau) r)); cregs;
        first [apply ceenv_sym, ceenv_shift_comp; assumption
              | apply dscons_seq, dcomp_assoc].
    + exact (H1 tau d0).
    + exact (H1 tau d1).
    + exact (Q _ _ d0 H4).
    + exact (Q _ _ d1 H5).
Qed.
