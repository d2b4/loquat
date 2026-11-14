(** The path of a composition at an identity type where the cofibration
    of the pair it reads holds, in C5's completeness model. Where the
    composition at [TId A a0 a1] reads at a stage [σ] a pair whose
    cofibration holds at [s], its path at [s ∘ σ], at any dimension, is
    related to the type's end [a0] ([id_left_path]): by gluing at [A]
    (NbeCperStat.v's [cper_glue]), one later stage [τ] at a time
    ([id_left_stage]). At [τ ∘ s ∘ σ] the composition reads its base
    along a trivial direction, or its tube at the target on the
    cofibration, a pair whose cofibration holds at the identity stage
    (NbeIdLeft.v's [id_left_at]); that pair's own clause at the identity
    type (NbeKanIdLaws.v's [cper_id_elim]), from the premises of the Kan
    predicate, relates its path to [a0]. This is the clause of a pair's
    cofibration that the relation at an identity type asks of the
    composition: the left end of part (I3c) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following NbeIdGlue.v's [glue_id_cof], the
    same clause for a computation glued at an identity type, one later
    stage at a time.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import NbeKanFill NbeComId NbeStageCases NbeCperStat NbeSumHead NbeKanIdLaws NbeIdLeft NbeIdGlue NbePathEnds.

(** * The path where the pair's cofibration holds *)

Section IdLeftPath.

Variables (l : nat) (A X' : ty) (a0 a1 : tm) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm)
  (rho rho' : cenv) (delta : stage).
(** The premises of the Kan predicate at the identity type. *)
Hypotheses (G : cereg rho)
  (P : ckan_prem l (TId A a0 a1) X' rho rho' delta r r1 r' r1' a a' t t' b b').

Let L := ceval (com (TId A a0 a1) r r' a t b) rho delta.
Let Wc := ceval b rho delta.
Let D1 := dscons (dsubst delta r') delta.

(** At each later stage [τ], the path of the composition at [s ∘ σ]
    agrees with the path of a pair related to [a0], as [cper_glue]
    asks: the base's along a trivial direction, the tube's at the
    target otherwise. *)
Lemma id_left_stage l0 xi sigma cf s r0 tau : cidp (comp_shift sigma L) cf -> sat s cf ->
  exists x,
  cper A (cenv_shift tau (cenv_ren xi (cenv_shift (dcomp s sigma) rho))) (dcomp tau (dcomp (dcomp s sigma) D1)) x
    (comp_shift tau (ceval a0 (cenv_ren xi (cenv_shift (dcomp s sigma) rho)) (dcomp (dcomp s sigma) D1))) /\
  cagree l0 (uels l0) A (cenv_shift tau (cenv_ren xi (cenv_shift (dcomp s sigma) rho)))
    (dcomp tau (dcomp (dcomp s sigma) D1)) (cpapp (cidpath (cren xi (comp_shift (dcomp s sigma) L))) r0) tau x.
Proof.
  intros X Hs.
  set (sg := dcomp s sigma).
  set (sg' := dcomp (dcomp tau s) sigma).
  assert (Q : seq sg' (dcomp tau sg)) by apply dcomp_assoc.
  assert (RL : creg L) by apply creg_eval, G.
  assert (RW : creg Wc) by apply creg_eval, G.
  assert (GE : cereg (cenv_ren xi (cenv_shift sg rho))) by apply cereg_ren, cereg_shift, G.
  assert (EE : forall u, seq u (dcomp tau sg) ->
     ceenv (cenv_ren xi (cenv_shift u rho)) (cenv_shift tau (cenv_ren xi (cenv_shift sg rho))))
    by (intros u Hu; exact (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_shift_seq _ _ _ G Hu))
                              (ceenv_ren_shift xi tau sg rho G))).
  assert (CL : rcof (fun m => comp_shift sg L m tau) (fun m => L m sg')).
  { apply rcof_req; intros m; apply rrel_req, (proj2 RL); intros n; symmetry; apply Q. }
  assert (A0 : forall E0 D0, ceenv E0 (cenv_shift tau (cenv_ren xi (cenv_shift sg rho))) ->
     seq D0 (dcomp tau (dcomp sg D1)) ->
     comp_eq (ceval a0 E0 D0) (comp_shift tau (ceval a0 (cenv_ren xi (cenv_shift sg rho)) (dcomp sg D1))))
    by (intros E0 D0 HE HD; exact (comp_eq_trans _ _ _ (comp_eq_eval a0 _ _ _ _ HE HD)
                                     (comp_eq_sym _ _ (comp_eq_shift_eval tau a0 _ _ GE)))).
  destruct (id_left_at l A X' a0 a1 r r1 r' r1' a a' t t' b b' rho rho' delta G P sigma (dcomp tau s) cf X
    (Semantics.sat_mono s tau cf Hs)) as [(Er & cf' & Xc & Sc) | (Ne & Ha & cf' & Xc & Sc)];
    [fold sg' in Er, Xc | fold sg' in Ne, Ha, Xc].
  - (* the base along a trivial direction *)
    destruct P as (_ & _ & _ & _ & PB & _).
    pose proof (proj1 (proj2 (cper_id_elim _ _ _ _ _ _ _ G PB)) Wc xi sg' cf' (or_introl eq_refl) Xc dvar
                  (dsubst tau r0) Sc) as K.
    assert (S1 : seq (dcomp dvar sg') (dcomp tau sg)) by exact (seq_trans _ _ _ (dcomp_id_l sg') Q).
    assert (S2 : seq (dcomp (dcomp dvar sg') (dscons (dsubst delta r) delta)) (dcomp tau (dcomp sg D1))).
    { intros [| n].
      - change (dsubst (dcomp dvar sg') (dsubst delta r) = dsubst tau (dsubst sg (dsubst delta r'))).
        rewrite <- !dsubst_dcomp.
        rewrite (dsubst_seq _ _ r (dcomp_seq _ _ _ _ (dcomp_id_l sg') (seq_refl delta))), Er.
        apply dsubst_seq, dcomp_seq; [exact Q | apply seq_refl].
      - change (dsubst (dcomp dvar sg') (delta n) = dsubst tau (dsubst sg (delta n))).
        rewrite <- !dsubst_dcomp; apply dsubst_seq, S1. }
    exists (cpapp (cidpath (cren xi (comp_shift (dcomp dvar sg') Wc))) (dsubst tau r0)); split.
    + refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ G)) (cereg_shift _ _ GE) (EE _ S1) S2
        (comp_eq_refl _) (A0 _ _ (EE _ S1) S2) _ _ K).
      * apply creg_papp, creg_idpath, creg_ren, creg_shift, RW.
      * apply creg_shift, creg_eval, GE.
    + left.
      change (rcof (fun m => vpapp m (cidpath (cren xi (comp_shift sg L)) m tau) (dsubst tau r0))
                (fun m => vpapp m (cidpath (cren xi (comp_shift (dcomp dvar sg') Wc)) m dvar)
                            (dsubst dvar (dsubst tau r0)))).
      rewrite dsubst_id.
      apply rcof_papp.
      * intros m m' Hl; apply (proj1 (creg_idpath _ (creg_ren xi _ (creg_shift sg _ RL))) _ _ Hl).
      * intros m m' Hl; apply (proj1 (creg_idpath _ (creg_ren xi _ (creg_shift (dcomp dvar sg') _ RW))) _ _ Hl).
      * refine (rcof_idpath _ _ (rcof_ren xi _ _ (rcof_trans _ _ _ CL
          (rcof_trans _ _ _ (rcof_com_id_base A a0 a1 r r' a t b rho delta sg' G (proj2 (dim_eqb_spec _ _) Er)) _)))).
        apply rcof_req; intros m; apply rrel_req, (proj2 RW); intros n; unfold dcomp; rewrite ?dsubst_id; reflexivity.
  - (* the tube at the target on the cofibration *)
    destruct P as (_ & _ & _ & _ & _ & PT & _).
    set (y := dsubst (dcomp sg' delta) r') in *.
    set (T := ctube t rho delta sg' y) in *.
    pose proof (PT sg' y Ha) as H.
    destruct (cper_reg _ _ _ _ _ H) as (RT & _).
    assert (Xc' : cidp (comp_shift dvar T) cf')
      by exact (cidp_ext _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ RT)) Xc).
    pose proof (proj1 (proj2 (cper_id_elim _ _ _ _ _ _ _ (cereg_shift _ _ G) H)) T xi dvar cf' (or_introl eq_refl)
                  Xc' dvar (dsubst tau r0) Sc) as K.
    assert (S1 : ceenv (cenv_ren xi (cenv_shift (dcomp dvar dvar) (cenv_shift sg' rho)))
                   (cenv_shift tau (cenv_ren xi (cenv_shift sg rho))))
      by exact (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_trans _ _ _
                  (ceenv_shift_seq _ _ _ (cereg_shift _ _ G) (dcomp_id_l dvar))
                  (ceenv_shift_dvar _ (cereg_shift _ _ G)))) (EE sg' Q)).
    assert (S2 : seq (dcomp (dcomp dvar dvar) (dscons y (dcomp sg' delta))) (dcomp tau (dcomp sg D1))).
    { intros [| n].
      - change (dsubst (dcomp dvar dvar) y = dsubst tau (dsubst sg (dsubst delta r'))).
        rewrite (dsubst_seq _ _ y (dcomp_id_l dvar)), dsubst_id; unfold y.
        rewrite <- !dsubst_dcomp; apply dsubst_seq, dcomp_seq; [exact Q | apply seq_refl].
      - change (dsubst (dcomp dvar dvar) (dsubst sg' (delta n)) = dsubst tau (dsubst sg (delta n))).
        rewrite (dsubst_seq _ _ _ (dcomp_id_l dvar)), dsubst_id, <- !dsubst_dcomp; apply dsubst_seq, Q. }
    exists (cpapp (cidpath (cren xi (comp_shift (dcomp dvar dvar) T))) (dsubst tau r0)); split.
    + refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ (cereg_shift _ _ G))) (cereg_shift _ _ GE)
        S1 S2 (comp_eq_refl _) (A0 _ _ S1 S2) _ _ K).
      * apply creg_papp, creg_idpath, creg_ren, creg_shift, RT.
      * apply creg_shift, creg_eval, GE.
    + left.
      change (rcof (fun m => vpapp m (cidpath (cren xi (comp_shift sg L)) m tau) (dsubst tau r0))
                (fun m => vpapp m (cidpath (cren xi (comp_shift (dcomp dvar dvar) T)) m dvar)
                            (dsubst dvar (dsubst tau r0)))).
      rewrite dsubst_id.
      assert (Hr : dim_eqb (dsubst (dcomp sg' delta) r) (dsubst (dcomp sg' delta) r') = false).
      { destruct (dim_eqb _ _) eqn:E; [apply dim_eqb_spec in E; contradiction | reflexivity]. }
      apply rcof_papp.
      * intros m m' Hl; apply (proj1 (creg_idpath _ (creg_ren xi _ (creg_shift sg _ RL))) _ _ Hl).
      * intros m m' Hl; apply (proj1 (creg_idpath _ (creg_ren xi _ (creg_shift (dcomp dvar dvar) _ RT))) _ _ Hl).
      * refine (rcof_idpath _ _ (rcof_ren xi _ _ (rcof_trans _ _ _ CL
          (rcof_trans _ _ _ (id_left_read_tube A a0 a1 r r' a t b rho delta G sg' Hr
                               (proj2 (decide_csat _ _) Ha)) _)))).
        apply rcof_req; intros m; apply rrel_req, (proj2 RT); intros n; unfold dcomp; rewrite ?dsubst_id; reflexivity.
Qed.

(** So the path is related to [a0]: by gluing, with [a0] related to
    itself from the identity stage. *)
Theorem id_left_path xi sigma cf : cidp (comp_shift sigma L) cf -> forall s r0, sat s cf ->
  cper A (cenv_ren xi (cenv_shift (dcomp s sigma) rho)) (dcomp (dcomp s sigma) D1)
    (cpapp (cidpath (cren xi (comp_shift (dcomp s sigma) L))) r0)
    (ceval a0 (cenv_ren xi (cenv_shift (dcomp s sigma) rho)) (dcomp (dcomp s sigma) D1)).
Proof.
  intros X s r0 Hs.
  set (E := cenv_ren xi (cenv_shift (dcomp s sigma) rho)); set (Dg := dcomp (dcomp s sigma) D1).
  assert (GE : cereg E) by apply cereg_ren, cereg_shift, G.
  assert (R0 : creg (ceval a0 E Dg)) by apply creg_eval, GE.
  (* [a0] related to itself, from the identity stage. *)
  destruct (id_left_stage 0 xi sigma cf s r0 dvar X Hs) as (x0 & H0 & _).
  pose proof (cper_trans _ _ _ _ _ _ (cereg_shift _ _ GE) (cper_sym _ _ _ _ _ (cereg_shift _ _ GE) H0) H0) as A0.
  apply (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GE) GE (ceenv_shift_dvar _ GE) (dcomp_id_l Dg)
    (comp_eq_shift_dvar _ R0) (comp_eq_shift_dvar _ R0) R0 R0) in A0.
  pose proof A0 as (l0 & R & D & _).
  apply (cper_glue l0 A E Dg _ _ GE (ex_intro _ R D)); [| exact A0 | intros tau; exact (id_left_stage l0 xi sigma cf s r0 tau X Hs)].
  apply creg_papp, creg_idpath, creg_ren, creg_shift, creg_eval, G.
Qed.

End IdLeftPath.
