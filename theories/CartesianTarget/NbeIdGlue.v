(** Gluing in C5's completeness model at identity types ([cglue_id]).
    A computation that agrees at each stage with one related to the
    shift of a fixed related computation meets the clause [id_at] by
    NbeIdGluePath.v; where it is a pair whose cofibration holds at a
    stage, its path at any dimension is related to the type's end [a0]
    by gluing at the underlying type, at each later stage from the path
    of the pair the stage's agreeing computation reads; and the neutral
    clause holds by NbeIdClause.v. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following NbeSumGlue.v's [cglue_sum], gluing
    at sums, after C4's NbeSigmaGlue.v (CartesianUniverses), whose
    header gives the sources. Departure: C4 has no identity types. The
    clause of a pair's cofibration has no counterpart at sums; the
    route by gluing at the underlying type is the one recorded in
    docs/process/decisions.md on 2026-11-12.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbePerCof NbeRenSumId NbeShiftSumId NbeSumHead NbePathEnds.
From Loquat.CartesianTarget Require Export NbeIdGluePath.

(** A computation's renaming reads the cofibrations it reads. *)
Lemma cidp_ren xi c cf : cidp c cf -> cidp (cren xi c) cf.
Proof.
  intros (m & p & H); exists m; unfold cren, vren; rewrite H; eexists; reflexivity.
Qed.

(** * The clause of a pair's cofibration *)

Section Glue.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

Section Cof.

Variables (A : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) (A' : ty) (a0' a1' : tm) (rho' : cenv)
  (delta' : stage) (RA RP : (nat -> nat) -> stage -> crel) (c d : comp).

Hypothesis Gr : cereg rho.
Hypothesis Gr' : cereg rho'.
Hypothesis DA : forall xi sigma,
  teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma).
Hypothesis DP : forall xi sigma,
  teq_ l U (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    (TPath (ty_dshift A') a0' a1') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')
    (RP xi sigma).
Hypothesis E0 : forall xi sigma,
  RA xi sigma (ceval a0 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
    (ceval a0' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')).
Hypothesis GA : forall xi sigma,
  cglue_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma).
Hypothesis Rc : creg c.
Hypothesis Rd : creg d.
Hypothesis Sd : forall xi sigma, id_at (RP xi sigma)
  (cren xi (comp_shift sigma d)) (cren xi (comp_shift sigma d)).
Hypothesis H : forall sigma, exists x R',
  teq_ l U (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta)
    (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) R' /\
  R' x (comp_shift sigma d) /\ cagree l U (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) c sigma x.

(** Where [c] is a pair whose cofibration holds at [s], its path at
    any dimension is related to [a0] at [s ∘ σ]. *)
Lemma glue_id_cof xi sigma cf : cidp (comp_shift sigma c) cf -> forall s r, sat s cf ->
  RA xi (dcomp s sigma) (cpapp (cidpath (cren xi (comp_shift (dcomp s sigma) c))) r)
    (ceval a0 (cenv_ren xi (cenv_shift (dcomp s sigma) rho)) (dcomp (dcomp s sigma) delta)).
Proof.
  intros X s r Hs.
  set (sg := dcomp s sigma).
  assert (G1 : cereg (cenv_ren xi (cenv_shift sg rho))) by apply cereg_ren, cereg_shift, Gr.
  assert (G1' : cereg (cenv_ren xi (cenv_shift sg rho'))) by apply cereg_ren, cereg_shift, Gr'.
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DA xi sg) (cereg_mono _ G1) (cereg_mono _ G1'))
    as (_ & Sy & Tr).
  apply (GA xi sg); [apply creg_papp, creg_idpath, creg_ren, creg_shift, Rc
                    | exact (Tr _ _ _ (E0 xi sg) (Sy _ _ (E0 xi sg))) |].
  intros tau.
  (* [c] is a pair at [τ ∘ s ∘ σ], whose cofibration holds at the
     identity stage. *)
  pose proof (glue_id_cstab l U U_creg U_ext _ _ _ _ _ _ _ _ _ _ RP c d Gr Gr' DP Rc Rd Sd H xi sigma) as CS.
  destruct (proj2 (proj2 (CS (dcomp tau s))) cf (cidp_ren xi _ _ X)) as (cf1 & X1 & E1).
  assert (X2 : cidp (cren xi (comp_shift (dcomp tau sg) c)) cf1).
  { refine (cidp_ext _ _ _ _ X1).
    refine (comp_eq_trans _ _ _ (comp_eq_sym _ _ (comp_eq_ren_shift_comp xi (dcomp tau s) sigma c Rc)) _).
    apply comp_eq_ren, comp_eq_shift_seq; [exact Rc | apply dcomp_assoc]. }
  assert (S1 : sat dvar cf1).
  { apply (proj2 (E1 dvar)), Semantics.sat_csubst.
    pose proof (Semantics.sat_mono s tau cf Hs) as K.
    revert K; apply Semantics.sat_ext; intros n; apply dsubst_id. }
  clear CS X1 E1.
  (* The computation related to the shift of [d] there is a pair whose
     cofibration holds, so its path is related to [a0]. *)
  destruct (H (dcomp tau sg)) as (x2 & R2 & D2 & Px & Ax).
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
  destruct Ax as [Ax | (e & N & _)]; cycle 1.
  { exfalso; exact (cidp_cneut _ ltac:(apply creg_ren, creg_shift, Rc) _ _ X2
                      (cneut_ren xi _ _ (cneut_id_cneut _ _ (cneu_id_cneut l U _ _ _ _ _ _ _ _ Rc N)))). }
  destruct (cid_heads_rcof _ _ (rcof_ren_shift xi (dcomp tau sg) c x2 Rc Rx Ax)) as (P & _).
  destruct (P cf1 X2) as (cf2 & X3 & EC).
  destruct (teq_id_inv l U _ _ _ _ _ _ _ _ _ _ _ D2) as (RA2 & RP2 & DA2 & _ & HR2 & _).
  pose proof Px as Px'; apply HR2 in Px' as (_ & _ & _ & C2 & _).
  pose proof (C2 x2 xi dvar cf2 (or_introl eq_refl) (cidp_ren_inv _ _ _ X3) dvar (dsubst tau r)
                (proj1 (EC dvar) S1)) as Q.
  clear P C2 HR2 X2 X3 EC.
  assert (G0 : cereg (cenv_ren xi (cenv_shift (dcomp dvar dvar) (cenv_shift (dcomp tau sg) rho))))
    by apply cereg_ren, cereg_shift, cereg_shift, Gr.
  assert (EE : ceenv (cenv_ren xi (cenv_shift (dcomp dvar dvar) (cenv_shift (dcomp tau sg) rho)))
                 (cenv_shift tau (cenv_ren xi (cenv_shift sg rho))))
    by exact (ceenv_trans _ _ _
                (ceenv_ren _ _ _ (ceenv_trans _ _ _ (ceenv_shift_seq _ _ _ (cereg_shift _ _ Gr) (dcomp_id_l dvar))
                                    (ceenv_shift_dvar _ (cereg_shift _ _ Gr))))
                (ceenv_ren_shift xi tau sg rho Gr)).
  assert (SS : seq (dcomp (dcomp dvar dvar) (dcomp (dcomp tau sg) delta)) (dcomp tau (dcomp sg delta)))
    by exact (seq_trans _ _ _ (seq_trans _ _ _ (dcomp_assoc dvar dvar _) (dcomp_id_l _))
                (seq_trans _ _ _ (dcomp_id_l _) (dcomp_assoc tau sg delta))).
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DA2 xi (dcomp dvar dvar)) G0 G0) as (Mv & Xe).
  exists (cpapp (cidpath (cren xi (comp_shift (dcomp dvar dvar) x2))) (dsubst tau r)), (RA2 xi (dcomp dvar dvar)).
  split; [apply Mv; first [apply cereg_shift, G1 | exact EE | exact SS] |].
  split.
  - refine (Xe _ _ _ _ Q (comp_eq_refl _) _ _ _).
    + exact (comp_eq_trans _ _ _ (comp_eq_eval a0 _ _ _ _ EE SS)
               (comp_eq_sym _ _ (comp_eq_shift_eval tau a0 _ _ G1))).
    + apply creg_papp, creg_idpath, creg_ren, creg_shift, Rx.
    + apply creg_shift, creg_eval, G1.
  - left.
    change (rcof (fun m => vpapp m (cidpath (cren xi (comp_shift sg c)) m tau) (dsubst tau r))
              (fun m => vpapp m (cidpath (cren xi (comp_shift (dcomp dvar dvar) x2)) m dvar)
                          (dsubst dvar (dsubst tau r)))).
    rewrite dsubst_id.
    apply rcof_papp.
    + intros m m' Hl; apply (proj1 (creg_idpath _ (creg_ren xi _ (creg_shift sg _ Rc))) _ _ Hl).
    + intros m m' Hl; apply (proj1 (creg_idpath _ (creg_ren xi _ (creg_shift (dcomp dvar dvar) _ Rx))) _ _ Hl).
    + refine (rcof_idpath _ _ (rcof_ren xi _ _ (rcof_trans _ _ _ Ax (rcof_req _ _ _)))).
      intros m; apply rrel_req, (proj2 Rx); intros n; reflexivity.
Qed.

End Cof.

(** * Gluing at identity types *)

Lemma cglue_id A a0 a1 rho delta A' a0' a1' rho' delta' (RA RP : (nat -> nat) -> stage -> crel) R :
  cereg rho -> cereg rho' ->
  (forall xi sigma,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
  (forall xi sigma,
     teq_ l U (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       (TPath (ty_dshift A') a0' a1') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')
       (RP xi sigma)) ->
  releq R (fun c c' => creg c /\ creg c' /\
    (forall xi sigma, id_at (RP xi sigma)
       (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\
    (forall d xi sigma cf, d = c \/ d = c' -> cidp (comp_shift sigma d) cf ->
      forall s r, sat s cf ->
      RA xi (dcomp s sigma) (cpapp (cidpath (cren xi (comp_shift (dcomp s sigma) d))) r)
        (ceval a0 (cenv_ren xi (cenv_shift (dcomp s sigma) rho)) (dcomp (dcomp s sigma) delta))) /\
    forall d xi sigma tau m A1 b0 b1 rho1 delta1 e, d = c \/ d = c' ->
      d m sigma = RNe (TId A1 b0 b1) rho1 delta1 e ->
      RA xi (dcomp tau sigma) (ceval b0 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1))
        (ceval a0 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
      RA xi (dcomp tau sigma) (ceval b1 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1))
        (ceval a1 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
      forall e', nterm e' ->
      RA xi (dcomp tau sigma) (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
        (creflect A1 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1) e')) ->
  (forall xi sigma,
     RA xi sigma (ceval a0 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
       (ceval a0' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta'))) ->
  (forall xi sigma, crefl_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma)) ->
  (forall xi sigma, cglue_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma)) ->
  (forall xi sigma,
     cglue_at l U (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       (RP xi sigma)) ->
  cglue_at l U (TId A a0 a1) rho delta R.
Proof.
  intros Gr Gr' DA DP HR E0 FA GA GP c d Rc Hd H.
  pose proof Hd as Hd'; apply HR in Hd' as (_ & Rd & Sd & Cd & Nd).
  apply HR; split; [exact Rc | split; [exact Rd | split; [| split]]].
  - (* The clause [id_at] at each renaming and stage. *)
    exact (glue_id_at l U U_creg U_ext _ _ _ _ _ _ _ _ _ _ RP c d Gr Gr' DP GP Rc Rd Sd H).
  - (* The clause of a pair's cofibration. *)
    intros dd xi sigma cf Hdd X s r Hs; destruct Hdd as [-> | ->];
      [exact (glue_id_cof _ _ _ _ _ _ _ _ _ _ RA RP c d Gr Gr' DA DP E0 GA Rc Rd Sd H xi sigma cf X s r Hs)
      | exact (Cd d xi sigma cf (or_introl eq_refl) X s r Hs)].
  - (* The neutral clause. *)
    intros dd xi sigma tau m A1 b0 b1 rho1 delta1 e Hdd E.
    destruct Hdd as [-> | ->]; [| exact (Nd d xi sigma tau m A1 b0 b1 rho1 delta1 e (or_introl eq_refl) E)].
    destruct (H sigma) as (x & R2 & D2 & Px & [Ax | (e0 & N & _)]).
    + destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
      pose proof (cereg_mono _ (cereg_shift sigma _ Gr)) as Ms.
      destruct (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D2 Ms Ms)) as (Sy2 & Tr2).
      exact (id_clause_rcof l U U_creg U_ext U_cof _ _ _ _ _ _ _ _ RA Gr Gr' DA
               c x sigma tau R2 m A1 b0 b1 rho1 delta1 e xi Rc Rx D2 (Tr2 _ _ _ Px (Sy2 _ _ Px)) Ax E).
    + exact (id_clause_cneu l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ RA Gr Gr' DA FA
               c sigma tau e0 m A1 b0 b1 rho1 delta1 e xi Rc N E).
Qed.

End Glue.
