(** Identity types in the guarded gluing judgments of C5
    (GluingGuard.v): their formation, as GluingIdRules.v has it over
    every glued substitution, at the parts of an identity type at every
    guarded glued substitution ([ggid_at], [ggid_at_intro]). The carrier
    is judged over every glued substitution, as the family of a Σ type
    is in GluingGuardSigma.v, and the endpoints only at the guarded
    ones; their ties and the identity and path types' relations come
    from the completeness model's guarded judgments (NbeSemGuardId.v,
    NbeSemGuardPath.v) through GluingGuardEnv.v, and the path type's
    parts from GluingGuardPath.v's formation. Part (n5d5e4c3d1) of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingIdRules.v ([gid_at],
    [gid_at_intro], [gsem_W_id]), restated over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Export GluingGuardPath.
From Loquat.CartesianTarget Require Import GluingTeq GluingWeaken GluingReflect NbeRbId NbePathEnds.
Import ListNotations.

(** * Formation *)

Section Formation.

Variables (phi : list cof) (Gamma : list ty) (P : ty) (a : cof) (k : tm) (A : ty) (a0 a1 : tm).

Local Notation PA := (TPath (ty_dshift A) a0 a1).

(** An identity type's parts at a guarded glued substitution, as
    GluingIdRules.v's [gid_at] has them at every glued substitution. *)
Definition ggid_at (l : nat) : Prop :=
  forall Delta tau rho delta, ggenv phi Gamma P a k Delta tau rho delta ->
    (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (gpa l A rho delta xi s) (gea l A rho delta xi s)) /\
    (forall xi s, glu l PA (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (gpa l PA rho delta xi s) (gea l PA rho delta xi s)) /\
    gid_parts A a0 a1 rho delta (gpa l A rho delta) (gea l A rho delta) (gpa l PA rho delta) Delta
      (ty_subst tau (ty_dsubst delta A)) (tm_subst tau (tm_dsubst delta a0)) (tm_subst tau (tm_dsubst delta a1)) /\
    tyof (TId A a0 a1) rho delta Delta (ty_subst tau (ty_dsubst delta (TId A a0 a1))) /\
    forall b, exists n, crb A rho delta (ceval (tend b a0 a1) rho delta) n /\
      nf_of Delta (ty_subst tau (ty_dsubst delta A)) (tm_subst tau (tm_dsubst delta (tend b a0 a1))) n.

Lemma ggid_at_intro : wf_ty phi (P :: Gamma) A ->
  (forall zeta, cgsem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta a)
     (tm_dsubst zeta k) (ty_dsubst zeta (TId A a0 a1)) (ty_dsubst zeta (TId A a0 a1))) ->
  (forall zeta, cgsem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta a)
     (tm_dsubst zeta k) (ty_dsubst zeta PA) (ty_dsubst zeta PA)) ->
  gsem_ty phi (P :: Gamma) A ->
  cgv_eq phi Gamma P a k a0 a0 A -> cgv_eq phi Gamma P a k a1 a1 A ->
  ggsem_tm phi Gamma P a k a0 A -> ggsem_tm phi Gamma P a k a1 A -> exists l, ggid_at l.
Proof.
  intros WA HIz HPz IA V0 V1 I0 I1.
  (* The path type, at the carrier shifted past a dimension. *)
  assert (Q : forall tau delta, ty_subst tau (ty_dsubst delta PA) =
      TPath (ty_dshift (ty_subst tau (ty_dsubst delta A))) (tm_subst tau (tm_dsubst delta a0)) (tm_subst tau (tm_dsubst delta a1)))
    by (intros; cbn [ty_dsubst ty_subst]; rewrite ty_dsubst_up_shift, ty_subst_dshift; reflexivity).
  (* The path type's guarded judgment, its line the carrier weakened. *)
  assert (IP : ggsem_ty phi Gamma P a k PA).
  { apply (ggsem_W_path _ _ _ _ _ _ _ _ HPz).
    - exact (ggsem_ty_of _ _ _ _ _ _ (gsem_ty_dshift _ _ _ WA IA)).
    - intros b; rewrite ty_dsubst1_shift; destruct b; assumption.
    - intros b; rewrite ty_dsubst1_shift; destruct b; assumption. }
  pose proof IA as (la & IA'); destruct IP as (lp & IP').
  destruct (ggenv_cteq_lvl _ _ _ _ _ _ _ (cgsem_ty_dc_at _ _ _ _ _ _ HIz)) as (kk & Hk).
  pose (l := max kk (max la lp)).
  assert (Hl : la <= l) by (unfold l; lia).
  assert (Hl' : lp <= l) by (unfold l; lia).
  assert (Hk' : kk <= l) by (unfold l; lia).
  exists l; intros Delta tau rho delta Hg.
  pose proof Hg as ((_ & _ & HD & Gr & _) & _).
  pose proof (Hk _ _ _ _ Hg) as (R & D).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ D Gr Gr) as (P0 & E0 & D0).
  destruct (glu_id_inv _ _ _ _ _ _ _ _ _ D0) as (PA0 & EA0 & PP0 & EP0 & DA0 & DP0 & _).
  assert (Rr := fun xi s => cereg_ren xi _ (cereg_shift s rho Gr)).
  assert (TA : forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (gpa l A rho delta xi s) (gea l A rho delta xi s))
    by (intros xi s; exact (glu_total_of l (gels l) (fun j _ => gels_ext l j) _ _ _ (Rr xi s)
      (ex_intro _ _ (ex_intro _ _ (glu_cumu kk _ _ _ _ _ _ Hk' (DA0 xi s)))))).
  assert (TP : forall xi s, glu l PA (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (gpa l PA rho delta xi s) (gea l PA rho delta xi s))
    by (intros xi s; exact (glu_total_of l (gels l) (fun j _ => gels_ext l j) _ _ _ (Rr xi s)
      (ex_intro _ _ (ex_intro _ _ (glu_cumu kk _ _ _ _ _ _ Hk' (DP0 xi s)))))).
  pose proof (fun Delta tau rho delta H => gty_cumu la _ _ _ _ _ _ Hl (IA' Delta tau rho delta H)) as IA2.
  pose proof (fun Delta tau rho delta H => gty_cumu lp _ _ _ _ _ _ Hl' (IP' Delta tau rho delta H)) as IP2.
  (* An endpoint, glued and tied at the carrier, and its readback. *)
  assert (Hb : forall b, gend (gea l A rho delta) Delta (ty_subst tau (ty_dsubst delta A))
      (tm_subst tau (tm_dsubst delta (tend b a0 a1))) (ceval (tend b a0 a1) rho delta) /\
    exists n, crb A rho delta (ceval (tend b a0 a1) rho delta) n /\
      nf_of Delta (ty_subst tau (ty_dsubst delta A)) (tm_subst tau (tm_dsubst delta (tend b a0 a1))) n).
  { intros b.
    assert (Vb : cgv_eq phi Gamma P a k (tend b a0 a1) (tend b a0 a1) A) by (destruct b; assumption).
    assert (Ib : ggsem_tm phi Gamma P a k (tend b a0 a1) A) by (destruct b; assumption).
    destruct (ggsem_tm_inst _ _ _ _ _ _ _ (ggsem_ty_of _ _ _ _ _ _ IA) Ib _ _ _ _ Hg) as (l1 & G).
    pose proof (creg_eval (tend b a0 a1) _ delta Gr) as Rc.
    pose proof (Rr (fun n => n) dvar) as G1.
    pose proof (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr)) as Es.
    pose proof (seq_sym _ _ (dcomp_id_l delta)) as Qs.
    pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr G1 Es Qs Rc (comp_eq_refl _) G) as G'.
    pose proof (ggenv_tm_tie _ _ _ _ _ _ _ _ _ _ _ Vb Hg) as Hy.
    pose proof (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ (cgv_at _ _ _ _ _ _ _ _ Vb) Hg) as Pe.
    assert (L1 : l <= max l l1) by lia.
    assert (L2 : l1 <= max l l1) by lia.
    split; [split; [| exact Hy] |].
    - exact (gout_of_gl _ _ _ _ _ _ _ _ _ _ _ _ Gr (fun xi s => glu_cumu _ _ _ _ _ _ _ L1 (TA xi s))
        (gl_cumu _ _ _ _ _ _ _ _ _ L2 G')).
    - pose proof (gl_self _ _ _ _ _ _ _ _ _ _ _ G1 Rc (TA (fun n => n) dvar) G') as He.
      destruct (cper_crb_self _ _ _ _ Gr Pe) as (n & Cn).
      exists n; split; [exact Cn |].
      exact (proj2 (glu_grr _ _ _ _ _ _ (TA (fun n => n) dvar) G1) _ _ _ _ _ _ He G' Hy
        (cper_eenv _ _ _ _ _ _ _ Gr G1 Es Qs Pe) (crb_move _ _ _ _ _ _ _ _ Es Qs (comp_eq_refl _) Cn)). }
  destruct (Hb false) as (B0 & n0 & C0 & N0); destruct (Hb true) as (B1 & n1 & C1 & N1).
  split; [exact TA | split; [exact TP | split; [| split; [| intros b; exact (proj2 (Hb b))]]]].
  - split; [exact (genv_ty_rel _ _ _ _ _ _ _ WA (proj1 Hg)) | split; [| exact (Logic.conj B0 B1)]].
    intros sigma xi Theta Hxi HT'.
    pose proof (ggenv_later sigma xi _ _ _ _ _ _ _ _ _ _ Hg Hxi HT') as Hg'.
    split.
    + rewrite ty_later; exact (gty_at _ _ _ _ _ _ (Rr xi sigma) (IA2 _ _ _ _ (proj1 Hg'))).
    + rewrite <- Q, ty_later; exact (gty_at _ _ _ _ _ _ (Rr xi sigma) (IP2 _ _ _ _ Hg')).
  - destruct (gty_at _ _ _ _ _ _ Gr (IA' _ _ _ _ (proj1 Hg))) as (PA1 & EA1 & DA & Ha).
    destruct (glu_tyof _ _ _ _ _ _ _ DA Gr _ _ Ha) as (NA & Ra & Na & _).
    pose proof (crbty_id_of _ _ _ _ _ _ _ _ Gr Ra C0 C1) as Rs.
    exists (TId NA n0 n1); split; [exact Rs | split; [exact (nt_id _ _ _ _ _ _ _ Na N0 N1) |]].
    exact (gty_rel_nbety _ _ _ _ _ _ Gr HD (ggenv_ty_rel _ _ _ _ _ _ _ _ _ _ HIz Hg) Rs).
Qed.

End Formation.

Theorem ggsem_W_id phi Gamma P a k A a0 a1 : wf_ty phi (P :: Gamma) A ->
  (forall zeta, cgsem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta a)
     (tm_dsubst zeta k) (ty_dsubst zeta (TId A a0 a1)) (ty_dsubst zeta (TId A a0 a1))) ->
  (forall zeta, cgsem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta a)
     (tm_dsubst zeta k) (ty_dsubst zeta (TPath (ty_dshift A) a0 a1)) (ty_dsubst zeta (TPath (ty_dshift A) a0 a1))) ->
  gsem_ty phi (P :: Gamma) A ->
  cgv_eq phi Gamma P a k a0 a0 A -> cgv_eq phi Gamma P a k a1 a1 A ->
  ggsem_tm phi Gamma P a k a0 A -> ggsem_tm phi Gamma P a k a1 A ->
  ggsem_ty phi Gamma P a k (TId A a0 a1).
Proof.
  intros WA HIz HPz IA V0 V1 I0 I1.
  destruct (ggid_at_intro _ _ _ _ _ _ _ _ WA HIz HPz IA V0 V1 I0 I1) as (l & H).
  apply (ggsem_ty_intro _ _ _ _ _ _ l); intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ Hg) as (TA & TP & Hp & Hy & _).
  eexists; eexists; split; [exact (glu_id _ _ _ _ _ _ _ _ _ _ _ _ _ TA TP (gty_same_refl _) (gtm_same_refl _)) |].
  split; [exact Hy |].
  destruct Hy as (N & _ & Nf & _).
  do 3 eexists; split; [exact (TE_refl _ _ _ (nfty_of_wf _ _ _ Nf)) | exact Hp].
Qed.

(** * Examples *)

(** At [bool] guarded by [true] where [⊤] holds, the type of paths from
    [true] to itself, as an identity type, is judged. *)
Example ggsem_id_true : ggsem_ty [] [] TBool ctop ttrue (TId TBool ttrue ttrue).
Proof.
  pose proof (C_cons _ _ _ (C_nil []) (W_bool [] [] (C_nil []))) as W1.
  pose proof (W_bool _ _ W1) as HB.
  pose proof (T_true _ _ W1) as Tt.
  assert (Vt : cgv_eq [] [] TBool ctop ttrue ttrue ttrue TBool)
    by (intros zeta; exact (cgsem_tm_of [] [] TBool ctop ttrue _ _ _ (csem_true _ _ (csem_ctx_of _ _ W1)))).
  pose proof (ggsem_tm_of [] [] TBool ctop ttrue _ _ (gsem_T_true _ _)) as It.
  apply (ggsem_W_id _ _ _ _ _ _ _ _ HB); try exact Vt; try exact It; try exact (gsem_W_bool _ _);
    intros zeta; apply cgsem_ty_of, csem_ty_eq_of, TE_refl; cbn.
  - exact (W_id _ _ _ _ _ HB Tt Tt).
  - apply W_path; [exact (wf_ty_dshift _ _ _ HB) | exact Tt | exact Tt].
Qed.
