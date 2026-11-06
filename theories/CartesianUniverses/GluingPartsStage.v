(** The parts of a clause of C4's gluing family (Gluing.v) at two stages.
    [gl] holds a derivation at each stage, and each stage's clause names its
    own parts of a type, with no inversion of type equality to relate them.
    But the parts named at one stage, restaged, have a [gfam] at every later
    stage's derivation ([gfam_dsubst]), and two parts with a [gfam] at one
    closure are equal, by [tyof_unique]: the first parts at once, the second
    once an argument is put in ([gfam_cod_eq]), which asks no equality of
    their contexts. GluingPartsElim.v reads a glued term with these. Part
    (n4c4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, for the clauses of GluingClauses.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingConv,
    CartesianUniverses.GluingLevels, CartesianUniverses.GluingParts,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeElPrem,
    CartesianUniverses.NbeKanPiLaws, CartesianUniverses.NbeNeApp, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeShiftLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingConv GluingLevels GluingParts.
From Loquat.CartesianUniverses Require Import NbeCperStat NbeElPrem NbeKanPiLaws NbeNeApp NbeRegular
  NbeSemDsubst NbeShiftLaws.
Import ListNotations.

(** * A family's relations at a later stage *)

Section Stage.
  Variables (l : nat) (A B : ty) (rho : cenv) (delta tau : stage)
    (PA : (nat -> nat) -> stage -> gtype) (EA : (nat -> nat) -> stage -> gterm)
    (PB : (nat -> nat) -> stage -> comp -> gtype) (EB : (nat -> nat) -> stage -> comp -> gterm)
    (PA' : (nat -> nat) -> stage -> gtype) (EA' : (nat -> nat) -> stage -> gterm)
    (PB' : (nat -> nat) -> stage -> comp -> gtype) (EB' : (nat -> nat) -> stage -> comp -> gterm).
  Hypothesis Gr : cereg rho.
  Hypothesis HA : forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s).
  Hypothesis HB : forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
    glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x).
  Hypothesis HA' : forall xi s, glu l A (cenv_ren xi (cenv_shift s (cenv_shift tau rho)))
    (dcomp s (dcomp tau delta)) (PA' xi s) (EA' xi s).
  Hypothesis HB' : forall xi s x,
    cper A (cenv_ren xi (cenv_shift s (cenv_shift tau rho))) (dcomp s (dcomp tau delta)) x x ->
    glu l B (ccons x (cenv_ren xi (cenv_shift s (cenv_shift tau rho)))) (dcomp s (dcomp tau delta))
      (PB' xi s x) (EB' xi s x).

  Let Rs xi s : cereg (cenv_ren xi (cenv_shift s rho)) := cereg_ren xi _ (cereg_shift s _ Gr).
  Let Rs' xi s : cereg (cenv_ren xi (cenv_shift s (cenv_shift tau rho))) :=
    cereg_ren xi _ (cereg_shift s _ (cereg_shift tau _ Gr)).

  Let Er xi s1 s2 : seq s1 (dcomp s2 tau) ->
    ceenv (cenv_ren xi (cenv_shift s1 rho)) (cenv_ren xi (cenv_shift s2 (cenv_shift tau rho))).
  Proof.
    intros Hs; apply ceenv_ren.
    exact (ceenv_trans _ _ _ (ceenv_shift_seq _ _ _ Gr Hs) (ceenv_sym _ _ (ceenv_shift_comp _ _ _ Gr))).
  Qed.

  Let Ed s1 s2 : seq s1 (dcomp s2 tau) -> seq (dcomp s1 delta) (dcomp s2 (dcomp tau delta)).
  Proof.
    intros Hs; exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ Hs (seq_refl _)) (dcomp_assoc _ _ _)).
  Qed.

  Lemma gstage_dom xi s1 s2 : seq s1 (dcomp s2 tau) ->
    gty_same (PA xi s1) (PA' xi s2) /\ gtm_same (EA xi s1) (EA' xi s2).
  Proof.
    intros Hs; exact (glu_irrel _ _ _ _ _ _ _ _ (glu_ext _ _ _ _ _ _ _ _ (Rs _ _) (Rs' _ _) (Er _ _ _ Hs) (Ed _ _ Hs) (HA xi s1))
      (HA' xi s2) (Rs' _ _)).
  Qed.

  Lemma gstage_cper xi s1 s2 x : seq s1 (dcomp s2 tau) ->
    cper A (cenv_ren xi (cenv_shift s2 (cenv_shift tau rho))) (dcomp s2 (dcomp tau delta)) x x ->
    cper A (cenv_ren xi (cenv_shift s1 rho)) (dcomp s1 delta) x x.
  Proof.
    intros Hs; apply cper_eenv; [exact (Rs' _ _) | exact (Rs _ _) | exact (ceenv_sym _ _ (Er _ _ _ Hs)) | exact (seq_sym _ _ (Ed _ _ Hs))].
  Qed.

  Lemma gstage_cod xi s1 s2 x : seq s1 (dcomp s2 tau) ->
    cper A (cenv_ren xi (cenv_shift s2 (cenv_shift tau rho))) (dcomp s2 (dcomp tau delta)) x x ->
    gty_same (PB xi s1 x) (PB' xi s2 x) /\ gtm_same (EB xi s1 x) (EB' xi s2 x).
  Proof.
    intros Hs Hx; pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
    assert (D := HB xi s1 x (gstage_cper _ _ _ _ Hs Hx)).
    refine (glu_irrel _ _ _ _ _ _ _ _ (glu_ext _ _ _ _ _ _ _ _ _ _ _ (Ed _ _ Hs) D) (HB' xi s2 x Hx) _).
    - exact (cereg_ccons _ _ Rx (Rs _ _)).
    - exact (cereg_ccons _ _ Rx (Rs' _ _)).
    - exact (ceenv_ccons _ _ _ _ (comp_eq_refl x) (Er _ _ _ Hs)).
    - exact (cereg_ccons _ _ Rx (Rs' _ _)).
  Qed.

  (** An argument glued at [EA]'s stage [s], after a later stage. *)
  Lemma gout_dsubst xi s Delta T b x :
    gout EA' xi s Delta T b x -> gout EA xi (dcomp s tau) Delta T b x.
  Proof.
    intros H t; apply (proj2 (gstage_dom xi _ (dcomp t s) (seq_sym _ _ (dcomp_assoc _ _ _)))).
    exact (H t).
  Qed.

  (** An argument at the identity stage, restaged. *)
  Lemma gout_stage xi Delta T b x : creg x -> gout EA xi dvar Delta T b x ->
    gout EA' xi dvar (dctx tau Delta) (ty_dsubst tau T) (tm_dsubst tau b) (comp_shift tau x).
  Proof.
    intros Rx H t; rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
    assert (H1 := H (dcomp t tau)).
    assert (Hs : seq (dcomp (dcomp t tau) dvar) (dcomp (dcomp t dvar) tau)).
    { exact (seq_trans _ _ _ (dcomp_id_r _) (dcomp_seq _ _ _ _ (seq_sym _ _ (dcomp_id_r _)) (seq_refl _))). }
    apply (proj2 (gstage_dom xi _ _ Hs)) in H1.
    exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ (HA' xi (dcomp t dvar)) (Rs' _ _)
      (creg_shift _ _ (creg_shift _ _ Rx)) (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ Rx)) H1).
  Qed.

  (** A [gfam] restaged. *)
  Lemma gfam_dsubst Gamma T1 T2 :
    gfam A rho delta PA EA PB Gamma T1 T2 ->
    gfam A (cenv_shift tau rho) (dcomp tau delta) PA' EA' PB' (dctx tau Gamma) (ty_dsubst tau T1) (ty_dsubst tau T2).
  Proof.
    intros [Ht Hf]; split; [exact (gty_rel_dsubst _ _ _ _ _ _ Gr Ht) |]; intros s xi Delta Hxi Wd.
    rewrite dctx_comp in Hxi; rewrite !ty_dsubst_comp.
    destruct (Hf (dcomp s tau) xi Delta Hxi Wd) as [H1 H2]; split.
    - exact (proj1 (proj1 (gstage_dom xi _ s (seq_refl _)) _ _) H1).
    - intros b x Hx Hb Hy.
      refine (proj1 (proj1 (gstage_cod xi _ s x (seq_refl _) Hx) _ _) (H2 b x (gstage_cper _ _ _ _ (seq_refl _) Hx) _ Hy)).
      exact (gout_dsubst _ _ _ _ _ _ Hb).
  Qed.
End Stage.

(** * Two parts of one closure *)

Section Unique.
  Variables (l : nat) (A B : ty) (rho : cenv) (delta : stage)
    (PA : (nat -> nat) -> stage -> gtype) (EA : (nat -> nat) -> stage -> gterm)
    (PB : (nat -> nat) -> stage -> comp -> gtype) (EB : (nat -> nat) -> stage -> comp -> gterm)
    (Gamma : list ty) (T1 T2 S1 S2 : ty).
  Hypothesis Gr : cereg rho.
  Hypothesis HA : forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s).
  Hypothesis HB : forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
    glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x).
  Hypothesis Hf : gfam A rho delta PA EA PB Gamma T1 T2.
  Hypothesis Hg : gfam A rho delta PA EA PB Gamma S1 S2.

  Let Rs xi s : cereg (cenv_ren xi (cenv_shift s rho)) := cereg_ren xi _ (cereg_shift s _ Gr).

  Lemma gfam_dom_eq s xi Delta : ren_ok xi (dctx s Gamma) Delta -> wf_ctx [] Delta ->
    ty_eq [] Delta (ty_ren xi (ty_dsubst s T1)) (ty_ren xi (ty_dsubst s S1)).
  Proof.
    intros Hxi Wd.
    exact (tyof_unique _ _ _ _ _ _ _ _ (Rs _ _) (ceenv_refl _) (seq_refl _)
      (glu_tyof _ _ _ _ _ _ _ (HA _ _) (Rs _ _) _ _ (proj1 (proj2 Hf _ _ _ Hxi Wd)))
      (glu_tyof _ _ _ _ _ _ _ (HA _ _) (Rs _ _) _ _ (proj1 (proj2 Hg _ _ _ Hxi Wd)))).
  Qed.

  (** An argument glued at one's first part is glued at the other's. *)
  Lemma gout_dom_conv s xi Delta b x : ren_ok xi (dctx s Gamma) Delta -> wf_ctx [] Delta ->
    gout EA xi s Delta (ty_ren xi (ty_dsubst s S1)) b x ->
    gout EA xi s Delta (ty_ren xi (ty_dsubst s T1)) b x.
  Proof.
    intros Hxi Wd H t; specialize (H t); rewrite !ty_dsubst_ren in H |- *.
    rewrite !ty_dsubst_comp in H |- *.
    assert (Hxi' : ren_ok xi (dctx (dcomp t s) Gamma) (dctx t Delta)).
    { pose proof (ren_ok_dsubst t _ _ _ Hxi) as H0; rewrite dctx_comp in H0; exact H0. }
    pose proof (gfam_dom_eq (dcomp t s) xi _ Hxi' (wf_ctx_dsubst t _ Wd)) as EQ.
    exact (glu_tm_ty _ _ _ _ _ _ _ _ _ _ _ (HA xi (dcomp t s)) (Rs _ _) H (TE_sym _ _ _ _ EQ)).
  Qed.

  (** Second parts are equal once an argument is put in. *)
  Lemma gfam_cod_eq s xi Delta b x : ren_ok xi (dctx s Gamma) Delta -> wf_ctx [] Delta ->
    cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
    gout EA xi s Delta (ty_ren xi (ty_dsubst s S1)) b x ->
    gtie Delta (ty_ren xi (ty_dsubst s S1)) b x ->
    ty_eq [] Delta (ty_subst1 b (ty_ren (up_ren xi) (ty_dsubst s T2)))
      (ty_subst1 b (ty_ren (up_ren xi) (ty_dsubst s S2))).
  Proof.
    intros Hxi Wd Hx Hb Hy.
    pose proof (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Hx)) (Rs xi s)) as R.
    exact (tyof_unique _ _ _ _ _ _ _ _ R (ceenv_refl _) (seq_refl _)
      (glu_tyof _ _ _ _ _ _ _ (HB _ _ _ Hx) R _ _ (proj2 (proj2 Hf _ _ _ Hxi Wd) b x Hx (gout_dom_conv _ _ _ _ _ Hxi Wd Hb) (gtie_ty _ _ _ _ _ (TE_sym _ _ _ _ (gfam_dom_eq _ _ _ Hxi Wd)) Hy)))
      (glu_tyof _ _ _ _ _ _ _ (HB _ _ _ Hx) R _ _ (proj2 (proj2 Hg _ _ _ Hxi Wd) b x Hx Hb Hy))).
  Qed.
End Unique.

(** * Later stages of a closure *)

Lemma ceenv_stage_dvar xi t rho : cereg rho ->
  ceenv (cenv_ren xi (cenv_shift dvar (cenv_shift t rho))) (cenv_shift t (cenv_ren xi (cenv_shift dvar rho))).
Proof. exact (ceenv_kripke_shift xi dvar t rho). Qed.

Lemma seq_stage_dvar t delta : seq (dcomp dvar (dcomp t delta)) (dcomp t (dcomp dvar delta)).
Proof.
  exact (seq_trans _ _ _ (dcomp_id_l _) (dcomp_seq _ _ _ _ (seq_refl _) (seq_sym _ _ (dcomp_id_l _)))).
Qed.

Lemma cper_stage A xi t rho delta x : cereg rho ->
  cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
  cper A (cenv_ren xi (cenv_shift dvar (cenv_shift t rho))) (dcomp dvar (dcomp t delta))
    (comp_shift t x) (comp_shift t x).
Proof.
  intros Gr Hx; pose proof (cper_shift _ _ _ _ _ t (cereg_ren xi _ (cereg_shift dvar _ Gr)) Hx) as H.
  refine (cper_eenv _ _ _ _ _ _ _ _ _ (ceenv_sym _ _ (ceenv_stage_dvar xi t rho Gr)) (seq_sym _ _ (seq_stage_dvar t delta)) H).
  - exact (cereg_shift t _ (cereg_ren xi _ (cereg_shift dvar _ Gr))).
  - exact (cereg_ren xi _ (cereg_shift dvar _ (cereg_shift t _ Gr))).
Qed.

(** [gout] at a family's relation is [gl] at its closure. *)
Lemma gl_of_gout l A rho delta PA EA xi s Delta T b x : cereg rho ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  gout EA xi s Delta T b x -> gl l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) Delta T b x.
Proof.
  intros Gr HA H t; exists (PA xi (dcomp t s)), (EA xi (dcomp t s)); split; [| exact (H t)].
  exact (glu_ext _ _ _ _ _ _ _ _ (cereg_ren xi _ (cereg_shift (dcomp t s) _ Gr))
    (cereg_shift t _ (cereg_ren xi _ (cereg_shift s _ Gr))) (ceenv_ren_shift xi t s rho Gr) (dcomp_assoc _ _ _)
    (HA xi (dcomp t s))).
Qed.

(** [gl] at a family's closure is [gout] at its relation. *)
Lemma gout_of_gl l A rho delta PA EA xi s Delta T b x : cereg rho ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  gl l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) Delta T b x -> gout EA xi s Delta T b x.
Proof.
  intros Gr HA H t; destruct (H t) as (P & E & D & He).
  assert (D' := glu_ext _ _ _ _ _ _ _ _ (cereg_shift t _ (cereg_ren xi _ (cereg_shift s _ Gr)))
    (cereg_ren xi _ (cereg_shift (dcomp t s) _ Gr)) (ceenv_sym _ _ (ceenv_ren_shift xi t s rho Gr))
    (seq_sym _ _ (dcomp_assoc _ _ _)) D).
  exact (proj1 (proj2 (glu_irrel _ _ _ _ _ _ _ _ D' (HA xi (dcomp t s)) (cereg_ren xi _ (cereg_shift (dcomp t s) _ Gr))) _ _ _ _) He).
Qed.

(** * Examples *)

(** Parts with a [gfam] have their first part equal to itself. *)
Example gfam_dom_eq_self l A rho delta PA EA PB Gamma T1 T2 : cereg rho ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  gfam A rho delta PA EA PB Gamma T1 T2 -> wf_ctx [] Gamma -> ty_eq [] Gamma T1 T1.
Proof.
  intros Gr HA Hf Wd.
  assert (Hxi0 : ren_ok (fun n => n) (dctx dvar Gamma) Gamma) by (rewrite dctx_id; apply ren_ok_id).
  pose proof (gfam_dom_eq l A rho delta PA EA PB Gamma T1 T2 T1 T2 Gr HA Hf Hf dvar _ _ Hxi0 Wd) as H.
  rewrite ty_ren_id, ty_dsubst_id in H; exact H.
Qed.
