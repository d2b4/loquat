(** A term glued at the circle (GluingS1.v's [gs1]) to a stuck composition [RHcom] and tied to
    it (GluingTie.v's [gtie]) equals a composition whose tube and base are glued to the reading's
    ([gs1_stuck_parts]), as in C3. Here they are also tied to the reading's
    ([gtie_stuck_base], [gtie_stuck_tube]): the term's tie at the identity stage relates the
    composition's reading to the term's, both stuck there, since a composition whose directions
    agree is related at the circle to nothing ([s1per_hcom_diag]); so the parts' readings are
    related, and a well-typed part is tied to its own evaluation (GluingTieEval.v). Part
    (n4d7b3a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, after C3's GluingS1indFill.v ([gs1_hcom_inv], CartesianCircle), which
    has no ties; C4's [gs1] reads the composition's cofibration up to entailment.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export GluingTieEval GluingS1 GluingTieMove.
From Loquat.CartesianUniverses Require Import NbeKanS1Read NbeSemS1 NbeElPrem NbeSbS1 GluingEnvModel
  NbeSemComplete Presupposition.
Import ListNotations.

(** * The circle in the model *)

(** A composition whose directions agree is not related at the circle. *)
Lemma s1per_hcom_diag c c' r a : s1per c c' -> chcom c r r a -> False.
Proof.
  intros P; revert r a; induction P as [c c' t Hn | c c' r0 r0' a0 a0' Hc Hc' _ _ _ _ _ _ _ _ _ _ IH _ _ _];
    intros r a Hr.
  - exact (crnf_chcom _ _ _ _ _ Hn Hr).
  - destruct (chcom_unique _ _ _ _ _ _ _ Hc Hr) as (<- & E & <-).
    exact (IH _ _ (s1coh_diag c r0 r0' a0 dvar ltac:(rewrite E; reflexivity)) r0 a0 Hr).
Qed.

(** The circle is equal to itself at any environments and stages. *)
Lemma cteq_s1 l rho delta rho' delta' : cteq l TS1 rho delta TS1 rho' delta'.
Proof. exists s1_rel; apply teq_s1; intros c c'; reflexivity. Qed.

(** A tie at the circle moves along computations related at every stage. *)
Lemma gtie_s1_move Gamma u c c' : creg c -> creg c' ->
  (forall s, s1per (comp_shift s c) (comp_shift s c')) -> gtie Gamma TS1 u c -> gtie Gamma TS1 u c'.
Proof.
  intros Rc Rc' S Y.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as G.
  refine (gtie_move _ _ TS1 (cenv_id Gamma) dvar _ _ _ G _ _ Y).
  - intros tau xi D _ _; exists 0; exact (cteq_s1 _ _ _ _ _).
  - apply (cper_every_fam 0 _ _ _ TS1 (cenv_id Gamma) dvar _ _ G G (fun xi sigma => cteq_s1 _ _ _ _ _)).
    apply (proj2 (cper_s1_iff _ _ _ _ G)); exact (conj Rc (conj Rc' S)).
Qed.

(** * A stuck composition *)

Section Stuck.

Variables (Delta : list ty) (u : tm) (X : comp) (r r' : dim) (a : cof).
Hypotheses (HD : wf_ctx [] Delta) (RX : creg X) (Hc : chcom X r r' a) (Y : gtie Delta TS1 u X).

Let G : cereg (cenv_id Delta) := cereg_cenv_ctx Delta (fun k => k).

(** The term's reading is the composition's, so its directions differ. *)
Lemma stuck_dims : r <> r'.
Proof.
  intros E; subst r'.
  destruct (proj1 (cper_s1_iff _ _ _ _ G) (gtie_id _ _ _ _ HD RX Y)) as (_ & _ & S).
  pose proof (S dvar) as S0.
  exact (s1per_hcom_diag _ _ _ _ (s1per_trans _ _ _ (s1per_sym _ _ S0) S0) Hc).
Qed.

Hypothesis (H : gs1 Delta u X).

(** The term equals a composition whose tube and base are glued to the reading's. *)
Theorem gs1_stuck_parts : exists t b,
  decide [] a = false /\ tm_eq [] Delta u (com TS1 r r' a t b) TS1 /\ kan_ok [] Delta TS1 r r' a t b /\
  (forall theta, decide [] (csubst theta (cshift a)) = true ->
     gs1 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (comp_shift theta (chtube X))) /\
  (forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (comp_shift sigma (chbase X))).
Proof.
  inversion H as [? ? ? t0 Hn | ? ? ? r1 r1' a1 a0 t b Hc1 Ha Ea1 Ea0 Hu Ht Hb]; subst.
  - destruct (crnf_chcom _ _ _ _ _ Hn Hc).
  - destruct (chcom_unique _ _ _ _ _ _ _ Hc1 Hc) as (-> & -> & ->).
    (* The composition's cofibration [a0] is the reading's [a] up to entailment. *)
    pose proof (proj2 (tm_eq_has_ty _ _ _ _ _ Hu)) as Hcom.
    destruct (com_inv _ _ _ _ _ _ _ _ _ Hcom) as (HA & Ht0 & Hb0 & Htb0).
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht0 _ (cof_le_swap_shift [] _ _ Ea1)) as Ht1.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ Htb0 _ (cof_le_swap [] _ _ Ea1)) as Htb1.
    assert (HK : kan_ok [] Delta TS1 r r' a t b) by exact (conj HA (conj Ht1 (conj Hb0 Htb1))).
    exists t, b; split; [exact Ha | split; [| split; [exact HK | split; [exact Ht | exact Hb]]]].
    refine (E_trans _ _ _ _ _ _ Hu _).
    exact (E_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcom (TE_refl _ _ _ HA) (Entailment.E_refl _ _) (Entailment.E_refl _ _)
      Ea0 Ea1 (Typing.E_refl _ _ _ _ Ht0) (Typing.E_refl _ _ _ _ Hb0)).
Qed.

Variables (t b : tm).
Hypotheses (Ha : decide [] a = false) (Hu : tm_eq [] Delta u (com TS1 r r' a t b) TS1)
  (HK : kan_ok [] Delta TS1 r r' a t b).

Let C := ceval (com TS1 r r' a t b) (cenv_id Delta) dvar.

(** At the identity stage, the composition is off its cofibration and a trivial direction. *)
Let Er : dsubst (dcomp dvar dvar) r <> dsubst (dcomp dvar dvar) r'.
Proof. change (dsubst dvar r <> dsubst dvar r'); rewrite !dsubst_id; exact stuck_dims. Qed.

Let Ea : ~ Semantics.sat (dcomp dvar dvar) a.
Proof.
  change (~ Semantics.sat dvar a); intros Hs.
  rewrite <- (csubst_id a), (proj2 (decide_csubst _ _) Hs) in Ha; discriminate.
Qed.

(** The composition's reading at the identity is stuck and related to the term's. *)
Lemma stuck_com_parts : s1parts C r a (chtube X) (chbase X) a.
Proof.
  pose proof (gtie_id _ _ _ _ HD RX Y) as P1.
  pose proof (csem_at_env _ _ _ _ Hu) as P2.
  pose proof (cper_s1_s1per _ _ _ _ G (cper_trans _ _ _ _ _ _ G (cper_sym _ _ _ _ _ G P2) P1)) as S.
  pose proof (s1_chcom r r' a t b (cenv_id Delta) dvar dvar Er Ea) as Hcc.
  change (chcom C (dsubst dvar r) (dsubst dvar r') (csubst dvar a)) in Hcc; rewrite !dsubst_id, csubst_id in Hcc.
  exact (s1parts_s1per _ _ _ _ _ _ S Hcc Hc).
Qed.

(** The base is tied to the reading's. *)
Theorem gtie_stuck_base : gtie Delta TS1 b (chbase X).
Proof.
  destruct stuck_com_parts as (_ & _ & Hb & _).
  assert (Hb0 : has_ty [] Delta b TS1) by exact (proj1 (proj2 (proj2 HK))).
  pose proof (creg_eval b _ dvar G) as Rb.
  pose proof (proj2 (creg_tube_base _ RX)) as RXb.
  refine (gtie_s1_move _ _ _ _ Rb RXb _ (gtie_eval _ _ _ HD Hb0)).
  intros s.
  pose proof (s1_c1_hbase r r' a t b (cenv_id Delta) dvar G dvar Er Ea s) as L.
  exact (s1per_move _ _ _ _ (creg_mono _ (creg_shift _ _ Rb)) (creg_mono _ (creg_shift _ _ RXb)) L
    (c1cof_comp_eq _ _ (comp_eq_refl _)) (Hb s)).
Qed.

(** The tube is tied to the reading's where the cofibration holds. *)
Theorem gtie_stuck_tube s x : Semantics.sat s a ->
  gtie (dctx s Delta) TS1 (tm_dsubst (dscons x s) t) (comp_shift (dscons x s) (chtube X)).
Proof.
  intros Hs.
  destruct stuck_com_parts as (_ & Ht & _ & _).
  pose proof (wf_ctx_dsubst s _ HD) as HG1.
  assert (Hv : has_ty [] (dctx s Delta) (tm_dsubst (dscons x s) t) TS1).
  { pose proof (has_ty_inst _ _ _ _ (dscons x s) (proj1 (proj2 HK))) as P; rewrite dctx_dscons_dshift in P; apply P.
    intros c [<- | []]; apply sat_entails_nil, (proj2 (Semantics.sat_cshift _ _)); exact Hs. }
  pose proof (cereg_cenv_ctx (dctx s Delta) (fun k => k)) as G1.
  pose proof (cereg_shift s _ G) as Gs.
  (* The tube's instance reads as the composition's tube at [s] and [x]. *)
  set (Tt := ctube t (cenv_id Delta) dvar s x).
  assert (RT : creg Tt) by (apply creg_eval, Gs).
  pose proof (cper_csim_r _ _ _ _ _ _ Tt G1 (creg_eval _ _ _ G1) RT (csim_refl _) (csim_dsubst _ _ _)
    (cper_env_stage s Delta _ _ HD Hv)) as Q.
  destruct (proj1 (cper_s1_iff _ _ _ _ G1) Q) as (R1 & _ & S1).
  pose proof (proj1 (creg_tube_base _ RX)) as RXt.
  refine (gtie_s1_move _ _ _ _ R1 (creg_shift _ _ RXt) _ (gtie_eval _ _ _ HG1 Hv)).
  intros s'; refine (s1per_trans _ _ _ (S1 s') _).
  (* That tube is related to the reading's at every later stage. *)
  pose proof (Ht (dcomp s' s) (dsubst s' x) (sat_later _ _ _ Hs)) as W.
  pose proof (s1_c1_htube r r' a t b (cenv_id Delta) dvar G dvar Er Ea (dcomp s' s) (dsubst s' x)) as L.
  refine (s1per_move _ _ _ _ (creg_mono _ (creg_shift _ _ RT)) (creg_mono _ (creg_shift _ _ (creg_shift _ _ RXt)))
    _ _ W).
  - exact (c1cof_trans _ _ _ L (c1cof_comp_eq _ _ (comp_eq_sym _ _ (ctube_shift t _ dvar G s' s x)))).
  - refine (c1cof_comp_eq _ _ (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_shift_comp _ _ _ RXt) _))).
    apply comp_eq_shift_seq; [exact RXt | intros [| n]; reflexivity].
Qed.

End Stuck.

(** * Examples *)

(** No composition from the first dimension to itself is related to itself at the circle. *)
Example s1per_hcom_diag_var c a : chcom c (dvar 0) (dvar 0) a -> ~ s1per c c.
Proof. intros Hc S; exact (s1per_hcom_diag _ _ _ _ S Hc). Qed.

(** The circle's [base] is tied to its evaluation. *)
Example gtie_base_s1 : gtie [] TS1 tbase (ceval tbase (cenv_id []) dvar).
Proof. apply gtie_eval; [constructor | apply T_base; constructor]. Qed.
