(** The Kan clause at the codes of Π and Σ types in C4's completeness
    model (C4's Norm, part (n3d8h3c6c), docs/plans/c4-norm.md). The
    clause reduces to the predicate at the abstraction of the code's own
    decoding ([ucl_code], by NbeKanSame.v's [ckan_rel_abs_same]). That
    abstraction is a Π or Σ type of decodings of its slots, Kan against
    every right side by NbeKanPiAny.v's [ckan_at_pi_any] and
    NbeKanSigmaAny.v's [ckan_at_sigma_any] where each slot, at every pair
    reached along the line, is related at [TU l]. A slot at such a pair
    computes as its part at a pair reached from the code's environment
    ([slots_reach]; NbeSlotCof.v), where the part's judgment relates it.

    Source: Written here, after NbeKanCon.v's [ucl_con] and
    NbeKanUGlueOff.v's [ucl_glue_off]; C3 (CartesianCircle) has no
    universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanSigmaAny,
    CartesianUniverses.NbeSlotCof, CartesianUniverses.NbeAbsSlots, CartesianUniverses.NbeAbsMove,
    CartesianUniverses.NbeReach, CartesianUniverses.NbeKanSame,
    CartesianUniverses.NbeKanRel, CartesianUniverses.NbeKanCof,
    CartesianUniverses.NbeKanU, CartesianUniverses.NbeKanBool,
    CartesianUniverses.NbeKanLeftSubst, CartesianUniverses.NbeKanFill,
    CartesianUniverses.NbeCtx, CartesianUniverses.NbeSemCodes,
    CartesianUniverses.NbeSemElCodes, CartesianUniverses.NbeSemForm,
    CartesianUniverses.NbeSubst, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbePerLaws, CartesianUniverses.NbeNeApp,
    CartesianUniverses.NbeSemDsubst,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianUniverses Require Export NbeKanSigmaAny.
From Loquat.CartesianUniverses Require Import NbeSlotCof NbeAbsSlots NbeAbsMove NbeReach NbeKanSame NbeKanRel NbeKanCof NbeKanU
  NbeKanBool NbeKanLeftSubst NbeKanFill NbeCtx NbeSemCodes NbeSemElCodes NbeSemForm NbeSubst NbeSubstWk NbePerLaws
  NbeNeApp NbeSemDsubst.
Import ListNotations.

(** * Moves *)

Lemma slots_cof_seq ctx j A E E' rho d d' : ceenv E E' -> seq d d' ->
  slots_cof ctx j A E rho d -> slots_cof ctx j A E' rho d'.
Proof.
  intros QE Qd H k t Hk; unfold slot_cof.
  refine (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ QE) (seq_sym _ _ Qd))) _).
  exact (ccof_trans _ _ _ (H k t Hk) (ccof_comp_eq _ _ (comp_eq_eval _ _ _ _ _ (ceenv_refl _) Qd))).
Qed.

(** Decodings of cofinal computations relate the same values. *)
Lemma cper_el_cof x t E rho d e e' : cereg E -> cereg rho -> ccof (ceval x E d) (ceval t rho d) ->
  cper (TEl x) E d e e' -> cper (TEl t) rho d e e'.
Proof.
  intros GE Gr C (l & R & D0 & H).
  pose proof (teq_abs l (TEl x) E d (TEl x) E d R D0 GE GE (TEl t) rho Gr (ccof_sym _ _ C)) as D1.
  exact (proj2 (cper_iff l _ _ _ _ _ _ R e e' Gr GE D1) H).
Qed.

(** * The slots at the pairs reached *)

Section Reach.

Variables (l : nat) (a b : tm) (R : cenv) (D : stage) (A0 : ty) (u v : comp).
Hypotheses (G : cereg R) (Ru : creg u) (Rv : creg v)
  (Hp0 : nth_error (ty_parts [] A0) 0 = Some (tm_dsubst D a))
  (Hp1 : nth_error (ty_parts [] A0) 1 = Some (lam (tm_dsubst D b)))
  (HA : forall R1 D1, kreach R R D R1 R1 D1 -> exists c, cper (TU l) R D (ceval a R1 D1) c)
  (HB : forall R1 D1 e, kreach R R D R1 R1 D1 -> cper (TEl a) R1 D1 e e ->
     exists c, cper (TU l) R D (ceval b (ccons e R1) D1) c).

Let E := abs_env u v (ty_parts [] A0) R.

Let GE : cereg E.
Proof. exact (cereg_abs_env _ _ _ _ Ru Rv G). Qed.

(** At a pair reached from the abstraction's environment, at every later
    stage and point, the slots compute as the parts at a pair reached
    from [R]. *)
Lemma slots_reach E1 E1' D1 : kreach E E dvar E1 E1' D1 -> forall s x,
  exists R1 D2, kreach R R D R1 R1 D2 /\ seq D2 (dcomp (dscons x (dcomp s D1)) D) /\
    slots_cof [] 2 A0 (cenv_shift s E1) R1 (dscons x (dcomp s D1)).
Proof.
  induction 1 as [| xi s0 E1 E1' D1 K IH | s0 E1 E1' D1 K IH]; intros s x.
  - exists (cenv_shift (dscons x s) R), (dcomp (dscons x s) D); split; [apply kreach_shift, kreach_refl | split].
    + apply dcomp_seq; [apply dscons_seq, seq_sym, dcomp_id_r | apply seq_refl].
    + refine (slots_cof_seq _ _ _ _ _ _ _ _ (ceenv_refl _) (dscons_seq _ _ _ (seq_sym _ _ (dcomp_id_r s))) _).
      exact (slots_com_el A0 R u v G Ru Rv s x).
  - destruct (IH (dcomp s s0) x) as (R1 & D2 & K2 & Q & S).
    destruct (kreach_reg _ _ _ _ _ _ GE GE K) as (G1 & _).
    destruct (kreach_reg _ _ _ _ _ _ G G K2) as (GR1 & _).
    assert (Qs : seq (dscons x (dcomp (dcomp s s0) D1)) (dscons x (dcomp s (dcomp s0 D1))))
      by (apply dscons_seq, dcomp_assoc).
    exists (cenv_ren xi (cenv_shift dvar R1)), (dcomp dvar D2); split; [apply kreach_ren, K2 | split].
    + refine (seq_trans _ _ _ (dcomp_id_l _) (seq_trans _ _ _ Q (dcomp_seq _ _ _ _ Qs (seq_refl _)))).
    + refine (slots_cof_seq _ _ _ _ _ _ _ _ _ _ (slots_cof_kripke _ _ _ _ _ _ xi dvar (cereg_shift _ _ G1) GR1 S)).
      * intros k; refine (comp_eq_trans _ _ _ _ (ceenv_ren_shift xi s s0 _ G1 k)).
        exact (ceenv_ren _ _ _ (ceenv_shift_dvar _ (cereg_shift _ _ G1)) k).
      * exact (seq_trans _ _ _ (dcomp_id_l _) Qs).
  - destruct (IH (dcomp s s0) x) as (R1 & D2 & K2 & Q & S).
    destruct (kreach_reg _ _ _ _ _ _ GE GE K) as (G1 & _).
    assert (Qs : seq (dscons x (dcomp (dcomp s s0) D1)) (dscons x (dcomp s (dcomp s0 D1))))
      by (apply dscons_seq, dcomp_assoc).
    exists R1, D2; split; [exact K2 | split].
    + exact (seq_trans _ _ _ Q (dcomp_seq _ _ _ _ Qs (seq_refl _))).
    + exact (slots_cof_seq _ _ _ _ _ _ _ _ (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G1)) Qs S).
Qed.

Corollary slots_reach_at E1 D1 x : kreach E E dvar E1 E1 D1 ->
  exists R1 D2, kreach R R D R1 R1 D2 /\ seq D2 (dcomp (dscons x D1) D) /\
    slots_cof [] 2 A0 E1 R1 (dscons x D1).
Proof.
  intros K; destruct (slots_reach _ _ _ K dvar x) as (R1 & D2 & K2 & Q & S).
  destruct (kreach_reg _ _ _ _ _ _ GE GE K) as (G1 & _).
  assert (Qd : seq (dscons x (dcomp dvar D1)) (dscons x D1)) by (apply dscons_seq, dcomp_id_l).
  exists R1, D2; split; [exact K2 | split].
  - exact (seq_trans _ _ _ Q (dcomp_seq _ _ _ _ Qd (seq_refl _))).
  - exact (slots_cof_seq _ _ _ _ _ _ _ _ (ceenv_shift_dvar _ G1) Qd S).
Qed.

(** A slot computing cofinally with a part related at [TU l] is
    related at [TU l]. *)
Lemma slot_part_univ zeta X t E2 d D2 c : cereg E2 -> creg X ->
  ccof X (ceval (tm_dsubst zeta t) E2 d) -> seq D2 (dcomp d zeta) ->
  cper (TU l) R D (ceval t E2 D2) c -> exists c', cper (TU l) E dvar X c'.
Proof.
  intros G2 RX C Q H0.
  pose proof (cper_l_eq _ _ _ _ _ _ G (creg_eval _ _ _ G2) (comp_eq_eval t _ _ _ _ (ceenv_refl _) Q) H0) as H1.
  pose proof (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ G2) (csim_dsubst_at _ _ _ _) H1) as H2.
  pose proof (cper_refl _ _ _ _ _ G H2) as H3.
  pose proof (cper_cof _ _ _ _ _ _ _ _ G G (cenv_cof_refl R) RX RX (ccof_sym _ _ C) (ccof_sym _ _ C) H3) as H4.
  exists X; exact (cper_univ_move _ _ _ E dvar _ _ H4).
Qed.

Lemma slot_reach_a E1 D1 x : kreach E E dvar E1 E1 D1 ->
  exists c, cper (TU l) E dvar (ceval (tslot [] 2) E1 (dscons x D1)) c.
Proof.
  intros K; destruct (slots_reach_at _ _ x K) as (R1 & D2 & K2 & Q & S).
  destruct (kreach_reg _ _ _ _ _ _ GE GE K) as (G1 & _).
  destruct (kreach_reg _ _ _ _ _ _ G G K2) as (GR1 & _).
  destruct (HA _ _ K2) as (c0 & H0).
  exact (slot_part_univ D _ a _ _ _ _ GR1 (creg_eval _ _ _ G1) (S 0 _ Hp0) Q H0).
Qed.

Lemma slot_reach_b E1 D1 x e : kreach E E dvar E1 E1 D1 ->
  cper (TEl (tslot [] 2)) E1 (dscons x D1) e e ->
  exists c, cper (TU l) E dvar (ceval (tslot [true] 3) (ccons e E1) (dscons x D1)) c.
Proof.
  intros K He; destruct (slots_reach_at _ _ x K) as (R1 & D2 & K2 & Q & S).
  destruct (kreach_reg _ _ _ _ _ _ GE GE K) as (G1 & _).
  destruct (kreach_reg _ _ _ _ _ _ G G K2) as (GR1 & _).
  destruct (cper_reg _ _ _ _ _ He) as (Re & _).
  pose proof (cper_el_cof _ _ _ _ _ _ _ G1 GR1 (S 0 _ Hp0) He) as He1.
  assert (He2 : cper (TEl a) R1 D2 e e).
  { exact (proj1 (cper_ty_dsubst_seq (TEl a) D _ _ _ _ _ GR1 (seq_sym _ _ Q)) He1). }
  destruct (HB _ _ _ K2 He2) as (c0 & H0).
  pose proof (slot_cof_lam _ _ _ _ _ _ _ G1 GR1 Re (S 1 _ Hp1)) as C.
  exact (slot_part_univ D _ b _ _ _ _ (cereg_ccons _ _ Re GR1) (creg_eval _ _ _ (cereg_ccons _ _ Re G1)) C Q H0).
Qed.

End Reach.

(** * The clause at a code from the predicate at its abstraction *)

Lemma ucl_code l t X R D : cereg R -> ccon t X ->
  (forall u v A' rho', creg u -> creg v -> cereg rho' ->
     ckan_at l (ty_abs [] 2 (ty_dsubst D X)) A' (abs_env u v (ty_parts [] (ty_dsubst D X)) R) rho' dvar) ->
  ucl (teq l) (ceval t R D).
Proof.
  intros G H K A1 d1 Hc A2 r2 d2 Hs u v A' r' Ru Rv G'.
  destruct (ccon_ccode_eq _ _ _ _ _ _ _ H Hc) as (-> & ->).
  assert (Hs2 : clsame X R D A2 r2 d2).
  { refine (clsame_trans _ _ _ X (cenv_shift dvar R) (dcomp dvar D) _ _ _ _
      (clsame_trans _ _ _ X (ccode_env (ceval t R D) dvar) (dcomp dvar D) _ _ _ _ Hs)).
    - apply clsame_eq; [exact G | apply cereg_shift, G | exact (ceenv_sym _ _ (ceenv_shift_dvar _ G)) |].
      exact (seq_sym _ _ (dcomp_id_l D)).
    - apply clsame_cof; [apply cereg_shift, G | apply cereg_code, creg_eval, G | | apply seq_refl].
      exact (cenv_cof_sym _ _ (cenv_cof_ccon _ _ _ _ _ G H)). }
  apply (proj1 (ckan_rel_abs_same _ _ _ _ _ _ _ Hs2 u v _ _ Ru Rv G')).
  assert (GX : cereg (abs_env u v (ty_parts [] (ty_dsubst D X)) R)) by exact (cereg_abs_env _ _ _ _ Ru Rv G).
  apply (proj1 (ckan_rel_iff _ _ _ _ _ _ GX G')).
  apply K; assumption.
Qed.

(** The Kripke clause from the clause at every pair of a stage and
    renaming. *)
Lemma ukel_code l t X rho delta : cereg rho -> ccon t X ->
  (forall xi s, ucl (teq l) (ceval t (cenv_ren xi (cenv_shift s rho)) (dcomp s delta))) ->
  ukel (teq l) (ceval t rho delta).
Proof.
  intros G _ H xi s.
  pose proof (cereg_ren xi _ (cereg_shift s _ G)) as Gs.
  refine (ucl_ext _ _ _ (creg_eval _ _ _ Gs) (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G)))
    (comp_eq_sym _ _ (comp_eq_eval_kripke _ _ _ _ _ G)) (H xi s)).
Qed.

(** * From the parts' judgments *)

Section Ctx.

Variables (phi : list cof) (Gamma : list ty) (l : nat).
Hypothesis (HG : csem_ctx phi Gamma).

Lemma reach_csub tau R D R1 R1' D1 : Instances.sat D phi -> cereg R ->
  csub_per Gamma D tau R tau R -> kreach R R D R1 R1' D1 ->
  Instances.sat D1 phi /\ cereg R1 /\ cereg R1' /\ csub_per Gamma D1 tau R1 tau R1'.
Proof.
  intros Hs G E K.
  induction K as [| xi sigma E1 E1' D1 _ (S1 & G1 & G1' & E1a) | s E1 E1' D1 _ (S1 & G1 & G1' & E1a)].
  - exact (conj Hs (conj G (conj G E))).
  - exact (csem_kripke _ _ _ _ _ _ _ xi sigma HG S1 G1 G1' E1a).
  - destruct (csem_kripke _ _ _ _ _ _ _ (fun n => n) s HG S1 G1 G1' E1a) as (S2 & G2 & G2' & E2).
    split; [exact S2 | split; [apply cereg_shift, G1 | split; [apply cereg_shift, G1' |]]].
    refine (csub_per_ext _ (dcomp s D1) _ _ _ _ _ _ _ G2 (cereg_shift _ _ G1) G2' (cereg_shift _ _ G1') _ _ (seq_refl _) E2);
      apply ceenv_ren_id.
Qed.

(** The clause at a code whose instances read types, from the predicate
    at their abstractions under the environments related to themselves. *)
Lemma csem_kan_code c (X : (nat -> tm) -> ty) : (forall tau, ccon (tm_subst tau c) (X tau)) ->
  (forall tau R D u v A' rho', Instances.sat D phi -> cereg R -> csub_per Gamma D tau R tau R ->
     creg u -> creg v -> cereg rho' ->
     ckan_at l (ty_abs [] 2 (ty_dsubst D (X tau))) A' (abs_env u v (ty_parts [] (ty_dsubst D (X tau))) R) rho' dvar) ->
  csem_kan phi Gamma l c.
Proof.
  intros HX K delta tau rho tau' rho' Hs G G' E.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs) G G' E) as E0.
  apply (ukel_code _ _ (X tau)); [exact G | apply HX |].
  intros xi s.
  destruct (csem_kripke _ _ _ _ _ _ _ xi s HG Hs G G E0) as (S1 & G1 & _ & E1).
  apply (ucl_code _ _ (X tau)); [exact G1 | apply HX |].
  intros u v A' rho1 Ru Rv G2; exact (K _ _ _ _ _ _ _ S1 G1 E1 Ru Rv G2).
Qed.

End Ctx.

Section Parts.

Variables (phi : list cof) (Gamma : list ty) (l : nat) (a b : tm).
Hypotheses (Ha : csem_tm_eq phi Gamma a a (TU l)) (Hb : csem_tm_eq phi (TEl a :: Gamma) b b (TU l)).

Lemma ucl_parts_reach tau R D : Instances.sat D phi -> cereg R -> csub_per Gamma D tau R tau R ->
  (forall R1 D1, kreach R R D R1 R1 D1 -> exists c, cper (TU l) R D (ceval (tm_subst tau a) R1 D1) c) /\
  (forall R1 D1 e, kreach R R D R1 R1 D1 -> cper (TEl (tm_subst tau a)) R1 D1 e e ->
     exists c, cper (TU l) R D (ceval (tm_subst (up tau) b) (ccons e R1) D1) c).
Proof.
  intros Hs G E; split.
  - intros R1 D1 K; destruct (reach_csub _ _ (proj1 (proj1 Ha)) _ _ _ _ _ _ Hs G E K) as (S1 & G1 & _ & E1).
    pose proof (proj2 Ha _ _ _ _ _ S1 G1 G1 E1) as H; cbn [ty_subst] in H.
    eexists; exact (cper_univ_move _ _ _ R D _ _ H).
  - intros R1 D1 e K He; destruct (reach_csub _ _ (proj1 (proj1 Ha)) _ _ _ _ _ _ Hs G E K) as (S1 & G1 & _ & E1).
    pose proof (csub_per_up _ _ _ _ _ _ (TEl a) _ _ G1 G1 E1 He) as E2.
    destruct (cper_reg _ _ _ _ _ He) as (Re & _).
    pose proof (proj2 Hb _ _ _ _ _ S1 (cereg_ccons _ _ Re G1) (cereg_ccons _ _ Re G1) E2) as H; cbn [ty_subst] in H.
    eexists; exact (cper_univ_move _ _ _ R D _ _ H).
Qed.

Theorem csem_kan_cpi : csem_kan phi Gamma l (cpi a b).
Proof.
  apply (csem_kan_code _ _ _ (proj1 (proj1 Ha)) _ (fun tau => TPi (TEl (tm_subst tau a)) (TEl (tm_subst (up tau) b))));
    [intros tau n R D; reflexivity |].
  intros tau R D u v A' rho1 Hs G E Ru Rv G2.
  destruct (ucl_parts_reach _ _ _ Hs G E) as (UA & UB).
  set (X := TPi (TEl (tm_subst tau a)) (TEl (tm_subst (up tau) b))).
  apply (ckan_at_pi_any l l (tslot [] 2) (tslot [true] 3) _ _ dvar (cereg_abs_env _ _ _ _ Ru Rv G) G2).
  - intros E2 D2 x K; exact (slot_reach_a l _ _ D (ty_dsubst D X) u v G Ru Rv eq_refl UA _ _ _ K).
  - intros E2 D2 x e K He; exact (slot_reach_b l _ _ _ D (ty_dsubst D X) u v G Ru Rv eq_refl eq_refl UB _ _ _ _ K He).
Qed.

Theorem csem_kan_csigma : csem_kan phi Gamma l (csigma a b).
Proof.
  apply (csem_kan_code _ _ _ (proj1 (proj1 Ha)) _ (fun tau => TSigma (TEl (tm_subst tau a)) (TEl (tm_subst (up tau) b))));
    [intros tau n R D; reflexivity |].
  intros tau R D u v A' rho1 Hs G E Ru Rv G2.
  destruct (ucl_parts_reach _ _ _ Hs G E) as (UA & UB).
  set (X := TSigma (TEl (tm_subst tau a)) (TEl (tm_subst (up tau) b))).
  apply (ckan_at_sigma_any l l (tslot [] 2) (tslot [true] 3) _ _ dvar (cereg_abs_env _ _ _ _ Ru Rv G) G2).
  - intros E2 D2 x K; exact (slot_reach_a l _ _ D (ty_dsubst D X) u v G Ru Rv eq_refl UA _ _ _ K).
  - intros E2 D2 x e K He; exact (slot_reach_b l _ _ _ D (ty_dsubst D X) u v G Ru Rv eq_refl eq_refl UB _ _ _ _ K He).
Qed.

End Parts.

(** * Examples *)

(** The clause at the code of [bool → bool], from the parts' judgments. *)
Example csem_kan_cpi_bool phi Gamma l :
  csem_tm_eq phi Gamma (cbool l) (cbool l) (TU l) -> csem_tm_eq phi (TEl (cbool l) :: Gamma) (cbool l) (cbool l) (TU l) ->
  csem_kan phi Gamma l (cpi (cbool l) (cbool l)).
Proof. apply csem_kan_cpi. Qed.
