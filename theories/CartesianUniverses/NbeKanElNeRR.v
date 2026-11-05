(** The right side's composition at two decodings whose code lines read
    neutral codes alike, in C4's completeness model (C4's Norm, part
    (n3d8h1c2a), docs/plans/c4-norm.md). Under the premises of the Kan
    predicate at [TEl c] against [TEl c'], where the left code line
    reads at each stage a code, or a neutral code that the right code
    line reads too, up to [unlift] (the case of [teq_ne]), the right
    side's composition is related at every stage to itself, its tube
    and its base ([rr_at]), as NbeKanElLeft.v's [ckan_at_el_l] asks
    where the code line reads a neutral code, with no Kan predicate of
    the right side. Along a trivial direction it reads its base, and on
    the cofibration its tube at the target, so gluing (NbeCperStat.v's
    [cper_glue]) relates it to them ([rr_base_at], [rr_tube_at]); and
    reflection ([cper_reflect]) relates it to itself, since at each
    later stage it reads its base or its tube, or, where the code line
    reads a code, the Kan predicate at the abstraction relates it there
    (NbeKanEl.v's [el_code_rr]), or, where it reads a neutral code, it
    reads one neutral composition (NbeComElNeAgree.v's
    [rcof_com_el_ne_agree]) ([rr_self_at]).

    Source: Written here, after C4's NbeKanElLeft.v, whose [el_stage]
    reads the left side's composition stage by stage; C3 has no
    universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanElLeft, CartesianUniverses.NbeComElNeAgree,
    CartesianUniverses.NbeKanSelf, CartesianUniverses.NbeKanIcomPrem,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeCtx,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeCperStat,
    CartesianUniverses.NbeKanFill, CartesianUniverses.NbeComEl,
    CartesianUniverses.NbeElPrem, CartesianUniverses.NbeElPoints,
    CartesianUniverses.NbeRegular, CartesianUniverses.NbeKanEl,
    CartesianUniverses.NbeKanIcomX,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws Stages.
From Loquat.CartesianUniverses Require Export NbeKanElLeft NbeComElNeAgree.
From Loquat.CartesianUniverses Require Import NbeKanSelf NbeKanIcomPrem NbeSemDsubst NbeCtx NbeShiftLaws
  NbeCperStat NbeKanFill NbeComEl NbeElPrem NbeElPoints NbeRegular NbeKanEl NbeKanIcomX.
Import ListNotations.

(** * Readings at a later stage *)

(** An evaluation shifted to [ν], read at [s], reads as the evaluation
    read at [s ∘ ν]. *)
Lemma rcof_later u E0 d nu s : cereg E0 ->
  rcof (fun m => ceval u (cenv_shift nu E0) (dcomp nu d) m s) (fun m => ceval u E0 d m (dcomp s nu)).
Proof.
  intros G0; apply rcof_req; intros m.
  exact (req_sym _ _ (comp_eq_shift_eval nu u E0 d G0 m s)).
Qed.

(** An evaluation reads alike at pointwise equal stages. *)
Lemma rcof_seq u E0 d s1 s2 : cereg E0 -> seq s1 s2 ->
  rcof (fun m => ceval u E0 d m s1) (fun m => ceval u E0 d m s2).
Proof.
  intros G0 S; pose proof (creg_eval u E0 d G0) as (_ & Rt).
  apply rcof_req; intros m; exact (rrel_req _ _ (Rt m _ _ S)).
Qed.

Section KanElNeRR.

Variables (l : nat) (c c' : tm) (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TEl c) (TEl c') rho rho' delta r r1 r' r1' a a' t t' b b').

Let R := com (TEl c') r1 r1' a' t' b'.

(** The code lines at a stage. *)
Let line sigma := ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)).
Let line' sigma := ceval c' (cenv_shift dshift (cenv_shift sigma rho')) (dup (dcomp sigma delta)).

(** The target at the stage [ν], and the right side's composition, its
    base and its tube there. *)
Let Y nu := dscons (dsubst (dcomp nu delta) r') (dcomp nu delta).
Let Rn nu := ceval R (cenv_shift nu rho') (dcomp nu delta).
Let Bn nu := ceval b' (cenv_shift nu rho') (dcomp nu delta).
Let Tn nu := ceval t' (cenv_shift nu rho') (Y nu).

Hypotheses
  (KA : forall sigma A1 delta1, ccode (line sigma) dvar A1 delta1 ->
     ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) (ty_dsubst (dup (dcomp sigma delta)) (TEl c'))
       (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1) (cenv_shift sigma rho') dvar)
  (HN : forall sigma e, ccne (line sigma) dvar e ->
     exists e', ccne (line' sigma) dvar e' /\ unlift e = unlift e').

(** ** Moves between the stages [s] after [ν] and [s ∘ ν] *)

Lemma seq_Y nu s : seq (Y (dcomp s nu)) (dcomp s (Y nu)).
Proof.
  refine (seq_trans _ _ _ _ (seq_sym _ _ (seq_shift_cons s (dcomp nu delta) r'))).
  unfold Y; rewrite (dsubst_seq _ _ r' (dcomp_assoc s nu delta)); apply dscons_seq, dcomp_assoc.
Qed.

Lemma mv nu s u v u' v' : comp_eq u u' -> comp_eq v v' -> creg u' -> creg v' ->
  cper (TEl c) (cenv_shift (dcomp s nu) rho) (Y (dcomp s nu)) u v ->
  cper (TEl c) (cenv_shift s (cenv_shift nu rho)) (dcomp s (Y nu)) u' v'.
Proof.
  intros Eu Ev Ru Rv; apply (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G)
    (cereg_shift _ _ (cereg_shift _ _ G)) (ceenv_later s nu rho G) (seq_Y nu s) Eu Ev Ru Rv).
Qed.

Lemma Rn_shift nu s : comp_eq (Rn (dcomp s nu)) (comp_shift s (Rn nu)).
Proof.
  refine (comp_eq_trans _ _ _ (comp_eq_eval2 _ _ _ _ _ G') _).
  apply comp_eq_sym, comp_eq_shift_eval, cereg_shift, G'.
Qed.

(** The target lines at a stage. *)
Lemma LN nu : cteq l (TEl c) (cenv_shift nu rho) (Y nu) (TEl c') (cenv_shift nu rho') (Y nu).
Proof.
  exact (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nu G G' P)).
Qed.

Lemma LL nu : cteq l (TEl c) (cenv_shift nu rho) (Y nu) (TEl c) (cenv_shift nu rho) (Y nu).
Proof. exact (cteq_refl _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') (LN nu)). Qed.

(** ** Along a trivial direction *)

(** Where the direction is trivial at [s ∘ ν], the right side's
    composition at [ν] reads at [s] its base. *)
Lemma rcof_base nu s : dsubst (dcomp (dcomp s nu) delta) r = dsubst (dcomp (dcomp s nu) delta) r' ->
  rcof (fun m => Rn nu m s) (fun m => comp_shift s (Bn nu) m dvar).
Proof.
  intros Hr; pose proof P as (Er & Er' & _).
  refine (rcof_trans _ _ _ (rcof_later R rho' delta nu s G') _).
  refine (rcof_trans _ _ _ (rcof_com_el_base c' r1 r1' a' t' b' rho' delta (dcomp s nu) G' _) _).
  - apply dim_eqb_spec; rewrite !dsubst_dcomp in Hr |- *; rewrite <- Er, <- Er'; exact Hr.
  - refine (rcof_trans _ _ _ (rcof_seq b' rho' delta _ _ G' (seq_sym _ _ (dcomp_assoc _ _ _))) _).
    exact (rcof_sym _ _ (rcof_later b' rho' delta nu (dcomp dvar s) G')).
Qed.

Lemma rr_base_at nu : dsubst (dcomp nu delta) r = dsubst (dcomp nu delta) r' ->
  cper (TEl c) (cenv_shift nu rho) (Y nu) (Rn nu) (Bn nu).
Proof.
  intros Hr.
  assert (Gs : cereg (cenv_shift nu rho)) by (apply cereg_shift, G).
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nu G G' P) as (_ & _ & _ & _ & Hb & _).
  assert (BB : cper (TEl c) (cenv_shift nu rho) (Y nu) (Bn nu) (Bn nu)).
  { unfold Y; rewrite <- Hr; exact (cper_trans _ _ _ _ _ _ Gs (cper_sym _ _ _ _ _ Gs Hb) Hb). }
  apply (cper_glue l _ _ _ _ _ Gs (LL nu) (creg_eval _ _ _ (cereg_shift _ _ G')) BB).
  intros s; exists (comp_shift s (Bn nu)); split; [exact (cper_shift _ _ _ _ _ s Gs BB) |].
  left; apply rcof_base.
  rewrite !dsubst_dcomp2, Hr; reflexivity.
Qed.

(** ** On the cofibration *)

(** Where the cofibration holds and the direction is not trivial at
    [s ∘ ν], the right side's composition at [ν] reads at [s] its tube
    at the target. *)
Lemma rcof_tube nu s :
  dim_eqb (dsubst (dcomp (dcomp s nu) delta) r) (dsubst (dcomp (dcomp s nu) delta) r') = false ->
  Semantics.sat (dcomp (dcomp s nu) delta) a ->
  rcof (fun m => Rn nu m s) (fun m => comp_shift s (Tn nu) m dvar).
Proof.
  intros Hr Ha; pose proof P as (Er & Er' & Ea & _).
  set (D := dcomp (dcomp s nu) delta) in *.
  assert (Er1 : dsubst D r = dsubst D r1) by (unfold D; rewrite !dsubst_dcomp, <- Er; reflexivity).
  assert (Er1' : dsubst D r' = dsubst D r1') by (unfold D; rewrite !dsubst_dcomp, <- Er'; reflexivity).
  assert (Ha' : decide [] (csubst D a') = true)
    by (apply decide_csubst; exact (proj1 (Ea (dcomp s nu)) Ha)).
  refine (rcof_trans _ _ _ (rcof_later R rho' delta nu s G') _).
  refine (rcof_trans _ _ _ (rcof_com_el_tube c' r1 r1' a' t' b' rho' delta (dcomp s nu) G' _ Ha') _).
  { fold D; rewrite <- Er1, <- Er1'; exact Hr. }
  fold D; rewrite <- Er1'.
  set (y := dsubst D r'); set (E := cenv_shift dshift (cenv_shift (dcomp s nu) rho')).
  assert (Gn : cereg (cenv_shift (dcomp s nu) rho')) by (apply cereg_shift, G').
  assert (GE : cereg E) by (apply cereg_shift, Gn).
  assert (Q : comp_eq (comp_shift (dscons y dvar) (ceval t' E (dup D)))
                (ceval t' (cenv_shift (dcomp s nu) rho') (dscons y D))).
  { apply (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE)), comp_eq_eval.
    - exact (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ Gn)
        (ceenv_shift_seq _ _ _ Gn (dshift_seq y dvar))).
    - exact (seq_sim_cons y _ _ _ (dcomp_id_l _)). }
  refine (rcof_trans _ (fun m => ceval t' E (dup D) m (dcomp dvar (dscons y dvar))) _
    (rcof_seq _ _ _ _ _ GE (seq_sym _ _ (dcomp_id_l _))) _).
  refine (rcof_trans _ _ _ (rcof_req _ _ (fun m => Q m dvar)) _).
  refine (rcof_trans _ _ _ (rcof_req _ _ (fun m => comp_eq_eval t' _ _ _ _
    (ceenv_later s nu rho' G') (seq_Y nu s) m dvar)) _).
  exact (rcof_later t' (cenv_shift nu rho') (Y nu) s dvar (cereg_shift _ _ G')).
Qed.

Lemma rr_tube_at nu : Semantics.sat (dcomp nu delta) a ->
  cper (TEl c) (cenv_shift nu rho) (Y nu) (Rn nu) (Tn nu).
Proof.
  intros Ha.
  assert (Gs : cereg (cenv_shift nu rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift nu rho')) by (apply cereg_shift, G').
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nu G G' P) as PS.
  assert (TT : cper (TEl c) (cenv_shift nu rho) (Y nu) (Tn nu) (Tn nu)).
  { pose proof (ckan_prem_tube0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' PS Ha) as H.
    exact (cper_trans _ _ _ _ _ _ Gs (cper_sym _ _ _ _ _ Gs H) H). }
  apply (cper_glue l _ _ _ _ _ Gs (LL nu) (creg_eval _ _ _ Gs') TT).
  intros s.
  assert (Has : Semantics.sat (dcomp (dcomp s nu) delta) a)
    by (apply (Semantics.sat_ext _ _ _ (seq_sym _ _ (dcomp_assoc _ _ _))), Semantics.sat_mono, Ha).
  destruct (dim_eqb (dsubst (dcomp (dcomp s nu) delta) r) (dsubst (dcomp (dcomp s nu) delta) r')) eqn:Hr.
  - (* the base, related to the tube at the target there *)
    apply dim_eqb_spec in Hr.
    exists (comp_shift s (Bn nu)); split; [| left; exact (rcof_base nu s Hr)].
    pose proof PS as (Er & _ & Ea & HA & _).
    destruct (ckan_prem_rr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' PS) as (_ & _ & _ & _ & _ & _ & Htb).
    set (D := dcomp s (dcomp nu delta)) in *.
    assert (Ex : dsubst D r1 = dsubst D r').
    { unfold D; rewrite dsubst_dcomp, <- Er, <- dsubst_dcomp.
      rewrite <- !(dsubst_seq _ _ _ (dcomp_assoc s nu delta)); exact Hr. }
    assert (Gss : cereg (cenv_shift s (cenv_shift nu rho))) by (apply cereg_shift, Gs).
    assert (Gss' : cereg (cenv_shift s (cenv_shift nu rho'))) by (apply cereg_shift, Gs').
    pose proof (Htb s (proj1 (Ea s) (proj1 (Semantics.sat_ext _ _ _ (dcomp_assoc _ _ _)) Has))) as H.
    fold D in H; rewrite Ex in H.
    apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ Gss Gss' (HA s (dsubst D r')))) in H.
    apply (cper_sym _ _ _ _ _ Gss) in H.
    refine (cper_move _ _ _ _ _ _ _ _ _ Gss Gss (ceenv_refl _) (seq_sym _ _ (seq_shift_cons _ _ _))
      (comp_eq_refl _) _ (creg_shift _ _ (creg_eval _ _ _ Gs')) (creg_shift _ _ (creg_eval _ _ _ Gs')) H).
    apply comp_eq_sym; refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ Gs') _).
    apply comp_eq_eval; [apply ceenv_refl | apply seq_shift_cons].
  - (* the tube at the target *)
    exists (comp_shift s (Tn nu)); split; [exact (cper_shift _ _ _ _ _ s Gs TT) |].
    left; exact (rcof_tube nu s Hr Has).
Qed.

(** ** Itself *)

(** The right side's composition is related to itself at every stage:
    where at a later stage the code line reads a neutral code, both read
    one neutral composition; elsewhere its base, its tube or the Kan
    predicate at the abstraction relate it there. *)
Lemma rr_self_at nu : cper (TEl c) (cenv_shift nu rho) (Y nu) (Rn nu) (Rn nu).
Proof.
  assert (Gs : cereg (cenv_shift nu rho)) by (apply cereg_shift, G).
  assert (RR : creg (Rn nu)) by (apply creg_eval, cereg_shift, G').
  apply (cper_reflect l _ _ _ _ _ Gs (LL nu) RR RR); intros s.
  set (n := dcomp s nu).
  assert (Gn : cereg (cenv_shift n rho)) by (apply cereg_shift, G).
  assert (RS : creg (comp_shift s (Rn nu))) by (apply creg_shift, RR).
  assert (M : cper (TEl c) (cenv_shift n rho) (Y n) (Rn n) (Rn n) ->
    cper (TEl c) (cenv_shift s (cenv_shift nu rho)) (dcomp s (Y nu)) (comp_shift s (Rn nu)) (comp_shift s (Rn nu)))
    by exact (mv nu s _ _ _ _ (Rn_shift nu s) (Rn_shift nu s) RS RS).
  destruct (dim_eqb (dsubst (dcomp n delta) r) (dsubst (dcomp n delta) r')) eqn:Hr.
  - right; apply M; apply dim_eqb_spec in Hr; pose proof (rr_base_at n Hr) as H.
    exact (cper_trans _ _ _ _ _ _ Gn H (cper_sym _ _ _ _ _ Gn H)).
  - destruct (decide [] (csubst (dcomp n delta) a)) eqn:Ha.
    + right; apply M; apply decide_csubst in Ha; pose proof (rr_tube_at n Ha) as H.
      exact (cper_trans _ _ _ _ _ _ Gn H (cper_sym _ _ _ _ _ Gn H)).
    + destruct (el_line0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n G G' P)) as (R0 & D0).
      destruct (teq_el_code_ne _ _ _ _ _ _ _ _ _ D0) as [(A1 & delta1 & Hc) | (e & He)].
      * right; apply M.
        exact (proj1 (el_code_rr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P n A1 delta1 Hc (KA n A1 delta1 Hc))).
      * left; destruct (HN n e He) as (e' & He' & Hu).
        destruct (rcof_com_el_ne_agree l c c' r r1 r' r1' a a' t t' b b' rho rho' delta n e e'
          G G' P Hr Ha He He' Hu) as (N & HNt & _ & HR).
        exists N; split; [exact HNt |].
        assert (C : cneu l (uels l) (TEl c) (cenv_shift s (cenv_shift nu rho)) (dcomp s (Y nu)) (Rn nu) s N).
        { assert (Gn' : cereg (cenv_shift n rho')) by (apply cereg_shift, G').
          destruct (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gn Gn' (cereg_shift _ _ Gs) Gn'
            (ceenv_later s nu rho G) (seq_Y nu s) (ceenv_refl _) (seq_refl _) (LN n)) as (R1 & D1).
          exists (TEl c'), (cenv_shift n rho'), (Y n), R1.
          split; [exact Gn' | split; [exact D1 |]].
          exact (rcof_trans _ _ _ (rcof_later R rho' delta nu s G') HR). }
        split; exact C.
Qed.

(** So the right side's composition is related, at every stage, to
    itself, its tube and its base, with no Kan predicate of the right
    side. *)
Lemma rr_at nu : ckan_rr (TEl c) (TEl c') (cenv_shift nu rho) (cenv_shift nu rho') (dcomp nu delta)
  r r1 r' r1' a a' t' b'.
Proof. split; [exact (rr_self_at nu) | split; [exact (rr_tube_at nu) | exact (rr_base_at nu)]]. Qed.

End KanElNeRR.
