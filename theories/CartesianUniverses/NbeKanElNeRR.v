(** The right side's composition at a decoding whose code line reads a
    neutral code, in C4's completeness model (C4's Norm, parts
    (n3d8h1c2a) and (n3d8h1c2b3), docs/plans/c4-norm.md). Under the
    premises of the Kan predicate at [TEl c] against a right side [A'],
    the right side's composition is related, at every stage where the
    left code line reads a neutral code, to itself, its tube and its
    base ([rr_at]), as NbeKanElLeft.v's [ckan_at_el_l] asks there, with
    no Kan predicate of the right side. There [A'] is Glue types whose
    cofibrations hold over a decoding (NbeKanRightStages.v's [gsh]),
    at that stage and after, so that along a trivial direction its
    composition reads its base, and on the cofibration its tube at the
    target, and gluing (NbeCperStat.v's [cper_glue]) relates it to them
    ([rr_base_at], [rr_tube_at]); and reflection ([cper_reflect])
    relates it to itself, since at each later stage it reads its base
    or its tube, or, where the code line reads a code, the Kan
    predicate at the abstraction relates it there (NbeKanEl.v's
    [el_code_rr]), or, where it reads a neutral code, it reads a
    neutral composition (NbeKanRightStages.v's [rcof_com_el_ne_read])
    ([rr_self_at]). Until part (n3d8h1c2b3) the right side was a
    decoding whose code line reads neutral codes alike (the case of
    [teq_ne]).

    Source: Written here, after C4's NbeKanElLeft.v, whose [el_stage]
    reads the left side's composition stage by stage; C3 has no
    universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanRightStages, CartesianUniverses.NbeKanElLeft,
    CartesianUniverses.NbeKanSelf, CartesianUniverses.NbeKanIcomPrem,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeCtx,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeCperStat,
    CartesianUniverses.NbeKanFill, CartesianUniverses.NbeElPrem,
    CartesianUniverses.NbeElPoints, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeKanEl, CartesianUniverses.NbeKanIcomX,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws Stages.
From Loquat.CartesianUniverses Require Export NbeKanElLeft NbeKanRightStages.
From Loquat.CartesianUniverses Require Import NbeKanSelf NbeKanIcomPrem NbeSemDsubst NbeCtx NbeShiftLaws
  NbeCperStat NbeKanFill NbeElPrem NbeElPoints NbeRegular NbeKanEl NbeKanIcomX.
Import ListNotations.

Section KanElNeRR.

Variables (l : nat) (c : tm) (A' : ty) (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b').

Let R := com A' r1 r1' a' t' b'.

(** The code line at a stage. *)
Let line sigma := ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)).

(** The target at the stage [ν], and the right side's composition, its
    base and its tube there. *)
Let Y nu := dscons (dsubst (dcomp nu delta) r') (dcomp nu delta).
Let Rn nu := ceval R (cenv_shift nu rho') (dcomp nu delta).
Let Bn nu := ceval b' (cenv_shift nu rho') (dcomp nu delta).
Let Tn nu := ceval t' (cenv_shift nu rho') (Y nu).

Hypothesis
  (KA : forall sigma A1 delta1, ccode (line sigma) dvar A1 delta1 ->
     ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) (ty_dsubst (dup (dcomp sigma delta)) A')
       (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1) (cenv_shift sigma rho') dvar).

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
Lemma LN nu : cteq l (TEl c) (cenv_shift nu rho) (Y nu) A' (cenv_shift nu rho') (Y nu).
Proof.
  exact (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nu G G' P)).
Qed.

Lemma LL nu : cteq l (TEl c) (cenv_shift nu rho) (Y nu) (TEl c) (cenv_shift nu rho) (Y nu).
Proof. exact (cteq_refl _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') (LN nu)). Qed.

(** Where the code line reads a neutral code, the right side is Glue
    types whose cofibrations hold over a decoding, there and after. *)
Lemma gsh_at nu e : ccne (line nu) dvar e -> forall s, gsh A' (dcomp (dcomp s nu) delta).
Proof.
  intros He s; refine (gsh_seq _ _ _ _ (seq_sym _ _ (dcomp_assoc s nu delta))).
  exact (gsh_later _ _ _ (gsh_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P He)).
Qed.

(** ** Along a trivial direction *)

(** Where the direction is trivial at [s ∘ ν], the right side's
    composition at [ν] reads at [s] its base. *)
Lemma rcof_base nu s : gsh A' (dcomp (dcomp s nu) delta) ->
  dsubst (dcomp (dcomp s nu) delta) r = dsubst (dcomp (dcomp s nu) delta) r' ->
  rcof (fun m => Rn nu m s) (fun m => comp_shift s (Bn nu) m dvar).
Proof.
  intros Hg Hr; pose proof P as (Er & Er' & _).
  refine (rcof_trans _ _ _ (rcof_later R rho' delta nu s G') _).
  refine (rcof_trans _ _ _ (rcof_com_gsh_base A' r1 r1' a' t' b' rho' delta (dcomp s nu) G' Hg _) _).
  - apply dim_eqb_spec; rewrite !dsubst_dcomp in Hr |- *; rewrite <- Er, <- Er'; exact Hr.
  - refine (rcof_trans _ _ _ (rcof_seq b' rho' delta _ _ G' (seq_sym _ _ (dcomp_assoc _ _ _))) _).
    exact (rcof_sym _ _ (rcof_later b' rho' delta nu (dcomp dvar s) G')).
Qed.

Lemma rr_base_at nu : (forall s, gsh A' (dcomp (dcomp s nu) delta)) ->
  dsubst (dcomp nu delta) r = dsubst (dcomp nu delta) r' ->
  cper (TEl c) (cenv_shift nu rho) (Y nu) (Rn nu) (Bn nu).
Proof.
  intros Hg Hr.
  assert (Gs : cereg (cenv_shift nu rho)) by (apply cereg_shift, G).
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nu G G' P) as (_ & _ & _ & _ & Hb & _).
  assert (BB : cper (TEl c) (cenv_shift nu rho) (Y nu) (Bn nu) (Bn nu)).
  { unfold Y; rewrite <- Hr; exact (cper_trans _ _ _ _ _ _ Gs (cper_sym _ _ _ _ _ Gs Hb) Hb). }
  apply (cper_glue l _ _ _ _ _ Gs (LL nu) (creg_eval _ _ _ (cereg_shift _ _ G')) BB).
  intros s; exists (comp_shift s (Bn nu)); split; [exact (cper_shift _ _ _ _ _ s Gs BB) |].
  left; apply rcof_base; [exact (Hg s) |].
  rewrite !dsubst_dcomp2, Hr; reflexivity.
Qed.

(** ** On the cofibration *)

(** Where the cofibration holds and the direction is not trivial at
    [s ∘ ν], the right side's composition at [ν] reads at [s] its tube
    at the target. *)
Lemma rcof_tube nu s : gsh A' (dcomp (dcomp s nu) delta) ->
  dim_eqb (dsubst (dcomp (dcomp s nu) delta) r) (dsubst (dcomp (dcomp s nu) delta) r') = false ->
  Semantics.sat (dcomp (dcomp s nu) delta) a ->
  rcof (fun m => Rn nu m s) (fun m => comp_shift s (Tn nu) m dvar).
Proof.
  intros Hg Hr Ha; pose proof P as (Er & Er' & Ea & _).
  set (D := dcomp (dcomp s nu) delta) in *.
  assert (Er1 : dsubst D r = dsubst D r1) by (unfold D; rewrite !dsubst_dcomp, <- Er; reflexivity).
  assert (Er1' : dsubst D r' = dsubst D r1') by (unfold D; rewrite !dsubst_dcomp, <- Er'; reflexivity).
  assert (Ha' : decide [] (csubst D a') = true)
    by (apply decide_csubst; exact (proj1 (Ea (dcomp s nu)) Ha)).
  refine (rcof_trans _ _ _ (rcof_later R rho' delta nu s G') _).
  refine (rcof_trans _ _ _ (rcof_com_gsh_tube A' r1 r1' a' t' b' rho' delta (dcomp s nu) G' Hg _ Ha') _).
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

Lemma rr_tube_at nu : (forall s, gsh A' (dcomp (dcomp s nu) delta)) -> Semantics.sat (dcomp nu delta) a ->
  cper (TEl c) (cenv_shift nu rho) (Y nu) (Rn nu) (Tn nu).
Proof.
  intros Hg Ha.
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
    exists (comp_shift s (Bn nu)); split; [| left; exact (rcof_base nu s (Hg s) Hr)].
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
    left; exact (rcof_tube nu s (Hg s) Hr Has).
Qed.

(** ** Itself *)

(** The right side's composition is related to itself at every stage:
    where at a later stage the code line reads a code, the Kan predicate
    at the abstraction relates it there; where it reads a neutral code,
    its base, its tube, or, off the direction and the cofibration, a
    neutral composition read at both sides. *)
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
  destruct (el_line0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n G G' P)) as (R0 & D0).
  destruct (teq_el_code_ne _ _ _ _ _ _ _ _ _ D0) as [(A1 & delta1 & Hc) | (e & He)].
  - right; apply M.
    exact (proj1 (el_code_rr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P n A1 delta1 Hc (KA n A1 delta1 Hc))).
  - pose proof (gsh_at n e He) as Hg.
    destruct (dim_eqb (dsubst (dcomp n delta) r) (dsubst (dcomp n delta) r')) eqn:Hr.
    + right; apply M; apply dim_eqb_spec in Hr; pose proof (rr_base_at n Hg Hr) as H.
      exact (cper_trans _ _ _ _ _ _ Gn H (cper_sym _ _ _ _ _ Gn H)).
    + destruct (decide [] (csubst (dcomp n delta) a)) eqn:Ha.
      * right; apply M; apply decide_csubst in Ha; pose proof (rr_tube_at n Hg Ha) as H.
        exact (cper_trans _ _ _ _ _ _ Gn H (cper_sym _ _ _ _ _ Gn H)).
      * left; destruct (rcof_com_el_ne_read l c A' r r1 r' r1' a a' t t' b b' rho rho' delta n e
          G G' P Hr Ha He) as (N & HNt & _ & C & rC & dC & GC & LC & HR).
        exists N; split; [exact HNt |].
        assert (CN : cneu l (uels l) (TEl c) (cenv_shift s (cenv_shift nu rho)) (dcomp s (Y nu)) (Rn nu) s N).
        { destruct (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gn GC (cereg_shift _ _ Gs) GC
            (ceenv_later s nu rho G) (seq_Y nu s) (ceenv_refl _) (seq_refl _) LC) as (R1 & D1).
          exists C, rC, dC, R1.
          split; [exact GC | split; [exact D1 |]].
          exact (rcof_trans _ _ _ (rcof_later R rho' delta nu s G') HR). }
        split; exact CN.
Qed.

(** So the right side's composition is related, at every stage where
    the code line reads a neutral code, to itself, its tube and its
    base, with no Kan predicate of the right side. *)
Lemma rr_at nu e : ccne (line nu) dvar e ->
  ckan_rr (TEl c) A' (cenv_shift nu rho) (cenv_shift nu rho') (dcomp nu delta) r r1 r' r1' a a' t' b'.
Proof.
  intros He; pose proof (gsh_at nu e He) as Hg.
  split; [exact (rr_self_at nu) | split; [exact (rr_tube_at nu Hg) | exact (rr_base_at nu Hg)]].
Qed.

End KanElNeRR.
