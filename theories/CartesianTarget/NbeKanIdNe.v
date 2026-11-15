(** Two compositions at identity types related there, in C5's
    completeness model. Under the premises of the Kan predicate at
    [TId A a0 a1] against [TId A' a0' a1'] (NbeKan.v's [ckan_prem]),
    and the Kan predicate at the path types, the two compositions are
    related at the identity type ([id_kan_com]), one later stage at a
    time by NbeCperStat.v's [cper_reflect]: along a trivial direction
    and on the cofibration by NbeKanIdEnds.v's [id_kan_ends], where the
    base and every clause of the tube read pairs by NbeKanIdPair.v's
    [id_kan_pair], and elsewhere both compositions read one neutral
    ([id_kan_ne]): NbeComIdNe.v's [rcof_com_id_reflect] on both sides,
    the readbacks of the base and the tube equal by NbeKanPremRb.v, and
    those of the identity types at the line by [crbty_prem_line]. Values
    related at an identity type read pairs or one neutral
    ([cper_id_heads]). Part (I3e3) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanSumNe.v, two compositions
    at sums, with pairs in place of injections into one part.
    Departure: the neutral composition reads back the identity type
    whole at the line, where a sum's read back its parts.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianInterval_Conj Require Import FacesStages.
From Loquat.CartesianTarget Require Import NbeComIdNe NbeComSumNe NbeCperStat NbeKanSelf NbeIdStab
  NbeStageCases NbeKanIdEnds NbeKanIdPair NbeKanSumNe NbeRbSum NbeKanIcomPrem NbeIdPart.
Import ListNotations.

(** * Heads *)

(** Two values related at an identity type read pairs, or one
    neutral. *)
Lemma cper_id_heads A a0 a1 E D c c' : cereg E -> cper (TId A a0 a1) E D c c' ->
  ((exists cf, cidp c cf) /\ (exists cf, cidp c' cf)) \/ (exists e, cneut c e /\ cneut c' e).
Proof.
  intros G H; destruct (cper_reg _ _ _ _ _ H) as (Rc & Rc').
  destruct (cper_id_elim _ _ _ _ _ _ _ G H) as (S & _).
  pose proof (comp_eq_ren_id_dvar c Rc) as Ec; pose proof (comp_eq_ren_id_dvar c' Rc') as Ec'.
  destruct (S (fun n => n) dvar) as (_ & _ & [(cf & cf' & X & X' & _) | (e & X & X')]).
  - left; split; [exists cf; exact (cidp_ext _ _ _ Ec X) | exists cf'; exact (cidp_ext _ _ _ Ec' X')].
  - right; exists e; split; [exact (cneut_ext _ _ _ Ec (cneut_id_cneut _ _ X)) | exact (cneut_ext _ _ _ Ec' (cneut_id_cneut _ _ X'))].
Qed.

(** A clause of the tube reading a pair is the tube at the clause's
    stage reading one. *)
Lemma tube_clause_ridpair_inv t rho delta sigma C n : cereg rho ->
  is_ridpair (ceval t (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)) n
                (dcomp dvar (face_mgu C))) = true ->
  exists cf, cidp (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) cf.
Proof.
  intros G H; apply ridpair_cidp; exists (S n).
  rewrite (is_ridpair_rrel _ _ ((proj2 (creg_eval t _ (dup (dcomp sigma delta))
    (cereg_shift _ _ (cereg_shift _ _ G)))) n _ _ (dcomp_id_l _))) in H.
  refine (is_ridpair_le rle_order _ _ (proj2 (com_tube_le n t rho delta sigma (face_mgu C) G)) _).
  refine (is_ridpair_le rle_order _ _ _ H); unfold ceval.
  apply (proj1 (fuel_mono n n (le_n n))); [| apply seq_refl].
  exact (env_le_venv dshift _ _ (env_le_venv sigma _ _ (cat_le rho n (S n) G (le_S _ _ (le_n n))))).
Qed.

(** * One neutral *)

(** At a stage off a trivial direction and off the cofibration, where
    the bases read pairs only if some consistent clause reads none on
    either side, both compositions read one neutral. *)

Section Ne.

Variables (l : nat) (A A' : ty) (a0 a1 a0' a1' : tm) (rho rho' : cenv) (delta sigma : stage)
  (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TId A a0 a1) (TId A' a0' a1') rho rho' delta r r1 r' r1' a a' t t' b b').

Let d := dcomp sigma delta.
Let D1 := dscons (dsubst delta r') delta.
Let L := ceval (com (TId A a0 a1) r r' a t b) rho delta.
Let L' := ceval (com (TId A' a0' a1') r1 r1' a' t' b') rho' delta.
Let W := comp_shift sigma (ceval b rho delta).
Let W' := comp_shift sigma (ceval b' rho' delta).
Let F := stuck_clauses (csubst d a).
Let Tl C := ctube t rho delta (face_stage C sigma) (face_mgu C 0).
Let Tr C := ctube t' rho' delta (face_stage C sigma) (face_mgu C 0).

Hypotheses (Hr : dim_eqb (dsubst d r) (dsubst d r') = false) (Ha : decide [] (csubst d a) = false)
  (Hst : (exists cb, cidp W cb) \/ (exists cb, cidp W' cb) ->
     exists C, In C F /\ clause_ok C = true /\ ~ (exists cf, cidp (Tl C) cf) /\ ~ (exists cf, cidp (Tr C) cf)).

(** The two cofibrations have the same clauses at the stage. *)
Lemma id_ne_faces : ccanon (csubst d a) = ccanon (csubst d a').
Proof.
  destruct (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as (_ & _ & Ea & _).
  apply ccanon_stages; intros s.
  apply Bool.eq_true_iff_eq; rewrite !decide_csat; apply Ea.
Qed.

(** Where a base reads a pair, not every consistent clause of its tube
    reads one: on the left side, and on the right. *)
Lemma id_stuck_l : forall cb, cidp W cb -> ~ (forall C, In C F -> clause_ok C = true ->
  exists m, is_ridpair (ceval t (cenv_shift dshift (cenv_shift sigma rho)) (dup d) m
                          (dcomp dvar (face_mgu C))) = true).
Proof.
  intros cb Hb Hall.
  destruct (Hst (or_introl (ex_intro _ cb Hb))) as (C & HC & Ok & Nl & _).
  destruct (Hall C HC Ok) as (n & Hn).
  exact (Nl (tube_clause_ridpair_inv t rho delta sigma C n G Hn)).
Qed.

Lemma id_stuck_r : forall cb, cidp W' cb -> ~ (forall C, In C (stuck_clauses (csubst d a')) ->
  clause_ok C = true ->
  exists m, is_ridpair (ceval t' (cenv_shift dshift (cenv_shift sigma rho')) (dup d) m
                          (dcomp dvar (face_mgu C))) = true).
Proof.
  intros cb Hb Hall; rewrite <- id_ne_faces in Hall.
  destruct (Hst (or_intror (ex_intro _ cb Hb))) as (C & HC & Ok & _ & Nr).
  destruct (Hall C HC Ok) as (n & Hn).
  exact (Nr (tube_clause_ridpair_inv t' rho' delta sigma C n G' Hn)).
Qed.

(** Both compositions are [cneu] at one neutral. *)
Theorem id_kan_ne : exists e, nterm e /\
  cneu l (uels l) (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma D1) L sigma e /\
  cneu l (uels l) (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma D1) L' sigma e.
Proof.
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  pose proof PS as (Er & Er' & Ea & _).
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  assert (GE : cereg (cenv_shift dshift (cenv_shift sigma rho))) by (apply cereg_shift, Gs).
  assert (GE' : cereg (cenv_shift dshift (cenv_shift sigma rho'))) by (apply cereg_shift, Gs').
  assert (Hr' : dim_eqb (dsubst d r1) (dsubst d r1') = false) by (unfold d; rewrite <- Er, <- Er'; exact Hr).
  assert (Ha' : decide [] (csubst d a') = false).
  { rewrite <- Ha; symmetry; apply Bool.eq_true_iff_eq; rewrite !decide_csat.
    rewrite <- !(Semantics.sat_ext _ _ _ (dcomp_id_l d)); apply Ea. }
  (* both sides read a neutral composition *)
  destruct (rcof_com_id_reflect A a0 a1 r r' a t b rho delta sigma G l A' a0' a1' rho' r1 r1' a' t' b' G' P
    Hr Ha id_stuck_l) as (xb & f & Ts & T & Hb & Hf & HT & HTs & HL).
  destruct (rcof_com_id_reflect A' a0' a1' r1 r1' a' t' b' rho' delta sigma G' l A a0 a1 rho r r' a t b G
    (ckan_prem_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) Hr' Ha' id_stuck_r)
    as (xb' & f' & Ts' & T' & Hb' & Hf' & HT' & HTs' & HR).
  (* the same one: the readbacks of the base, the tube and the type agree *)
  pose proof id_ne_faces as FF; unfold d in *.
  rewrite <- Er in Hb'; rewrite <- FF in Hf', HTs'; rewrite <- Er, <- Er', <- FF in HR.
  rewrite <- (crb_prem_base_eq l (TId A a0 a1) (TId A' a0' a1') r r1 r' r1' a a' t t' b b' rho rho' delta sigma
    G G' P _ _ Hb Hb') in HR.
  rewrite (rsys_ext_ok _ _ (fun e1 => Some (f e1))) in HTs'.
  2:{ intros e1 He1 Ok; f_equal; symmetry.
      exact (crb_prem_tube_eq l (TId A a0 a1) (TId A' a0' a1') r r1 r' r1' a a' t t' b b' rho rho' delta sigma
        G G' P e1 _ _ He1 Ok (Hf e1 He1 Ok) (Hf' e1 He1 Ok)). }
  rewrite HTs in HTs'; injection HTs' as <-.
  destruct (crbty_prem_line l (TId A a0 a1) (TId A' a0' a1') r r1 r' r1' a a' t t' b b' rho rho' delta sigma
    G G' P) as (T0 & H0 & H0').
  rewrite <- (crbty_unique_mono _ _ _ _ _ (cereg_mono _ GE) HT H0) in H0'.
  rewrite (crbty_unique_mono _ _ _ _ _ (cereg_mono _ GE') HT' H0') in HR.
  (* at closures equal to the identity type's at the stage *)
  pose proof (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst (dcomp sigma delta) r') Gs Gs' PS)
    as Line.
  pose proof (seq_shift_cons sigma delta r') as S.
  destruct (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs Gs Gs Gs (ceenv_refl _) (seq_sym _ _ S) (ceenv_refl _)
    (seq_refl _) (cteq_refl _ _ _ _ _ _ _ Gs Gs' Line)) as (R1 & D1l).
  destruct (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs Gs' Gs Gs' (ceenv_refl _) (seq_sym _ _ S) (ceenv_refl _)
    (seq_refl _) Line) as (R2 & D2l).
  eexists; split; [| split].
  3:{ exists (TId A' a0' a1'), (cenv_shift sigma rho'),
        (dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta)), R2.
      split; [exact Gs' | split; [exact D2l |]].
      exact (rcof_trans _ _ _ HR (rcof_sym _ _ (rcof_reflect_id _ _ _ _ _ _ (cereg_mono _ Gs')))). }
  2:{ exists (TId A a0 a1), (cenv_shift sigma rho),
        (dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta)), R1.
      split; [exact Gs | split; [exact D1l |]].
      exact (rcof_trans _ _ _ HL (rcof_sym _ _ (rcof_reflect_id _ _ _ _ _ _ (cereg_mono _ Gs)))). }
  split; [intros [H | [H | [H | [H | (u & H)]]]]; discriminate | intros [H | (u & H)]; discriminate].
Qed.

End Ne.

(** * Two compositions at identity types *)

(** Given the Kan predicate at the path types, against the right side's
    and themselves, at the environments of the compositions at the path
    type at every later stage, two compositions at identity types are
    related at the identity type. *)
Theorem id_kan_com l A A' a0 a1 a0' a1' r r1 r' r1' a a' t t' b b' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_prem l (TId A a0 a1) (TId A' a0' a1') rho rho' delta r r1 r' r1' a a' t t' b b' ->
  (forall sigma s b t b' t', ckan_at l (id_line (dcomp s (dcomp sigma delta)) A a0 a1)
     (id_line (dcomp s (dcomp sigma delta)) A' a0' a1')
     (id_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta)))
     (id_env b' t' (cenv_shift s (cenv_shift sigma rho')) (dcomp s (dcomp sigma delta))) dvar) ->
  (forall sigma s b t, ckan_at l (id_line (dcomp s (dcomp sigma delta)) A a0 a1)
     (id_line (dcomp s (dcomp sigma delta)) A a0 a1)
     (id_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta)))
     (id_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))) dvar) ->
  cper (TId A a0 a1) rho (dscons (dsubst delta r') delta)
    (ceval (com (TId A a0 a1) r r' a t b) rho delta) (ceval (com (TId A' a0' a1') r1 r1' a' t' b') rho' delta).
Proof.
  intros G G' P KX K0.
  set (L := com (TId A a0 a1) r r' a t b); set (L' := com (TId A' a0' a1') r1 r1' a' t' b').
  assert (CL : cteq l (TId A a0 a1) rho (dscons (dsubst delta r') delta) (TId A a0 a1) rho
                 (dscons (dsubst delta r') delta))
    by exact (cteq_refl _ _ _ _ _ _ _ G G' (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst delta r') G G' P)).
  apply (cper_reflect l _ _ _ _ _ G CL (creg_eval _ _ _ G) (creg_eval _ _ _ G')).
  intros sigma.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  set (d := dcomp sigma delta).
  (* a relation at the stage, read at the shifts *)
  assert (MV : cper (TId A a0 a1) (cenv_shift sigma rho) (dscons (dsubst d r') d)
                 (ceval L (cenv_shift sigma rho) d) (ceval L' (cenv_shift sigma rho') d) ->
               cper (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma (dscons (dsubst delta r') delta))
                 (comp_shift sigma (ceval L rho delta)) (comp_shift sigma (ceval L' rho' delta))).
  { intros H.
    apply (cper_eenv _ _ _ _ _ _ _ Gs Gs (ceenv_refl _) (seq_sym _ _ (seq_shift_cons _ _ _))) in H.
    exact (cper_ext _ _ _ _ _ _ _ Gs (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))
      (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G')) (creg_shift _ _ (creg_eval _ _ _ G))
      (creg_shift _ _ (creg_eval _ _ _ G')) H). }
  (* along a trivial direction, or on the cofibration *)
  destruct (dim_eqb (dsubst d r) (dsubst d r')) eqn:Hr.
  { right; apply MV, (id_kan_ends _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' PS).
    left; apply dim_eqb_spec, Hr. }
  destruct (decide [] (csubst d a)) eqn:Ha.
  { right; apply MV, (id_kan_ends _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' PS).
    right; apply NbeStageCases.decide_csat, Ha. }
  pose proof P as (_ & _ & _ & _ & Hb & Ht & _).
  assert (MW : cmono (comp_shift sigma (ceval b rho delta)))
    by exact (proj1 (creg_shift _ _ (creg_eval _ _ _ G))).
  assert (MW' : cmono (comp_shift sigma (ceval b' rho' delta)))
    by exact (proj1 (creg_shift _ _ (creg_eval _ _ _ G'))).
  assert (Mt : forall s0 x, cmono (ctube t rho delta s0 x))
    by (intros; exact (proj1 (creg_eval _ _ _ (cereg_shift _ _ G)))).
  assert (Mt' : forall s0 x, cmono (ctube t' rho' delta s0 x))
    by (intros; exact (proj1 (creg_eval _ _ _ (cereg_shift _ _ G')))).
  (* the bases' heads: a neutral, or pairs *)
  destruct (cper_id_heads _ _ _ _ _ _ _ Gs (cper_shift _ _ _ _ _ sigma G Hb))
    as [((cb & Hw) & Hw') | (e & Nw & Nw')].
  2:{ left; apply (id_kan_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hr Ha).
      intros [(cb & X) | (cb & X)]; exfalso;
        [exact (cidp_cneut _ MW _ _ X Nw) | exact (cidp_cneut _ MW' _ _ X Nw')]. }
  (* every clause reads a pair, or some clause reads none on either side *)
  destruct (list_split (fun C => exists cf, cidp (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) cf)
    (fun C => ~ (exists cf, cidp (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) cf) /\
              ~ (exists cf, cidp (ctube t' rho' delta (face_stage C sigma) (face_mgu C 0)) cf))
    clause_ok (stuck_clauses (csubst d a))) as [Hall | (C0 & HC0 & Ok0 & Q0)].
  { intros C HC Ok.
    destruct (cper_id_heads _ _ _ _ _ _ _ (cereg_shift _ _ G)
      (Ht (face_stage C sigma) (face_mgu C 0) (face_stage_sat a delta sigma C HC Ok)))
      as [(X & _) | (e & X & X')]; [left; exact X |].
    right; split; intros (cf & Y);
      [exact (cidp_cneut _ (Mt _ _) _ _ Y X) | exact (cidp_cneut _ (Mt' _ _) _ _ Y X')]. }
  - (* pairs *)
    right; apply MV.
    assert (Na : ~ Semantics.sat d a)
      by (intros S; apply NbeStageCases.decide_csat in S; rewrite S in Ha; discriminate).
    assert (St : forall s0 x, Semantics.sat (dcomp s0 delta) a -> cstab (ctube t rho delta s0 x))
      by (intros s0 x Hs; exact (cper_id_cstab _ _ _ _ _ _ _ (cereg_shift _ _ G) (Ht _ _ Hs))).
    apply (id_kan_pair l A A' a0 a1 a0' a1' (cenv_shift sigma rho) (cenv_shift sigma rho') d r r1 r' r1' a a'
      t t' b b' cb Gs Gs' PS).
    + exact (cidp_ext _ _ _ (comp_eq_shift_eval sigma b rho delta G) Hw).
    + intros s x Hs; apply sat_later_iff in Hs.
      destruct (tube_pair_later a t rho delta G St sigma Na Hall s x Hs) as (cf & X).
      exists cf; exact (cidp_ext _ _ _ (comp_eq_ctube_later t rho delta s sigma x G) X).
    + intros s; apply KX.
    + intros s; apply K0.
  - (* one neutral *)
    left; apply (id_kan_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hr Ha).
    intros _; exists C0; split; [exact HC0 | split; [exact Ok0 | exact Q0]].
Qed.
