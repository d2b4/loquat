(** Two compositions at sums related at the sum, in C5's completeness
    model. Under the premises of the Kan predicate at [TSum A B] against
    [TSum A' B'] (NbeKan.v's [ckan_prem]), and the Kan predicate at the
    parts, the two compositions are related at the sum ([sum_kan_com]),
    one later stage at a time by NbeCperStat.v's [cper_reflect]: along a
    trivial direction and on the cofibration by NbeKanSumEnds.v's
    [sum_kan_ends], where the base and every clause of the tube read
    injections into one part by NbeKanSumInj.v's [sum_kan_inj], and
    elsewhere both compositions read one neutral ([sum_kan_ne]):
    NbeComSumNe.v's [rcof_com_sum_reflect] on both sides, the readbacks
    equal by NbeKanPremRb.v. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeComSumNe.v, a stuck
    composition at a sum read as a neutral, NbeKanPremRb.v, the
    readbacks of two premises equal, and NbeKanSumEnds.v.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianInterval_Conj Require Import FacesStages.
From Loquat.CartesianTarget Require Import NbeComSumNe NbeCperStat NbeKanSelf NbeSumStab NbeSumOutPart
  NbeSumHead NbeStageCases NbeKanIcomPrem NbeKanSumEnds NbeKanSumInj.
Import ListNotations.

(** * Heads *)

(** Two values related at a sum read injections into one part, or one
    neutral. *)
Lemma cper_sum_heads A B E D c c' : cereg E -> cper (TSum A B) E D c c' ->
  (exists bp, cpart bp c /\ cpart bp c') \/ (exists e, cneut c e /\ cneut c' e).
Proof.
  intros G H; destruct (cper_reg _ _ _ _ _ H) as (Rc & Rc').
  destruct (cper_sum_elim _ _ _ _ _ _ G H) as (S & _).
  pose proof (comp_eq_ren_id_dvar c Rc) as Ec; pose proof (comp_eq_ren_id_dvar c' Rc') as Ec'.
  destruct (S (fun n => n) dvar) as (_ & _ & [(X & X' & _) | [(X & X' & _) | (e & X & X')]]).
  - left; exists true; split; [exact (cinl_ext _ _ Ec X) | exact (cinl_ext _ _ Ec' X')].
  - left; exists false; split; [exact (cinr_ext _ _ Ec X) | exact (cinr_ext _ _ Ec' X')].
  - right; exists e; split; [exact (cneut_ext _ _ _ Ec (cneut_sum_cneut _ _ X)) | exact (cneut_ext _ _ _ Ec' (cneut_sum_cneut _ _ X'))].
Qed.

(** A value reads at most one head. *)
Lemma cpart_excl bp c e : cmono c -> cpart bp c -> (cpart (negb bp) c \/ cneut c e) -> False.
Proof.
  intros M X [Y | Y]; [| exact (cpart_cneut _ _ _ M X Y)].
  destruct bp; [exact (cinl_cinr c M X Y) | exact (cinl_cinr c M Y X)].
Qed.

(** Every clause satisfies [P] or [Q]: so all satisfy [P], or one
    satisfies [Q]. *)
Lemma list_split {X : Type} (P Q : X -> Prop) (ok : X -> bool) (F : list X) :
  (forall C, In C F -> ok C = true -> P C \/ Q C) ->
  (forall C, In C F -> ok C = true -> P C) \/ (exists C, In C F /\ ok C = true /\ Q C).
Proof.
  induction F as [| C0 F IH]; intros H; [left; intros C [] |].
  destruct IH as [Hall | (C & HC & Ok & Q0)].
  - intros C HC; apply H; right; exact HC.
  - destruct (ok C0) eqn:Ok0.
    + destruct (H C0 (or_introl eq_refl) Ok0) as [P0 | Q0];
        [left | right; exists C0; split; [left; reflexivity | split; assumption]].
      intros C [<- | HC] OkC; [exact P0 | exact (Hall C HC OkC)].
    + left; intros C [<- | HC] OkC; [rewrite Ok0 in OkC; discriminate | exact (Hall C HC OkC)].
  - right; exists C; split; [right; exact HC | split; assumption].
Qed.

(** * One neutral *)

(** At a stage off a trivial direction and off the cofibration, where
    for each part the bases read some consistent clause reads it on
    neither side, both compositions read one neutral. *)

Section Ne.

Variables (l : nat) (A B A' B' : ty) (rho rho' : cenv) (delta sigma : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TSum A B) (TSum A' B') rho rho' delta r r1 r' r1' a a' t t' b b').

Let d := dcomp sigma delta.
Let D1 := dscons (dsubst delta r') delta.
Let L := ceval (com (TSum A B) r r' a t b) rho delta.
Let L' := ceval (com (TSum A' B') r1 r1' a' t' b') rho' delta.
Let W := comp_shift sigma (ceval b rho delta).
Let W' := comp_shift sigma (ceval b' rho' delta).
Let F := stuck_clauses (csubst d a).
Let Tl C := ctube t rho delta (face_stage C sigma) (face_mgu C 0).
Let Tr C := ctube t' rho' delta (face_stage C sigma) (face_mgu C 0).

Hypotheses (Hr : dim_eqb (dsubst d r) (dsubst d r') = false) (Ha : decide [] (csubst d a) = false)
  (Hst : forall bp, cpart bp W \/ cpart bp W' ->
     exists C, In C F /\ clause_ok C = true /\ ~ cpart bp (Tl C) /\ ~ cpart bp (Tr C)).

(** The two cofibrations have the same clauses at the stage. *)
Lemma ne_faces : ccanon (csubst d a) = ccanon (csubst d a').
Proof.
  destruct (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as (_ & _ & Ea & _).
  apply ccanon_stages; intros s.
  apply Bool.eq_true_iff_eq; rewrite !decide_csat; apply Ea.
Qed.

(** Where a base reads a part, not every consistent clause of its tube
    reads it: on the left side, and on the right. *)
Lemma ne_stuck_l : forall bp, cpart bp W -> ~ (forall C, In C F -> clause_ok C = true ->
  exists m, is_rpart bp (ceval t (cenv_shift dshift (cenv_shift sigma rho)) (dup d) m
                           (dcomp dvar (face_mgu C))) = true).
Proof.
  intros bp Hb Hall.
  destruct (Hst bp (or_introl Hb)) as (C & HC & Ok & Nl & _).
  destruct (Hall C HC Ok) as (n & Hn).
  exact (Nl (tube_clause_rpart_inv bp t rho delta sigma C n G Hn)).
Qed.

Lemma ne_stuck_r : forall bp, cpart bp W' -> ~ (forall C, In C (stuck_clauses (csubst d a')) ->
  clause_ok C = true ->
  exists m, is_rpart bp (ceval t' (cenv_shift dshift (cenv_shift sigma rho')) (dup d) m
                           (dcomp dvar (face_mgu C))) = true).
Proof.
  intros bp Hb Hall; rewrite <- ne_faces in Hall.
  destruct (Hst bp (or_intror Hb)) as (C & HC & Ok & _ & Nr).
  destruct (Hall C HC Ok) as (n & Hn).
  exact (Nr (tube_clause_rpart_inv bp t' rho' delta sigma C n G' Hn)).
Qed.

(** Both compositions are [cneu] at one neutral. *)
Theorem sum_kan_ne : exists e, nterm e /\
  cneu l (uels l) (TSum A B) (cenv_shift sigma rho) (dcomp sigma D1) L sigma e /\
  cneu l (uels l) (TSum A B) (cenv_shift sigma rho) (dcomp sigma D1) L' sigma e.
Proof.
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  pose proof PS as (Er & Er' & Ea & _).
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  assert (Hr' : dim_eqb (dsubst d r1) (dsubst d r1') = false) by (unfold d; rewrite <- Er, <- Er'; exact Hr).
  assert (Ha' : decide [] (csubst d a') = false).
  { rewrite <- Ha; symmetry; apply Bool.eq_true_iff_eq; rewrite !decide_csat.
    rewrite <- !(Semantics.sat_ext _ _ _ (dcomp_id_l d)); apply Ea. }
  (* both sides read a neutral composition *)
  destruct (rcof_com_sum_reflect A B r r' a t b rho delta sigma G l A' B' rho' r1 r1' a' t' b' G' P
    Hr Ha ne_stuck_l) as (xb & f & Ts & TA & TB & Hb & Hf & HA & HB & HT & HL).
  destruct (rcof_com_sum_reflect A' B' r1 r1' a' t' b' rho' delta sigma G' l A B rho r r' a t b G
    (ckan_prem_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) Hr' Ha' ne_stuck_r)
    as (xb' & f' & Ts' & TA' & TB' & Hb' & Hf' & HA' & HB' & HT' & HR).
  (* the same one: the readbacks of the base, the tube and the parts agree *)
  pose proof ne_faces as FF; unfold d in *.
  rewrite <- Er in Hb'; rewrite <- FF in Hf', HT'; rewrite <- Er, <- Er', <- FF in HR.
  rewrite <- (crb_prem_base_eq l (TSum A B) (TSum A' B') r r1 r' r1' a a' t t' b b' rho rho' delta sigma
    G G' P _ _ Hb Hb') in HR.
  rewrite (rsys_ext_ok _ _ (fun e1 => Some (f e1))) in HT'.
  2:{ intros e1 He1 Ok; f_equal; symmetry.
      exact (crb_prem_tube_eq l (TSum A B) (TSum A' B') r r1 r' r1' a a' t t' b b' rho rho' delta sigma
        G G' P e1 _ _ He1 Ok (Hf e1 He1 Ok) (Hf' e1 He1 Ok)). }
  rewrite HT in HT'; injection HT' as <-.
  destruct (crbty_sum_parts_eq A B r r' a t b rho delta sigma G l A' B' rho' r1 r1' a' t' b' G' P
    _ _ _ _ HA HB HA' HB') as (<- & <-).
  (* at closures equal to the sum's at the stage *)
  pose proof (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst (dcomp sigma delta) r') Gs Gs' PS)
    as Line.
  pose proof (seq_shift_cons sigma delta r') as S.
  destruct (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs Gs Gs Gs (ceenv_refl _) (seq_sym _ _ S) (ceenv_refl _)
    (seq_refl _) (cteq_refl _ _ _ _ _ _ _ Gs Gs' Line)) as (R1 & D1l).
  destruct (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs Gs' Gs Gs' (ceenv_refl _) (seq_sym _ _ S) (ceenv_refl _)
    (seq_refl _) Line) as (R2 & D2l).
  eexists; split; [| split].
  3:{ exists (TSum A' B'), (cenv_shift sigma rho'),
        (dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta)), R2.
      split; [exact Gs' | split; [exact D2l |]].
      exact (rcof_trans _ _ _ HR (rcof_sym _ _ (rcof_reflect_sum _ _ _ _ _ (cereg_mono _ Gs')))). }
  2:{ exists (TSum A B), (cenv_shift sigma rho),
        (dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta)), R1.
      split; [exact Gs | split; [exact D1l |]].
      exact (rcof_trans _ _ _ HL (rcof_sym _ _ (rcof_reflect_sum _ _ _ _ _ (cereg_mono _ Gs)))). }
  split; [intros [H | [H | [H | [H | (u & H)]]]]; discriminate | intros [H | (u & H)]; discriminate].
Qed.

End Ne.

(** * Two compositions at sums *)

(** Given the Kan predicate at the parts, against the right side's
    parts and themselves, at the environments of the compositions at a
    part at every later stage, two compositions at sums are related at
    the sum. *)
Theorem sum_kan_com l A B A' B' r r1 r' r1' a a' t t' b b' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_prem l (TSum A B) (TSum A' B') rho rho' delta r r1 r' r1' a a' t t' b b' ->
  (forall bp sigma s b t b' t', ckan_at l (part_ty (dcomp s (dcomp sigma delta)) (spart bp A B))
     (part_ty (dcomp s (dcomp sigma delta)) (spart bp A' B'))
     (part_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta)))
     (part_env b' t' (cenv_shift s (cenv_shift sigma rho')) (dcomp s (dcomp sigma delta))) dvar) ->
  (forall bp sigma s b t, ckan_at l (part_ty (dcomp s (dcomp sigma delta)) (spart bp A B))
     (part_ty (dcomp s (dcomp sigma delta)) (spart bp A B))
     (part_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta)))
     (part_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))) dvar) ->
  cper (TSum A B) rho (dscons (dsubst delta r') delta)
    (ceval (com (TSum A B) r r' a t b) rho delta) (ceval (com (TSum A' B') r1 r1' a' t' b') rho' delta).
Proof.
  intros G G' P KX K0.
  set (L := com (TSum A B) r r' a t b); set (L' := com (TSum A' B') r1 r1' a' t' b').
  assert (CL : cteq l (TSum A B) rho (dscons (dsubst delta r') delta) (TSum A B) rho (dscons (dsubst delta r') delta))
    by exact (cteq_refl _ _ _ _ _ _ _ G G' (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst delta r') G G' P)).
  apply (cper_reflect l _ _ _ _ _ G CL (creg_eval _ _ _ G) (creg_eval _ _ _ G')).
  intros sigma.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  set (d := dcomp sigma delta).
  (* a relation at the stage, read at the shifts *)
  assert (MV : cper (TSum A B) (cenv_shift sigma rho) (dscons (dsubst d r') d)
                 (ceval L (cenv_shift sigma rho) d) (ceval L' (cenv_shift sigma rho') d) ->
               cper (TSum A B) (cenv_shift sigma rho) (dcomp sigma (dscons (dsubst delta r') delta))
                 (comp_shift sigma (ceval L rho delta)) (comp_shift sigma (ceval L' rho' delta))).
  { intros H.
    apply (cper_eenv _ _ _ _ _ _ _ Gs Gs (ceenv_refl _) (seq_sym _ _ (seq_shift_cons _ _ _))) in H.
    exact (cper_ext _ _ _ _ _ _ _ Gs (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))
      (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G')) (creg_shift _ _ (creg_eval _ _ _ G))
      (creg_shift _ _ (creg_eval _ _ _ G')) H). }
  (* along a trivial direction, or on the cofibration *)
  destruct (dim_eqb (dsubst d r) (dsubst d r')) eqn:Hr.
  { right; apply MV, (sum_kan_ends _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' PS).
    left; apply dim_eqb_spec, Hr. }
  destruct (decide [] (csubst d a)) eqn:Ha.
  { right; apply MV, (sum_kan_ends _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' PS).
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
  assert (NB : forall bp bp', bp' <> bp -> bp' = negb bp) by (intros [|] [|] Hne; cbn; congruence).
  (* the bases' heads: a neutral, or one part *)
  destruct (cper_sum_heads _ _ _ _ _ _ Gs (cper_shift _ _ _ _ _ sigma G Hb)) as [(bp & Hw & Hw') | (e & Nw & Nw')].
  2:{ left; apply (sum_kan_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hr Ha).
      intros bp [X | X]; exfalso; [exact (cpart_cneut _ _ _ MW X Nw) | exact (cpart_cneut _ _ _ MW' X Nw')]. }
  (* every clause reads the base's part, or some clause reads it on neither side *)
  destruct (list_split (fun C => cpart bp (ctube t rho delta (face_stage C sigma) (face_mgu C 0)))
    (fun C => ~ cpart bp (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) /\
              ~ cpart bp (ctube t' rho' delta (face_stage C sigma) (face_mgu C 0)))
    clause_ok (stuck_clauses (csubst d a))) as [Hall | (C0 & HC0 & Ok0 & Q0)].
  { intros C HC Ok.
    destruct (cper_sum_heads _ _ _ _ _ _ (cereg_shift _ _ G)
      (Ht (face_stage C sigma) (face_mgu C 0) (face_stage_sat a delta sigma C HC Ok)))
      as [(bp' & X & X') | (e & X & X')].
    - destruct (Bool.bool_dec bp' bp) as [-> | Hne]; [left; exact X | right; split; intros Y].
      + apply (cpart_excl bp _ tstar (Mt _ _) Y); left; rewrite <- (NB _ _ Hne); exact X.
      + apply (cpart_excl bp _ tstar (Mt' _ _) Y); left; rewrite <- (NB _ _ Hne); exact X'.
    - right; split; intros Y; [exact (cpart_cneut _ _ _ (Mt _ _) Y X) | exact (cpart_cneut _ _ _ (Mt' _ _) Y X')]. }
  - (* injections into one part *)
    right; apply MV.
    assert (Na : ~ Semantics.sat d a)
      by (intros S; apply NbeStageCases.decide_csat in S; rewrite S in Ha; discriminate).
    assert (St : forall s0 x, Semantics.sat (dcomp s0 delta) a -> cstab (ctube t rho delta s0 x))
      by (intros s0 x Hs; exact (cper_sum_cstab _ _ _ _ _ _ (cereg_shift _ _ G) (Ht _ _ Hs))).
    apply (sum_kan_inj l bp A B A' B' (cenv_shift sigma rho) (cenv_shift sigma rho') d r r1 r' r1' a a' t t' b b'
      Gs Gs' PS).
    + exact (cpart_ext _ _ _ (comp_eq_shift_eval sigma b rho delta G) Hw).
    + intros s x Hs; apply sat_later_iff in Hs.
      exact (cpart_ext _ _ _ (comp_eq_ctube_later t rho delta s sigma x G)
        (tube_part_later a t rho delta G St bp sigma Na Hall s x Hs)).
    + intros s; apply KX.
    + intros s; apply K0.
  - (* one neutral *)
    left; apply (sum_kan_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hr Ha).
    intros bp' X; destruct (Bool.bool_dec bp' bp) as [-> | Hne];
      [exists C0; split; [exact HC0 | split; [exact Ok0 | exact Q0]] | exfalso].
    rewrite (NB _ _ Hne) in X; destruct X as [X | X];
      [exact (cpart_excl bp _ tstar MW Hw (or_introl X)) | exact (cpart_excl bp _ tstar MW' Hw' (or_introl X))].
Qed.
