(** The Kan predicate of C5's gluing family at a sum ([gkan_sum]), given
    the predicate at each part at every later stage of the environment of
    a composition's payloads ([gsum_parts_kan]). Along a trivial direction
    and on the cofibration, GluingKanOff.v's [gkan_of_off] glues the
    composition. Off both, as NbeKanSumNe.v's [sum_kan_com] splits the
    completeness model: where the base and every consistent clause of the
    tube read injections into one part, the composition is the injection
    of the composition at the part, whose payload GluingSumOut.v's
    [gsum_out] glues at the part at every later stage ([gkan_sum_inj]);
    elsewhere it is GluingComSumNe.v's stuck composition, the reflection
    of a neutral ([gcom_sum_ne]). A sum's parts are glued types at every
    stage ([gsum_parts_gty]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanSumNe.v ([sum_kan_com],
    the case split in the completeness model) and GluingKanSigma.v
    ([gkan_sigma], the predicate at Σ from its components').

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingSumOut GluingComSumNe.
From Loquat.CartesianTarget Require Import NbeKanSumNe NbeKanSumInj NbeSumStab NbeSumHead Presupposition
  NbeSumPrem.
Import ListNotations.

(** * A sum's parts glued at every stage *)

Lemma gsum_parts_gty l A B rho delta PA EA PB EB Gamma T1 T2 : cereg rho -> wf_ctx [] Gamma ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s, glu l B (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PB xi s) (EB xi s)) ->
  gsum_parts A B rho delta PA PB Gamma T1 T2 -> gty l A rho delta Gamma T1 /\ gty l B rho delta Gamma T2.
Proof.
  intros Gr W HA HB (_ & _ & Hp).
  assert (Gs : forall s, cereg (cenv_shift s rho)) by (intros; apply cereg_shift, Gr).
  assert (Gi : forall s, cereg (cenv_ren (fun n => n) (cenv_shift s rho))) by (intros; apply cereg_ren, Gs).
  split; intros s; destruct (Hp s (fun n => n) (dctx s Gamma) (ren_ok_id _) (proj1 judg_dsubst _ _ W s)) as (PA0 & PB0);
    rewrite ty_ren_id in PA0, PB0.
  - exists (PA (fun n => n) s), (EA (fun n => n) s); split; [| exact PA0].
    exact (glu_ext _ _ _ _ _ _ _ _ (Gi s) (Gs s) (ceenv_ren_id _) (seq_refl _) (HA _ s)).
  - exists (PB (fun n => n) s), (EB (fun n => n) s); split; [| exact PB0].
    exact (glu_ext _ _ _ _ _ _ _ _ (Gi s) (Gs s) (ceenv_ren_id _) (seq_refl _) (HB _ s)).
Qed.

(** * Injections into one part *)

Section Inj.
Variables (l : nat) (A B : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T Bm : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TSum A B) rho delta Delta A' r r' a t b T Bm).

Local Notation q' := (dsubst delta r').
Local Notation D' := (dscons q' delta).
Local Notation c := (ceval (com (TSum A B) r r' a T Bm) rho delta).

Variables (bp : bool).
Hypotheses (Hw : cpart bp (ceval Bm rho delta))
  (Hf : forall s x, Semantics.sat (dcomp s delta) a -> cpart bp (ctube T rho delta s x))
  (Ea : decide [] (csubst delta a) = false)
  (K : forall b t s, gkan l (part_ty delta (spart bp A B)) (cenv_shift s (part_env b t rho delta)) (dcomp s dvar)).

Theorem gkan_sum_inj : gl_one l (TSum A B) rho D' Delta (ty_dsubst1 q' A') (com A' (dsubst delta r) q' (csubst delta a) t b) c.
Proof.
  destruct (gsum_line_parts l A B rho delta Delta A' r r' a t b T Bm H) as (L1 & L2 & PA & EA & PB & EB & DA & DB & QL & Hs).
  destruct (gsum_out l A B rho delta Delta A' r r' a t b T Bm G H bp L1 L2 PA PB EA EB DA DB QL Hs Hw Hf Ea (K _ _))
    as (b0 & Ev & Gv & Tv).
  destruct (gty_one_end _ _ _ _ _ _ q' G (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar _)) as (P & E & D & Hp).
  destruct (glu_sum_inv _ _ _ _ _ _ _ _ D) as (PA' & EA' & PB' & EB' & DA' & DB' & SP & SE).
  destruct (proj1 (SP _ _) Hp) as (Ty & T1 & T2 & Q & Hparts).
  exists P, E; split; [exact D |].
  apply (proj2 (SE _ _ _ _)).
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Kan.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ Kan) as Hu.
  pose proof (has_ty_wf_ctx _ _ _ _ Hu) as W.
  assert (Rc : creg c) by apply creg_eval, G.
  assert (Hc : cpart bp c).
  { exact (cpart_ext _ _ _ (comp_eq_shift_dvar _ Rc)
      (inj_reads _ bp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ delta dvar G (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) Hw Hf)). }
  pose proof (ty_eq_dsubst1 [] Delta _ _ q' QL) as Q'.
  pose proof (E_conv _ _ _ _ _ _ Ev (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ Q') Q)) as Ev'.
  destruct (gsum_parts_gty _ _ _ _ _ _ _ _ _ _ _ _ G W DA' DB' Hparts) as (GA & GB).
  assert (Gi : cereg (cenv_ren (fun n => n) (cenv_shift dvar rho))) by (apply cereg_ren, cereg_shift, G).
  assert (Back : forall X PX EX Z v, (forall xi s, glu l X (cenv_ren xi (cenv_shift s rho)) (dcomp s D') (PX xi s) (EX xi s)) ->
      gl l X rho D' Delta Z v (cout c) -> gout EX (fun n => n) dvar Delta Z v (cout c)).
  { intros X PX EX Z v HX Hv; apply (gout_of_gl _ _ _ _ _ _ _ _ _ _ _ _ G HX).
    exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ G Gi (ceenv_sym _ _ (ceenv_ren_id_shift _ G))
      (seq_sym _ _ (dcomp_id_l _)) (creg_out _ Rc) (comp_eq_refl _) Hv). }
  split; [exact (Logic.conj Rc (Logic.conj Hu Ty)) |].
  exists T1, T2; split; [exact Q | split; [exact Hparts |]].
  destruct bp; cbn [spart sinj] in Gv, Ev', Hc.
  - left; split; [exact Hc |]; eexists; split; [exact Ev' |].
    exact (Back _ _ _ _ _ DA' (gl_at_type _ _ _ _ _ _ _ _ _ _ G GA Gv)).
  - right; left; split; [exact Hc |]; eexists; split; [exact Ev' |].
    exact (Back _ _ _ _ _ DB' (gl_at_type _ _ _ _ _ _ _ _ _ _ G GB Gv)).
Qed.

End Inj.

(** * The predicate at a sum *)

(** What the case at a sum reads of a line's parts: the predicate at each
    part, at every later stage of the environment of a composition's
    payloads. *)
Definition gsum_parts_kan (l : nat) (A B : ty) (rho : cenv) (delta : stage) : Prop :=
  forall bp b t s, gkan l (part_ty delta (spart bp A B)) (cenv_shift s (part_env b t rho delta)) (dcomp s dvar).

Theorem gkan_sum l A B rho delta : cereg rho -> gsum_parts_kan l A B rho delta -> gkan l (TSum A B) rho delta.
Proof.
  intros G K; apply (gkan_of_off _ _ _ _ G).
  intros Delta A' r r' a t b T Bm H Er Sa.
  assert (Ea : decide [] (csubst delta a) = false).
  { destruct (decide _ _) eqn:E; [| reflexivity].
    exfalso; apply Sa, (proj1 (NbeStageCases.decide_csat _ _) E). }
  pose proof (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & Hb & Ht & _).
  assert (Rb : creg (ceval Bm rho delta)) by apply creg_eval, G.
  assert (Mt : forall s0 x, cmono (ctube T rho delta s0 x))
    by (intros; exact (proj1 (creg_eval _ _ _ (cereg_shift _ _ G)))).
  assert (NB : forall bp bp', bp' <> bp -> bp' = negb bp) by (intros [|] [|] Hne; cbn; congruence).
  (* the base's head: a neutral, or one part *)
  destruct (cper_sum_heads _ _ _ _ _ _ G Hb) as [(bp & Hw & _) | (e & Nw & _)].
  2:{ apply (gcom_sum_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ G H Er Sa).
      intros bp X; exfalso.
      exact (cpart_cneut _ _ _ (proj1 Rb) (cpart_ext _ _ _ (comp_eq_shift_dvar _ Rb) X) Nw). }
  (* every clause of the tube reads the base's part, or some clause does not *)
  destruct (list_split (fun C => cpart bp (ctube T rho delta (NbeStageCases.face_stage C dvar) (face_mgu C 0)))
    (fun C => ~ cpart bp (ctube T rho delta (NbeStageCases.face_stage C dvar) (face_mgu C 0)))
    clause_ok (stuck_clauses (csubst (dcomp dvar delta) a))) as [Hall | (C0 & HC0 & Ok0 & Q0)].
  { intros C HC Ok.
    destruct (cper_sum_heads _ _ _ _ _ _ (cereg_shift _ _ G)
      (Ht (NbeStageCases.face_stage C dvar) (face_mgu C 0) (NbeStageCases.face_stage_sat a delta dvar C HC Ok)))
      as [(bp' & X & _) | (e & X & _)].
    - destruct (Bool.bool_dec bp' bp) as [-> | Hne]; [left; exact X | right; intros Y].
      apply (cpart_excl bp _ tstar (Mt _ _) Y); left; rewrite <- (NB _ _ Hne); exact X.
    - right; intros Y; exact (cpart_cneut _ _ _ (Mt _ _) Y X). }
  - (* injections into one part *)
    assert (St : forall s0 x, Semantics.sat (dcomp s0 delta) a -> cstab (ctube T rho delta s0 x))
      by (intros s0 x Hs; exact (cper_sum_cstab _ _ _ _ _ _ (cereg_shift _ _ G) (Ht _ _ Hs))).
    assert (Na : ~ Semantics.sat (dcomp dvar delta) a)
      by (intros S; apply Sa, (proj1 (Semantics.sat_ext _ _ _ (dcomp_id_l delta)) S)).
    apply (gkan_sum_inj l A B rho delta Delta A' r r' a t b T Bm G H bp Hw); [| exact Ea | intros; apply K].
    intros s x Hs.
    assert (Hs' : Semantics.sat (dcomp (dcomp s dvar) delta) a).
    { apply sat_later_iff.
      refine (proj2 (Semantics.sat_ext _ _ _ _) Hs).
      exact (dcomp_seq _ _ _ _ (seq_refl s) (dcomp_id_l delta)). }
    refine (cpart_ext _ _ _ _ (tube_part_later a T rho delta G St bp dvar Na Hall s x Hs')).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_shift_seq _ _ _ G (dcomp_id_r s))
      (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (dcomp_id_r s) (seq_refl _)))).
  - (* one neutral *)
    apply (gcom_sum_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ G H Er Sa).
    intros bp' X Hall'.
    destruct (Bool.bool_dec bp' bp) as [-> | Hne].
    + destruct (Hall' C0 HC0 Ok0) as (n & Hn).
      exact (Q0 (tube_clause_rpart_inv bp T rho delta dvar C0 n G Hn)).
    + rewrite (NB _ _ Hne) in X.
      exact (cpart_excl bp _ tstar (proj1 Rb) Hw (or_introl (cpart_ext _ _ _ (comp_eq_shift_dvar _ Rb) X))).
Qed.

(** * Examples *)

(** At a sum of booleans, given the predicate at its parts. *)
Example gkan_sum_bool l rho delta : cereg rho -> gsum_parts_kan l TBool TBool rho delta ->
  gkan l (TSum TBool TBool) rho delta.
Proof. exact (gkan_sum l TBool TBool rho delta). Qed.
