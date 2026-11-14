(** The natural numbers' eliminator in C5's completeness model where
    both scrutinees, computations related at [nat], read at a stage one
    normal form that is neither zero nor a successor: both [cnatrec]s
    read there the neutral [natrec] of the common readbacks of the
    motive, the base and the step ([natrec_stage_ne]), the case of a
    neutral of [natrec]'s congruence. The motive reads back under a
    variable, the base at zero and the step under the predecessor's
    variable and the recursive call reflected at the motive, each
    related at [nat] or at the motive on both sides, so the two sides
    read back alike ([natrec_motive_rb], [natrec_base_rb],
    [natrec_step_rb]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemIfStage.v
    ([if_branch_rb], [if_stage_ne]) and NbeSemSumrecNe.v
    ([sumrec_branch_rb]), whose branches bind no variable or one where
    the step binds two. C4 has no natural numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeNeNatrec NbeSemMotive NbeKanNat NbeSemNat NbeRenLaws
  NbeRcomNat NbePerLeft NbeNeIf Typing.

(** * Constant numerals and neutrals at [nat] *)

(** A constant reading has well-founded predecessors: each successor
    peels a constructor. *)
Lemma nwf_const t : nwf (fun _ u => u = t).
Proof.
  induction t; constructor; intros sigma u H; try discriminate H.
  injection H as ->; apply (nwf_incl _ _ IHt); intros s u' H; injection H as ->; reflexivity.
Qed.

Lemma cper_nat_rnf t rho delta : cereg rho -> cper TNat rho delta (fun _ _ => RNf t) (fun _ _ => RNf t).
Proof.
  intros G; apply (cper_nat_iff _ _ _ _ G).
  assert (R : creg (fun _ _ => RNf t))
    by (split; [intros m m' _ sigma; apply rle_refl | intros m; apply (vrel_nf t)]).
  assert (N : forall sigma, cnf (fun _ _ => RNf t) sigma t) by (intros sigma; exists 0; reflexivity).
  assert (Nu : cnumeric (fun _ _ => RNf t)).
  { split; [intros m sigma; right; exists t; reflexivity | split].
    - intros sigma s u H; rewrite (cnf_unique _ _ _ _ H (N sigma)).
      exists t; split; [apply N | apply nsame_refl].
    - apply (nwf_incl _ _ (nwf_const t)); intros sigma u H; exact (cnf_unique _ _ _ _ H (N sigma)). }
  split; [exact R | split; [exact R | split; [exact Nu | split; [exact Nu |]]]].
  intros sigma; exists t; split; apply N.
Qed.

Lemma ccof_succ c d : ccof c d -> ccof (csucc c) (csucc d).
Proof.
  intros (H1 & H2); split; intros m; [destruct (H1 m) as (m' & Hm) | destruct (H2 m) as (m' & Hm)];
    exists m'; intros s; apply (ord_succ rle_order), Hm.
Qed.

Lemma ccof_eval_zero rho delta : ccof (fun _ _ => RNf tzero) (ceval tzero rho delta).
Proof.
  split; intros m; [exists 1 | exists 0]; intros sigma; [apply rle_refl |].
  destruct m; [exact I | apply rle_refl].
Qed.

(** The step's type under the twice lifted substitution. *)
Lemma ty_subst_up_natrec_step tau C :
  ty_subst (up (up tau)) (natrec_step_ty C)
  = ty_subst (scons (tsucc (var 1)) (fun k => tm_ren S (tm_ren S (tau k)))) C.
Proof. unfold natrec_step_ty; rewrite ty_subst_comp; apply ty_subst_ext; intros [| n]; reflexivity. Qed.

Lemma nterm_natrec TC tz ts e : nterm (natrec TC tz ts e).
Proof. split; [intros [H | [H | [H | [H | (? & H)]]]]; discriminate | intros [H | (? & H)]; discriminate]. Qed.

Lemma nterm_var n : nterm (var n).
Proof. split; [intros [H | [H | [H | [H | (? & H)]]]]; discriminate | intros [H | (? & H)]; discriminate]. Qed.

Section Natrec.

Variables (phi : list cof) (Gamma : list ty) (C C' : ty) (s s' : tm) (lC : nat).
Hypotheses (HG : csem_ctx phi Gamma) (HC : csem_ty_lvl phi (TNat :: Gamma) lC C C')
  (HCl : csem_ty_lvl phi (TNat :: Gamma) lC C C)
  (Hs : csem_tm_eq phi (C :: TNat :: Gamma) s s' (natrec_step_ty C)).
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hd : csat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

Local Notation CT := (ty_subst (up tau) C).
Local Notation CT' := (ty_subst (up tau') C').
Local Notation ST := (tm_subst (up (up tau)) s).
Local Notation ST' := (tm_subst (up (up tau')) s').
Local Notation cvn := (fun (_ : nat) (_ : stage) => RNf (var 1)).
Local Notation csv := (fun (_ : nat) (_ : stage) => RNf (tsucc (var 1))).

Section Stage.

Variable sigma : stage.

Local Notation rS := (cenv_shift sigma rho).
Local Notation rS' := (cenv_shift sigma rho').
Local Notation rS2 := (cenv_ren S (cenv_ren S (cenv_shift sigma rho))).
Local Notation rS2' := (cenv_ren S (cenv_ren S (cenv_shift sigma rho'))).
Local Notation dS := (dcomp sigma delta).

(** The premises at the stage, under two variables. *)
Lemma natrec_at2 : csat dS phi /\ cereg rS2 /\ cereg rS2' /\ csub_per Gamma dS tau rS2 tau' rS2'.
Proof.
  destruct (csem_kripke _ _ _ _ _ _ _ (fun n => S (S n)) sigma HG Hd G G' E) as (Hs2 & G2 & G2' & E2).
  assert (H2 : cereg rS2) by (apply cereg_ren, cereg_ren, cereg_shift, G).
  assert (H2' : cereg rS2') by (apply cereg_ren, cereg_ren, cereg_shift, G').
  split; [exact Hs2 | split; [exact H2 | split; [exact H2' |]]].
  exact (csub_per_ext _ _ _ _ _ _ _ _ _ G2 H2 G2' H2' (ceenv_sym _ _ (ceenv_ren_comp _ _ _))
           (ceenv_sym _ _ (ceenv_ren_comp _ _ _)) (seq_refl _) E2).
Qed.

(** The motive reads back alike under a variable. *)
Lemma natrec_motive_rb :
  crbty_at CT (ccons (fun _ => vvar0) (cenv_ren S rS)) dS CT' (ccons (fun _ => vvar0) (cenv_ren S rS')) dS.
Proof.
  destruct (csem_kripke _ _ _ _ _ _ _ S sigma HG Hd G G' E) as (Hs1 & G1 & G1' & E1).
  pose proof (cper_nat_rnf (var 0) _ dS G1) as Hv0; destruct (cper_reg _ _ _ _ _ Hv0) as (Rv0 & _).
  exact (cteq_crbty _ _ _ _ _ _ _ (cereg_ccons _ _ Rv0 G1) (cereg_ccons _ _ Rv0 G1')
           (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs1 G1 G1' E1 Hv0)).
Qed.

(** Bases related at the motive's instance at zero read back alike at
    zero. *)
Lemma natrec_base_rb wz wz' : cper (ty_subst (scons tzero tau) C) rho delta wz wz' ->
  exists tz, crb CT (ccons (fun _ => vzero) rS) dS (comp_shift sigma wz) tz /\
    crb CT' (ccons (fun _ => vzero) rS') dS (comp_shift sigma wz') tz.
Proof.
  intros Hw.
  pose proof (csat_comp _ sigma _ Hd) as Hs1.
  pose proof (cereg_shift sigma _ G) as G1. pose proof (cereg_shift sigma _ G') as G1'.
  pose proof (csem_shift _ _ _ _ _ _ _ sigma HG Hd G G' E) as E1.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs1) G1 G1' E1) as E1l.
  pose proof (cper_nat_rnf tzero _ dS G1) as Hz; destruct (cper_reg _ _ _ _ _ Hz) as (Rz & _).
  assert (Gz : cereg (ccons (fun _ => vzero) rS)) by (apply cereg_ccons; assumption).
  assert (Gz' : cereg (ccons (fun _ => vzero) rS')) by (apply cereg_ccons; assumption).
  assert (Hz0 : cper (ty_subst tau TNat) rS dS (fun _ => vzero) (ceval tzero rS dS))
    by exact (cper_r_ccof _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (ccof_eval_zero _ _) Hz).
  pose proof (cmot _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs1 G1 G1 E1l Hz0) as Tz.
  pose proof (cper_shift _ _ _ _ _ sigma G Hw) as Hw1.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G1 Gz (cteq_sym _ _ _ _ _ _ _ Gz G1 Tz))) in Hw1.
  exact (cper_crb _ _ _ _ _ _ _ _ _ Gz Gz' (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs1 G1 G1' E1 Hz) Hw1).
Qed.

(** The steps read back alike under the predecessor's variable and the
    recursive call reflected at the motive, at the motive under the
    successor of that variable. *)
Lemma natrec_step_rb : exists ts,
  crb CT (ccons csv rS2) dS (ceval ST (ccons (creflect CT (ccons cvn rS2) dS (var 0)) (ccons cvn rS2)) dS) ts /\
  crb CT' (ccons csv rS2') dS (ceval ST' (ccons (creflect CT' (ccons cvn rS2') dS (var 0)) (ccons cvn rS2')) dS) ts.
Proof.
  destruct natrec_at2 as (Hs2 & G2 & G2' & E2).
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs2) G2 G2' E2) as E2l.
  pose proof (cper_nat_rnf (var 1) _ dS G2) as PN; destruct (cper_reg _ _ _ _ _ PN) as (Rn & _).
  pose proof (cper_nat_rnf (tsucc (var 1)) _ dS G2) as PS; destruct (cper_reg _ _ _ _ _ PS) as (Rs & _).
  assert (Gn : cereg (ccons cvn rS2)) by (apply cereg_ccons; assumption).
  assert (Gn' : cereg (ccons cvn rS2')) by (apply cereg_ccons; assumption).
  assert (Gs : cereg (ccons csv rS2)) by (apply cereg_ccons; assumption).
  assert (Gs' : cereg (ccons csv rS2')) by (apply cereg_ccons; assumption).
  (* The recursive call, reflected on both sides, related at the motive. *)
  pose proof (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs2 G2 G2' E2 PN) as TV.
  assert (PR : cper CT (ccons cvn rS2) dS (creflect CT (ccons cvn rS2) dS (var 0))
                 (creflect CT' (ccons cvn rS2') dS (var 0))).
  { destruct TV as (R & D).
    apply (proj2 (cper_iff _ _ _ _ _ _ _ R _ _ Gn Gn' D)).
    exact (creflect_rel_lvl _ _ _ _ _ _ _ _ _ Gn Gn' (nterm_var 0) D). }
  destruct (cper_reg _ _ _ _ _ PR) as (Rr & Rr').
  set (Es := ccons (creflect CT (ccons cvn rS2) dS (var 0)) (ccons cvn rS2)).
  set (Es' := ccons (creflect CT' (ccons cvn rS2') dS (var 0)) (ccons cvn rS2')).
  assert (GE : cereg Es) by (apply cereg_ccons; assumption).
  assert (GE' : cereg Es') by (apply cereg_ccons; assumption).
  pose proof (proj2 Hs _ _ _ _ _ Hs2 GE GE'
                (csub_per_up _ _ _ _ _ _ C _ _ Gn Gn' (csub_per_up _ _ _ _ _ _ TNat _ _ G2 G2' E2 PN) PR)) as W.
  rewrite ty_subst_up_natrec_step in W.
  (* The step's type is the motive under the successor. *)
  assert (Esub : csub_per (TNat :: Gamma) dS (scons (tsucc (var 1)) (fun k => tm_ren S (tm_ren S (tau k)))) Es
                   (up tau) (ccons csv rS2)).
  { split.
    - apply (csub_per_wk_l _ _ _ _ _ _ _ Gn Gs Rr).
      exact (csub_per_wk _ _ _ _ _ _ _ _ G2 G2 Rn Rs E2l).
    - change (cper TNat Es dS (ceval (tsucc (var 1)) Es dS) (ceval (var 0) (ccons csv rS2) dS)).
      pose proof (cper_nat_rnf (tsucc (var 1)) _ dS GE) as PE.
      refine (cper_r_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ Gs) (ccof_sym _ _ (ccof_var 0 _ dS Gs)) _).
      refine (cper_l_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE) _ PE).
      apply (ccof_trans _ (csucc (ceval (var 1) Es dS))).
      + exact (ccof_succ _ _ (ccof_sym _ _ (ccof_var 1 _ dS GE))).
      + exact (ccof_sym _ _ (ccof_eval_succ _ _ _ GE)). }
  pose proof (HCl _ _ _ _ _ Hs2 GE Gs Esub) as TS.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GE Gs TS)) in W.
  exact (cper_crb _ _ _ _ _ _ _ _ _ Gs Gs' (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs2 G2 G2' E2 PS) W).
Qed.

End Stage.

(** * Both scrutinees at one neutral *)

Variables (wz wz' x x' : comp).
Hypotheses (Hw : cper (ty_subst (scons tzero tau) C) rho delta wz wz') (Hx : cper TNat rho delta x x').

Local Notation c := (cnatrec CT ST rho delta wz x).
Local Notation c' := (cnatrec CT' ST' rho' delta wz' x').

(** Where both scrutinees read the normal form [e], neither zero nor a
    successor, at the stage [σ], both [cnatrec]s read the neutral
    [natrec] of the common readbacks. *)
Lemma natrec_stage_ne sigma e : e <> tzero -> (forall t, e <> tsucc t) -> cnf x sigma e -> cnf x' sigma e ->
  exists e', nterm e' /\
    cneu lC (uels lC) CT (cenv_shift sigma (ccons x rho)) (dcomp sigma delta) c sigma e' /\
    cneu lC (uels lC) CT (cenv_shift sigma (ccons x rho)) (dcomp sigma delta) c' sigma e'.
Proof.
  intros Hz Hsu Hc Hc'.
  destruct (cper_reg _ _ _ _ _ Hw) as (Rw & Rw'); destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
  destruct (proj1 (cper_nat_iff _ _ _ _ G) Hx) as (_ & _ & (Bx & _) & (Bx' & _) & _).
  destruct (natrec_motive_rb sigma) as (TC & HT & HT').
  destruct (natrec_base_rb sigma wz wz' Hw) as (tz & H1 & H1').
  destruct (natrec_step_rb sigma) as (ts & H2 & H2').
  (* The motive at each scrutinee, at the stage. *)
  pose proof (csat_comp _ sigma _ Hd) as Hs1.
  pose proof (cereg_shift sigma _ G) as G1. pose proof (cereg_shift sigma _ G') as G1'.
  pose proof (csem_shift _ _ _ _ _ _ _ sigma HG Hd G G' E) as E1.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs1) G1 G1' E1) as E1l.
  pose proof (cper_shift _ _ _ _ _ sigma G Hx) as Hxs.
  pose proof (cper_shift _ _ _ _ _ sigma G (cper_refl _ _ _ _ _ G Hx)) as Hxx.
  assert (Gx : cereg (ccons (comp_shift sigma x) (cenv_shift sigma rho)))
    by (apply cereg_ccons; [apply creg_shift, Rx | exact G1]).
  assert (Gx' : cereg (ccons (comp_shift sigma x') (cenv_shift sigma rho')))
    by (apply cereg_ccons; [apply creg_shift, Rx' | exact G1']).
  assert (Gc : cereg (cenv_shift sigma (ccons x rho))) by (apply cereg_shift, cereg_ccons; assumption).
  assert (Ee : ceenv (ccons (comp_shift sigma x) (cenv_shift sigma rho)) (cenv_shift sigma (ccons x rho)))
    by exact (ceenv_sym _ _ (ceenv_shift_ccons _ _ _)).
  pose proof (cmot_up _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs1 G1 G1 E1l Hxx) as Tl.
  pose proof (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs1 G1 G1' E1 Hxs) as Tr.
  exists (natrec TC tz ts e); split; [apply nterm_natrec | split].
  - refine (cneu_cnatrec _ _ _ _ _ _ _ _ _ _ _ G (proj1 Rw) Rx (cnf_rnf _ _ _ Rx Bx Hc) Hz Hsu HT H1 H2 _ _ _ _ _).
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gx Gx Gc Gx Ee (seq_refl _) (ceenv_refl _) (seq_refl _) Tl).
  - refine (cneu_cnatrec _ _ _ _ _ _ _ _ _ _ _ G' (proj1 Rw') Rx' (cnf_rnf _ _ _ Rx' Bx' Hc') Hz Hsu HT' H1' H2'
              _ _ _ _ _).
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gx Gx' Gc Gx' Ee (seq_refl _) (ceenv_refl _) (seq_refl _) Tr).
Qed.

End Natrec.

(** * Examples *)

(** The numeral one, as a constant reading, is related to itself at
    [nat]. *)
Example cper_nat_one rho delta : cereg rho ->
  cper TNat rho delta (fun _ _ => RNf (tsucc tzero)) (fun _ _ => RNf (tsucc tzero)).
Proof. apply cper_nat_rnf. Qed.
