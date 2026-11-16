(** The Kan predicate's induction over valid lines
    (GluingKanMotiveValid.v), on the derivation in [glu_] of the
    closure: the motive over valid lines holds at the closure of every
    derivation, given the predicate at every closure at each level below
    ([glu_kan_motv]). At a Π, Σ, path, sum or identity closure, or a
    Glue closure off its cofibration, a valid line at its head equal to
    it is of the same former (NbeCanon.v's [teq_pi_chead],
    [teq_sigma_chead], [teq_path_chead] and [teq_glue_off_chead],
    NbeKanSumAny.v's [teq_sum_chead] and NbeKanIdAny.v's [teq_id_chead],
    the sides swapped by NbeCtx.v's [cteq_sym]), so Kan by the case at
    that former, from its parts' predicates, which
    GluingKanMotiveValidPi.v, GluingKanMotiveValidSigma.v,
    GluingKanMotiveValidSumId.v and GluingKanMotiveValidGlue.v give from
    the motive at the closure's parts, which the induction holds. At a
    decoding of a code and at a Glue type on its cofibration, the motive
    is the motive at the decoding or at its [T] ([gkan_motv_el_code],
    [gkan_motv_glue_on]), and GluingKanMotiveValid.v gives the leaves. A
    part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingKanMotiveInd.v
    (CartesianUniverses), whose header gives the sources; the cases at
    sums and identity types are new.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export GluingKanMotiveValidSumId.
From Loquat.CartesianTarget Require Import NbeCanon NbeRegularRead NbeKanSumAny NbeKanIdAny GluingKanSum
  GluingKanId.
Import List.ListNotations.

(** * Decodings of codes and Glue types on their cofibrations *)

(** The motive over valid lines at a code's decoding is the motive at the decoding of the code. *)
Lemma gkan_motv_el_code l t E D A1 delta1 : cereg E -> ccode (ceval t E D) dvar A1 delta1 ->
  gkan_motv l A1 (ccode_env (ceval t E D) dvar) delta1 -> gkan_motv l (TEl t) E D.
Proof.
  intros GE K M A rho delta G W C.
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  assert (GK : cereg (ccode_env (ceval t E D) dvar)) by exact (cereg_code _ _ (creg_eval _ _ _ GE)).
  apply M; [exact G | exact W |].
  exact (cteq_sym _ _ _ _ _ _ _ GK G1 (cteq_el_code_l _ _ _ _ _ _ _ _ _ GE K (cteq_sym _ _ _ _ _ _ _ G1 GE C))).
Qed.

(** The motive over valid lines at a Glue type's [T], on its cofibration, is the motive at the
    Glue type. *)
Lemma gkan_motv_glue_on l a T f B E D : cereg E -> decide [] (csubst D a) = true ->
  gkan_motv l T E D -> gkan_motv l (TGlue a T f B) E D.
Proof.
  intros GE Ha M A rho delta G W C.
  apply M; [exact G | exact W |].
  exact (cteq_glue_on_r _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) GE Ha C).
Qed.

(** * The induction *)

(** The motive over valid lines at the closure of every derivation, given the predicate at every
    closure at each level below. *)
Theorem glu_kan_motv l G X E D P Q : glu_ l G X E D P Q -> cereg E ->
  (forall j, j < l -> forall Y rho delta, cereg rho -> gkanv j Y rho delta) -> gkan_motv l X E D.
Proof.
  intros Dg; induction Dg as
    [ rho delta P Q | rho delta P Q | rho delta P Q | rho delta P Q | rho delta P Q | j rho delta P Q Hj _ _
    | A B rho delta PA EA PB EB P Q DA IA DB IB _ _
    | A B rho delta PA EA PB EB P Q DA IA DB IB _ _
    | A a0 a1 rho delta PA EA P Q DA IA _ _
    | A B rho delta PA EA PB EB P Q DA IA DB IB _ _
    | A a0 a1 rho delta PA EA PP EP P Q DA IA DP IP _ _
    | a T f B rho delta PB EB PT ET PF EF P Q Ha DB IB DT IT DF IF _ _
    | a T f B rho delta P Q Ha DT IT
    | t rho delta A1 delta1 P Q Hc DA IA
    | t rho delta e P Q He _ _ ]; intros GE K.
  - exact (gkan_motv_bool l rho delta GE).
  - exact (gkan_motv_s1 l rho delta GE).
  - exact (gkan_motv_nat l rho delta GE).
  - exact (gkan_motv_empty l rho delta GE).
  - exact (gkan_motv_unit l rho delta GE).
  - exact (gkan_motv_univ l j rho delta GE (K j Hj)).
  - apply (gkan_motv_head_unfold l _ _ _ GE); intros A0 rho0 delta0 G0 Hh W C.
    destruct (cteq_sym _ _ _ _ _ _ _ (cereg_shift _ _ G0) GE C) as (R & C').
    destruct (teq_pi_chead _ _ _ _ _ _ _ _ _ _ Hh C') as (A1 & B1 & ->).
    apply (gkan_pi _ _ _ _ _ G0), (gkan_motv_pi_parts l A1 B1 A B rho0 delta0 rho delta G0 GE); [| | exact C].
    + intros xi sigma; apply IA; [reg | exact K].
    + intros xi sigma c Hc; apply IB; [exact Hc | | exact K].
      apply cereg_ccons; [exact (proj1 (cper_reg _ _ _ _ _ Hc)) | reg].
  - apply (gkan_motv_head_unfold l _ _ _ GE); intros A0 rho0 delta0 G0 Hh W C.
    destruct (cteq_sym _ _ _ _ _ _ _ (cereg_shift _ _ G0) GE C) as (R & C').
    destruct (teq_sigma_chead _ _ _ _ _ _ _ _ _ _ Hh C') as (A1 & B1 & ->).
    apply (gkan_sigma _ _ _ _ _ G0), (gkan_motv_sigma_parts l A1 B1 A B rho0 delta0 rho delta G0 GE); [| | exact W | exact C].
    + intros xi sigma; apply IA; [reg | exact K].
    + intros xi sigma c Hc; apply IB; [exact Hc | | exact K].
      apply cereg_ccons; [exact (proj1 (cper_reg _ _ _ _ _ Hc)) | reg].
  - apply (gkan_motv_head_unfold l _ _ _ GE); intros A0 rho0 delta0 G0 Hh W C.
    destruct (cteq_sym _ _ _ _ _ _ _ (cereg_shift _ _ G0) GE C) as (R & C').
    destruct (teq_path_chead _ _ _ _ _ _ _ _ _ _ _ Hh C') as (A1 & c0 & c1 & ->).
    apply (gkan_path _ _ _ _ _ _ G0), (gkan_motv_path_parts l A1 c0 c1 A a0 a1 rho0 delta0 rho delta G0 GE);
      [| exact W | exact C].
    intros sigma r; apply IA; [reg | exact K].
  - apply (gkan_motv_head_unfold l _ _ _ GE); intros A0 rho0 delta0 G0 Hh W C.
    destruct (cteq_sym _ _ _ _ _ _ _ (cereg_shift _ _ G0) GE C) as (R & C').
    destruct (teq_sum_chead _ _ _ _ _ _ _ _ _ _ Hh C') as (A1 & B1 & ->).
    apply (gkan_sum _ _ _ _ _ G0), (gkan_motv_sum_parts l A1 B1 A B rho0 delta0 rho delta G0 GE); [| | exact W | exact C].
    + intros sigma; refine (gkan_motv_eenv _ _ _ _ _ _ _ _ (ceenv_ren_id _) (seq_refl _) (IA (fun n => n) sigma _ K)); reg.
    + intros sigma; refine (gkan_motv_eenv _ _ _ _ _ _ _ _ (ceenv_ren_id _) (seq_refl _) (IB (fun n => n) sigma _ K)); reg.
  - apply (gkan_motv_head_unfold l _ _ _ GE); intros A0 rho0 delta0 G0 Hh W C.
    destruct (cteq_sym _ _ _ _ _ _ _ (cereg_shift _ _ G0) GE C) as (R & C').
    destruct (teq_id_chead _ _ _ _ _ _ _ _ _ _ _ Hh C') as (A1 & b0 & b1 & ->).
    apply (gkan_id _ _ _ _ _ _ G0), (gkan_motv_id_path l A1 b0 b1 A a0 a1 rho0 delta0 rho delta G0 GE); [| exact W | exact C].
    intros sigma; refine (gkan_motv_eenv _ _ _ _ _ _ _ _ (ceenv_ren_id _) (seq_refl _) (IP (fun n => n) sigma _ K)); reg.
  - apply (gkan_motv_head_unfold l _ _ _ GE); intros A0 rho0 delta0 G0 Hh W C.
    destruct (cteq_sym _ _ _ _ _ _ _ (cereg_shift _ _ G0) GE C) as (R & C').
    destruct (teq_glue_off_chead _ _ _ _ _ _ _ _ _ _ _ _ Ha Hh C') as (c0 & T0 & f0 & B0 & -> & _).
    cbn [chead] in Hh.
    apply (gkan_glue_off l c0 T0 f0 B0 rho0 delta0 G0 (eq_trans (NbeStageCases.decide_call_generic c0 delta0) Hh)).
    apply (gkan_motv_glue_parts l c0 T0 f0 B0 a T f B rho0 delta0 rho delta G0 GE Hh Ha); [| | exact W | exact C].
    + intros sigma; apply IB; [reg | exact K].
    + intros sigma Hs; apply (IT sigma Hs); [reg | exact K].
  - exact (gkan_motv_glue_on l a T f B rho delta GE Ha (IT GE K)).
  - exact (gkan_motv_el_code l t rho delta A1 delta1 GE Hc (IA (cereg_code _ _ (creg_eval _ _ _ GE)) K)).
  - exact (gkan_motv_ne l t e rho delta GE He).
Qed.
