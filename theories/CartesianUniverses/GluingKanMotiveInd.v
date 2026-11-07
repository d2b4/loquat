(** The Kan predicate's induction over valid lines (GluingKanMotiveValid.v), on the derivation in
    [glu_] of the closure: the motive over valid lines holds at the closure of every derivation,
    given the predicate at every closure at each level below ([glu_kan_motv]). At a Π, Σ or path
    closure, or a Glue closure off its cofibration, a valid line at its head equal to it is of the
    same former ([cteq_head_pi], [cteq_head_sigma], [cteq_head_path], [cteq_head_glue]), so
    Kan by the case at that former, from its parts' predicates, which
    GluingKanMotiveValidPi.v, GluingKanMotiveValidSigma.v and GluingKanMotiveValidGlue.v give
    from the motive at the closure's parts, which the induction holds. At a decoding of a code
    and at a Glue type on its cofibration, the motive is the motive at the decoding or at its
    [T] ([gkan_motv_el_code], [gkan_motv_glue_on]), and GluingKanMotiveValid.v gives the leaves.
    Part (n4e7e6c1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here. C3 (CartesianCircle) goes by the size of the line and has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingKanMotiveValidGlue.
From Loquat.CartesianUniverses Require Import NbeRegularRead.
Import List.ListNotations.

(** * Lines at their head *)

(** A line at its head equal to a Π, Σ or path closure, or to a Glue closure off its
    cofibration, is of the same former. *)
Lemma cteq_head_pi l A rho delta X Y E D : chead A delta -> cteq l A rho delta (TPi X Y) E D ->
  exists A1 B1, A = TPi A1 B1.
Proof.
  intros Hh (R & H); unfold teq in H.
  inversion H; subst; cbn [chead] in Hh; solve [eauto | contradiction | congruence].
Qed.

Lemma cteq_head_sigma l A rho delta X Y E D : chead A delta -> cteq l A rho delta (TSigma X Y) E D ->
  exists A1 B1, A = TSigma A1 B1.
Proof.
  intros Hh (R & H); unfold teq in H.
  inversion H; subst; cbn [chead] in Hh; solve [eauto | contradiction | congruence].
Qed.

Lemma cteq_head_path l A rho delta X b0 b1 E D : chead A delta -> cteq l A rho delta (TPath X b0 b1) E D ->
  exists A1 a0 a1, A = TPath A1 a0 a1.
Proof.
  intros Hh (R & H); unfold teq in H.
  inversion H; subst; cbn [chead] in Hh; solve [eauto | contradiction | congruence].
Qed.

Lemma cteq_head_glue l A rho delta a T f B E D : chead A delta -> decide [] (csubst D a) = false ->
  cteq l A rho delta (TGlue a T f B) E D -> exists c0 T0 f0 B0, A = TGlue c0 T0 f0 B0.
Proof.
  intros Hh Ha (R & H); unfold teq in H.
  inversion H; subst; cbn [chead] in Hh; solve [eauto 6 | contradiction | congruence].
Qed.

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
  (forall j, j < l -> forall Y rho delta, cereg rho -> gkan j Y rho delta) -> gkan_motv l X E D.
Proof.
  intros Dg; induction Dg as
    [ rho delta P Q | rho delta P Q | j rho delta P Q Hj _ _
    | A B rho delta PA EA PB EB P Q DA IA DB IB _ _
    | A B rho delta PA EA PB EB P Q DA IA DB IB _ _
    | A a0 a1 rho delta PA EA P Q DA IA _ _
    | a T f B rho delta PB EB PT ET PF EF P Q Ha DB IB DT IT DF IF _ _
    | a T f B rho delta P Q Ha DT IT
    | t rho delta A1 delta1 P Q Hc DA IA
    | t rho delta e P Q He _ _ ]; intros GE K.
  - exact (gkan_motv_bool l rho delta GE).
  - exact (gkan_motv_s1 l rho delta GE).
  - exact (gkan_motv_univ l j rho delta GE (K j Hj)).
  - apply (gkan_motv_head_unfold l _ _ _ GE); intros A0 rho0 delta0 G0 Hh W C.
    destruct (cteq_head_pi _ _ _ _ _ _ _ _ Hh C) as (A1 & B1 & ->).
    apply (gkan_pi _ _ _ _ _ G0), (gkan_motv_pi_parts l A1 B1 A B rho0 delta0 rho delta G0 GE); [| | exact C].
    + intros xi sigma; apply IA; [reg | exact K].
    + intros xi sigma c Hc; apply IB; [exact Hc | | exact K].
      apply cereg_ccons; [exact (proj1 (cper_reg _ _ _ _ _ Hc)) | reg].
  - apply (gkan_motv_head_unfold l _ _ _ GE); intros A0 rho0 delta0 G0 Hh W C.
    destruct (cteq_head_sigma _ _ _ _ _ _ _ _ Hh C) as (A1 & B1 & ->).
    apply (gkan_sigma _ _ _ _ _ G0), (gkan_motv_sigma_parts l A1 B1 A B rho0 delta0 rho delta G0 GE); [| | exact W | exact C].
    + intros xi sigma; apply IA; [reg | exact K].
    + intros xi sigma c Hc; apply IB; [exact Hc | | exact K].
      apply cereg_ccons; [exact (proj1 (cper_reg _ _ _ _ _ Hc)) | reg].
  - apply (gkan_motv_head_unfold l _ _ _ GE); intros A0 rho0 delta0 G0 Hh W C.
    destruct (cteq_head_path _ _ _ _ _ _ _ _ _ Hh C) as (A1 & c0 & c1 & ->).
    apply (gkan_path _ _ _ _ _ _ G0), (gkan_motv_path_parts l A1 c0 c1 A a0 a1 rho0 delta0 rho delta G0 GE);
      [| exact W | exact C].
    intros sigma r; apply IA; [reg | exact K].
  - apply (gkan_motv_head_unfold l _ _ _ GE); intros A0 rho0 delta0 G0 Hh W C.
    destruct (cteq_head_glue _ _ _ _ _ _ _ _ _ _ Hh Ha C) as (c0 & T0 & f0 & B0 & ->).
    cbn [chead] in Hh.
    apply (gkan_glue_off l c0 T0 f0 B0 rho0 delta0 G0 (eq_trans (decide_call_generic c0 delta0) Hh)).
    apply (gkan_motv_glue_parts l c0 T0 f0 B0 a T f B rho0 delta0 rho delta G0 GE Hh Ha); [| | exact W | exact C].
    + intros sigma; apply IB; [reg | exact K].
    + intros sigma Hs; apply (IT sigma Hs); [reg | exact K].
  - exact (gkan_motv_glue_on l a T f B rho delta GE Ha (IT GE K)).
  - exact (gkan_motv_el_code l t rho delta A1 delta1 GE Hc (IA (cereg_code _ _ (creg_eval _ _ _ GE)) K)).
  - exact (gkan_motv_ne l t e rho delta GE He).
Qed.
