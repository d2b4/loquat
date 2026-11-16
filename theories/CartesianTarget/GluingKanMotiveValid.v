(** The Kan predicate's induction (GluingKanMotive.v) over valid lines,
    and its leaves. A closure is valid when it is equal to itself in the
    model at every renaming and stage of its environment (GluingKan.v's
    [kvalid]), as a line of an instance is; the motive over valid lines
    ([gkan_motv]) asks [gkan] at every valid line equal to the closure.
    A valid decoding line reads natural codes (NbeUnatOfTeq.v's
    [unat_of_teq], [el_line_nat]), and the abstraction of the code's
    decoding is valid (NbeElAbsRen.v's [teq_el_abs_ren],
    [el_abs_valid]), so the predicate at the valid lines at their head
    gives the motive over valid lines ([gkan_motv_head_unfold]), with no
    naturality hypothesis, as GluingKanMotiveEl.v's
    [gkan_mot_head_unfold] needs. So the motive holds at the leaves of
    the induction: [bool], the circle, [nat], the empty type and unit
    ([cteq_head_con]), a universe given the predicate at the level
    below, and a decoding of a neutral code. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingKanMotiveValid.v
    (CartesianUniverses), whose header gives the sources; the leaves at
    [nat], the empty type and unit are new.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export GluingKanMotiveLeaves.
From Loquat.CartesianTarget Require Import GluingKanLeaves GluingKanCode GluingKanGlueOn
  GluingKanUniv NbeUnatOfTeq NbeElAbsRen NbeKanGlueAny NbeComEl NbeElPrem NbeShiftSumId
  GluingKanGnf.
Import List.ListNotations.

(** * The motive over valid lines *)

(** The motive over valid lines: every valid syntactic line equal in the model to the closure
    [X] at [E] and [D] is Kan. *)
Definition gkan_motv (l : nat) (X : ty) (E : cenv) (D : stage) : Prop :=
  forall A rho delta, cereg rho -> kvalid l A (cenv_shift dshift rho) (dup delta) ->
    cteq l A (cenv_shift dshift rho) (dup delta) X E D -> gkan l A rho delta.

(** The motive over all lines gives it. *)
Lemma gkan_motv_of l X E D : gkan_mot l X E D -> gkan_motv l X E D.
Proof. intros M A rho delta G _; exact (M A rho delta G). Qed.

(** * A valid decoding line *)

Section ElLine.

Variables (l : nat) (u : tm) (rho : cenv) (delta : stage).
Hypotheses (G : cereg rho) (W : kvalid l (TEl u) (cenv_shift dshift rho) (dup delta)).

(** The line's environment and stage at which [gkan_el_code] reads its code. *)
Let E1 := cenv_shift dshift (cenv_shift dvar rho).
Let D1 := dup (dcomp dvar delta).

Lemma el_valid_id : kvalid l (TEl u) E1 D1.
Proof.
  assert (GS : cereg (cenv_shift dshift rho)) by reg.
  assert (G1 : cereg E1) by (unfold E1; reg).
  refine (kvalid_eenv l (TEl u) _ _ E1 D1 GS G1 _ _ W).
  - exact (ceenv_sym _ _ (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) (ceenv_shift_seq _ _ _ G (dcomp_id_r _)))).
  - intros n; symmetry; apply dup_ext, dcomp_id_l.
Qed.

(** The code the line reads there is natural. *)
Theorem el_line_nat : unat (teq l) (ceval u E1 D1).
Proof.
  assert (G1 : cereg E1) by (unfold E1; reg).
  apply (unat_of_teq l u E1 D1 G1); intros xi sigma.
  destruct (el_valid_id xi sigma) as (R & H).
  exists (TEl u), (cenv_ren xi (cenv_shift sigma E1)), (dcomp sigma D1), R; split; [reg | exact H].
Qed.

(** The abstraction of the code's decoding is valid. *)
Lemma el_abs_valid A1 delta1 T B : ccode (ceval u E1 D1) dvar A1 delta1 ->
  kvalid l (ty_abs [] 2 (ty_dsubst delta1 A1))
    (cenv_shift dshift (el_env u T B (cenv_shift dvar rho) (dcomp dvar delta) A1 delta1)) (dup dvar).
Proof.
  intros Hc xi sigma.
  assert (G1 : cereg E1) by (unfold E1; reg).
  assert (Rb : creg (ceval B (cenv_shift dvar rho) (dcomp dvar delta))) by (apply creg_eval; reg).
  assert (RT : creg (cvtube (ceval T E1 D1))) by (apply creg_cvtube, creg_eval, G1).
  assert (Gk : cereg (ccode_env (ceval u E1 D1) dvar)) by reg.
  assert (Ga : cereg (el_env u T B (cenv_shift dvar rho) (dcomp dvar delta) A1 delta1))
    by exact (cereg_abs_env _ _ _ _ Rb RT Gk).
  set (x := dsubst sigma (dvar 0)); set (s := dcomp sigma dshift).
  assert (GP : cereg (cenv_ren xi (cenv_shift (dscons x s) E1))) by reg.
  destruct (el_valid_id xi (dscons x s)) as (R & DT).
  destruct (teq_el_abs_ren l l u E1 D1 A1 delta1 _ _ s x xi _ _ _ R (le_n l) G1 Rb RT GP el_line_nat Hc DT)
    as (R' & DA).
  assert (GQ : cereg (cenv_ren xi (cenv_shift s (el_env u T B (cenv_shift dvar rho) (dcomp dvar delta) A1 delta1))))
    by reg.
  pose proof (ex_intro _ R' DA : cteq l _ _ _ _ _ _) as C1.
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ GQ GP GQ C1 (cteq_sym _ _ _ _ _ _ _ GQ GP C1)) as C2.
  assert (GR : cereg (cenv_ren xi (cenv_shift sigma
                 (cenv_shift dshift (el_env u T B (cenv_shift dvar rho) (dcomp dvar delta) A1 delta1))))) by reg.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GQ GQ GR GR _ _ _ _ C2).
  1, 3: exact (ceenv_ren xi _ _ (ceenv_sym _ _ (ceenv_shift_comp _ _ _ Ga))).
  all: intros [| n]; reflexivity.
Qed.

End ElLine.

(** * The motive *)

(** The predicate at every valid line at its head equal to the closure gives the motive over
    valid lines. *)
Theorem gkan_motv_head_unfold l X E D : cereg E ->
  (forall A rho delta, cereg rho -> chead A (dup delta) -> kvalid l A (cenv_shift dshift rho) (dup delta) ->
     cteq l A (cenv_shift dshift rho) (dup delta) X E D -> gkan l A rho delta) ->
  gkan_motv l X E D.
Proof.
  intros GE H A; induction A; intros rho delta G W C;
    try (apply H; [exact G | cbn [chead]; tauto | exact W | exact C]).
  - assert (GS : cereg (cenv_shift dshift rho)) by reg.
    destruct (decide [] (csubst (dup delta) c)) eqn:Hc.
    + apply (gkan_glue_on l c A1 t A2 rho delta G (eq_trans (NbeStageCases.decide_call_generic c delta) Hc)).
      apply IHA1; [exact G | | exact (cteq_glue_on_l _ _ _ _ _ _ _ _ _ _ GS GE Hc C)].
      intros xi sigma.
      assert (GX : cereg (cenv_ren xi (cenv_shift sigma (cenv_shift dshift rho)))) by reg.
      pose proof (decide_dcomp c sigma (dup delta) Hc) as Hs.
      exact (cteq_glue_on_l _ _ _ _ _ _ _ _ _ _ GX GX Hs (cteq_glue_on_r _ _ _ _ _ _ _ _ _ _ GX GX Hs (W xi sigma))).
    + apply H; [exact G | cbn [chead]; exact Hc | exact W | exact C].
  - destruct (el_line_id l X E D t rho delta GE G C) as (R & C1).
    destruct (teq_el_code_ne _ _ _ _ _ _ _ _ _ C1) as [(A1 & d1 & Hc) | (e & He)].
    + apply (gkan_el_code l l t rho delta A1 d1 G Hc (el_line_nat l t rho delta G W)); intros T B.
      assert (G2 : cereg (cenv_shift dshift (cenv_shift dvar rho))) by reg.
      assert (Rb : creg (ceval B (cenv_shift dvar rho) (dcomp dvar delta))) by (apply creg_eval; reg).
      assert (RT : creg (cvtube (ceval T (cenv_shift dshift (cenv_shift dvar rho)) (dup (dcomp dvar delta)))))
        by (apply creg_cvtube, creg_eval, G2).
      assert (Gk : cereg (ccode_env (ceval t (cenv_shift dshift (cenv_shift dvar rho)) (dup (dcomp dvar delta))) dvar))
        by reg.
      destruct (el_line_pt l X E D t rho delta GE G C) as (R2 & Dt).
      destruct (teq_el_abs t _ _ A1 d1 _ _ G2 Rb RT Hc l _ _ _ _ dshift (dvar 0) _ _ _ _ GE C1 Dt) as (R' & DX).
      apply H.
      * exact (cereg_abs_env _ _ _ _ Rb RT Gk).
      * apply chead_abs, chead_dsubst.
        apply (chead_seq A1 d1); [| exact (teq_el_cheads _ _ _ _ _ _ _ _ _ _ C1 Hc _ _ _ Hc)].
        exact (seq_sym _ _ (seq_dup_id_comp _)).
      * exact (el_abs_valid l t rho delta G W A1 d1 T B Hc).
      * exists R'; exact DX.
    + exact (gkan_el_ne l t rho delta e G He).
Qed.

(** * The leaves *)

Corollary gkan_motv_bool l E D : cereg E -> gkan_motv l TBool E D.
Proof.
  intros GE; apply (gkan_motv_head_unfold l _ E D GE); intros A rho delta G Hh _ C.
  rewrite (cteq_head_closed _ _ _ _ _ _ _ Hh C (or_introl eq_refl)); exact (gkan_bool l rho delta G).
Qed.

Corollary gkan_motv_s1 l E D : cereg E -> gkan_motv l TS1 E D.
Proof.
  intros GE; apply (gkan_motv_head_unfold l _ E D GE); intros A rho delta G Hh _ C.
  rewrite (cteq_head_closed _ _ _ _ _ _ _ Hh C (or_intror (or_introl eq_refl))); exact (gkan_s1 l rho delta G).
Qed.

(** At a universe, given the predicate at the level below. *)
Corollary gkan_motv_univ l k E D : cereg E -> (forall X rho delta, cereg rho -> gkanv k X rho delta) ->
  gkan_motv l (TU k) E D.
Proof.
  intros GE K; apply (gkan_motv_head_unfold l _ E D GE); intros A rho delta G Hh _ C.
  rewrite (cteq_head_closed _ _ _ _ _ _ _ Hh C (or_intror (or_intror (ex_intro _ k eq_refl)))).
  exact (gkan_univ l k rho delta G K).
Qed.

(** A line at its head equal to [nat], the empty type or unit is that type. *)
Lemma cteq_head_con l A rho delta X E D : chead A delta -> cteq l A rho delta X E D ->
  X = TNat \/ X = TEmpty \/ X = TUnit -> A = X.
Proof.
  intros Hh (R & H) HX; unfold teq in H.
  destruct HX as [-> | [-> | ->]]; inversion H; subst; cbn [chead] in Hh;
    solve [reflexivity | contradiction | congruence].
Qed.

Corollary gkan_motv_nat l E D : cereg E -> gkan_motv l TNat E D.
Proof.
  intros GE; apply (gkan_motv_head_unfold l _ E D GE); intros A rho delta G Hh _ C.
  rewrite (cteq_head_con _ _ _ _ _ _ _ Hh C (or_introl eq_refl)); exact (gkan_nat l rho delta G).
Qed.

Corollary gkan_motv_empty l E D : cereg E -> gkan_motv l TEmpty E D.
Proof.
  intros GE; apply (gkan_motv_head_unfold l _ E D GE); intros A rho delta G Hh _ C.
  rewrite (cteq_head_con _ _ _ _ _ _ _ Hh C (or_intror (or_introl eq_refl))); exact (gkan_empty l rho delta G).
Qed.

Corollary gkan_motv_unit l E D : cereg E -> gkan_motv l TUnit E D.
Proof.
  intros GE; apply (gkan_motv_head_unfold l _ E D GE); intros A rho delta G Hh _ C.
  rewrite (cteq_head_con _ _ _ _ _ _ _ Hh C (or_intror (or_intror eq_refl))); exact (gkan_unit l rho delta G).
Qed.

Corollary gkan_motv_ne l t e E D : cereg E -> ccne (ceval t E D) dvar e -> gkan_motv l (TEl t) E D.
Proof. intros GE He; exact (gkan_motv_of _ _ _ _ (gkan_mot_ne l t e E D GE He)). Qed.
