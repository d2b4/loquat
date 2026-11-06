(** The layers of a type closure related to a decoding of a neutral
    code in C4's completeness model (C4's Norm, part (n3d8h1c2b2a),
    docs/plans/c4-norm.md). A right side related, at the generic point
    of a line, to a decoding whose code line reads a neutral code is
    ([nlay_teq]) a decoding of a neutral code with the same [unlift]
    ([teq_ne]), a Glue type whose cofibration holds, over such a type
    ([teq_glue_r]), or a decoding whose code reads codes whose decodings
    are such types ([teq_el_r]): finitely many layers, which [nlay]
    records. Unlike the derivation, the layers move along cofinally
    equivalent environments and stages ([nlay_cof]), similar closures
    ([nlay_sim]) and closures with the same type formers and parts
    computing cofinally ([nlay_cabs], NbeAbsMove.v's [cabs]), so to the
    abstraction at which composition at a decoding composes
    ([nlay_el_abs], Evaluation.v's [vcom_el]); the reading of the right
    side's composition goes by induction on them (part (n3d8h1c2b2b)).

    Source: Written here, for C4's decodings; C3 (CartesianCircle) has
    no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeAbsSlots, CartesianUniverses.NbeSimNe,
    CartesianUniverses.NbeSimClo, CartesianUniverses.NbeCofReadings,
    CartesianUniverses.NbePerIrrel, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeElPrem, CartesianUniverses.NbeComEl,
    CartesianUniverses.NbeShiftCodes, CartesianUniverses.NbeKanBool,
    CartesianUniverses.ContextLaws, CartesianInterval.Decision,
    CartesianInterval.StageDecisions,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision StageDecisions Stages.
From Loquat.CartesianUniverses Require Export NbeAbsSlots.
From Loquat.CartesianUniverses Require Import NbeSimNe NbeSimClo NbeCofReadings NbePerIrrel NbeRegular
  NbeShiftCodes NbeKanBool ContextLaws NbeElPrem NbeComEl.
Import ListNotations.

(** * The layers *)

(** [nlay u n B E d]: the closure [B] under [E] at [d] is a decoding
    whose code reads, at the identity stage, a neutral code [e] with
    [unlift e = u], or a Glue type whose cofibration holds over such a
    closure, or a decoding whose code reads codes, each of whose
    decodings is such a closure; [n] bounds the number of layers above
    the neutral decoding. *)
Inductive nlay (u : tm) : nat -> ty -> cenv -> stage -> Prop :=
| nlay_ne n t E d e : ccne (ceval t E d) dvar e -> unlift e = u -> nlay u n (TEl t) E d
| nlay_glue n a T f B E d : decide [] (csubst d a) = true -> nlay u n T E d ->
    nlay u (S n) (TGlue a T f B) E d
| nlay_el n t E d : ccodes (ceval t E d) ->
    (forall A1 d1, ccode (ceval t E d) dvar A1 d1 -> nlay u n A1 (ccode_env (ceval t E d) dvar) d1) ->
    nlay u (S n) (TEl t) E d.

(** * Moves *)

(** Equivalent environments are cofinally equivalent. *)
Lemma cenv_cof_eenv rho rho' : ceenv rho rho' -> cenv_cof rho rho'.
Proof.
  intros E; split; intros m; exists m; apply env_req_le; intros k sigma;
    [exact (E k m sigma) | exact (req_sym _ _ (E k m sigma))].
Qed.


(** Along cofinally equivalent environments and stages. *)
Theorem nlay_cof u n B E d : nlay u n B E d -> cereg E ->
  forall E' d', cereg E' -> cenv_cof E E' -> seq d d' -> nlay u n B E' d'.
Proof.
  induction 1 as [n t E d e He Hu | n a T f B E d Ha HT IH | n t E d Hs Hc IH]; intros G E' d' G' HE Hd.
  - assert (Q : ccof (ceval t E d) (ceval t E' d')).
    { apply (ccof_trans _ _ _ (ccof_eval t E E' d G G' HE)), ccof_comp_eq.
      exact (comp_eq_eval _ _ _ _ _ (ceenv_refl _) Hd). }
    exact (nlay_ne _ _ _ _ _ e (ccne_cle _ _ _ _ (proj1 Q) He) Hu).
  - apply nlay_glue; [rewrite <- (decide_seq _ _ _ Hd); exact Ha | exact (IH G E' d' G' HE Hd)].
  - assert (Q : ccof (ceval t E d) (ceval t E' d')).
    { apply (ccof_trans _ _ _ (ccof_eval t E E' d G G' HE)), ccof_comp_eq.
      exact (comp_eq_eval _ _ _ _ _ (ceenv_refl _) Hd). }
    apply nlay_el; [exact (ccodes_cle _ _ (proj1 Q) Hs) |]; intros A1 d1 Hc1.
    destruct (ccode_cle _ _ _ _ _ (proj2 Q) Hc1) as (d2 & Hc2 & S2).
    exact (IH A1 d2 Hc2 (cereg_code _ _ (creg_eval _ _ _ G)) _ _ (cereg_code _ _ (creg_eval _ _ _ G'))
      (cenv_cof_code _ _ _ Q) (seq_sym _ _ S2)).
Qed.

(** A right side related to a decoding whose code reads a neutral code
    at the identity stage has layers: the derivation's constructors
    with such a left side are [teq_ne], [teq_glue_r] and [teq_el_r],
    since [teq_el_l] asks the left side's code to read a code there.
    At [teq_el_r] the code read is one decoding at stages equal
    pointwise ([ccode_unique]), so one bound serves them all. *)
Theorem nlay_teq l U c rho delta A' rho' delta' R e : cereg rho -> cereg rho' ->
  teq_ l U (TEl c) rho delta A' rho' delta' R -> ccne (ceval c rho delta) dvar e ->
  exists n, nlay (unlift e) n A' rho' delta'.
Proof.
  intros G G' D; remember (TEl c) as A eqn:EA; revert c EA G G'.
  induction D; intros c0 EA G G' He; try discriminate EA.
  - destruct (IHD c0 EA G G' He) as (n & Hn); exists (S n); apply nlay_glue; assumption.
  - injection EA as <-; destruct H as ((A1 & d1 & Hc) & _).
    exfalso; exact (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ G)) He Hc).
  - assert (Gk : cereg (ccode_env (ceval t' rho' delta') dvar)) by exact (cereg_code _ _ (creg_eval _ _ _ G')).
    pose proof H0 as ((A0 & d0 & Hc0) & _).
    destruct (H2 A0 d0 Hc0 c0 EA G Gk He) as (n & Hn).
    exists (S n); apply nlay_el; [exact H0 |]; intros A1 d1 Hc1.
    destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ (creg_eval _ _ _ G')) Hc0 Hc1) as (<- & S01).
    exact (nlay_cof _ _ _ _ _ Hn Gk _ _ Gk (cenv_cof_refl _) S01).
  - injection EA as <-; destruct H as (e0 & e' & He0 & He' & Hu).
    exists 0; apply (nlay_ne _ _ _ _ _ e' He'); rewrite <- Hu; f_equal.
    exact (ccne_unique _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ G)) He0 He).
Qed.

(** Along similar closures. *)
Theorem nlay_sim u n B E d : nlay u n B E d -> cereg E ->
  forall B' E' d', cereg E' -> cclo_sim B' E' d' B E d -> nlay u n B' E' d'.
Proof.
  induction 1 as [n t E d e He Hu | n a T f B E d Ha HT IH | n t E d Hs Hc IH]; intros G B' E' d' G' HS.
  - destruct (HS 0) as (xi & tau & EB & _); cbn [ty_ren ty_dsubst] in EB; subst B'.
    assert (C : csim (ceval (tm_ren xi (tm_dsubst tau t)) E' d') (ceval t E d)).
    { apply csim_eval; intros m; destruct (HS m) as (xi' & tau' & EB' & S & Hm).
      cbn [ty_ren ty_dsubst] in EB'; injection EB' as EB'.
      exists xi', tau'; split; [exact EB' | split; assumption]. }
    exact (nlay_ne _ _ _ _ _ e (proj2 (ccne_sim _ _ _ _ C) He) Hu).
  - destruct (HS 0) as (xi & tau & EB & S & _); cbn [ty_ren ty_dsubst] in EB; subst B'.
    apply nlay_glue; [rewrite (decide_sim _ _ _ _ S); exact Ha |].
    apply (IH G _ _ _ G'); intros m; destruct (HS m) as (xi' & tau' & EB' & S' & Hm).
    cbn [ty_ren ty_dsubst] in EB'; injection EB' as _ ET _ _.
    exists xi', tau'; split; [exact ET | split; assumption].
  - destruct (HS 0) as (xi & tau & EB & _); cbn [ty_ren ty_dsubst] in EB; subst B'.
    assert (C : csim (ceval (tm_ren xi (tm_dsubst tau t)) E' d') (ceval t E d)).
    { apply csim_eval; intros m; destruct (HS m) as (xi' & tau' & EB' & S & Hm).
      cbn [ty_ren ty_dsubst] in EB'; injection EB' as EB'.
      exists xi', tau'; split; [exact EB' | split; assumption]. }
    apply nlay_el.
    + destruct Hs as ((A0 & d0 & H0) & Hr); split.
      * destruct (ccode_sim_r _ _ _ _ _ C H0) as (A2 & d2 & _ & _ & H2 & _); exists A2, d2; exact H2.
      * intros sigma; destruct (Hr sigma) as [(A3 & d3 & H3) | (e3 & H3)].
        -- left; destruct (ccode_sim_r _ _ _ _ _ C H3) as (A2 & d2 & _ & _ & H2 & _); exists A2, d2; exact H2.
        -- right; exists e3; exact (proj2 (ccne_sim _ _ _ _ C) H3).
    + intros A1 d1 Hc1; destruct (ccode_sim _ _ _ _ _ C Hc1) as (A2 & d2 & xi2 & tau2 & Hc2 & _).
      apply (IH A2 d2 Hc2 (cereg_code _ _ (creg_eval _ _ _ G)) A1 _ d1 (cereg_code _ _ (creg_eval _ _ _ G'))).
      exact (cclo_sim_code _ _ _ _ _ _ _ (creg_eval _ _ _ G') (creg_eval _ _ _ G) C Hc1 Hc2).
Qed.

(** Along closures with the same type formers and cofibrations and
    parts computing cofinally ([cabs]). *)
Theorem nlay_cabs u n B E d : nlay u n B E d -> cereg E ->
  forall X EX, cereg EX -> cabs X B EX E d -> nlay u n X EX d.
Proof.
  induction 1 as [n t E d e He Hu | n a T f B E d Ha HT IH | n t E d Hs Hc IH]; intros G X EX GX HX.
  - destruct X as [| | | | | | | x]; cbn [cabs] in HX; try contradiction.
    exact (nlay_ne _ _ _ _ _ e (ccne_cle _ _ _ _ (proj2 HX) He) Hu).
  - destruct X as [| | | | a0 X1 g X2 | | | x]; cbn [cabs] in HX; try contradiction.
    destruct HX as (<- & H1 & _); exact (nlay_glue _ _ _ _ _ _ _ _ Ha (IH G _ _ GX H1)).
  - destruct X as [| | | | | | | x]; cbn [cabs] in HX; try contradiction.
    apply nlay_el; [exact (ccodes_cle _ _ (proj2 HX) Hs) |]; intros A1 d1 Hc1.
    destruct (ccode_cle _ _ _ _ _ (proj1 HX) Hc1) as (d2 & Hc2 & S2).
    exact (nlay_cof _ _ _ _ _ (Hc A1 d2 Hc2) (cereg_code _ _ (creg_eval _ _ _ G)) _ _
      (cereg_code _ _ (creg_eval _ _ _ GX)) (cenv_cof_code _ _ _ (ccof_sym _ _ HX)) (seq_sym _ _ S2)).
Qed.

(** * The abstraction of a code's decoding *)

(** Composition at a decoding whose code line reads the code [A1] at
    [δ1] composes at the abstraction of [A1] substituted by [δ1], under
    the environment of its base [b], its tube [T] and the paths of
    [A1]'s parts (Evaluation.v's [vcom_el]); at the identity stage of
    its line, that abstraction has the layers of [A1]. *)
Theorem nlay_el_abs u n A1 c delta1 b T : creg c -> creg b -> creg T ->
  nlay u n A1 (ccode_env c dvar) delta1 ->
  nlay u n (ty_abs [] 2 (ty_dsubst delta1 A1))
    (cenv_shift dshift (abs_env b T (ty_parts [] (ty_dsubst delta1 A1)) (ccode_env c dvar))) (dup dvar).
Proof.
  intros Rc Rb RT H.
  set (R := ccode_env c dvar) in *; set (A := ty_dsubst delta1 A1).
  assert (GR : cereg R) by exact (cereg_code _ _ Rc).
  set (s0 := dscons (dvar 0) dshift).
  assert (S0 : seq s0 dvar) by (intros [| i]; reflexivity).
  (* the decoding substituted by [δ1], at the identity stage *)
  assert (HA : nlay u n A R dvar).
  { apply (nlay_sim _ _ _ _ _ H GR _ _ _ GR); intros m; exists (fun n => n), delta1.
    split; [unfold A; rewrite ty_ren_id; reflexivity |].
    split; [apply dcomp_id_l | apply env_sim_refl]. }
  (* at the stage of the line's identity point *)
  assert (HA0 : nlay u n A (cenv_shift s0 R) s0).
  { apply (nlay_cof _ _ _ _ _ HA GR); [apply cereg_shift, GR | | exact (seq_sym _ _ S0)].
    assert (E : ceenv R (cenv_shift s0 R)).
    { exact (ceenv_sym _ _ (ceenv_trans _ _ _ (ceenv_shift_seq _ _ _ GR S0) (ceenv_shift_dvar _ GR))). }
    exact (cenv_cof_eenv _ _ E). }
  assert (GX : cereg (cenv_shift dshift (abs_env b T (ty_parts [] A) R)))
    by exact (cereg_shift _ _ (cereg_abs_env _ _ _ _ Rb RT GR)).
  pose proof (cabs_com_el A R b T GR Rb RT dshift (dvar 0)) as HX.
  exact (nlay_cabs _ _ _ _ _ HA0 (cereg_shift _ _ GR) _ _ GX HX).
Qed.
