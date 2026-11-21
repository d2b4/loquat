(** Filling in C4's completeness model (C4's Norm, part (n3d8g2),
    docs/plans/c4-norm.md): [fill A r a t b], the composition from [r]
    to a fresh dimension [y] in the line weakened past [y], read at
    each point [y] of the line from the Kan predicate [ckan_at]
    (NbeKan.v) at the weakened line, at the level at which the lines
    are equal. It is related to the other side's filler, to the tube at
    [y] where the cofibration holds, and to the base at [y = r]. The
    cases of the predicate at Σ and Π compose in families read at a
    filler.

    Source: Written here, following C3's NbeKanFill.v (CartesianCircle),
    unchanged but for its imports, the level of C4's predicate, and C3's
    laws of [cper] and [cteq] under equal environments and stages and
    dimension substitutions ([cper_csim_iff], [cper_ty_dsubst_seq],
    [cteq_ty_dsubst_seq], and C3's [cper_ext] as [cper_move]), stated
    here from C4's NbeSubstWk.v and NbeSemDsubst.v. C3's file follows
    C2's and C1c's NbeKanFill.v, and through them C1c's OpenKanSigma.v,
    whose lemma [ocomp_fill] it reads in the completeness model, after
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Theorem 4.19 (1), filling, (14) (pp. 23–24), and the remark after it
    that filling preserves equality (p. 24). The filler is related to
    the other side's, to the tube where the cofibration holds, and to
    the base at [y = r], read in the completeness model; filling is here
    a composition from [r] to a fresh dimension, where the paper's is a
    composition along the connection [i ∧ j] (p. 24).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics.
From Loquat.CartesianInterval Require InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeModelInstance.
From Loquat.CartesianUniverses Require Import NbeCperStat NbeSimClo NbeSubstWk NbeSemDsubst
  SubstLaws ContextLaws.
Import ListNotations.

(** * The filler's relations *)

(** What readers ask of a filler at a stage: at each later point it is related to the other, to the
    other tube where the cofibration holds, and to the other base at the source. *)
Definition fill_rel (A A' : ty) (r r1 : dim) (a a' : cof) (t t' b b' : tm) (E E' : cenv) (D0 : stage) : Prop :=
  forall sigma y, let D := dscons y (dcomp sigma D0) in
  cper A (cenv_shift sigma E) D (ceval (fill A r a t b) (cenv_shift sigma E) D)
    (ceval (fill A' r1 a' t' b') (cenv_shift sigma E') D) /\
  (Semantics.sat (dcomp sigma D0) a ->
   cper A (cenv_shift sigma E) D (ceval (fill A r a t b) (cenv_shift sigma E) D)
     (ctube t' E' D0 sigma y)) /\
  (dsubst (dcomp sigma D0) r = y ->
   cper A (cenv_shift sigma E) D (ceval (fill A r a t b) (cenv_shift sigma E) D)
     (comp_shift sigma (ceval b' E' D0))).

(** * Moving between a stage and its weakening *)

(** C3's laws of [cper] and [cteq] in the shapes C3's proofs use, from
    C4's NbeSubstWk.v and NbeSemDsubst.v. *)
Ltac cregs := repeat first [assumption | apply cereg_shift].

Lemma cper_csim_iff A rho delta c c' d d' : cereg rho -> creg c -> creg c' -> creg d -> creg d' ->
  csim c d -> csim c' d' -> cper A rho delta c c' <-> cper A rho delta d d'.
Proof.
  intros G Rc Rc' Rd Rd' Hc Hc'; split;
    [apply (cper_csim_r _ _ _ c c'); assumption | apply cper_csim; assumption].
Qed.

Lemma cper_ty_dsubst_seq A tau rho E E' c c' : cereg rho -> seq (dcomp E tau) E' ->
  cper (ty_dsubst tau A) rho E c c' <-> cper A rho E' c c'.
Proof.
  intros G Q; rewrite (cper_ty_dsubst _ _ _ _ _ _ G); split; intros P;
    [exact (cper_eenv _ _ _ _ _ _ _ G G (ceenv_refl _) Q P)
    | exact (cper_eenv _ _ _ _ _ _ _ G G (ceenv_refl _) (seq_sym _ _ Q) P)].
Qed.

Lemma cteq_ty_dsubst_seq l A A' tau rho rho' E E' : cereg rho -> cereg rho' ->
  seq (dcomp E tau) E' ->
  cteq l (ty_dsubst tau A) rho E (ty_dsubst tau A') rho' E <-> cteq l A rho E' A' rho' E'.
Proof.
  intros G G' Q; rewrite (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G G'); split; intros P;
    [exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G' G G' (ceenv_refl _) Q (ceenv_refl _) Q P)
    | exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G' G G' (ceenv_refl _) (seq_sym _ _ Q)
               (ceenv_refl _) (seq_sym _ _ Q) P)].
Qed.

(** C3's [cper_ext]: a relation moved to equal environments and stages
    of its type, and to equal computations. *)
Lemma cper_move A rho delta rho1 delta1 c c' d d' : cereg rho -> cereg rho1 ->
  ceenv rho rho1 -> seq delta delta1 -> comp_eq c d -> comp_eq c' d' -> creg d -> creg d' ->
  cper A rho delta c c' -> cper A rho1 delta1 d d'.
Proof.
  intros G G1 E Q Ec Ec' Rd Rd' P.
  exact (cper_ext _ _ _ _ _ _ _ G1 Ec Ec' Rd Rd' (cper_eenv _ _ _ _ _ _ _ G G1 E Q P)).
Qed.


(** A term with its dimensions substituted by [τ] reads, at a stage,
    as the term at that stage after [τ]. *)
Lemma cper_l_dsubst Y rho0 delta0 d u tau rho2 E E' : cereg rho0 -> cereg rho2 -> creg d ->
  seq (dcomp E tau) E' ->
  cper Y rho0 delta0 (ceval (tm_dsubst tau u) rho2 E) d <-> cper Y rho0 delta0 (ceval u rho2 E') d.
Proof.
  intros G0 G2 Rd Q.
  rewrite (cper_csim_iff Y rho0 delta0 _ _ (ceval u rho2 (dcomp E tau)) d G0
    ltac:(apply creg_eval, G2) Rd ltac:(apply creg_eval, G2) Rd
    (fun m => eval_dsubst_sim m u tau (cat rho2 m) E) (csim_refl d)).
  split; intros P; refine (cper_l_eq _ _ _ _ _ _ G0 ltac:(apply creg_eval, G2) _ P);
    apply comp_eq_eval; [apply ceenv_refl | exact Q | apply ceenv_refl | apply seq_sym, Q].
Qed.

Lemma cper_r_dsubst Y rho0 delta0 c u tau rho2 E E' : cereg rho0 -> cereg rho2 -> creg c ->
  seq (dcomp E tau) E' ->
  cper Y rho0 delta0 c (ceval (tm_dsubst tau u) rho2 E) <-> cper Y rho0 delta0 c (ceval u rho2 E').
Proof.
  intros G0 G2 Rc Q.
  rewrite (cper_csim_iff Y rho0 delta0 _ _ c (ceval u rho2 (dcomp E tau)) G0
    Rc ltac:(apply creg_eval, G2) Rc ltac:(apply creg_eval, G2)
    (csim_refl c) (fun m => eval_dsubst_sim m u tau (cat rho2 m) E)).
  split; intros P; refine (cper_r_eq _ _ _ _ _ _ G0 ltac:(apply creg_eval, G2) _ P);
    apply comp_eq_eval; [apply ceenv_refl | exact Q | apply ceenv_refl | apply seq_sym, Q].
Qed.

(** * The filler *)

Section Fill.

Variables (l : nat) (A A' : ty) (r r1 : dim) (a a' : cof) (t t' b b' : tm) (rho rho' : cenv)
  (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho') (Er : dsubst delta r = dsubst delta r1)
  (Ea : forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a')
  (HL : forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))
  (Hb : cper A rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta))
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x))
  (Htb : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta)))
  (K : forall sigma y, ckan_at l (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A')
     (cenv_shift sigma rho) (cenv_shift sigma rho') (dscons y (dcomp sigma delta))).

(** A term read at a stage shifted twice is read at the composite. *)
Lemma fill_line_move X sigma2 sigma z u u' :
  cper X (cenv_shift (dcomp sigma2 sigma) rho) (dscons z (dcomp (dcomp sigma2 sigma) delta))
    (ceval u (cenv_shift (dcomp sigma2 sigma) rho) (dscons z (dcomp (dcomp sigma2 sigma) delta)))
    (ceval u' (cenv_shift (dcomp sigma2 sigma) rho') (dscons z (dcomp (dcomp sigma2 sigma) delta))) ->
  cper X (cenv_shift sigma2 (cenv_shift sigma rho)) (dscons z (dcomp sigma2 (dcomp sigma delta)))
    (ceval u (cenv_shift sigma2 (cenv_shift sigma rho)) (dscons z (dcomp sigma2 (dcomp sigma delta))))
    (ceval u' (cenv_shift sigma2 (cenv_shift sigma rho')) (dscons z (dcomp sigma2 (dcomp sigma delta)))).
Proof.
  intros P.
  assert (Gc : cereg (cenv_shift (dcomp sigma2 sigma) rho)) by cregs.
  assert (G2 : cereg (cenv_shift sigma2 (cenv_shift sigma rho))) by cregs.
  assert (G2' : cereg (cenv_shift sigma2 (cenv_shift sigma rho'))) by cregs.
  assert (Q : seq (dscons z (dcomp (dcomp sigma2 sigma) delta)) (dscons z (dcomp sigma2 (dcomp sigma delta))))
    by (apply dscons_seq, dcomp_assoc).
  refine (cper_move X _ _ _ _ _ _ _ _ Gc G2 (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) Q _ _
    (creg_eval _ _ _ G2) (creg_eval _ _ _ G2') P).
  - apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_comp, G | exact Q].
  - apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_comp, G' | exact Q].
Qed.

(** The premises of the Kan predicate at the filler's line, at the point [y]. *)
Lemma fill_kan_prem sigma y :
  ckan_prem l (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A') (cenv_shift sigma rho)
    (cenv_shift sigma rho') (dscons y (dcomp sigma delta)) (dshift_dim r) (dshift_dim r1) (dvar 0) (dvar 0)
    (cshift a) (cshift a') (tm_dsubst (dup dshift) t) (tm_dsubst (dup dshift) t') (tm_dshift b) (tm_dshift b').
Proof.
  set (D := dscons y (dcomp sigma delta)).
  assert (G1 : cereg (cenv_shift sigma rho)) by cregs.
  assert (G1' : cereg (cenv_shift sigma rho')) by cregs.
  assert (QS : seq (dcomp D dshift) (dcomp sigma delta)) by (intros n; reflexivity).
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - unfold D; rewrite !dsubst_dscons_shift, !dsubst_dcomp, Er; reflexivity.
  - reflexivity.
  - intros sigma2; unfold D; rewrite !InstanceLaws.sat_line_stage; apply Ea.
  - intros sigma2 z.
    assert (Gc : cereg (cenv_shift (dcomp sigma2 sigma) rho)) by cregs.
    assert (Gc' : cereg (cenv_shift (dcomp sigma2 sigma) rho')) by cregs.
    assert (G2 : cereg (cenv_shift sigma2 (cenv_shift sigma rho))) by cregs.
    assert (G2' : cereg (cenv_shift sigma2 (cenv_shift sigma rho'))) by cregs.
    unfold D; rewrite (cteq_ty_dsubst_seq _ _ _ _ _ _ _ _ G2 G2' (seq_dcomp_dup_dshift _ _ _ _)).
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gc Gc' G2 G2'
      (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (dscons_seq _ _ _ (dcomp_assoc _ _ _))
      (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G')) (dscons_seq _ _ _ (dcomp_assoc _ _ _))
      (HL (dcomp sigma2 sigma) z)).
  - unfold D at 1; rewrite dsubst_dscons_shift.
    rewrite (cper_ty_dsubst_seq _ (dup dshift) _ (dscons (dsubst (dcomp sigma delta) r) D)
      (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta)) _ _ G1
      ltac:(intros [| n]; reflexivity)).
    unfold tm_dshift.
    rewrite (cper_l_dsubst _ _ _ _ _ _ _ _ _ G1 G1 ltac:(apply creg_eval, G1') QS).
    rewrite (cper_r_dsubst _ _ _ _ _ _ _ _ _ G1 G1' ltac:(apply creg_eval, G1) QS).
    refine (cper_eenv _ _ _ _ _ _ _ G1 G1 (ceenv_refl _) _ (cper_shift_eval A _ _ _ _ _ _ _ _ sigma G G G' Hb)).
    intros [| n]; [symmetry; apply dsubst_dcomp | reflexivity].
  - intros sigma2 z Hs; unfold D in Hs; rewrite InstanceLaws.sat_line_stage in Hs.
    assert (G2 : cereg (cenv_shift sigma2 (cenv_shift sigma rho))) by cregs.
    assert (G2' : cereg (cenv_shift sigma2 (cenv_shift sigma rho'))) by cregs.
    unfold ctube, D; rewrite (cper_ty_dsubst_seq _ _ _ _ _ _ _ G2 (seq_dcomp_dup_dshift _ _ _ _)).
    rewrite (cper_l_dsubst _ _ _ _ _ _ _ _ _ G2 G2 ltac:(apply creg_eval, G2') (seq_dcomp_dup_dshift _ _ _ _)).
    rewrite (cper_r_dsubst _ _ _ _ _ _ _ _ _ G2 G2' ltac:(apply creg_eval, G2) (seq_dcomp_dup_dshift _ _ _ _)).
    apply fill_line_move, (Ht _ _ Hs).
  - intros sigma2 Hs; unfold D in Hs; rewrite InstanceLaws.sat_line_stage in Hs.
    assert (G2 : cereg (cenv_shift sigma2 (cenv_shift sigma rho))) by cregs.
    assert (Gc : cereg (cenv_shift (dcomp sigma2 sigma) rho)) by cregs.
    set (q := dsubst (dcomp (dcomp sigma2 sigma) delta) r).
    assert (Eq : dsubst (dcomp sigma2 D) (dshift_dim r) = q)
      by (unfold q, D; rewrite !dsubst_dcomp, dsubst_dscons_shift, !dsubst_dcomp; reflexivity).
    assert (Q : seq (dscons q (dcomp (dcomp sigma2 sigma) delta))
                  (dscons q (dcomp sigma2 (dcomp sigma delta))))
      by (apply dscons_seq, dcomp_assoc).
    assert (Rb : creg (ceval (tm_dshift b) (cenv_shift sigma2 (cenv_shift sigma rho)) (dcomp sigma2 D)))
      by (apply creg_eval, G2).
    rewrite Eq; unfold ctube, D; rewrite (cper_ty_dsubst_seq _ _ _ _ _ _ _ G2 (seq_dcomp_dup_dshift _ _ _ _)).
    apply (cper_r_eq _ _ _ _ _ _ G2 ltac:(apply creg_shift, creg_eval, G1)
      (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G1))).
    unfold tm_dshift in Rb |- *; unfold D in Rb.
    rewrite (cper_l_dsubst _ _ _ _ _ _ _ _ _ G2 G2 Rb (seq_dcomp_dup_dshift _ _ _ _)).
    rewrite (cper_r_dsubst _ _ _ _ _ _ _ _ _ G2 G2 ltac:(apply creg_eval, G2)
      (fun n => eq_refl : dcomp (dcomp sigma2 (dscons y (dcomp sigma delta))) dshift n
                          = dcomp sigma2 (dcomp sigma delta) n)).
    pose proof (Htb _ Hs) as P; fold q in P; unfold ctube in P.
    refine (cper_move A _ _ _ _ _ _ _ _ Gc G2 (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) Q _ _
      (creg_eval _ _ _ G2) (creg_eval _ _ _ G2) P).
    + apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_comp, G | exact Q].
    + eapply comp_eq_trans; [apply comp_eq_shift_eval, G |].
      apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_comp, G | apply dcomp_assoc].
Qed.

(** The filler at the point [y]: related to the other side's, to the
    tube where the cofibration holds, and to the base at [y = r]. *)
Lemma fill_kan : fill_rel A A' r r1 a a' t t' b b' rho rho' delta.
Proof.
  intros sigma y D.
  assert (G1 : cereg (cenv_shift sigma rho)) by cregs.
  assert (G1' : cereg (cenv_shift sigma rho')) by cregs.
  assert (QD : seq (dcomp (dscons y D) (dup dshift)) D) by (intros [| n]; reflexivity).
  assert (QS : seq (dcomp D dshift) (dcomp sigma delta)) by (intros n; reflexivity).
  destruct (fill_kan_prem sigma y) as (E1 & E2 & E3 & E4 & E5 & E6 & E7); fold D in E1, E2, E3, E4, E5, E6, E7.
  destruct (K sigma y _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (P1 & P2 & P3).
  fold D in P1, P2, P3; change (dsubst D (dvar 0)) with y in P1, P2, P3.
  rewrite (cper_ty_dsubst_seq _ _ _ _ _ _ _ G1 QD) in P1.
  rewrite (cper_ty_dsubst_seq _ _ _ _ _ _ _ G1 QD) in P2.
  rewrite (cper_ty_dsubst_seq _ _ _ _ _ _ _ G1 QD) in P3.
  assert (R : creg (ceval (fill A r a t b) (cenv_shift sigma rho) D)) by (apply creg_eval, G1).
  unfold fill in R |- *; split; [exact P1 | split].
  + intros Ha.
    assert (Ha' : Semantics.sat D (cshift a)) by (unfold D; apply sat_cshift, Ha).
    specialize (P2 Ha').
    rewrite (cper_r_dsubst _ _ _ _ _ _ _ _ _ G1 G1' R QD) in P2; exact P2.
  + intros Ey.
    assert (Ey' : dsubst D (dshift_dim r) = y) by (unfold D; rewrite dsubst_dscons_shift; exact Ey).
    specialize (P3 Ey'); unfold tm_dshift in P3.
    rewrite (cper_r_dsubst _ _ _ _ _ _ _ _ _ G1 G1' R QS) in P3.
    exact (cper_r_eq _ _ _ _ _ _ G1 ltac:(apply creg_shift, creg_eval, G')
      (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G')) P3).
Qed.

End Fill.
