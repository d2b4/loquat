(** Filling in C1c's completeness model: [fill A r a t b], the
    composition from [r] to a fresh dimension [y] in the line weakened
    past [y], read at each point [y] of the line from the Kan predicate
    [ckan_at] (NbeKan.v) at the weakened line. It is related to the
    other side's filler, to the tube at [y] where the cofibration
    holds, and to the base at [y = r]. The cases of the predicate at Σ
    and Π compose in families read at a filler.

    Source: Written here, following C1c's OpenKanSigma.v, whose lemma
    [ocomp_fill] this file reads in the completeness model, after
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Theorem 4.19 (1), filling (p. 23).

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeKan, CartesianPiSigma.NbeSemPath,
    CartesianPiSigma.SubstLaws, CartesianPiSigma.ContextLaws,
    CartesianInterval.Semantics, CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics.
From Loquat.CartesianInterval Require InstanceLaws.
From Loquat.CartesianPiSigma Require Export NbeKan.
From Loquat.CartesianPiSigma Require Import NbeSemPath SubstLaws ContextLaws.
Import ListNotations.

(** * Moving between a stage and its weakening *)

(** Similar computations are related alike. *)
Lemma cper_csim_iff Y rho0 delta0 c c' d d' : cereg rho0 -> creg c -> creg c' -> creg d -> creg d' ->
  csim c d -> csim c' d' -> cper Y rho0 delta0 c c' <-> cper Y rho0 delta0 d d'.
Proof.
  intros G0 Rc Rc' Rd Rd' Hc Hc'.
  refine (proj1 (cper_cteq_sim Y) _ _ _ _ _ _ _ _ _ G0 G0 _ Rc Rc' Rd Rd' Hc Hc').
  intros m; exists (fun n => n), dvar; rewrite ty_dsubst_id, ty_ren_id.
  split; [reflexivity | split; [intros i; reflexivity | intros k s; apply rsim_refl]].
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

(** A line weakened past a dimension is the line at the stage without
    it. *)
Lemma cper_dup Y rho0 E E' c c' : cereg rho0 -> seq (dcomp E (dup dshift)) E' ->
  cper (ty_dsubst (dup dshift) Y) rho0 E c c' <-> cper Y rho0 E' c c'.
Proof.
  intros G0 Q; rewrite (cper_ty_dsubst _ _ _ _ _ _ G0).
  split; intros P; destruct (cper_reg _ _ _ _ _ P) as (R & R');
    refine (cper_ext _ _ _ _ _ _ _ _ _ G0 G0 (ceenv_refl _) _ (comp_eq_refl _) (comp_eq_refl _) R R' P);
    [exact Q | apply seq_sym, Q].
Qed.

Lemma cteq_dup Y Y' rho0 rho0' E E' : cereg rho0 -> cereg rho0' -> seq (dcomp E (dup dshift)) E' ->
  cteq (ty_dsubst (dup dshift) Y) rho0 E (ty_dsubst (dup dshift) Y') rho0' E <->
  cteq Y rho0 E' Y' rho0' E'.
Proof.
  intros G0 G0' Q; rewrite (cteq_ty_dsubst _ _ _ _ _ _ _ _ G0 G0').
  split; intros P.
  - exact (cteq_ext _ _ _ _ _ _ _ _ _ _ G0 G0 G0' G0' (ceenv_refl _) Q (ceenv_refl _) Q P).
  - exact (cteq_ext _ _ _ _ _ _ _ _ _ _ G0 G0 G0' G0' (ceenv_refl _) (seq_sym _ _ Q)
      (ceenv_refl _) (seq_sym _ _ Q) P).
Qed.

(** The stages of the weakened line, over a point [z] of its direction
    and a point [y] of the filler, are those of the line at [z]. *)
Lemma seq_dup sigma2 z y s :
  seq (dcomp (dscons z (dcomp sigma2 (dscons y s))) (dup dshift)) (dscons z (dcomp sigma2 s)).
Proof. intros [| n]; reflexivity. Qed.

Lemma sat_cshift_dscons y s a : Semantics.sat (dscons y s) (cshift a) <-> Semantics.sat s a.
Proof. unfold cshift; rewrite sat_csubst; reflexivity. Qed.

(** * The filler *)

Section Fill.

Variables (A A' : ty) (r r1 : dim) (a a' : cof) (t t' b b' : tm) (rho rho' : cenv)
  (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho') (Er : dsubst delta r = dsubst delta r1)
  (Ea : forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a')
  (HL : forall sigma x, cteq A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))
  (Hb : cper A rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta))
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x))
  (Htb : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta)))
  (K : forall sigma y, ckan_at (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A')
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
  refine (cper_ext X _ _ _ _ _ _ _ _ Gc G2 (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) Q _ _
    (creg_eval _ _ _ G2) (creg_eval _ _ _ G2') P).
  - apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_comp, G | exact Q].
  - apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_comp, G' | exact Q].
Qed.

(** The filler at the point [y]: related to the other side's, to the
    tube where the cofibration holds, and to the base at [y = r]. *)
Lemma fill_kan sigma y :
  let D := dscons y (dcomp sigma delta) in
  cper A (cenv_shift sigma rho) D (ceval (fill A r a t b) (cenv_shift sigma rho) D)
    (ceval (fill A' r1 a' t' b') (cenv_shift sigma rho') D) /\
  (Semantics.sat (dcomp sigma delta) a ->
   cper A (cenv_shift sigma rho) D (ceval (fill A r a t b) (cenv_shift sigma rho) D)
     (ctube t' rho' delta sigma y)) /\
  (dsubst (dcomp sigma delta) r = y ->
   cper A (cenv_shift sigma rho) D (ceval (fill A r a t b) (cenv_shift sigma rho) D)
     (comp_shift sigma (ceval b' rho' delta))).
Proof.
  intros D.
  assert (G1 : cereg (cenv_shift sigma rho)) by cregs.
  assert (G1' : cereg (cenv_shift sigma rho')) by cregs.
  assert (QD : seq (dcomp (dscons y D) (dup dshift)) D) by (intros [| n]; reflexivity).
  assert (QS : seq (dcomp D dshift) (dcomp sigma delta)) by (intros n; reflexivity).
  pose proof (K sigma y (dshift_dim r) (dshift_dim r1) (dvar 0) (dvar 0) (cshift a) (cshift a')
    (tm_dsubst (dup dshift) t) (tm_dsubst (dup dshift) t') (tm_dshift b) (tm_dshift b')) as P;
    fold D in P.
  destruct P as (P1 & P2 & P3).
  - unfold D; rewrite !dsubst_dscons_shift, !dsubst_dcomp, Er; reflexivity.
  - reflexivity.
  - intros sigma2; unfold D; rewrite !InstanceLaws.sat_line_stage; apply Ea.
  - intros sigma2 z.
    assert (Gc : cereg (cenv_shift (dcomp sigma2 sigma) rho)) by cregs.
    assert (Gc' : cereg (cenv_shift (dcomp sigma2 sigma) rho')) by cregs.
    assert (G2 : cereg (cenv_shift sigma2 (cenv_shift sigma rho))) by cregs.
    assert (G2' : cereg (cenv_shift sigma2 (cenv_shift sigma rho'))) by cregs.
    unfold D; rewrite (cteq_dup _ _ _ _ _ _ G2 G2' (seq_dup _ _ _ _)).
    exact (cteq_ext _ _ _ _ _ _ _ _ _ _ Gc G2 Gc' G2'
      (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (dscons_seq _ _ _ (dcomp_assoc _ _ _))
      (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G')) (dscons_seq _ _ _ (dcomp_assoc _ _ _))
      (HL (dcomp sigma2 sigma) z)).
  - unfold D at 1; rewrite dsubst_dscons_shift.
    rewrite (cper_dup _ _ (dscons (dsubst (dcomp sigma delta) r) D)
      (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta)) _ _ G1
      ltac:(intros [| n]; reflexivity)).
    unfold tm_dshift.
    rewrite (cper_l_dsubst _ _ _ _ _ _ _ _ _ G1 G1 ltac:(apply creg_eval, G1') QS).
    rewrite (cper_r_dsubst _ _ _ _ _ _ _ _ _ G1 G1' ltac:(apply creg_eval, G1) QS).
    pose proof (cper_shift A rho _ _ _ sigma G Hb) as S.
    refine (cper_ext A _ _ _ _ _ _ _ _ G1 G1 (ceenv_refl _) _ _ _
      (creg_eval _ _ _ G1) (creg_eval _ _ _ G1') S).
    + intros [| n]; [symmetry; apply dsubst_dcomp | reflexivity].
    + apply comp_eq_eval_shift, G.
    + apply comp_eq_eval_shift, G'.
  - intros sigma2 z Hs; unfold D in Hs; rewrite InstanceLaws.sat_line_stage in Hs.
    assert (G2 : cereg (cenv_shift sigma2 (cenv_shift sigma rho))) by cregs.
    assert (G2' : cereg (cenv_shift sigma2 (cenv_shift sigma rho'))) by cregs.
    unfold ctube, D; rewrite (cper_dup _ _ _ _ _ _ G2 (seq_dup _ _ _ _)).
    rewrite (cper_l_dsubst _ _ _ _ _ _ _ _ _ G2 G2 ltac:(apply creg_eval, G2') (seq_dup _ _ _ _)).
    rewrite (cper_r_dsubst _ _ _ _ _ _ _ _ _ G2 G2' ltac:(apply creg_eval, G2) (seq_dup _ _ _ _)).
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
    rewrite Eq; unfold ctube, D; rewrite (cper_dup _ _ _ _ _ _ G2 (seq_dup _ _ _ _)).
    apply (cper_r_eq _ _ _ _ _ _ G2 ltac:(apply creg_shift, creg_eval, G1)
      (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G1))).
    unfold tm_dshift in Rb |- *; unfold D in Rb.
    rewrite (cper_l_dsubst _ _ _ _ _ _ _ _ _ G2 G2 Rb (seq_dup _ _ _ _)).
    rewrite (cper_r_dsubst _ _ _ _ _ _ _ _ _ G2 G2 ltac:(apply creg_eval, G2)
      (fun n => eq_refl : dcomp (dcomp sigma2 (dscons y (dcomp sigma delta))) dshift n
                          = dcomp sigma2 (dcomp sigma delta) n)).
    pose proof (Htb _ Hs) as P; fold q in P; unfold ctube in P.
    refine (cper_ext A _ _ _ _ _ _ _ _ Gc G2 (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) Q _ _
      (creg_eval _ _ _ G2) (creg_eval _ _ _ G2) P).
    + apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_comp, G | exact Q].
    + eapply comp_eq_trans; [apply comp_eq_eval_shift, G |].
      apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_comp, G | apply dcomp_assoc].
  - change (dsubst D (dvar 0)) with y in P1, P2, P3.
    rewrite (cper_dup _ _ _ _ _ _ G1 QD) in P1.
    rewrite (cper_dup _ _ _ _ _ _ G1 QD) in P2.
    rewrite (cper_dup _ _ _ _ _ _ G1 QD) in P3.
    assert (R : creg (ceval (fill A r a t b) (cenv_shift sigma rho) D)) by (apply creg_eval, G1).
    unfold fill in R |- *; split; [exact P1 | split].
    + intros Ha.
      assert (Ha' : Semantics.sat D (cshift a)) by (unfold D; apply sat_cshift_dscons, Ha).
      specialize (P2 Ha').
      rewrite (cper_r_dsubst _ _ _ _ _ _ _ _ _ G1 G1' R QD) in P2; exact P2.
    + intros Ey.
      assert (Ey' : dsubst D (dshift_dim r) = y) by (unfold D; rewrite dsubst_dscons_shift; exact Ey).
      specialize (P3 Ey'); unfold tm_dshift in P3.
      rewrite (cper_r_dsubst _ _ _ _ _ _ _ _ _ G1 G1' R QS) in P3.
      exact (cper_r_eq _ _ _ _ _ _ G1 ltac:(apply creg_shift, creg_eval, G')
        (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G')) P3).
Qed.

End Fill.
