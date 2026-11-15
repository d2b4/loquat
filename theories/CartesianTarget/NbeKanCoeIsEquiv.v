(** The coercion [coe_is_equiv] (ComU.v) of [com_u]'s equivalence in
    C5's completeness model: where the cofibration [α] of a
    composition in a universe holds, the coercions from [r'] to [r] of
    the identity equivalences of the tube at [r'] along the line of
    [is_equiv] types are related at the line's type at [r]
    ([cper_coe_is_equiv_line]), and along a trivial direction the left
    one to the right identity equivalence
    ([cper_coe_is_equiv_line_refl]), by the line's Kan predicate
    (NbeKanIsEquivFun.v's [ckan_at_line_coe_is_equiv]). Its base, the
    identity equivalences, is related at the line's type at [r']
    ([cper_id_src]): there they are related at the type over the
    identity (NbeSemIdEquiv.v's [cper_id_is_equiv], at the tube's
    codes at [r'], [cper_univ_src]), which is the line's type, since
    along a trivial direction the line's function is related to the
    identity ([cper_coe_fun_src], by the predicate's clause at a
    trivial direction, [cper_coe_line_refl]) and NbeIsEquivEq.v's
    [cteq_is_equiv] equates the types from their parts. A part of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanCoeIsEquiv.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeKanIsEquivFun.
From Loquat.CartesianTarget Require Import EvalSimilar NbeSemIdEquiv NbeIsEquivEq.
Import ListNotations.

(** * Coercions along a trivial direction *)

(** Along a trivial direction, the coercion along a line of codes Kan
    at its decodings is related to the other side's argument. *)
Lemma cper_coe_line_refl j u u' E E' D q p xs xs' : cereg E -> cereg E' ->
  (forall sigma z, cper (TU j) (cenv_shift sigma E) (dscons z (dcomp sigma D))
     (ctube u E D sigma z) (ctube u' E' D sigma z)) ->
  dsubst D q = dsubst D p ->
  ckan_at j (TEl (tm_ren S u)) (TEl (tm_ren S u')) (ccons xs E) (ccons xs' E') D ->
  cper (TEl u) E (dscons (dsubst D q) D) xs xs' ->
  cper (TEl u) E (dscons (dsubst D p) D) (ceval (coe (TEl (tm_ren S u)) q p (var 0)) (ccons xs E) D) xs'.
Proof.
  intros G G' Hu Eqp K Hx; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
  pose proof (cereg_ccons _ _ Rx G) as Gc; pose proof (cereg_ccons _ _ Rx' G') as Gc'.
  assert (Rf : forall y, cteq j (TEl u) E (dscons y D) (TEl u) E (dscons y D)).
  { intros y; destruct (cteq_coe_line_at j u u' E E' D G G' Hu y) as (R0 & D0).
    exists R0; exact (teq_refl_lvl _ _ _ _ _ _ _ _ G G' D0). }
  assert (Tp : cteq j (TEl (tm_ren S u)) (ccons xs E) (dscons (dsubst D p) D) (TEl u) E (dscons (dsubst D p) D))
    by exact (proj2 (cteq_ty_ren_l _ (TEl u) S _ _ _ _ _ Gc G) (Rf _)).
  assert (Tq : cteq j (TEl u) E (dscons (dsubst D q) D) (TEl (tm_ren S u)) (ccons xs E) (dscons (dsubst D q) D))
    by exact (proj2 (cteq_ty_ren_r _ (TEl u) _ _ (TEl u) S _ _ G Gc) (Rf _)).
  assert (Hv : cper (TEl (tm_ren S u)) (ccons xs E) (dscons (dsubst D q) D)
                 (ceval (var 0) (ccons xs E) D) (ceval (var 0) (ccons xs' E') D)).
  { apply (cper_ccof _ _ _ xs xs' _ _ Gc (creg_eval _ _ _ Gc) (creg_eval _ _ _ Gc'));
      [exact (ccof_sym _ _ (ccof_var 0 _ _ Gc)) | exact (ccof_sym _ _ (ccof_var 0 _ _ Gc')) |].
    exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G Gc Tq) Hx). }
  assert (HL : forall sigma y,
    cteq j (TEl (tm_ren S u)) (cenv_shift sigma (ccons xs E)) (dscons y (dcomp sigma D))
      (TEl (tm_ren S u')) (cenv_shift sigma (ccons xs' E')) (dscons y (dcomp sigma D))).
  { intros sigma y.
    apply (proj2 (cteq_ty_ren_l _ (TEl u) S _ _ _ _ _ (cereg_shift _ _ Gc) (cereg_shift _ _ Gc'))).
    apply (proj2 (cteq_ty_ren_r _ (TEl u) _ _ (TEl u') S _ _ (cereg_shift _ _ G) (cereg_shift _ _ Gc'))).
    exact (cteq_coe_line j u u' E E' D G G' Hu sigma y). }
  destruct (K q q p p cbot cbot abort abort (var 0) (var 0) eq_refl eq_refl
              (fun _ => iff_refl _) HL Hv ltac:(intros ? ? F; discriminate F) ltac:(intros ? F; discriminate F))
    as (_ & _ & K3).
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gc G Tp)).
  apply (cper_ccof _ _ _ _ _ _ _ Gc (creg_eval _ _ _ Gc) Rx' (ccof_refl _) (ccof_var 0 _ D Gc')).
  exact (K3 Eqp).
Qed.

(** * The coercion of the identity equivalence *)

Section CoeIsEquiv.

Variables (j : nat) (r r1 r' r1' : dim) (a : cof) (t t' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').
Hypotheses (Er : dsubst delta r = dsubst delta r1) (Er' : dsubst delta r' = dsubst delta r1').
Hypothesis Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
  cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ctube t rho delta sigma x) (ctube t' rho' delta sigma x).
Hypothesis Ha : Semantics.sat delta a.

Local Notation X0 := (tm_dshift (tm_dsubst1 r' t)).
Local Notation F0 := (coe_fun (tm_dsubst (dup dshift) t) (dshift_dim r') (dvar 0)).

(** At the source, the line's function is related to the identity. *)
Lemma cper_coe_fun_src sigma x : dsubst (dcomp sigma delta) r' = x ->
  cper (TPi (TEl X0) (ty_ren S (TEl t))) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ceval F0 (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
    (ceval id_fun (cenv_shift sigma rho) (dscons x (dcomp sigma delta))).
Proof.
  intros Ex.
  assert (Gs : cereg (cenv_shift sigma rho)) by reg.
  assert (Gs' : cereg (cenv_shift sigma rho')) by reg.
  destruct (cteq_refl _ _ _ _ _ _ _ Gs Gs' (cteq_fun_line j r' r1' a t t' rho rho' delta G G' Er' Ht Ha sigma x))
    as (R & D).
  apply (proj2 (cper_pi_iff _ _ _ _ _ _ _ _ Gs D)).
  split; [apply creg_eval, Gs | split; [apply creg_eval, Gs | intros xi s e e' He]].
  destruct (cper_reg _ _ _ _ _ He) as (Re & Re').
  assert (GE : cereg (cenv_ren xi (cenv_shift s (cenv_shift sigma rho)))) by reg.
  assert (GE' : cereg (cenv_ren xi (cenv_shift s (cenv_shift sigma rho')))) by reg.
  pose proof (cereg_ccons _ _ Re GE) as Gc.
  unfold coe_fun, id_fun; apply cper_l_app_lam; [exact Gc | exact Gs | exact Re |].
  apply cper_r_app_lam; [exact Gc | exact Gs | exact Re' |].
  apply (cper_r_ccof _ _ _ _ e'); [exact Gc | apply creg_eval, cereg_ccons; [exact Re' | exact GE] |
    apply ccof_sym, ccof_var, cereg_ccons; [exact Re' | exact GE] |].
  apply (proj2 (cper_ty_ren _ _ _ _ _ _ Gc)).
  apply (proj1 (cper_ty_dsubst_seq (TEl t) (dup dshift) _ _ _ _ _ GE (seq_dup_head _))).
  pose proof (cper_tube_dup j a t t' rho rho' delta G G' Ht Ha sigma x) as Hd.
  pose proof (cuniv_all_el j _ _ _ Gs Gs' (ceq (dvar 0) (dvar 0)) (tm_dsubst (dup dshift) t)
    (tm_dsubst (dup dshift) t') (fun s0 z _ => Hd s0 z) xi s e e' Re Re' ltac:(cbn; reflexivity)) as K.
  pose proof (cper_tube_moved j _ _ _ _ _ xi s Gs Gs' Hd) as Hu.
  refine (cper_coe_line_refl j _ _ _ _ _ (dshift_dim r') (dvar 0) e e' GE GE' Hu _ K _).
  { subst x; unfold dshift_dim; rewrite !dsubst_comp; unfold dcomp; cbn; rewrite <- !dsubst_comp; reflexivity. }
  set (D0 := dcomp s (dcomp sigma delta)).
  pose proof (proj1 (cper_ty_dsubst_seq (TEl (tm_dsubst1 r' t)) dshift _ (dcomp s (dscons x (dcomp sigma delta))) D0
    _ _ GE ltac:(intros n; reflexivity)) He) as H1.
  pose proof (proj1 (cper_ty_dsubst_seq (TEl t) (dscons r' dvar) _ D0 (dscons (dsubst D0 r') D0) _ _ GE
    ltac:(intros [| n]; reflexivity)) H1) as H2.
  refine (proj2 (cper_ty_dsubst_seq (TEl t) (dup dshift) _ _ _ _ _ GE _) H2).
  intros [| n]; [| reflexivity]; unfold dshift_dim; rewrite !dsubst_comp; reflexivity.
Qed.

(** At the source, the decodings of the tube and of the line's codes
    are related at [TU j]. *)
Lemma cper_univ_src sigma :
  cper (TU j) (cenv_shift sigma rho) (dcomp sigma delta)
    (ceval (tm_dsubst1 r' t) (cenv_shift sigma rho) (dcomp sigma delta))
    (ceval (tm_dsubst1 r1' t') (cenv_shift sigma rho') (dcomp sigma delta)).
Proof.
  assert (Gs : cereg (cenv_shift sigma rho)) by reg.
  assert (Gs' : cereg (cenv_shift sigma rho')) by reg.
  set (x := dsubst (dcomp sigma delta) r').
  pose proof (Ht sigma x (NbeStageCases.sat_later _ _ _ Ha)) as H.
  apply (cper_univ_move _ (cenv_shift sigma rho) (dscons x (dcomp sigma delta))).
  unfold tm_dsubst1.
  refine (cper_l_sim _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (fun m => eval_dsubst_sim m t _ _ _) _).
  refine (cper_r_sim _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs') (fun m => eval_dsubst_sim m t' _ _ _) _).
  refine (cper_l_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs)
    (comp_eq_eval t _ _ (dscons x (dcomp sigma delta)) _ (ceenv_refl _) _) _); [intros [| n]; reflexivity |].
  refine (cper_r_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs')
    (comp_eq_eval t' _ _ (dscons x (dcomp sigma delta)) _ (ceenv_refl _) _) H).
  intros [| n]; [| reflexivity]; unfold x; cbn; unfold dcomp; rewrite <- !dsubst_comp, Er'; reflexivity.
Qed.

(** At the source, the line's type of proofs is the type over the
    identity. *)
Lemma cteq_line_id sigma :
  cteq j (is_equiv (TEl X0) (TEl t) F0) (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta))
    (is_equiv (TEl X0) (TEl X0) id_fun) (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta)).
Proof.
  assert (Gs : cereg (cenv_shift sigma rho)) by reg.
  set (x := dsubst (dcomp sigma delta) r').
  pose proof (Ht sigma x (NbeStageCases.sat_later _ _ _ Ha)) as Hx.
  pose proof (cper_line_src j r' r1' a t t' rho rho' delta G G' Er' Ht sigma x (NbeStageCases.sat_later _ _ _ Ha)) as HX.
  assert (HT : cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ceval X0 (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
    (ceval X0 (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))) by exact (cper_refl _ _ _ _ _ Gs HX).
  assert (HB : cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ceval t (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
    (ceval X0 (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))).
  { apply (cper_univ_line_src j t r' rho delta sigma x _ _ _ G), (cper_refl _ _ _ _ _ Gs Hx). }
  exact (cteq_is_equiv j (TEl X0) (TEl t) F0 (TEl X0) (TEl X0) id_fun _ _ _ Gs Gs
    (kreach_cteq_el _ _ _ _ _ _ Gs Gs HT) (kreach_cteq_el _ _ _ _ _ _ Gs Gs HB)
    (cper_coe_fun_src sigma x eq_refl)).
Qed.

(** At the source, the identity equivalences of the tube's codes are
    related at the line's type of proofs that its function is an
    equivalence. *)
Lemma cper_id_src sigma :
  cper (is_equiv (TEl X0) (TEl t) F0) (cenv_shift sigma rho)
    (dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta))
    (ceval (id_is_equiv (TEl (tm_dsubst1 r' t))) (cenv_shift sigma rho) (dcomp sigma delta))
    (ceval (id_is_equiv (TEl (tm_dsubst1 r1' t'))) (cenv_shift sigma rho') (dcomp sigma delta)).
Proof.
  assert (Gs : cereg (cenv_shift sigma rho)) by reg.
  assert (Gs' : cereg (cenv_shift sigma rho')) by reg.
  set (x := dsubst (dcomp sigma delta) r').
  pose proof (cper_id_is_equiv _ _ _ _ _ _ Gs Gs' (cper_univ_src sigma)) as H0.
  pose proof (proj2 (cper_ty_dsubst_seq _ dshift _ (dscons x (dcomp sigma delta)) _ _ _ Gs
    ltac:(intros n; reflexivity)) H0) as H1.
  rewrite ty_dsubst_is_equiv in H1; cbn [ty_dsubst tm_dsubst id_fun] in H1.
  exact (proj2 (cper_teq _ _ _ _ _ _ _ _ _ Gs Gs (cteq_line_id sigma)) H1).
Qed.

(** The line's types are related at each later stage and point. *)
Lemma cteq_line_is_equiv sigma x :
  cteq j (is_equiv (TEl X0) (TEl t) F0) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (is_equiv (TEl (tm_dshift (tm_dsubst1 r1' t'))) (TEl t')
       (coe_fun (tm_dsubst (dup dshift) t') (dshift_dim r1') (dvar 0)))
    (cenv_shift sigma rho') (dscons x (dcomp sigma delta)).
Proof.
  assert (Gs : cereg (cenv_shift sigma rho)) by reg.
  assert (Gs' : cereg (cenv_shift sigma rho')) by reg.
  apply (cteq_is_equiv _ _ _ _ _ _ _ _ _ _ Gs Gs').
  - exact (kreach_cteq_el _ _ _ _ _ _ Gs Gs'
      (cper_line_src j r' r1' a t t' rho rho' delta G G' Er' Ht sigma x (NbeStageCases.sat_later _ _ _ Ha))).
  - exact (kreach_cteq_el _ _ _ _ _ _ Gs Gs' (Ht sigma x (NbeStageCases.sat_later _ _ _ Ha))).
  - exact (cper_coe_fun_line j r' r1' a t t' rho rho' delta G G' Er' Ht Ha sigma x).
Qed.

(** The coercions' base: the identity equivalences at the line's type at [r']. *)
Lemma cper_id_base :
  cper (is_equiv (TEl X0) (TEl t) F0) rho (dscons (dsubst delta r') delta)
    (ceval (id_is_equiv (TEl (tm_dsubst1 r' t))) rho delta)
    (ceval (id_is_equiv (TEl (tm_dsubst1 r1' t'))) rho' delta).
Proof.
  refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) _
    (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G) (dcomp_id_l delta))
    (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G') (dcomp_id_l delta))
    (creg_eval _ _ _ G) (creg_eval _ _ _ G') (cper_id_src dvar)).
  rewrite (dsubst_seq _ _ r' (dcomp_id_l delta)); exact (dscons_seq _ _ _ (dcomp_id_l delta)).
Qed.

(** Where [α] holds, the coercions of the identity equivalences along
    the line are related at the line's type at [r], and along a
    trivial direction the left one is related to the right identity
    equivalence. *)
Lemma cper_coe_is_equiv_clauses :
  cper (is_equiv (TEl X0) (TEl t) F0) rho (dscons (dsubst delta r) delta)
    (ceval (coe_is_equiv t r r') rho delta) (ceval (coe_is_equiv t' r1 r1') rho' delta) /\
  (dsubst delta r' = dsubst delta r ->
   cper (is_equiv (TEl X0) (TEl t) F0) rho (dscons (dsubst delta r) delta)
     (ceval (coe_is_equiv t r r') rho delta) (ceval (id_is_equiv (TEl (tm_dsubst1 r1' t'))) rho' delta)).
Proof.
  pose proof (ckan_at_line_coe_is_equiv j r' r1' a t t' rho rho' delta G G' Er' Ht Ha j) as K.
  destruct (K r' r1' r r1 cbot cbot abort abort (id_is_equiv (TEl (tm_dsubst1 r' t)))
              (id_is_equiv (TEl (tm_dsubst1 r1' t'))) Er' Er (fun _ => iff_refl _) cteq_line_is_equiv cper_id_base
              ltac:(intros ? ? F; discriminate F) ltac:(intros ? F; discriminate F)) as (K1 & _ & K3).
  exact (Logic.conj K1 K3).
Qed.

Theorem cper_coe_is_equiv_line :
  cper (is_equiv (TEl X0) (TEl t) F0) rho (dscons (dsubst delta r) delta)
    (ceval (coe_is_equiv t r r') rho delta) (ceval (coe_is_equiv t' r1 r1') rho' delta).
Proof. exact (proj1 cper_coe_is_equiv_clauses). Qed.

(** Along a trivial direction where [α] holds, the coercion of the
    identity equivalence is related to the other side's identity
    equivalence at the line's type at [r]. *)
Theorem cper_coe_is_equiv_line_refl : dsubst delta r' = dsubst delta r ->
  cper (is_equiv (TEl X0) (TEl t) F0) rho (dscons (dsubst delta r) delta)
    (ceval (coe_is_equiv t r r') rho delta) (ceval (id_is_equiv (TEl (tm_dsubst1 r1' t'))) rho' delta).
Proof. exact (proj2 cper_coe_is_equiv_clauses). Qed.

End CoeIsEquiv.
