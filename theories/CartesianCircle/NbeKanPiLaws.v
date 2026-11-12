(** Laws of C3's completeness model for the Kan predicate at Π: [com]
    at a Π type is [com_pi], a λ whose body is a composition in the
    family over the filler of the coercion of the argument, so a
    composition applied, at a renaming and stage, to an argument is
    that body under the argument consed to the environment. The line of
    a Π type, read at the shifted environments of [cper]'s renamings
    and stages, gives the domain and the family there; and a type
    renamed is the type under the environment read through the
    renaming, and a renamed function applied under an environment is
    the function under the environment's tail applied.

    Source: Written here, following C2's NbeKanPiLaws.v (CartesianGlue),
    unchanged; C2's file follows C1c's NbeKanPiLaws.v
    (CartesianPiSigma), with C2's similarity of evaluation, whose law of
    [unglue] comes before that of application (EvalSimilar.v). C1c's
    file is written for the case of Π types of the Kan predicate, which
    follows C1c's OpenKanPi.v ([kan_comp_pi]), after Huber, Canonicity
    for Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.19, case Pi-C
    (p. 25). The predicate (NbeKan.v) relates two compositions at the
    target, and a composition to its tube's end where its cofibration
    holds: the theorem's (2) and (3), and the first conclusion of its
    (1), read in the completeness model, from any [r] to any [r'] where
    the theorem's go from [i0] to [i1]. It also relates a composition
    along a trivial direction to its base, which the theorem does not
    state, and it does not state the second conclusion of (1), the
    composition forced equal to its reduct.

    System: CartesianCircle. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Semantics.
From Loquat.CartesianCircle Require Export NbeKanSigmaLaws.
From Loquat.CartesianCircle Require Import Typing NbeBeta SubstLaws EvalSimilar.

(** * The body of [com_pi] *)

(** The body of the λ of [com_pi]: a composition in [B] over the filler
    of the coercion of the argument, index 0. *)
Definition com_pi_body (A B : ty) (r r' : dim) (a : cof) (t b : tm) : tm :=
  let F := fill (ty_ren S A) r' cbot abort (var 0) in
  com (ty_subst (scons F (fun n => var (S n))) B) r r' a
    (app (tm_ren S t) F) (app (tm_ren S b) (coe (ty_ren S A) r' r (var 0))).

Lemma com_pi_lam A B r r' a t b : com_pi A B r r' a t b = lam (com_pi_body A B r r' a t b).
Proof. reflexivity. Qed.

(** A composition at a Π type applied, at a renaming and stage, to an
    argument is the body under the argument consed to the environment. *)
Lemma cper_l_app_com_pi Y rho0 delta0 d A B r r' a t b rho delta xi sigma e :
  cereg rho0 -> cereg rho -> creg e ->
  cper Y rho0 delta0
    (ceval (com_pi_body A B r r' a t b) (ccons e (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)) d ->
  cper Y rho0 delta0 (capp (cren xi (comp_shift sigma (ceval (com (TPi A B) r r' a t b) rho delta))) e) d.
Proof.
  intros G0 G Re P.
  assert (G1 : cereg (cenv_ren xi (cenv_shift sigma rho))) by cregs.
  assert (Rl : creg (ceval (lam (com_pi_body A B r r' a t b)) rho delta)) by apply creg_eval, G.
  assert (Rc : creg (ceval (com (TPi A B) r r' a t b) rho delta)) by apply creg_eval, G.
  apply (cper_l_ccof _ _ _ (capp (cren xi (comp_shift sigma (ceval (lam (com_pi_body A B r r' a t b)) rho delta))) e));
    [exact G0 | apply creg_app; [apply creg_ren, creg_shift, Rc | exact Re] | |].
  - apply ccof_app; [apply creg_ren, creg_shift, Rl | apply creg_ren, creg_shift, Rc | exact Re | exact Re | |
      apply ccof_refl].
    apply ccof_ren, ccof_shift; rewrite <- com_pi_lam; apply ccof_sym, ccof_com_pi, G.
  - apply (cper_l_eq _ _ _ (capp (ceval (lam (com_pi_body A B r r' a t b)) (cenv_ren xi (cenv_shift sigma rho))
      (dcomp sigma delta)) e));
      [exact G0 | apply creg_app; [apply creg_ren, creg_shift, Rl | exact Re]
      | apply comp_eq_app; [apply comp_eq_sym, comp_eq_eval_kripke, G | apply comp_eq_refl] |].
    apply (cper_l_ccof _ _ _ _ _ _ G0 ltac:(apply creg_app; [apply creg_eval, G1 | exact Re])
      (ccof_sym _ _ (ccof_app_lam _ _ _ _ G1 Re)) P).
Qed.

Lemma cper_r_app_com_pi Y rho0 delta0 c A B r r' a t b rho delta xi sigma e :
  cereg rho0 -> cereg rho -> creg e ->
  cper Y rho0 delta0 c
    (ceval (com_pi_body A B r r' a t b) (ccons e (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)) ->
  cper Y rho0 delta0 c (capp (cren xi (comp_shift sigma (ceval (com (TPi A B) r r' a t b) rho delta))) e).
Proof.
  intros G0 G Re P.
  assert (G1 : cereg (cenv_ren xi (cenv_shift sigma rho))) by cregs.
  assert (Rl : creg (ceval (lam (com_pi_body A B r r' a t b)) rho delta)) by apply creg_eval, G.
  assert (Rc : creg (ceval (com (TPi A B) r r' a t b) rho delta)) by apply creg_eval, G.
  apply (cper_r_ccof _ _ _ _ (capp (cren xi (comp_shift sigma (ceval (lam (com_pi_body A B r r' a t b)) rho delta))) e));
    [exact G0 | apply creg_app; [apply creg_ren, creg_shift, Rc | exact Re] | |].
  - apply ccof_app; [apply creg_ren, creg_shift, Rl | apply creg_ren, creg_shift, Rc | exact Re | exact Re | |
      apply ccof_refl].
    apply ccof_ren, ccof_shift; rewrite <- com_pi_lam; apply ccof_sym, ccof_com_pi, G.
  - apply (cper_r_eq _ _ _ _ (capp (ceval (lam (com_pi_body A B r r' a t b)) (cenv_ren xi (cenv_shift sigma rho))
      (dcomp sigma delta)) e));
      [exact G0 | apply creg_app; [apply creg_ren, creg_shift, Rl | exact Re]
      | apply comp_eq_app; [apply comp_eq_sym, comp_eq_eval_kripke, G | apply comp_eq_refl] |].
    apply (cper_r_ccof _ _ _ _ _ _ G0 ltac:(apply creg_app; [apply creg_eval, G1 | exact Re])
      (ccof_sym _ _ (ccof_app_lam _ _ _ _ G1 Re)) P).
Qed.

(** * Applications of renamed functions *)

(** A renamed function applied, under an environment, is the function
    under the environment's tail applied. *)
Lemma cper_l_app_ren Y rho0 delta0 u w E D d : cereg rho0 -> cereg E -> creg d ->
  cper Y rho0 delta0 (capp (ceval u (fun k => E (S k)) D) (ceval w E D)) d ->
  cper Y rho0 delta0 (ceval (app (tm_ren S u) w) E D) d.
Proof.
  intros G0 GE Rd P.
  apply (cper_l_ccof _ _ _ (capp (ceval (tm_ren S u) E D) (ceval w E D)));
    [exact G0 | apply creg_eval, GE | apply ccof_sym, ccof_eval_app, GE |].
  refine (cper_l_sim _ _ _ _ _ _ G0 (creg_app _ _ (creg_eval _ _ _ GE) (creg_eval _ _ _ GE)) _ P).
  intros m s; apply (proj1 (proj2 (proj2 (eval_sim m)))); [apply eval_ren_sim | apply vsim_refl].
Qed.

Lemma cper_r_app_ren Y rho0 delta0 c u w E D : cereg rho0 -> cereg E -> creg c ->
  cper Y rho0 delta0 c (capp (ceval u (fun k => E (S k)) D) (ceval w E D)) ->
  cper Y rho0 delta0 c (ceval (app (tm_ren S u) w) E D).
Proof.
  intros G0 GE Rc P.
  apply (cper_r_ccof _ _ _ _ (capp (ceval (tm_ren S u) E D) (ceval w E D)));
    [exact G0 | apply creg_eval, GE | apply ccof_sym, ccof_eval_app, GE |].
  refine (cper_r_sim _ _ _ _ _ _ G0 (creg_app _ _ (creg_eval _ _ _ GE) (creg_eval _ _ _ GE)) _ P).
  intros m s; apply (proj1 (proj2 (proj2 (eval_sim m)))); [apply eval_ren_sim | apply vsim_refl].
Qed.

(** * Renamed types *)

(** A renamed type under an environment is the type under the
    environment read through the renaming, as [cper_ty_ren] says of
    [cper]. *)
Corollary cteq_ty_ren A A' xi xi' rho delta rho' delta' : cereg rho -> cereg rho' ->
  cteq (ty_ren xi A) rho delta (ty_ren xi' A') rho' delta' <->
  cteq A (fun k => rho (xi k)) delta A' (fun k => rho' (xi' k)) delta'.
Proof.
  intros G G'.
  exact (proj2 (cper_cteq_sim A) _ _ _ _ _ _ _ _ _ _ _ G (fun k => G (xi k)) G' (fun k => G' (xi' k))
    (cclo_sim_ren_r A xi rho delta) (cclo_sim_ren_r A' xi' rho' delta')).
Qed.

(** * The line of a Π type at a renaming and stage *)

Lemma ceenv_kripke_shift xi sigma sigma2 rho : cereg rho ->
  ceenv (cenv_ren xi (cenv_shift dvar (cenv_shift (dcomp sigma2 sigma) rho)))
    (cenv_shift sigma2 (cenv_ren xi (cenv_shift sigma rho))).
Proof.
  intros G k; apply comp_eq_ren.
  eapply comp_eq_trans; [apply comp_eq_shift_id, creg_shift, G |].
  apply comp_eq_sym, comp_eq_shift_comp, G.
Qed.

Section Line.

Variables (A B A' B' : ty) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (HL : forall sigma x, cteq (TPi A B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     (TPi A' B') (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).

(** The domain at a point of the line, under the environment of a
    renaming and stage, shifted. *)
Lemma cteq_pi_line_dom xi sigma sigma2 x :
  cteq A (cenv_shift sigma2 (cenv_ren xi (cenv_shift sigma rho))) (dscons x (dcomp sigma2 (dcomp sigma delta)))
    A' (cenv_shift sigma2 (cenv_ren xi (cenv_shift sigma rho'))) (dscons x (dcomp sigma2 (dcomp sigma delta))).
Proof.
  pose proof (proj1 (HL (dcomp sigma2 sigma) x) xi dvar) as T.
  assert (G0 : cereg (cenv_ren xi (cenv_shift dvar (cenv_shift (dcomp sigma2 sigma) rho)))) by cregs.
  assert (G0' : cereg (cenv_ren xi (cenv_shift dvar (cenv_shift (dcomp sigma2 sigma) rho')))) by cregs.
  assert (GE : cereg (cenv_shift sigma2 (cenv_ren xi (cenv_shift sigma rho)))) by cregs.
  assert (GE' : cereg (cenv_shift sigma2 (cenv_ren xi (cenv_shift sigma rho')))) by cregs.
  exact (cteq_ext _ _ _ _ _ _ _ _ _ _ G0 GE G0' GE'
    (ceenv_kripke_shift _ _ _ _ G) (dcomp_id_dscons_seq _ _ _ _)
    (ceenv_kripke_shift _ _ _ _ G') (dcomp_id_dscons_seq _ _ _ _) T).
Qed.

(** The family at related points of the domain there. *)
Lemma cteq_pi_line_fam xi sigma sigma2 x u u' :
  let E := cenv_shift sigma2 (cenv_ren xi (cenv_shift sigma rho)) in
  let E' := cenv_shift sigma2 (cenv_ren xi (cenv_shift sigma rho')) in
  let D := dscons x (dcomp sigma2 (dcomp sigma delta)) in
  cper A E D u u' -> cteq B (ccons u E) D B' (ccons u' E') D.
Proof.
  intros E E' D P; destruct (cper_reg _ _ _ _ _ P) as (Ru & Ru').
  set (E0 := cenv_ren xi (cenv_shift dvar (cenv_shift (dcomp sigma2 sigma) rho))).
  set (E0' := cenv_ren xi (cenv_shift dvar (cenv_shift (dcomp sigma2 sigma) rho'))).
  set (D0 := dcomp dvar (dscons x (dcomp (dcomp sigma2 sigma) delta))).
  assert (GE : cereg E) by (unfold E; cregs).
  assert (GE' : cereg E') by (unfold E'; cregs).
  assert (G0 : cereg E0) by (unfold E0; cregs).
  assert (G0' : cereg E0') by (unfold E0'; cregs).
  assert (P0 : cper A E0 D0 u u').
  { refine (cper_ext _ _ _ _ _ _ _ _ _ GE G0 (ceenv_sym _ _ (ceenv_kripke_shift _ _ _ _ G))
      (seq_sym _ _ (dcomp_id_dscons_seq _ _ _ _)) (comp_eq_refl _) (comp_eq_refl _) Ru Ru' P). }
  pose proof (proj2 (HL (dcomp sigma2 sigma) x) xi dvar u u' P0) as T.
  exact (cteq_ext _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ru G0) (cereg_ccons _ _ Ru GE)
    (cereg_ccons _ _ Ru' G0') (cereg_ccons _ _ Ru' GE')
    (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_kripke_shift _ _ _ _ G)) (dcomp_id_dscons_seq _ _ _ _)
    (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_kripke_shift _ _ _ _ G')) (dcomp_id_dscons_seq _ _ _ _) T).
Qed.

(** The filler of the coercion of an argument, at each point of the
    line, from the predicate at the domain weakened past the argument
    and the filler's dimension, the right side's from its own
    direction [r1'], equal to [r'] at the stage. *)
Lemma fill_coe_kan r' r1' xi sigma e e' : dsubst delta r' = dsubst delta r1' ->
  let Ex := cenv_ren xi (cenv_shift sigma rho) in
  let Ex' := cenv_ren xi (cenv_shift sigma rho') in
  cper A Ex (dcomp sigma (dscons (dsubst delta r') delta)) e e' ->
  (forall sigma2 y, ckan_at (ty_dsubst (dup dshift) (ty_ren S A)) (ty_dsubst (dup dshift) (ty_ren S A'))
     (cenv_shift sigma2 (ccons e Ex)) (cenv_shift sigma2 (ccons e' Ex'))
     (dscons y (dcomp sigma2 (dcomp sigma delta)))) ->
  forall sigma2 y,
  let E := cenv_shift sigma2 (ccons e Ex) in
  let D := dscons y (dcomp sigma2 (dcomp sigma delta)) in
  cper (ty_ren S A) E D (ceval (fill (ty_ren S A) r' cbot abort (var 0)) E D)
    (ceval (fill (ty_ren S A') r1' cbot abort (var 0)) (cenv_shift sigma2 (ccons e' Ex')) D) /\
  (dsubst (dcomp sigma2 (dcomp sigma delta)) r' = y ->
   cper (ty_ren S A) E D (ceval (fill (ty_ren S A) r' cbot abort (var 0)) E D)
     (comp_shift sigma2 (ceval (var 0) (ccons e' Ex') (dcomp sigma delta)))).
Proof.
  intros Er' Ex Ex' He Kf sigma2 y E D.
  destruct (cper_reg _ _ _ _ _ He) as (Re & Re').
  assert (Gx : cereg Ex) by (unfold Ex; cregs).
  assert (Gx' : cereg Ex') by (unfold Ex'; cregs).
  assert (Ga : cereg (ccons e Ex)) by cregs.
  assert (Ga' : cereg (ccons e' Ex')) by cregs.
  assert (HLa : forall s x, cteq (ty_ren S A) (cenv_shift s (ccons e Ex)) (dscons x (dcomp s (dcomp sigma delta)))
    (ty_ren S A') (cenv_shift s (ccons e' Ex')) (dscons x (dcomp s (dcomp sigma delta)))).
  { intros s x.
    assert (Gs : cereg (cenv_shift s (ccons e Ex))) by cregs.
    assert (Gs' : cereg (cenv_shift s (ccons e' Ex'))) by cregs.
    apply (proj2 (cteq_ty_ren _ _ _ _ _ _ _ _ Gs Gs')).
    exact (cteq_pi_line_dom xi sigma s x). }
  assert (Hba : cper (ty_ren S A) (ccons e Ex) (dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta))
    (ceval (var 0) (ccons e Ex) (dcomp sigma delta)) (ceval (var 0) (ccons e' Ex') (dcomp sigma delta))).
  { apply (proj2 (cper_ty_ren _ _ _ _ _ _ Ga)).
    apply (cper_l_ccof _ _ _ e _ _ Gx (creg_eval _ _ _ Ga) (ccof_sym _ _ (ccof_var 0 _ (dcomp sigma delta) Ga))).
    apply (cper_r_ccof _ _ _ _ e' _ Gx (creg_eval _ _ _ Ga') (ccof_sym _ _ (ccof_var 0 _ (dcomp sigma delta) Ga'))).
    refine (cper_ext _ _ _ _ _ _ _ _ _ Gx Gx (ceenv_refl _) _ (comp_eq_refl _) (comp_eq_refl _) Re Re' He).
    intros [| n]; [symmetry; apply dsubst_dcomp | reflexivity]. }
  pose proof (fill_kan (ty_ren S A) (ty_ren S A') r' r1' cbot cbot abort abort (var 0) (var 0)
    (ccons e Ex) (ccons e' Ex') (dcomp sigma delta) Ga Ga'
    ltac:(rewrite !dsubst_dcomp, Er'; reflexivity) (fun _ => iff_refl _) HLa Hba
    (fun s x H => False_rect _ (sat_cbot_any _ H)) (fun s H => False_rect _ (sat_cbot_any _ H)) Kf sigma2 y) as P; cbv zeta in P.
  split; [exact (proj1 P) | exact (proj2 (proj2 P))].
Qed.

End Line.
