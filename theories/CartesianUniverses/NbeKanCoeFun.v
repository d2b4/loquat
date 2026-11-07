(** Coercions along a line of codes in C4's completeness model (C4's Norm, parts (n3d8h2c2c3b2) and
    (n4e6c1), docs/plans/c4-norm.md): given the line Kan at its decodings, the coercions of arguments
    related at the source are related at the target ([cper_coe_line]); and [coe_fun] (ComU.v) along
    related lines of codes is related at the functions between the decodings of the line's ends
    ([cper_coe_fun]), the Kan predicate coming from NbeKanLineEl.v's [cuniv_all_el] and the relation
    at the function type being read through NbeSemPi.v's [cper_pi_iff].

    Source: Written here, following NbeKanUFun.v's [cper_coe_tube] and NbeKanPiLaws.v's
    [cper_l_app_com_pi]. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianUniverses Require Export NbeKanIsEquivLine.
From Loquat.CartesianUniverses Require Import EvalSimilar ComU.

(** * Applications of an abstraction *)

Lemma cper_l_app_lam Y rho0 delta0 d u rho delta xi sigma e : cereg rho0 -> cereg rho -> creg e ->
  cper Y rho0 delta0 (ceval u (ccons e (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)) d ->
  cper Y rho0 delta0 (capp (cren xi (comp_shift sigma (ceval (lam u) rho delta))) e) d.
Proof.
  intros G0 G Re P.
  assert (G1 : cereg (cenv_ren xi (cenv_shift sigma rho))) by reg.
  assert (Rl : creg (ceval (lam u) rho delta)) by apply creg_eval, G.
  apply (cper_l_eq _ _ _ (capp (ceval (lam u) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) e));
    [exact G0 | apply creg_app; [apply creg_ren, creg_shift, Rl | exact Re]
    | apply comp_eq_app; [apply comp_eq_sym, comp_eq_eval_kripke, G | apply comp_eq_refl] |].
  exact (cper_l_ccof _ _ _ _ _ _ G0 ltac:(apply creg_app; [apply creg_eval, G1 | exact Re])
    (ccof_sym _ _ (ccof_app_lam _ _ _ _ G1 Re)) P).
Qed.

Lemma cper_r_app_lam Y rho0 delta0 c u rho delta xi sigma e : cereg rho0 -> cereg rho -> creg e ->
  cper Y rho0 delta0 c (ceval u (ccons e (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)) ->
  cper Y rho0 delta0 c (capp (cren xi (comp_shift sigma (ceval (lam u) rho delta))) e).
Proof.
  intros G0 G Re P.
  assert (G1 : cereg (cenv_ren xi (cenv_shift sigma rho))) by reg.
  assert (Rl : creg (ceval (lam u) rho delta)) by apply creg_eval, G.
  apply (cper_r_eq _ _ _ _ (capp (ceval (lam u) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) e));
    [exact G0 | apply creg_app; [apply creg_ren, creg_shift, Rl | exact Re]
    | apply comp_eq_app; [apply comp_eq_sym, comp_eq_eval_kripke, G | apply comp_eq_refl] |].
  exact (cper_r_ccof _ _ _ _ _ _ G0 ltac:(apply creg_app; [apply creg_eval, G1 | exact Re])
    (ccof_sym _ _ (ccof_app_lam _ _ _ _ G1 Re)) P).
Qed.

(** * Coercions along a line of codes *)

Section Coe.

Variables (j : nat) (u u' : tm) (E E' : cenv) (D : stage).
Hypotheses (G : cereg E) (G' : cereg E').
Hypothesis Hu : forall sigma z, cper (TU j) (cenv_shift sigma E) (dscons z (dcomp sigma D))
  (ctube u E D sigma z) (ctube u' E' D sigma z).

Lemma cteq_coe_line s y :
  cteq j (TEl u) (cenv_shift s E) (dscons y (dcomp s D)) (TEl u') (cenv_shift s E') (dscons y (dcomp s D)).
Proof.
  apply teq_decode_urel; [apply cereg_shift, G | apply cereg_shift, G' |].
  exact (proj1 (cper_univ_iff _ _ _ _ _) (Hu s y)).
Qed.

Lemma cteq_coe_line_at y : cteq j (TEl u) E (dscons y D) (TEl u') E' (dscons y D).
Proof.
  assert (G1 : cereg (cenv_shift dvar E)) by reg.
  assert (G1' : cereg (cenv_shift dvar E')) by reg.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G1' G G' (ceenv_shift_dvar _ G) (dscons_seq _ _ _ (dcomp_id_l _))
    (ceenv_shift_dvar _ G') (dscons_seq _ _ _ (dcomp_id_l _)) (cteq_coe_line dvar y)).
Qed.

(** Coercions along the line's decodings of arguments related at the
    source are related at the target, given the line Kan. *)
Theorem cper_coe_line q q1 p p1 xs xs' :
  dsubst D q = dsubst D q1 -> dsubst D p = dsubst D p1 ->
  ckan_at j (TEl (tm_ren S u)) (TEl (tm_ren S u')) (ccons xs E) (ccons xs' E') D ->
  cper (TEl u) E (dscons (dsubst D q) D) xs xs' ->
  cper (TEl u) E (dscons (dsubst D p) D)
    (ceval (coe (TEl (tm_ren S u)) q p (var 0)) (ccons xs E) D)
    (ceval (coe (TEl (tm_ren S u')) q1 p1 (var 0)) (ccons xs' E') D).
Proof.
  intros Eq Ep K Hx; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
  pose proof (cereg_ccons _ _ Rx G) as Gc; pose proof (cereg_ccons _ _ Rx' G') as Gc'.
  assert (Rf : forall y, cteq j (TEl u) E (dscons y D) (TEl u) E (dscons y D)).
  { intros y; destruct (cteq_coe_line_at y) as (R0 & D0).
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
    exact (cteq_coe_line sigma y). }
  destruct (K q q1 p p1 cbot cbot abort abort (var 0) (var 0) Eq Ep
              (fun _ => iff_refl _) HL Hv ltac:(intros ? ? F; discriminate F) ltac:(intros ? F; discriminate F))
    as (K1 & _ & _).
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gc G Tp) K1).
Qed.

End Coe.

(** * Moves *)

(** A line of codes related at [TU j] at every later stage and point
    stays so under a renaming of a later stage. *)
Lemma cper_tube_moved j u u' E E' D xi s : cereg E -> cereg E' ->
  (forall sigma z, cper (TU j) (cenv_shift sigma E) (dscons z (dcomp sigma D))
     (ctube u E D sigma z) (ctube u' E' D sigma z)) ->
  forall sigma z, cper (TU j) (cenv_shift sigma (cenv_ren xi (cenv_shift s E))) (dscons z (dcomp sigma (dcomp s D)))
    (ctube u (cenv_ren xi (cenv_shift s E)) (dcomp s D) sigma z)
    (ctube u' (cenv_ren xi (cenv_shift s E')) (dcomp s D) sigma z).
Proof.
  intros G G' Hu sigma z.
  assert (GE : cereg (cenv_ren xi (cenv_shift s E))) by reg.
  assert (GE' : cereg (cenv_ren xi (cenv_shift s E'))) by reg.
  pose proof (cereg_shift sigma _ GE) as GsE.
  assert (Q : seq (dscons z (dcomp (dcomp sigma s) D)) (dscons z (dcomp sigma (dcomp s D))))
    by exact (dscons_seq _ _ _ (dcomp_assoc sigma s D)).
  pose proof (cper_univ_ren _ _ _ (cenv_shift sigma (cenv_ren xi (cenv_shift s E)))
    (dscons z (dcomp sigma (dcomp s D))) _ _ xi (cereg_shift _ _ G) GsE (Hu (dcomp sigma s) z)) as H.
  exact (cper_r_eq _ _ _ _ _ _ GsE (creg_eval _ _ _ (cereg_shift _ _ GE')) (comp_eq_moved _ _ _ _ _ _ _ G' Q)
           (cper_l_eq _ _ _ _ _ _ GsE (creg_eval _ _ _ GsE) (comp_eq_moved _ _ _ _ _ _ _ G Q) H)).
Qed.

(** Codes related at [TU j] have decodings equal at every pair
    reached. *)
Lemma kreach_cteq_el j X X' E E' D : cereg E -> cereg E' ->
  cper (TU j) E D (ceval X E D) (ceval X' E' D) ->
  forall E1 E1' D1, kreach E E' D E1 E1' D1 -> cteq j (TEl X) E1 D1 (TEl X') E1' D1.
Proof.
  intros G G' H E1 E1' D1 K; destruct (kreach_reg _ _ _ _ _ _ G G' K) as (G1 & G1').
  apply teq_decode_urel; [exact G1 | exact G1' |].
  apply (proj1 (cper_univ_iff j E1 D1 _ _)).
  refine (kreach_cper_eval (S j) (TU j) (TU j) X X' E E' D E1 E1' D1 G G' _ H K).
  intros E2 E2' D2 _; exists (uels (S j) j); apply teq_univ; [lia | apply releq_refl].
Qed.

(** * [coe_fun] along a line of codes *)

(** The line's codes at two points of one closure's stage. *)
Lemma cper_code_point j u u' E E' D q q1 rho delta : cereg E -> cereg E' ->
  (forall s z, cper (TU j) (cenv_shift s E) (dscons z (dcomp s D)) (ctube u E D s z) (ctube u' E' D s z)) ->
  dsubst D q = dsubst D q1 ->
  cper (TU j) rho delta (ceval (tm_dsubst1 q u) E D) (ceval (tm_dsubst1 q1 u') E' D).
Proof.
  intros G G' Hu Eq.
  pose proof (Hu dvar (dsubst D q)) as H.
  pose proof (cereg_shift dvar _ G) as G1.
  apply (cper_univ_move _ (cenv_shift dvar E) (dscons (dsubst D q) (dcomp dvar D))).
  refine (cper_l_sim _ _ _ _ _ _ G1 (creg_eval _ _ _ G) (fun m => eval_dsubst_sim m u _ _ _) _).
  refine (cper_r_sim _ _ _ _ _ _ G1 (creg_eval _ _ _ G') (fun m => eval_dsubst_sim m u' _ _ _) _).
  refine (cper_l_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G) (comp_eq_eval u _ _ _ _ (ceenv_shift_dvar _ G) _) _).
  2: refine (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G') (comp_eq_eval u' _ _ _ _ (ceenv_shift_dvar _ G') _) H).
  - intros [| n]; [reflexivity | exact (dcomp_id_l D n)].
  - intros [| n]; [exact Eq | exact (dcomp_id_l D n)].
Qed.

(** [coe_fun] along related lines of codes is related at the functions between the decodings of the
    line's ends. *)
Theorem cper_coe_fun j u u' E E' D q q1 p p1 : cereg E -> cereg E' ->
  (forall s z, cper (TU j) (cenv_shift s E) (dscons z (dcomp s D)) (ctube u E D s z) (ctube u' E' D s z)) ->
  dsubst D q = dsubst D q1 -> dsubst D p = dsubst D p1 ->
  cper (TPi (TEl (tm_dsubst1 q u)) (ty_ren S (TEl (tm_dsubst1 p u)))) E D
    (ceval (coe_fun u q p) E D) (ceval (coe_fun u' q1 p1) E' D).
Proof.
  intros G G' Hu Eq Ep.
  assert (C : cteq j (TPi (TEl (tm_dsubst1 q u)) (ty_ren S (TEl (tm_dsubst1 p u)))) E D
      (TPi (TEl (tm_dsubst1 q1 u')) (ty_ren S (TEl (tm_dsubst1 p1 u')))) E' D).
  { apply cteq_fun_reached; [exact G | exact G' | |]; apply kreach_cteq_el; try assumption;
      apply (cper_code_point _ _ _ _ _ _ _ _ _ _ G G' Hu); assumption. }
  destruct (cteq_refl _ _ _ _ _ _ _ G G' C) as (R & D0).
  apply (proj2 (cper_pi_iff _ _ _ _ _ _ _ _ G D0)).
  split; [apply creg_eval, G | split; [apply creg_eval, G' | intros xi s e e' He]].
  destruct (cper_reg _ _ _ _ _ He) as (Re & Re').
  assert (GE : cereg (cenv_ren xi (cenv_shift s E))) by reg.
  assert (GE' : cereg (cenv_ren xi (cenv_shift s E'))) by reg.
  pose proof (cereg_ccons _ _ Re GE) as Gc.
  unfold coe_fun; apply cper_l_app_lam; [exact Gc | exact G | exact Re |].
  apply cper_r_app_lam; [exact Gc | exact G' | exact Re' |].
  apply (proj2 (cper_ty_ren _ _ _ _ _ _ Gc)).
  apply (proj2 (cper_ty_dsubst_seq (TEl u) (dscons p dvar) _ (dcomp s D) (dscons (dsubst (dcomp s D) p) (dcomp s D)) _ _ GE
    ltac:(intros [| n]; reflexivity))).
  pose proof (cuniv_all_el j _ _ _ G G' (ceq (dvar 0) (dvar 0)) u u' (fun s0 z _ => Hu s0 z) xi s e e' Re Re' ltac:(cbn; reflexivity)) as K.
  pose proof (cper_tube_moved j _ _ _ _ _ xi s G G' Hu) as Hm.
  refine (cper_coe_line j _ _ _ _ _ GE GE' Hm q q1 p p1 e e' _ _ K _).
  - unfold dcomp; rewrite <- !dsubst_comp, Eq; reflexivity.
  - unfold dcomp; rewrite <- !dsubst_comp, Ep; reflexivity.
  - exact (proj1 (cper_ty_dsubst_seq (TEl u) (dscons q dvar) _ (dcomp s D) (dscons (dsubst (dcomp s D) q) (dcomp s D)) _ _ GE
      ltac:(intros [| n]; reflexivity)) He).
Qed.
