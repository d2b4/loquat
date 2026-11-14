(** The variable of [sumrec]'s motive at a neutral scrutinee in C5's
    completeness model: where a computation related at a sum reads, at
    a stage, a neutral at a sum of its own closure, a neutral reflected
    at that closure is related at the sum to the same neutral reflected
    at the sum's own closure ([cper_sum_var]), by [teq_sum]'s neutral
    clause, which relates the reflections at the parts at every later
    stage and renaming ([sum_var_part]). [vsumrec] reads back the
    motive under the variable reflected at the neutral's closure, so
    related scrutinees that read one neutral give related motives
    there. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSumRel.v, whose neutral
    clause it reads at a reflection, and NbeRbPi.v ([creflect_rel]) for
    a reflection related to itself. C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeKanSumLaws NbePerLeft NbeAbsKripke
  NbeRenLaws NbeRegularRead NbeReflectSum NbeKanFill.

(** * Moving relations and reflections at sums *)

Lemma reflect_sum_at A B F d e0 m s A2 B2 rho2 delta2 e :
  creflect (TSum A B) F d e0 m s = RNe (TSum A2 B2) rho2 delta2 e ->
  A2 = A /\ B2 = B /\ delta2 = dcomp s d.
Proof. destruct m; cbn; intros H; inversion H; subst; auto. Qed.

Lemma cne_env_reflect_sum A B F d e0 s : cereg F ->
  cenv_cof (cne_env (creflect (TSum A B) F d e0) s) (cenv_shift s F).
Proof.
  intros G; exact (rcof_env _ _ (rcof_reflect_sum _ _ (cenv_shift s F) (dcomp s d) (tm_dsubst s e0)
    (cereg_mono _ (cereg_shift s _ G)))).
Qed.

Lemma clause_reflect_sum (b : bool) X L DL a A1 B1 F d e0 s m A2 B2 rho2 delta2 e xi tau e' :
  cereg F -> cereg L -> creflect (TSum A1 B1) F d e0 m s = RNe (TSum A2 B2) rho2 delta2 e ->
  cper X L DL a (creflect (spart b A1 B1) (cenv_ren xi (cenv_shift (dcomp tau s) F)) (dcomp (dcomp tau s) d) e') ->
  cper X L DL a (creflect (spart b A2 B2) (cenv_ren xi (cenv_shift tau (cne_env (creflect (TSum A1 B1) F d e0) s)))
    (dcomp tau delta2) e').
Proof.
  intros G GL Ey H; destruct (reflect_sum_at _ _ _ _ _ _ _ _ _ _ _ _ Ey) as (-> & -> & ->).
  assert (Gc : cereg (cne_env (creflect (TSum A1 B1) F d e0) s)) by (apply cereg_cne, creg_reflect, G).
  assert (G2 : cereg (cenv_ren xi (cenv_shift tau (cenv_shift s F)))) by (apply cereg_ren, cereg_shift, cereg_shift, G).
  refine (cper_r_ccof _ _ _ _ _ _ GL (creg_reflect _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gc))) _
    (cper_ext _ _ _ _ _ _ _ GL (comp_eq_refl _) _ (proj1 (cper_reg _ _ _ _ _ H)) (creg_reflect _ _ _ _ G2) H)).
  - apply ccof_reflect; [exact G2 | apply cereg_ren, cereg_shift, Gc | | apply seq_refl].
    apply cenv_cof_ren, cenv_cof_shift, cenv_cof_sym, cne_env_reflect_sum, G.
  - apply creflect_ext; [apply ceenv_ren, ceenv_sym, ceenv_shift_comp, G | apply dcomp_assoc].
Qed.

Lemma cneut_sum_reflect xi s A B F d e0 : cereg F ->
  cneut_sum (cren xi (comp_shift s (creflect (TSum A B) F d e0))) (tm_ren xi (tm_dsubst s e0)).
Proof.
  intros G; apply cneut_sum_ren; apply (cneut_sum_shift_at _ s 1 A B (venv s (cat F 1)) (dcomp s d));
    [apply creg_reflect, G | reflexivity].
Qed.

Lemma sum_at_reflect RA RB xi s A B F d A1 B1 F1 d1 e0 : cereg F -> cereg F1 ->
  sum_at RA RB (cren xi (comp_shift s (creflect (TSum A B) F d e0)))
    (cren xi (comp_shift s (creflect (TSum A1 B1) F1 d1 e0))).
Proof.
  intros G G1.
  pose proof (cneut_sum_reflect xi s A B F d e0 G) as N.
  pose proof (cneut_sum_reflect xi s A1 B1 F1 d1 e0 G1) as N1.
  split; [| split; [| right; right; exists (tm_ren xi (tm_dsubst s e0)); split; assumption]];
    eapply cstab_cneut; try (eapply cneut_sum_cneut; eassumption);
    apply creg_ren, creg_shift, creg_reflect; assumption.
Qed.

Lemma cper_sum_reflect l A B E D R A1 B1 F d e0 : cereg E -> cereg F ->
  teq l (TSum A B) E D (TSum A B) E D R ->
  (forall b xi tau e', nterm e' ->
     cper (spart b A B) (cenv_ren xi (cenv_shift tau E)) (dcomp tau D)
       (creflect (spart b A B) (cenv_ren xi (cenv_shift tau E)) (dcomp tau D) e')
       (creflect (spart b A1 B1) (cenv_ren xi (cenv_shift tau F)) (dcomp tau d) e')) ->
  cper (TSum A B) E D (creflect (TSum A B) E D e0) (creflect (TSum A1 B1) F d e0).
Proof.
  intros GE GF DT P.
  apply (proj2 (cper_sum_iff _ _ _ _ _ _ _ _ GE DT)).
  split; [apply creg_reflect, GE | split; [apply creg_reflect, GF | split]].
  - intros xi s; apply sum_at_reflect; assumption.
  - assert (Q : forall b d0 xi s tau m A2 B2 rho2 delta2 e,
      d0 = creflect (TSum A B) E D e0 \/ d0 = creflect (TSum A1 B1) F d e0 ->
      d0 m s = RNe (TSum A2 B2) rho2 delta2 e -> forall e', nterm e' ->
      cper (spart b A B) (cenv_ren xi (cenv_shift (dcomp tau s) E)) (dcomp (dcomp tau s) D)
        (creflect (spart b A B) (cenv_ren xi (cenv_shift (dcomp tau s) E)) (dcomp (dcomp tau s) D) e')
        (creflect (spart b A2 B2) (cenv_ren xi (cenv_shift tau (cne_env d0 s))) (dcomp tau delta2) e')).
    { intros b d0 xi s tau m A2 B2 rho2 delta2 e [-> | ->] Ey e' He;
        (apply (clause_reflect_sum b _ _ _ _ _ _ _ _ _ _ m _ _ rho2 _ e);
           [assumption | apply cereg_ren, cereg_shift, GE | exact Ey |]).
      - destruct (teq_sum_part _ _ b _ _ _ _ _ _ _ _ _ DT) as (RX & DX).
        exists l, (RX xi (dcomp tau s)); split; [exact (DX xi (dcomp tau s)) |].
        apply (creflect_rel_lvl l); [apply cereg_ren, cereg_shift, GE | apply cereg_ren, cereg_shift, GE
                                    | exact He | exact (DX xi (dcomp tau s))].
      - exact (P b xi (dcomp tau s) e' He). }
    intros d0 xi s tau m A2 B2 rho2 delta2 e Hd Ey e' He.
    exact (Logic.conj (Q true d0 xi s tau m A2 B2 rho2 delta2 e Hd Ey e' He)
             (Q false d0 xi s tau m A2 B2 rho2 delta2 e Hd Ey e' He)).
Qed.

Lemma sum_var_part A B rho delta c sigma m0 A1 B1 rho1 d1 e zeta b xi tau e' :
  cereg rho -> cper (TSum A B) rho delta c c ->
  c m0 (dcomp dvar sigma) = RNe (TSum A1 B1) rho1 d1 e -> nterm e' ->
  cper (spart b A B) (cenv_ren xi (cenv_shift tau (cenv_ren zeta (cenv_shift sigma rho))))
    (dcomp tau (dcomp sigma delta))
    (creflect (spart b A B) (cenv_ren xi (cenv_shift tau (cenv_ren zeta (cenv_shift sigma rho))))
       (dcomp tau (dcomp sigma delta)) e')
    (creflect (spart b A1 B1) (cenv_ren xi (cenv_shift tau (cenv_ren zeta (cne_env c (dcomp dvar sigma)))))
       (dcomp tau d1) e').
Proof.
  intros G Hc E0 He.
  pose proof Hc as (l & R & DS & _).
  destruct (proj2 (proj2 (proj2 (proj1 (cper_sum_iff _ _ _ _ _ _ _ _ G DS) Hc)))
              c (fun n => xi (zeta n)) (dcomp dvar sigma) tau m0 A1 B1 rho1 d1 e (or_introl eq_refl) E0 e' He)
    as (QA & QB).
  set (N := cne_env c (dcomp dvar sigma)).
  assert (Rc : creg c) by exact (proj1 (cper_reg _ _ _ _ _ Hc)).
  assert (GN : cereg N) by (apply cereg_cne, Rc).
  assert (G0 : cereg (cenv_ren (fun n => xi (zeta n)) (cenv_shift (dcomp tau (dcomp dvar sigma)) rho)))
    by (apply cereg_ren, cereg_shift, G).
  assert (G1 : cereg (cenv_ren xi (cenv_shift tau (cenv_ren zeta (cenv_shift sigma rho)))))
    by (apply cereg_ren, cereg_shift, cereg_ren, cereg_shift, G).
  assert (G2 : cereg (cenv_ren xi (cenv_shift tau (cenv_ren zeta N)))) by (apply cereg_ren, cereg_shift, cereg_ren, GN).
  assert (Ee : ceenv (cenv_ren (fun n => xi (zeta n)) (cenv_shift (dcomp tau (dcomp dvar sigma)) rho))
                 (cenv_ren xi (cenv_shift tau (cenv_ren zeta (cenv_shift sigma rho))))).
  { eapply ceenv_trans; [| apply ceenv_sym, ceenv_kripke2, G].
    apply ceenv_ren, ceenv_shift_seq; [exact G |]; apply dcomp_seq; [apply seq_refl | apply dcomp_id_l]. }
  assert (Sd : seq (dcomp (dcomp tau (dcomp dvar sigma)) delta) (dcomp tau (dcomp sigma delta))).
  { eapply seq_trans; [apply dcomp_assoc |]; apply dcomp_seq; [apply seq_refl |].
    apply dcomp_seq; [apply dcomp_id_l | apply seq_refl]. }
  assert (Er : ceenv (cenv_ren (fun n => xi (zeta n)) (cenv_shift tau N)) (cenv_ren xi (cenv_shift tau (cenv_ren zeta N))))
    by exact (ceenv_sym _ _ (ceenv_ren_comp xi zeta (cenv_shift tau N))).
  assert (Qb : cper (spart b A B) (cenv_ren (fun n => xi (zeta n)) (cenv_shift (dcomp tau (dcomp dvar sigma)) rho))
                 (dcomp (dcomp tau (dcomp dvar sigma)) delta)
                 (creflect (spart b A B) (cenv_ren (fun n => xi (zeta n)) (cenv_shift (dcomp tau (dcomp dvar sigma)) rho))
                    (dcomp (dcomp tau (dcomp dvar sigma)) delta) e')
                 (creflect (spart b A1 B1) (cenv_ren (fun n => xi (zeta n)) (cenv_shift tau N)) (dcomp tau d1) e'))
    by (destruct b; assumption).
  refine (cper_move _ _ _ _ _ _ _ _ _ G0 G1 Ee Sd (creflect_ext _ _ _ _ _ _ Ee Sd)
            (creflect_ext _ _ _ _ _ _ Er (seq_refl _)) (creg_reflect _ _ _ _ G1) (creg_reflect _ _ _ _ G2) Qb).
Qed.

Lemma cper_sum_var k A B rho delta c sigma m0 A1 B1 rho1 d1 e zeta e0 :
  cereg rho -> cper (TSum A B) rho delta c c -> c m0 (dcomp dvar sigma) = RNe (TSum A1 B1) rho1 d1 e ->
  cteq k (TSum A B) (cenv_ren zeta (cenv_shift sigma rho)) (dcomp sigma delta)
    (TSum A B) (cenv_ren zeta (cenv_shift sigma rho)) (dcomp sigma delta) ->
  cper (TSum A B) (cenv_ren zeta (cenv_shift sigma rho)) (dcomp sigma delta)
    (creflect (TSum A B) (cenv_ren zeta (cenv_shift sigma rho)) (dcomp sigma delta) e0)
    (creflect (TSum A1 B1) (cenv_ren zeta (cne_env c (dcomp dvar sigma))) d1 e0).
Proof.
  intros G Hc E0 (R & DT).
  apply (cper_sum_reflect k _ _ _ _ R); [apply cereg_ren, cereg_shift, G
                                        | apply cereg_ren, cereg_cne, (cper_reg _ _ _ _ _ Hc) | exact DT |].
  intros b xi tau e' He; exact (sum_var_part _ _ _ _ _ _ _ _ _ _ _ _ zeta b xi tau e' G Hc E0 He).
Qed.

(** At the stage itself, with no further stage or renaming. *)
Lemma sum_var_part0 A B rho delta c sigma m0 A1 B1 rho1 d1 e zeta b e' :
  cereg rho -> cper (TSum A B) rho delta c c ->
  c m0 (dcomp dvar sigma) = RNe (TSum A1 B1) rho1 d1 e -> nterm e' ->
  cper (spart b A B) (cenv_ren zeta (cenv_shift sigma rho)) (dcomp sigma delta)
    (creflect (spart b A B) (cenv_ren zeta (cenv_shift sigma rho)) (dcomp sigma delta) e')
    (creflect (spart b A1 B1) (cenv_ren zeta (cne_env c (dcomp dvar sigma))) d1 e').
Proof.
  intros G Hc E0 He.
  pose proof (sum_var_part _ _ _ _ _ _ _ _ _ _ _ _ zeta b (fun n => n) dvar e' G Hc E0 He) as H.
  assert (G0 : cereg (cenv_ren zeta (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
  assert (GN : cereg (cenv_ren zeta (cne_env c (dcomp dvar sigma))))
    by (apply cereg_ren, cereg_cne, (cper_reg _ _ _ _ _ Hc)).
  refine (cper_move _ _ _ _ _ _ _ _ _ _ G0 (ceenv_ren_id_shift _ G0) (dcomp_id_l _)
            (creflect_ext _ _ _ _ _ _ (ceenv_ren_id_shift _ G0) (dcomp_id_l _))
            (creflect_ext _ _ _ _ _ _ (ceenv_ren_id_shift _ GN) (dcomp_id_l _))
            (creg_reflect _ _ _ _ G0) (creg_reflect _ _ _ _ GN) H).
  apply cereg_ren, cereg_shift, G0.
Qed.
