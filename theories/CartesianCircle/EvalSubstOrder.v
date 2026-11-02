(** C3's evaluation under a substitution of terms against evaluation
    under an environment of the substitution's values, in
    SubstOrder.v's order: at every fuel up to the order's grade, the
    value of a term substituted by [sg] and substituted of dimensions by
    [τ] is below its value under an environment above [sg]'s values and
    the stage composed with [τ]; [unglue], application, path
    application, [if] and [s1ind] preserve the order, and readback of a
    value defined below another, at a type substituted alike, gives the
    other's normal form. Part (d6d4b3b2) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following C3's EvalSimilar.v, whose induction
    on the fuel, for all the functions at once, it restates for the
    order up to a substitution: readback is below rather than equal,
    and the values met are regular (StageLaws.v), so that environments
    move under a stage by the naturality of evaluation (EvalStage.v).
    [s1ind] on a stuck composition evaluates [s1ind_comt] under four
    values more, so under the substitution lifted four times.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.SubstOrderLaws, CartesianCircle.EvalStageExt,
    CartesianCircle.Induction, CartesianCircle.ComGlueLaws,
    CartesianCircle.S1indReadings, CartesianCircle.SubstLaws,
    CartesianCircle.SyntaxLaws, CartesianCircle.Fuel,
    CartesianInterval.Faces, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool Lia.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianCircle Require Export SubstOrderLaws.
From Loquat.CartesianCircle Require Import EvalStageExt Induction ComGlueLaws S1indReadings SubstLaws
  SyntaxLaws Fuel.

(** * Regular values *)

Lemma eval_reg n t rho delta : erel rho rho -> vrel (eval n t rho delta) (eval n t rho delta).
Proof. intros H; apply (proj1 (eval_vrel n)); [exact H | apply seq_refl]. Qed.

Lemma vrel_at v sigma : vrel v v -> rrel (v sigma) (v sigma).
Proof. intros H; apply H, seq_refl. Qed.

(** A path's values along the variable [0] of a stage. *)
Lemma vrel_line n w : vrel w w ->
  vrel (fun sigma => vpapp n (w (dcomp sigma dshift)) (sigma 0))
    (fun sigma => vpapp n (w (dcomp sigma dshift)) (sigma 0)).
Proof.
  intros H s s' Hs; rewrite (Hs 0); apply (proj1 (proj2 (proj2 (proj2 (eval_vrel n))))).
  apply H, dcomp_seq; [exact Hs | apply seq_refl].
Qed.

(** * Environments under dimension substitutions *)

Lemma env_sub_dsubst g tau sg rho D rho' :
  env_sub g sg rho (dcomp D tau) rho' -> env_sub g (fun k => tm_dsubst tau (sg k)) rho D rho'.
Proof.
  intros H k j sigma Hj; apply (rsub_sim_l _ _ _ (eval j (sg k) rho (dcomp D tau) sigma)).
  - exact (eval_dsubst_sim j (sg k) tau rho D sigma).
  - apply H, Hj.
Qed.

(** The motive of [s1ind] on a stuck composition, under a substitution
    of its context lifted past its four variables. *)
Lemma ty_dsubst_subst_up delta sg tau delta' C :
  seq (dcomp delta tau) delta' ->
  ty_dsubst delta (ty_subst (up sg) (ty_dsubst tau C))
  = ty_subst (up (fun k => tm_dsubst delta (sg k))) (ty_dsubst delta' C).
Proof.
  intros Hd; rewrite ty_dsubst_subst, ty_dsubst_comp, (ty_dsubst_ext C (fun n => dsubst delta (tau n)) delta' Hd).
  apply ty_subst_ext; intros [| k]; cbn [up scons]; [reflexivity |]; apply tm_dsubst_ren.
Qed.

Lemma s1ind_comt_subst sg C r r' a :
  s1ind_comt (ty_subst (up sg) C) r r' a = tm_subst (up (up (up (up sg)))) (s1ind_comt C r r' a).
Proof.
  unfold s1ind_comt; rewrite tm_subst_s1ind_com; cbn [tm_subst]; f_equal.
  rewrite ty_subst_ren, ty_ren_subst; apply ty_subst_ext; intros [| k]; [reflexivity |].
  cbn [up scons up_ren Nat.add]; rewrite !tm_ren_comp; apply tm_ren_ext; reflexivity.
Qed.

(** Case on the first readback in a hypothesis [E] that a match on it
    is [Some]: its [None] case contradicts [E]. *)
Local Ltac rb_some E t1 E1 :=
  match type of E with
  | context [readback ?n ?X ?r ?d ?w] =>
      destruct (readback n X r d w) as [t1 |] eqn:E1; [| cbn in E; discriminate E]
  | context [readback_ty ?n ?X ?r ?d] =>
      destruct (readback_ty n X r d) as [t1 |] eqn:E1; [| cbn in E; discriminate E]
  end.

(** * The theorem *)

Theorem eval_sub g n : n <= g ->
  (forall t sg tau rho rho' delta delta', erel rho rho -> env_sub g sg rho delta rho' ->
     seq (dcomp delta tau) delta' ->
     vsub g (eval n (tm_subst sg (tm_dsubst tau t)) rho delta) (eval n t rho' delta')) /\
  (forall sg tau a rho rho' delta delta' wf wf' w w', erel rho rho -> env_sub g sg rho delta rho' ->
     seq (dcomp delta tau) delta' -> vrel wf wf -> vsub g wf wf' -> vrel w w -> vsub g w w' ->
     vsub g (vunglue_at n (csubst tau a) rho delta wf w) (vunglue_at n a rho' delta' wf' w')) /\
  (forall f f' a a', rrel f f -> rsub g f f' -> vrel a a -> vsub g a a' ->
     rsub g (vapp n f a) (vapp n f' a')) /\
  (forall p p' r, rrel p p -> rsub g p p' -> rsub g (vpapp n p r) (vpapp n p' r)) /\
  (forall C sg tau rho rho' delta delta' b b' w1 w1' w2 w2', erel rho rho ->
     env_sub g sg rho delta rho' -> seq (dcomp delta tau) delta' ->
     vrel b b -> vsub g b b' -> vrel w1 w1 -> vsub g w1 w1' -> vrel w2 w2 -> vsub g w2 w2' ->
     rsub g (vif n (ty_subst (up sg) (ty_dsubst tau C)) rho delta b w1 w2)
       (vif n C rho' delta' b' w1' w2')) /\
  (forall C sg tau rho rho' delta delta' wb wb' wl wl' x x', erel rho rho ->
     env_sub g sg rho delta rho' -> seq (dcomp delta tau) delta' ->
     vrel wb wb -> vsub g wb wb' -> vrel wl wl -> vsub g wl wl' -> vrel x x -> vsub g x x' ->
     rsub g (vs1ind n (ty_subst (up sg) (ty_dsubst tau C)) rho delta wb wl x)
       (vs1ind n C rho' delta' wb' wl' x')) /\
  (forall A sg tau rho rho' delta delta' v v' u, erel rho rho -> env_sub g sg rho delta rho' ->
     seq (dcomp delta tau) delta' -> vrel v v -> vsub g v v' ->
     readback n (ty_subst sg (ty_dsubst tau A)) rho delta v = Some u ->
     readback n A rho' delta' v' = Some u) /\
  (forall A sg tau rho rho' delta delta' X, erel rho rho -> env_sub g sg rho delta rho' ->
     seq (dcomp delta tau) delta' ->
     readback_ty n (ty_subst sg (ty_dsubst tau A)) rho delta = Some X ->
     readback_ty n A rho' delta' = Some X).
Proof.
  induction n as [| n IH]; intros Hn.
  { repeat split; intros; try discriminate; try intros ?; apply rsub_bot. }
  destruct (IH ltac:(lia)) as (Hev & Hun & Hap & Hpa & Hif & Hs1 & Hrb & Hrt).
  destruct (eval_vrel n) as (Rev & Run & Rap & Rpa & _ & _ & _ & _).
  split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
  - intros t sg tau rho rho' delta delta' Rr Hr Hd.
    assert (HE : forall u, vsub g (eval n (tm_subst sg (tm_dsubst tau u)) rho delta)
                             (eval n u rho' delta'))
      by (intros u; apply Hev; assumption).
    assert (RE : forall u, vrel (eval n u rho delta) (eval n u rho delta))
      by (intros u; apply eval_reg, Rr).
    destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u | a t b
                  | a f h | | r | C b l x];
      intros sigma; simpl;
      pose proof (seq_sim_comp sigma _ _ _ Hd) as Hsd;
      pose proof (erel_venv _ _ _ _ Rr (seq_refl sigma)) as Rrs;
      pose proof (env_sub_venv g sigma _ _ _ _ Rr Hr) as Hrs.
    + exact (Hr k (S n) sigma Hn).
    + reflexivity.
    + reflexivity.
    + apply Hif; try assumption; try (apply vrel_shift; [apply RE | apply seq_refl]);
        intros s; apply HE.
    + exists sg, tau; split; [reflexivity | split; [exact Hsd | exact Hrs]].
    + apply Hap; [apply vrel_at, RE | apply HE | apply vrel_shift; [apply RE | apply seq_refl] |].
      intros s; apply HE.
    + split; apply HE.
    + apply rsub_fst, HE.
    + apply rsub_snd; [apply HE | intros s; apply rsub_fst, HE].
    + intros r; apply (Hev t (dlift sg) (dup tau) _ _ (dscons r (dcomp sigma delta))
                         (dscons r (dcomp sigma delta')) Rrs
                         (env_sub_dlift _ _ _ _ _ _ Hrs (dshift_seq _ _)) (seq_sim_cons _ _ _ _ Hsd)).
    + rewrite (dsubst_sim _ _ _ r Hd); apply Hpa; [apply vrel_at, RE | apply HE].
    + pose proof (erel_venv _ _ _ _ Rrs (seq_refl dshift)) as Rrt.
      pose proof (env_sub_dlift _ _ _ _ (dup (dcomp sigma delta)) _
                    (env_sub_venv g dshift _ _ _ _ Rrs Hrs) (dshift_seq _ _)) as Hrd.
      pose proof (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hsd)) as Hu.
      destruct A as [| A B | A B | A a0 a1 | c T f B |]; simpl.
      * rewrite (dsubst_sim _ _ _ r Hsd), (dsubst_sim _ _ _ r' Hsd), (csubst_sim _ _ _ a Hsd).
        destruct (dim_eqb _ _); [apply HE |].
        destruct (decide _ _); [apply (Hev t (dlift sg) (dup tau) _ _ _ _ Rrt Hrd Hu) |].
        apply rsub_stuck; [intros s; apply (Hev t (dlift sg) (dup tau) _ _ _ _ Rrt Hrd Hu) | apply HE].
      * rewrite <- tm_subst_com_pi, <- tm_dsubst_com_pi; apply HE.
      * rewrite <- tm_subst_com_sigma, <- tm_dsubst_com_sigma; apply HE.
      * rewrite <- tm_subst_com_path, <- tm_dsubst_com_path; apply HE.
      * rewrite (csubst_sim (dup (dcomp sigma delta)) (dup (dcomp sigma delta')) _ c Hu).
        destruct (decide _ _); [apply (HE (com T r r' a t b)) |].
        rewrite <- tm_subst_com_glue, <- tm_dsubst_com_glue; apply HE.
      * rewrite (dsubst_sim _ _ _ r Hsd), (dsubst_sim _ _ _ r' Hsd), (csubst_sim _ _ _ a Hsd).
        destruct (dim_eqb _ _); [apply HE |].
        destruct (decide _ _); [apply (Hev t (dlift sg) (dup tau) _ _ _ _ Rrt Hrd Hu) |].
        repeat split; intros s; [apply (Hev t (dlift sg) (dup tau) _ _ _ _ Rrt Hrd Hu) | apply HE].
    + reflexivity.
    + rewrite (csubst_sim _ _ _ a Hsd); destruct (decide _ _); apply HE.
    + rewrite (csubst_sim _ _ _ a Hsd); destruct (decide _ _); [| simpl]; apply HE.
    + exact (Hun sg tau a _ _ _ _ _ _ _ _ Rr Hr Hd (RE _) (HE f) (RE _) (HE h) sigma).
    + reflexivity.
    + rewrite (dsubst_sim _ _ _ r Hd); apply rsub_refl.
    + apply Hs1; try assumption; try (apply vrel_shift; [apply RE | apply seq_refl]);
        intros s; [apply (HE b) | apply (HE (plam l)) | apply (HE x)].
  - intros sg tau a rho rho' delta delta' wf wf' w w' Rr Hr Hd Rwf Hwf Rw Hw sigma; simpl.
    rewrite (csubst_sim _ _ _ a (seq_sim_comp sigma _ _ _ Hd)).
    destruct (decide _ _); [| apply rsub_unglue, Hw].
    apply Hap; [apply rrel_fst, vrel_at, Rwf | apply rsub_fst, Hwf
               | apply vrel_shift; [exact Rw | apply seq_refl] | intros s; apply Hw].
  - intros f f' a a' Rf Hf Ra Ha;
      destruct f as [t | A rho delta e | t rho delta | a1 a2 | q | c | q q' c t u |];
      [| | | | | | | apply rsub_bot].
    + destruct f'; cbn in Hf; try contradiction; subst; apply rsub_refl.
    + destruct (rsub_ne_inv _ _ _ _ _ _ Hf) as (A' & rho' & delta' & sg & tau & -> & -> & Hr & Hd).
      destruct Rf as (_ & _ & _ & Rr).
      destruct A' as [| A B | A B | A a0 a1 | c T f B |]; simpl; try reflexivity.
      destruct (readback n (ty_subst sg (ty_dsubst tau A)) rho delta a) as [u |] eqn:E;
        [| apply rsub_bot].
      rewrite (Hrb A sg tau rho rho' delta delta' a a' u Rr Hr Hd Ra Ha E).
      apply rsub_reflect; [apply env_sub_up |]; assumption.
    + destruct f' as [| | t' rho' delta' | | | | |]; cbn in Hf; try contradiction.
      destruct Hf as (sg & tau & -> & Hd & Hr); destruct Rf as (_ & _ & Rr).
      exact (Hev t' (up sg) tau (econs a rho) (econs a' rho') delta delta'
               (erel_econs _ _ _ _ Ra Rr) (env_sub_up _ _ _ _ _ _ _ Hr Ha) Hd dvar).
    + destruct f'; cbn in Hf; try contradiction; apply rsub_refl.
    + destruct f'; cbn in Hf; try contradiction; apply rsub_refl.
    + destruct f'; cbn in Hf; try contradiction; apply rsub_refl.
    + destruct f'; cbn in Hf; try contradiction; apply rsub_refl.
  - intros p p' r Rp Hp;
      destruct p as [t | A rho delta e | t rho delta | a1 a2 | q | c | q q' c t u |];
      [| | | | | | | apply rsub_bot].
    + destruct p'; cbn in Hp; try contradiction; subst; apply rsub_refl.
    + destruct (rsub_ne_inv _ _ _ _ _ _ Hp) as (A' & rho' & delta' & sg & tau & -> & -> & Hr & Hd).
      destruct Rp as (_ & _ & _ & Rr).
      destruct A' as [| A B | A B | A a0 a1 | c T f B |]; simpl; try reflexivity.
      destruct r as [| | j]; [apply (Hev a0 sg tau _ _ _ _ Rr Hr Hd) | apply (Hev a1 sg tau _ _ _ _ Rr Hr Hd) |].
      apply rsub_reflect; [apply (env_sub_dlift _ _ _ _ _ _ Hr (dshift_seq _ _)) | apply seq_sim_cons, Hd].
    + destruct p'; cbn in Hp; try contradiction; apply rsub_refl.
    + destruct p'; cbn in Hp; try contradiction; apply rsub_refl.
    + destruct p'; cbn in Hp; try contradiction; apply Hp.
    + destruct p'; cbn in Hp; try contradiction; apply rsub_refl.
    + destruct p'; cbn in Hp; try contradiction; apply rsub_refl.
  - intros C sg tau rho rho' delta delta' b b' w1 w1' w2 w2' Rr Hr Hd Rb Hb Rw1 Hw1 Rw2 Hw2; simpl.
    set (CL := ty_subst (up sg) (ty_dsubst tau C)).
    assert (Hneu : forall e, rsub g
      (match readback_ty n CL (econs vvar0 (renv S rho)) delta,
             readback n CL (econs vtrue rho) delta w1,
             readback n CL (econs vfalse rho) delta w2 with
       | Some C', Some v1, Some v2 => rreflect CL (econs b rho) delta (tif C' e v1 v2)
       | _, _, _ => RBot end)
      (match readback_ty n C (econs vvar0 (renv S rho')) delta',
             readback n C (econs vtrue rho') delta' w1',
             readback n C (econs vfalse rho') delta' w2' with
       | Some C', Some v1, Some v2 => rreflect C (econs b' rho') delta' (tif C' e v1 v2)
       | _, _, _ => RBot end)).
    { intros e.
      destruct (readback_ty n CL (econs vvar0 (renv S rho)) delta) as [C1 |] eqn:E0;
        [| apply rsub_bot].
      destruct (readback n CL (econs vtrue rho) delta w1) as [u1 |] eqn:E1; [| apply rsub_bot].
      destruct (readback n CL (econs vfalse rho) delta w2) as [u2 |] eqn:E2; [| apply rsub_bot].
      rewrite (Hrt C (up sg) tau _ (econs vvar0 (renv S rho')) delta delta' C1
                 (erel_econs _ _ _ _ (vrel_nf (var 0)) (erel_renv S _ _ Rr))
                 (env_sub_up _ _ _ _ _ _ _ (env_sub_renv _ S _ _ _ _ Hr) (vsub_refl _ _)) Hd E0).
      rewrite (Hrb C (up sg) tau _ (econs vtrue rho') delta delta' w1 w1' u1
                 (erel_econs _ _ _ _ (vrel_nf ttrue) Rr)
                 (env_sub_up _ _ _ _ _ _ _ Hr (vsub_refl _ _)) Hd Rw1 Hw1 E1).
      rewrite (Hrb C (up sg) tau _ (econs vfalse rho') delta delta' w2 w2' u2
                 (erel_econs _ _ _ _ (vrel_nf tfalse) Rr)
                 (env_sub_up _ _ _ _ _ _ _ Hr (vsub_refl _ _)) Hd Rw2 Hw2 E2).
      apply rsub_reflect; [apply env_sub_up |]; assumption. }
    pose proof (Hb dvar) as Hb0.
    destruct (b dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | q | c | q q' c t u |];
      [| | | | | | | apply rsub_bot];
      destruct (b' dvar) as [e' | | | | | | |]; cbn in Hb0; try contradiction; try reflexivity.
    subst e'; destruct e; try solve [apply Hw1 | apply Hw2]; exact (Hneu _).
  - intros C sg tau rho rho' delta delta' wb wb' wl wl' x x' Rr Hr Hd Rwb Hwb Rwl Hwl Rx Hx; simpl.
    set (CL := ty_subst (up sg) (ty_dsubst tau C)).
    assert (Hneu : forall e, rsub g
      (match readback_ty n CL (econs vvar0 (renv S rho)) delta,
             readback n CL (econs vbase rho) delta wb,
             readback n CL (econs vloop0 (venv dshift rho)) (dcomp dshift delta)
               (fun sigma => vpapp n (wl (dcomp sigma dshift)) (sigma 0)) with
       | Some C', Some b', Some l' => rreflect CL (econs x rho) delta (s1ind C' b' l' e)
       | _, _, _ => RBot end)
      (match readback_ty n C (econs vvar0 (renv S rho')) delta',
             readback n C (econs vbase rho') delta' wb',
             readback n C (econs vloop0 (venv dshift rho')) (dcomp dshift delta')
               (fun sigma => vpapp n (wl' (dcomp sigma dshift)) (sigma 0)) with
       | Some C', Some b', Some l' => rreflect C (econs x' rho') delta' (s1ind C' b' l' e)
       | _, _, _ => RBot end)).
    { intros e.
      destruct (readback_ty n CL (econs vvar0 (renv S rho)) delta) as [C1 |] eqn:E0;
        [| apply rsub_bot].
      destruct (readback n CL (econs vbase rho) delta wb) as [u1 |] eqn:E1; [| apply rsub_bot].
      destruct (readback n CL (econs vloop0 (venv dshift rho)) (dcomp dshift delta)
                  (fun sigma => vpapp n (wl (dcomp sigma dshift)) (sigma 0))) as [u2 |] eqn:E2;
        [| apply rsub_bot].
      rewrite (Hrt C (up sg) tau _ (econs vvar0 (renv S rho')) delta delta' C1
                 (erel_econs _ _ _ _ (vrel_nf (var 0)) (erel_renv S _ _ Rr))
                 (env_sub_up _ _ _ _ _ _ _ (env_sub_renv _ S _ _ _ _ Hr) (vsub_refl _ _)) Hd E0).
      rewrite (Hrb C (up sg) tau _ (econs vbase rho') delta delta' wb wb' u1
                 (erel_econs _ _ _ _ (vrel_nf tbase) Rr)
                 (env_sub_up _ _ _ _ _ _ _ Hr (vsub_refl _ _)) Hd Rwb Hwb E1).
      rewrite (Hrb C (up sg) tau _ (econs vloop0 (venv dshift rho')) _ (dcomp dshift delta') _
                 (fun sigma => vpapp n (wl' (dcomp sigma dshift)) (sigma 0)) u2
                 (erel_econs _ _ _ _ vrel_loop0 (erel_venv _ _ _ _ Rr (seq_refl _)))
                 (env_sub_up _ _ _ _ _ _ _ (env_sub_venv g dshift _ _ _ _ Rr Hr) (vsub_refl _ _))
                 (seq_sim_comp _ _ _ _ Hd) (vrel_line n wl Rwl)
                 (fun s => Hpa _ _ _ (vrel_at _ _ Rwl) (Hwl _)) E2).
      apply rsub_reflect; [apply env_sub_up |]; assumption. }
    pose proof (Hx dvar) as Hx0; pose proof (vrel_at x dvar Rx) as Rx0.
    destruct (x dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | q | c | q q' c t u |];
      [| | | | | | | apply rsub_bot];
      destruct (x' dvar) as [e' | | | | | | q2 q2' c2 t2 u2 |]; cbn in Hx0; try contradiction;
      try reflexivity.
    + subst e'; destruct e; try exact (Hneu _); [apply Hwb |].
      destruct d; try exact (Hneu _); apply Hpa; [apply vrel_at, Rwl | apply Hwl].
    + destruct Hx0 as (<- & <- & <- & Ht & Hu); destruct Rx0 as (_ & _ & _ & Rt & Ru).
      change (rsub g (eval n (s1ind_comt (ty_dsubst delta CL) q q' c)
                        (econs u (econs (vtube t) (econs wb (econs wl rho)))) dvar dvar)
                (eval n (s1ind_comt (ty_dsubst delta' C) q q' c)
                   (econs u2 (econs (vtube t2) (econs wb' (econs wl' rho')))) dvar dvar)).
      unfold CL; rewrite (ty_dsubst_subst_up delta sg tau delta' C Hd), s1ind_comt_subst.
      pose proof (env_sub_dsubst g delta sg rho dvar rho'
                    (env_sub_seq _ _ _ _ _ _ Hr (seq_sym _ _ (dcomp_id_l delta)))) as H0.
      pose proof (Hev (s1ind_comt (ty_dsubst delta' C) q q' c)
                    (up (up (up (up (fun k => tm_dsubst delta (sg k)))))) dvar
                    (econs u (econs (vtube t) (econs wb (econs wl rho))))
                    (econs u2 (econs (vtube t2) (econs wb' (econs wl' rho')))) dvar dvar
                    (erel_econs _ _ _ _ Ru (erel_econs _ _ _ _ (vrel_tube _ _ Rt)
                       (erel_econs _ _ _ _ Rwb (erel_econs _ _ _ _ Rwl Rr))))
                    (env_sub_up _ _ _ _ _ _ _ (env_sub_up _ _ _ _ _ _ _
                       (env_sub_up _ _ _ _ _ _ _ (env_sub_up _ _ _ _ _ _ _ H0 Hwl) Hwb)
                       (vsub_tube _ _ _ Ht)) Hu)
                    (fun i => eq_refl)) as H.
      rewrite tm_dsubst_id in H; exact (H dvar).
  - intros A sg tau rho rho' delta delta' v v' u Rr Hr Hd Rv Hv E;
      destruct A as [| A B | A B | A a0 a1 | a T f B |]; simpl in E |- *.
    + exact (rnfo_sub _ _ _ _ (Hv dvar) E).
    + pose proof (erel_renv S _ _ Rr) as RrS; pose proof (env_sub_renv g S _ _ _ _ Hr) as HrS.
      pose proof (vrel_reflect (ty_subst sg (ty_dsubst tau A)) _ _ delta delta (var 0) RrS (seq_refl _))
        as RX.
      pose proof (vsub_reflect g sg tau A _ _ _ _ (var 0) RrS HrS Hd) as HX.
      set (x := vreflect (ty_subst sg (ty_dsubst tau A)) (renv S rho) delta (var 0)) in *.
      assert (RV : vrel (fun s => vapp n (rd_ren S (v s)) (vshift s x))
                     (fun s => vapp n (rd_ren S (v s)) (vshift s x)))
        by (intros s s' Hs; apply Rap; [apply rrel_ren, Rv, Hs | apply vrel_shift; [exact RX | exact Hs]]).
      assert (HV : vsub g (fun s => vapp n (rd_ren S (v s)) (vshift s x))
                     (fun s => vapp n (rd_ren S (v' s))
                                 (vshift s (vreflect A (renv S rho') delta' (var 0)))))
        by (intros s; apply Hap; [apply rrel_ren, vrel_at, Rv | apply rsub_ren, Hv
                                 | apply vrel_shift; [exact RX | apply seq_refl] | intros s'; apply HX]).
      rb_some E t1 E1; injection E as <-.
      rewrite (Hrb B (up sg) tau _ (econs (vreflect A (renv S rho') delta' (var 0)) (renv S rho'))
                 delta delta' _ _ t1 (erel_econs _ _ _ _ RX RrS) (env_sub_up _ _ _ _ _ _ _ HrS HX) Hd
                 RV HV E1).
      reflexivity.
    + assert (RA : vrel (fun s => vfst (v s)) (fun s => vfst (v s)))
        by (intros s s' Hs; apply rrel_fst, Rv, Hs).
      assert (HA : vsub g (fun s => vfst (v s)) (fun s => vfst (v' s)))
        by (intros s; apply rsub_fst, Hv).
      assert (RB : vrel (fun s => vsnd (v s) (vshift s (fun s => vfst (v s))))
                     (fun s => vsnd (v s) (vshift s (fun s => vfst (v s)))))
        by (intros s s' Hs; apply rrel_snd; [apply Rv, Hs | apply vrel_shift; [exact RA | exact Hs]]).
      assert (HB : vsub g (fun s => vsnd (v s) (vshift s (fun s => vfst (v s))))
                     (fun s => vsnd (v' s) (vshift s (fun s => vfst (v' s)))))
        by (intros s; apply rsub_snd; [apply Hv | intros s'; apply HA]).
      rb_some E t1 E1; rb_some E t2 E2; injection E as <-.
      rewrite (Hrb A sg tau rho rho' delta delta' _ _ t1 Rr Hr Hd RA HA E1).
      rewrite (Hrb B (up sg) tau _ (econs (fun s => vfst (v' s)) rho') delta delta' _ _ t2
                 (erel_econs _ _ _ _ RA Rr) (env_sub_up _ _ _ _ _ _ _ Hr HA) Hd RB HB E2).
      reflexivity.
    + rb_some E t1 E1; injection E as <-.
      rewrite (Hrb A (dlift sg) (dup tau) (venv dshift rho) (venv dshift rho')
                 (dscons (dvar 0) (dcomp dshift delta)) (dscons (dvar 0) (dcomp dshift delta')) _
                 (fun s => vpapp n (v' (dcomp s dshift)) (s 0)) t1
                 (erel_venv _ _ _ _ Rr (seq_refl _))
                 (env_sub_dlift _ _ _ _ _ _ (env_sub_venv g dshift _ _ _ _ Rr Hr) (dshift_seq _ _))
                 (seq_sim_cons _ _ _ _ (seq_sim_comp _ _ _ _ Hd)) (vrel_line n v Rv)
                 (fun s => Hpa _ _ _ (vrel_at _ _ Rv) (Hv _)) E1).
      reflexivity.
    + rewrite (csubst_sim _ _ _ a Hd) in E; destruct (decide _ _);
        [exact (Hrb T sg tau rho rho' delta delta' v v' u Rr Hr Hd Rv Hv E) |].
      destruct (rbsys _ _) as [s1 |] eqn:E1 in E; [| discriminate E].
      rb_some E t2 E2; injection E as <-.
      assert (E1' : rbsys (fun e => readback n T (venv (face_mgu e) rho') (dcomp (face_mgu e) delta')
                                     (vshift (face_mgu e) v')) (faces (csubst delta' a)) = Some s1).
      { apply (rbsys_mono _ _ _ _) with (2 := E1); intros e x Ex.
        exact (Hrb T sg tau _ _ _ _ _ _ x (erel_venv _ _ _ _ Rr (seq_refl _))
                 (env_sub_venv g _ _ _ _ _ Rr Hr) (seq_sim_comp _ _ _ _ Hd)
                 (vrel_shift _ _ _ _ Rv (seq_refl _)) (fun s => Hv _) Ex). }
      rewrite E1', (Hrb B sg tau rho rho' delta delta' _ (vunglue_at n a rho' delta' (eval n f rho' delta') v')
                     t2 Rr Hr Hd (Run _ _ _ _ _ _ _ _ _ Rr (seq_refl _) (eval_reg _ _ _ _ Rr) Rv)
                     (Hun sg tau a _ _ _ _ _ _ _ _ Rr Hr Hd (eval_reg _ _ _ _ Rr)
                        (Hev f sg tau _ _ _ _ Rr Hr Hd) Rv Hv) E2).
      reflexivity.
    + pose proof (Hv dvar) as Hv0; pose proof (vrel_at v dvar Rv) as Rv0.
      destruct (v dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | q | c | q q' c t w |];
        [| | | | | | | discriminate E];
        destruct (v' dvar) as [e' | | | | | | q2 q2' c2 t2 w2 |]; cbn in Hv0; try contradiction;
        try exact E.
      * subst e'; exact E.
      * destruct Hv0 as (<- & <- & <- & Ht & Hw); destruct Rv0 as (_ & _ & _ & Rt & Rw).
        destruct (rsys _ _) as [s1 |] eqn:E1 in E; [| discriminate E].
        rb_some E t3 E3; injection E as <-.
        assert (E1' : rsys (faces c) (fun e => readback n TS1 rho' delta' (vshift (dup (face_mgu e)) t2))
                        = Some s1).
        { apply (rsys_le _ _ _ _) with (2 := E1); intros e x Ex.
          exact (Hrb TS1 sg tau rho rho' delta delta' _ _ x Rr Hr Hd (vrel_shift _ _ _ _ Rt (seq_refl _))
                   (fun s => Ht _) Ex). }
        rewrite E1', (Hrb TS1 sg tau rho rho' delta delta' w w2 t3 Rr Hr Hd Rw Hw E3); reflexivity.
  - intros A sg tau rho rho' delta delta' X Rr Hr Hd E;
      destruct A as [| A B | A B | A a0 a1 | a T f B |]; simpl in E |- *.
    + exact E.
    + pose proof (erel_renv S _ _ Rr) as RrS; pose proof (env_sub_renv g S _ _ _ _ Hr) as HrS.
      pose proof (vrel_reflect (ty_subst sg (ty_dsubst tau A)) _ _ delta delta (var 0) RrS (seq_refl _))
        as RX.
      pose proof (vsub_reflect g sg tau A _ _ _ _ (var 0) RrS HrS Hd) as HX.
      rb_some E t1 E1; rb_some E t2 E2; injection E as <-.
      rewrite (Hrt A sg tau rho rho' delta delta' t1 Rr Hr Hd E1),
        (Hrt B (up sg) tau _ (econs (vreflect A (renv S rho') delta' (var 0)) (renv S rho')) delta delta'
           t2 (erel_econs _ _ _ _ RX RrS) (env_sub_up _ _ _ _ _ _ _ HrS HX) Hd E2).
      reflexivity.
    + pose proof (erel_renv S _ _ Rr) as RrS; pose proof (env_sub_renv g S _ _ _ _ Hr) as HrS.
      pose proof (vrel_reflect (ty_subst sg (ty_dsubst tau A)) _ _ delta delta (var 0) RrS (seq_refl _))
        as RX.
      pose proof (vsub_reflect g sg tau A _ _ _ _ (var 0) RrS HrS Hd) as HX.
      rb_some E t1 E1; rb_some E t2 E2; injection E as <-.
      rewrite (Hrt A sg tau rho rho' delta delta' t1 Rr Hr Hd E1),
        (Hrt B (up sg) tau _ (econs (vreflect A (renv S rho') delta' (var 0)) (renv S rho')) delta delta'
           t2 (erel_econs _ _ _ _ RX RrS) (env_sub_up _ _ _ _ _ _ _ HrS HX) Hd E2).
      reflexivity.
    + pose proof (env_sub_dlift _ _ _ _ _ _ Hr (dshift_seq d0 delta)) as H0.
      pose proof (env_sub_dlift _ _ _ _ _ _ Hr (dshift_seq d1 delta)) as H1.
      rb_some E t1 E1; rb_some E t2 E2; rb_some E t3 E3; injection E as <-.
      rewrite (Hrt A (dlift sg) (dup tau) (venv dshift rho) (venv dshift rho') _
                 (dscons (dvar 0) (dcomp dshift delta')) t1 (erel_venv _ _ _ _ Rr (seq_refl _))
                 (env_sub_dlift _ _ _ _ _ _ (env_sub_venv g dshift _ _ _ _ Rr Hr) (dshift_seq _ _))
                 (seq_sim_cons _ _ _ _ (seq_sim_comp _ _ _ _ Hd)) E1).
      rewrite (Hrb A (dlift sg) (dup tau) rho rho' _ (dscons d0 delta') _ (eval n a0 rho' delta') t2
                 Rr H0 (seq_sim_cons _ _ _ _ Hd) (eval_reg _ _ _ _ Rr) (Hev a0 sg tau _ _ _ _ Rr Hr Hd) E2).
      rewrite (Hrb A (dlift sg) (dup tau) rho rho' _ (dscons d1 delta') _ (eval n a1 rho' delta') t3
                 Rr H1 (seq_sim_cons _ _ _ _ Hd) (eval_reg _ _ _ _ Rr) (Hev a1 sg tau _ _ _ _ Rr Hr Hd) E3).
      reflexivity.
    + rewrite (csubst_sim _ _ _ a Hd) in E; destruct (decide _ _);
        [exact (Hrt T sg tau rho rho' delta delta' X Rr Hr Hd E) |].
      destruct (rbsys_ty _ _) as [S1 |] eqn:E0 in E; [| discriminate E].
      destruct (rbsys _ _) as [s1 |] eqn:E1 in E; [| discriminate E].
      rb_some E t1 E2; injection E as <-.
      pose proof (fun e => erel_venv _ _ (face_mgu e) _ Rr (seq_refl _)) as Re.
      pose proof (fun e => env_sub_venv g (face_mgu e) _ _ _ _ Rr Hr) as He.
      pose proof (fun e => seq_sim_comp (face_mgu e) _ _ _ Hd) as Hs.
      assert (E0' : rbsys_ty (fun e => readback_ty n T (venv (face_mgu e) rho')
                                        (dcomp (face_mgu e) delta')) (faces (csubst delta' a))
                    = Some S1).
      { apply (rbsys_ty_mono _ _ _ _) with (2 := E0); intros e x Ex.
        exact (Hrt T sg tau _ _ _ _ x (Re e) (He e) (Hs e) Ex). }
      assert (E1' : rbsys (fun e => readback n (equiv T B) (venv (face_mgu e) rho')
                                     (dcomp (face_mgu e) delta')
                                     (eval n f (venv (face_mgu e) rho') (dcomp (face_mgu e) delta')))
                      (faces (csubst delta' a)) = Some s1).
      { apply (rbsys_mono _ _ _ _) with (2 := E1); intros e x Ex.
        rewrite <- ty_subst_equiv, <- ty_dsubst_equiv in Ex.
        exact (Hrb (equiv T B) sg tau _ _ _ _ _ _ x (Re e) (He e) (Hs e)
                 (eval_reg _ _ _ _ (Re e)) (Hev f sg tau _ _ _ _ (Re e) (He e) (Hs e)) Ex). }
      rewrite E0', E1', (Hrt B sg tau rho rho' delta delta' t1 Rr Hr Hd E2); reflexivity.
    + exact E.
Qed.

(** * Corollaries *)

(** The value of a substituted term is below its value under an
    environment above the substitution's values. *)
Corollary eval_subst_sub g n t sg rho delta rho' :
  n <= g -> erel rho rho -> env_sub g sg rho delta rho' ->
  vsub g (eval n (tm_subst sg t) rho delta) (eval n t rho' delta).
Proof.
  intros Hn Rr Hr; rewrite <- (tm_dsubst_id t) at 1.
  exact (proj1 (eval_sub g n Hn) t sg dvar _ _ _ _ Rr Hr (dcomp_id_r _)).
Qed.

Corollary readback_subst_sub g n A sg rho delta rho' v v' u :
  n <= g -> erel rho rho -> env_sub g sg rho delta rho' -> vrel v v -> vsub g v v' ->
  readback n (ty_subst sg A) rho delta v = Some u -> readback n A rho' delta v' = Some u.
Proof.
  intros Hn Rr Hr Rv Hv; rewrite <- (ty_dsubst_id A) at 1.
  exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (eval_sub g n Hn)))))))
           A sg dvar _ _ _ _ _ _ u Rr Hr (dcomp_id_r _) Rv Hv).
Qed.

Corollary readback_ty_subst_sub g n A sg rho delta rho' X :
  n <= g -> erel rho rho -> env_sub g sg rho delta rho' ->
  readback_ty n (ty_subst sg A) rho delta = Some X -> readback_ty n A rho' delta = Some X.
Proof.
  intros Hn Rr Hr; rewrite <- (ty_dsubst_id A) at 1.
  exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (eval_sub g n Hn)))))))
           A sg dvar _ _ _ _ X Rr Hr (dcomp_id_r _)).
Qed.

(** * Examples *)

(** [(λ x. y) true] with [true] substituted for [y] is below the same
    term with [y] valued [true]. *)
Example eval_app_true_sub g n :
  n <= g ->
  vsub g (eval n (tm_subst (scons ttrue var) (app (lam (var 1)) ttrue)) (fun _ => vbot) dvar)
    (eval n (app (lam (var 1)) ttrue) (econs vtrue (fun _ => vbot)) dvar).
Proof.
  intros Hn; apply eval_subst_sub; [exact Hn | intros k s s' _; reflexivity |].
  apply env_sub_true.
Qed.
