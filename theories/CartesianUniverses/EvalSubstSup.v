(** C4's evaluation under an environment below evaluation under a
    substitution of terms, at a larger fuel, in SubstOrderSup.v's order:
    the value of a term under an environment below the values of [sg]'s
    terms at the fuel [S g], at the fuel [n], is below the value of the
    term substituted by [sg] and of dimensions by [τ] at the fuel
    [n + S g], under the stage composed with [τ]; the operations on
    values preserve the order, and readback of a value below another, at
    a type substituted alike, gives the same normal form. With
    EvalSubstOrder.v, a substituted term and the term under the
    environment of the substitution's values compute cofinally alike.
    Part (n3d8h3c3) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's EvalSubstOrder.v, with the
    sides swapped and the substituted side at the larger fuel: a variable
    reads the environment at a fixed fuel, which the substituted side
    reaches, having [S g] left at the end of every path of evaluation
    from [n + S g].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.SubstOrderSup,
    CartesianUniverses.EvalSubstOrder, CartesianUniverses.Abstraction,
    CartesianUniverses.Induction, CartesianUniverses.ComGlueLaws,
    CartesianUniverses.ComLaws, CartesianUniverses.ComU,
    CartesianUniverses.SubstLaws, CartesianUniverses.SyntaxLaws,
    CartesianUniverses.Fuel, CartesianInterval.Faces,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool Lia.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianUniverses Require Export SubstOrderSup EvalSubstOrder.
From Loquat.CartesianUniverses Require Import Abstraction Induction ComGlueLaws ComLaws ComU SubstLaws
  SyntaxLaws Fuel.
Import ListNotations.

Lemma rsup_lift g a b : rsup g a b -> rsup g (rlift a) (rlift b).
Proof.
  intros H; destruct a, b; cbn in H |- *; try contradiction; try exact I; try exact H;
    try (subst; reflexivity).
  destruct H as (sg & tau & -> & H); exists sg, tau; split; [| exact H].
  rewrite ty_dsubst_lift, ty_subst_lift; reflexivity.
Qed.

Lemma vsup_code g sg tau A rho rho' delta delta' :
  erel rho rho -> env_sup g sg rho delta rho' -> seq (dcomp delta tau) delta' ->
  vsup g (vcode A rho' delta') (vcode (ty_subst sg (ty_dsubst tau A)) rho delta).
Proof.
  intros Rr Hr Hd sigma; cbn; exists sg, tau; split; [reflexivity | split];
    [apply seq_sim_comp, Hd | apply env_sup_venv; assumption].
Qed.

(** Case on the first readback in a hypothesis [E] that a match on it
    is [Some]: its [None] case contradicts [E]. *)
Local Ltac rb_some E t1 E1 :=
  match type of E with
  | context [readback ?n ?X ?r ?d ?w] =>
      destruct (readback n X r d w) as [t1 |] eqn:E1; [| cbn in E; discriminate E]
  | context [readback_ty ?n ?X ?r ?d] =>
      destruct (readback_ty n X r d) as [t1 |] eqn:E1; [| cbn in E; discriminate E]
  | context [readback_code ?n ?l ?X ?r ?d] =>
      destruct (readback_code n l X r d) as [t1 |] eqn:E1; [| cbn in E; discriminate E]
  end.

(** * The theorem *)

(** The order at two readings that reduce to one. *)
Local Ltac sup_refl := first [apply rsup_refl | reflexivity].

Theorem eval_sup g n :
  (forall t sg tau rho rho' delta delta', erel rho rho -> env_sup g sg rho delta rho' ->
     seq (dcomp delta tau) delta' ->
     vsup g (eval n t rho' delta') (eval (n + S g) (tm_subst sg (tm_dsubst tau t)) rho delta)) /\
  (forall ca ca' c sg tau rho rho' d d' r r' a T T' w w', rrel ca' ca' -> rsup g ca ca' -> erel rho rho ->
     env_sup g sg rho d rho' -> seq (dcomp d tau) d' -> vrel T' T' -> vsup g T T' -> vrel w' w' -> vsup g w w' ->
     rsup g (vcom_el n ca c rho' d' r r' a T w)
       (vcom_el (n + S g) ca' (tm_subst (dlift sg) (tm_dsubst (dup tau) c)) rho d r r' a T' w')) /\
  (forall sg tau a rho rho' delta delta' wf wf' w w', erel rho rho -> env_sup g sg rho delta rho' ->
     seq (dcomp delta tau) delta' -> vrel wf' wf' -> vsup g wf wf' -> vrel w' w' -> vsup g w w' ->
     vsup g (vunglue_at n a rho' delta' wf w) (vunglue_at (n + S g) (csubst tau a) rho delta wf' w')) /\
  (forall f f' a a', rrel f' f' -> rsup g f f' -> vrel a' a' -> vsup g a a' ->
     rsup g (vapp n f a) (vapp (n + S g) f' a')) /\
  (forall p p' r, rrel p' p' -> rsup g p p' -> rsup g (vpapp n p r) (vpapp (n + S g) p' r)) /\
  (forall C sg tau rho rho' delta delta' b b' w1 w1' w2 w2', erel rho rho ->
     env_sup g sg rho delta rho' -> seq (dcomp delta tau) delta' ->
     vrel b' b' -> vsup g b b' -> vrel w1' w1' -> vsup g w1 w1' -> vrel w2' w2' -> vsup g w2 w2' ->
     rsup g (vif n C rho' delta' b w1 w2)
       (vif (n + S g) (ty_subst (up sg) (ty_dsubst tau C)) rho delta b' w1' w2')) /\
  (forall C sg tau rho rho' delta delta' wb wb' wl wl' x x', erel rho rho ->
     env_sup g sg rho delta rho' -> seq (dcomp delta tau) delta' ->
     vrel wb' wb' -> vsup g wb wb' -> vrel wl' wl' -> vsup g wl wl' -> vrel x' x' -> vsup g x x' ->
     rsup g (vs1ind n C rho' delta' wb wl x)
       (vs1ind (n + S g) (ty_subst (up sg) (ty_dsubst tau C)) rho delta wb' wl' x')) /\
  (forall A sg tau rho rho' delta delta' e, erel rho rho -> env_sup g sg rho delta rho' ->
     seq (dcomp delta tau) delta' ->
     rsup g (reflect n A rho' delta' e) (reflect (n + S g) (ty_subst sg (ty_dsubst tau A)) rho delta e)) /\
  (forall a b, rrel b b -> rsup g a b -> rsup g (vfst n a) (vfst (n + S g) b)) /\
  (forall a b x y, rrel b b -> rsup g a b -> vrel y y -> vsup g x y ->
     rsup g (vsnd n a x) (vsnd (n + S g) b y)) /\
  (forall a b, rrel b b -> rsup g a b -> rsup g (vunglue n a) (vunglue (n + S g) b)) /\
  (forall A sg tau rho rho' delta delta' v v' u, erel rho rho -> env_sup g sg rho delta rho' ->
     seq (dcomp delta tau) delta' -> vrel v' v' -> vsup g v v' ->
     readback n A rho' delta' v = Some u ->
     readback (n + S g) (ty_subst sg (ty_dsubst tau A)) rho delta v' = Some u) /\
  (forall A sg tau rho rho' delta delta' X, erel rho rho -> env_sup g sg rho delta rho' ->
     seq (dcomp delta tau) delta' ->
     readback_ty n A rho' delta' = Some X ->
     readback_ty (n + S g) (ty_subst sg (ty_dsubst tau A)) rho delta = Some X) /\
  (forall l A sg tau rho rho' delta delta' X, erel rho rho -> env_sup g sg rho delta rho' ->
     seq (dcomp delta tau) delta' ->
     readback_code n l A rho' delta' = Some X ->
     readback_code (n + S g) l (ty_subst sg (ty_dsubst tau A)) rho delta = Some X).
Proof.
  induction n as [| n IH].
  { repeat split; intros; try discriminate; try intros ?; apply rsup_bot. }
  destruct IH as (Hev & Hce & Hun & Hap & Hpa & Hif & Hs1 & Hre & Hfs & Hsn & Hug & Hrb & Hrt & Hrc).
  destruct (eval_vrel (n + S g)) as (Rev & Rce & Run & Rap & Rpa & Rif & Rs1 & Rre & Rfs & Rsn & Rug & _ & _ & _).
  (* The variable [0] reflected at every stage, past a binder. *)
  assert (RVr : forall A rho delta, erel rho rho ->
    vrel (fun sigma => reflect (n + S g) A (venv sigma (renv S rho)) (dcomp sigma delta) (var 0))
         (fun sigma => reflect (n + S g) A (venv sigma (renv S rho)) (dcomp sigma delta) (var 0))).
  { intros A rho delta Rr s s' Hs; apply Rre;
      [apply erel_venv; [apply erel_renv, Rr | exact Hs] | apply dcomp_seq; [exact Hs | apply seq_refl]]. }
  assert (Hvr : forall A sg tau rho rho' delta delta', erel rho rho -> env_sup g sg rho delta rho' ->
    seq (dcomp delta tau) delta' ->
    vsup g (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))
           (fun sigma => reflect (n + S g) (ty_subst sg (ty_dsubst tau A)) (venv sigma (renv S rho))
                           (dcomp sigma delta) (var 0))).
  { intros A sg tau rho rho' delta delta' Rr Hr Hd s; apply Hre;
      [apply erel_venv; [apply erel_renv, Rr | apply seq_refl]
      | apply env_sup_venv; [apply erel_renv, Rr | apply env_sup_renv, Hr] | apply seq_sim_comp, Hd]. }
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split;
    [| split; [| split; [| split; [| split; [| split]]]]]]]]]]]].
  - intros t sg tau rho rho' delta delta' Rr Hr Hd.
    assert (HE : forall u, vsup g (eval n u rho' delta')
                             (eval (n + S g) (tm_subst sg (tm_dsubst tau u)) rho delta))
      by (intros u; apply Hev; assumption).
    assert (RE : forall u, vrel (eval (n + S g) u rho delta) (eval (n + S g) u rho delta))
      by (intros u; apply eval_reg, Rr).
    destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u | a t b
                  | a f h | | r | C b l x | l j | l | l | a b | a b | a a0 a1 | c t f b | a];
      intros sigma; simpl;
      pose proof (seq_sim_comp sigma _ _ _ Hd) as Hsd;
      pose proof (erel_venv _ _ _ _ Rr (seq_refl sigma)) as Rrs;
      pose proof (env_sup_venv g sigma _ _ _ _ Rr Hr) as Hrs.
    + assert (Hm : rle (eval (S g) (sg k) rho delta sigma) (eval (S (n + S g)) (sg k) rho delta sigma))
        by (refine (proj1 (fuel_mono (S g) _ _) _ _ _ _ _ (env_le_refl _) (seq_refl _) sigma); lia).
      exact (rsup_le_r _ _ _ _ (Hr k sigma) Hm).
    + reflexivity.
    + reflexivity.
    + apply Hif; try assumption; try (apply vrel_shift; [apply RE | apply seq_refl]);
        intros s; apply HE.
    + exists sg, tau; split; [reflexivity | split; [exact Hsd | exact Hrs]].
    + apply Hap; [apply vrel_at, RE | apply HE | apply vrel_shift; [apply RE | apply seq_refl] |].
      intros s; apply HE.
    + split; apply HE.
    + apply Hfs; [apply vrel_at, RE | apply HE].
    + apply Hsn; [apply vrel_at, RE | apply HE | |].
      * intros s s' Hs; apply Rfs, RE, dcomp_seq; [exact Hs | apply seq_refl].
      * intros s; apply Hfs; [apply vrel_at, RE | apply HE].
    + intros r; apply (Hev t (dlift sg) (dup tau) _ _ (dscons r (dcomp sigma delta))
                         (dscons r (dcomp sigma delta')) Rrs
                         (env_sup_dlift _ _ _ _ _ _ Hrs (dshift_seq _ _)) (seq_sim_cons _ _ _ _ Hsd)).
    + rewrite (dsubst_sim _ _ _ r Hd); apply Hpa; [apply vrel_at, RE | apply HE].
    + pose proof (erel_venv _ _ _ _ Rrs (seq_refl dshift)) as Rrt.
      pose proof (env_sup_dlift _ _ _ _ (dup (dcomp sigma delta)) _
                    (env_sup_venv g dshift _ _ _ _ Rrs Hrs) (dshift_seq _ _)) as Hrd.
      pose proof (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hsd)) as Hu.
      destruct A as [| A B | A B | A a0 a1 | c T f B | | l | c]; simpl.
      * rewrite (dsubst_sim _ _ _ r Hsd), (dsubst_sim _ _ _ r' Hsd), (csubst_sim _ _ _ a Hsd).
        destruct (dim_eqb _ _); [apply HE |].
        destruct (decide _ _); [apply (Hev t (dlift sg) (dup tau) _ _ _ _ Rrt Hrd Hu) |].
        apply rsup_stuck; [intros s; apply (Hev t (dlift sg) (dup tau) _ _ _ _ Rrt Hrd Hu) | apply HE].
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
      * rewrite <- tm_subst_com_u, <- tm_dsubst_com_u; apply HE.
      * rewrite (dsubst_sim _ _ _ r Hsd), (dsubst_sim _ _ _ r' Hsd), (csubst_sim _ _ _ a Hsd).
        destruct (dim_eqb _ _); [apply HE |].
        destruct (decide _ _); [apply (Hev t (dlift sg) (dup tau) _ _ _ _ Rrt Hrd Hu) |].
        apply Hce; try assumption.
        -- apply vrel_at, eval_reg, Rrt.
        -- apply (Hev c (dlift sg) (dup tau) _ _ _ _ Rrt Hrd Hu).
        -- apply eval_reg, Rrt.
        -- intros s; apply (Hev t (dlift sg) (dup tau) _ _ _ _ Rrt Hrd Hu).
        -- apply vrel_shift; [apply RE | apply seq_refl].
        -- intros s; apply HE.
    + reflexivity.
    + rewrite (csubst_sim _ _ _ a Hsd); destruct (decide _ _); apply HE.
    + rewrite (csubst_sim _ _ _ a Hsd); destruct (decide _ _); [| simpl]; apply HE.
    + exact (Hun sg tau a _ _ _ _ _ _ _ _ Rr Hr Hd (RE _) (HE f) (RE _) (HE h) sigma).
    + reflexivity.
    + rewrite (dsubst_sim _ _ _ r Hd); apply rsup_refl.
    + apply Hs1; try assumption; try (apply vrel_shift; [apply RE | apply seq_refl]);
        intros s; [apply (HE b) | apply (HE (plam l)) | apply (HE x)].
    + exact (vsup_code g sg tau (TU j) _ _ _ _ Rr Hr Hd sigma).
    + exact (vsup_code g sg tau TBool _ _ _ _ Rr Hr Hd sigma).
    + exact (vsup_code g sg tau TS1 _ _ _ _ Rr Hr Hd sigma).
    + exact (vsup_code g sg tau (TPi (TEl a) (TEl b)) _ _ _ _ Rr Hr Hd sigma).
    + exact (vsup_code g sg tau (TSigma (TEl a) (TEl b)) _ _ _ _ Rr Hr Hd sigma).
    + exact (vsup_code g sg tau (TPath (TEl a) a0 a1) _ _ _ _ Rr Hr Hd sigma).
    + rewrite (csubst_sim _ _ _ c Hsd); destruct (decide _ _);
        [apply HE | exact (vsup_code g sg tau (TGlue c (TEl t) f (TEl b)) _ _ _ _ Rr Hr Hd sigma)].
    + apply rsup_lift, HE.
  - intros ca ca' c sg tau rho rho' d d' r r' a T T' w w' Rca Hca Rr Hr Hd RT HT Rw Hw;
      destruct ca as [e | A' rho1 delta1 e | t rho1 delta1 | a1 a2 | q | b | q q' c1 t1 u1 | A' rho1 delta1 |];
      [| | | | | | | | apply rsup_bot]; simpl.
    + destruct ca'; cbn in Hca; try contradiction; subst; simpl.
      pose proof (erel_venv _ _ _ _ Rr (seq_refl dshift)) as Rrt.
      pose proof (env_sup_dlift _ _ _ _ (dup d) _ (env_sup_venv g dshift _ _ _ _ Rr Hr) (dshift_seq _ _)) as Hrd.
      pose proof (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hd)) as Hu.
      destruct (rsys _ _) as [Ts |] eqn:E1; [| apply rsup_bot].
      destruct (readback n (TEl c) rho' (dscons r d') w) as [b0 |] eqn:E2; [| apply rsup_bot].
      assert (E1' : rsys (faces a) (fun e' => readback (n + S g) (TEl (tm_subst (dlift sg) (tm_dsubst (dup tau) c)))
                         (venv (dup (face_mgu e')) (venv dshift rho))
                         (dcomp (dup (face_mgu e')) (dup d)) (vshift (dup (face_mgu e')) T')) = Some Ts).
      { apply (rsys_le _ _ _ _) with (2 := E1); intros e' x Ex.
        exact (Hrb (TEl c) (dlift sg) (dup tau) _ _ _ _ _ _ x
                 (erel_venv _ _ _ _ Rrt (seq_refl _)) (env_sup_venv g _ _ _ _ _ Rrt Hrd)
                 (seq_sim_comp _ _ _ _ Hu) (vrel_shift _ _ _ _ RT (seq_refl _)) (fun s => HT _) Ex). }
      rewrite E1'.
      pose proof (Hrb (TEl c) (dlift sg) (dup tau) rho rho' (dscons r d) (dscons r d') w w' b0 Rr
                    (env_sup_dlift _ _ _ _ _ _ Hr (dshift_seq _ _)) (seq_sim_cons r _ _ _ Hd) Rw Hw E2) as E2'.
      cbn [ty_dsubst ty_subst] in E2'; rewrite E2'.
      exact (Hre (TEl c) (dlift sg) (dup tau) rho rho' (dscons r' d) (dscons r' d') _ Rr
               (env_sup_dlift _ _ _ _ _ _ Hr (dshift_seq _ _)) (seq_sim_cons r' _ _ _ Hd)).
    + destruct ca'; cbn in Hca; try contradiction; sup_refl.
    + destruct ca'; cbn in Hca; try contradiction; sup_refl.
    + destruct ca'; cbn in Hca; try contradiction; sup_refl.
    + destruct ca'; cbn in Hca; try contradiction; sup_refl.
    + destruct ca'; cbn in Hca; try contradiction; sup_refl.
    + destruct ca'; cbn in Hca; try contradiction; sup_refl.
    + destruct (rsup_code_inv _ _ _ _ _ Hca) as (A2 & rho2 & delta2 & sg1 & tau1 & -> & -> & Hr1 & Hd1).
      destruct Rca as (_ & _ & Rr1); simpl.
      rewrite ty_dsubst_subst, ty_dsubst_comp,
        (ty_dsubst_ext A' (fun k => dsubst delta2 (tau1 k)) delta1 Hd1), ty_abs_subst.
      set (sg2 := fun k => tm_dsubst delta2 (sg1 k)).
      pose proof (ty_parts_subst nil sg2 (ty_dsubst delta1 A')) as EP; cbn [upcs] in EP; rewrite EP.
      pose proof (env_sup_dsubst g delta2 sg1 rho2 dvar rho1
                    (env_sup_seq _ _ _ _ _ _ Hr1 (seq_sym _ _ (dcomp_id_l delta2)))) as H0.
      pose proof (Hev (com (ty_abs nil 2 (ty_dsubst delta1 A')) r r' a (papp (var 1) (dvar 0)) (var 0))
                    var dvar
                    (econs w' (econs (vtube T') (fun j => vtube (eval (n + S g) (nth j
                       (map (tm_subst sg2) (ty_parts nil (ty_dsubst delta1 A'))) abort) rho2 dvar))))
                    (econs w (econs (vtube T) (fun j => vtube (eval n (nth j
                       (ty_parts nil (ty_dsubst delta1 A')) abort) rho1 dvar)))) dvar dvar) as H.
      rewrite tm_dsubst_id, tm_subst_id in H.
      refine (H _ _ (fun i => eq_refl) dvar).
      * apply erel_econs; [exact Rw | apply erel_econs; [apply vrel_tube, RT |]].
        intros k; apply vrel_tube, eval_reg; exact Rr1.
      * apply env_sup_vars.
        intros [| [| k]]; cbn [econs]; [exact Hw | apply vsup_tube, HT | apply vsup_tube].
        rewrite (map_nth (tm_subst sg2) _ abort k).
        pose proof (Hev (nth k (ty_parts nil (ty_dsubst delta1 A')) abort) sg2 dvar rho2 rho1 dvar dvar Rr1 H0
                      (fun i => eq_refl)) as H'.
        rewrite tm_dsubst_id in H'; exact H'.
  - intros sg tau a rho rho' delta delta' wf wf' w w' Rr Hr Hd Rwf Hwf Rw Hw sigma; simpl.
    rewrite (csubst_sim _ _ _ a (seq_sim_comp sigma _ _ _ Hd)).
    destruct (decide _ _); [| apply Hug; [apply vrel_at, Rw | apply Hw]].
    apply Hap; [apply Rfs, vrel_at, Rwf | apply Hfs; [apply vrel_at, Rwf | apply Hwf]
               | apply vrel_shift; [exact Rw | apply seq_refl] | intros s; apply Hw].
  - intros f f' a a' Rf Hf Ra Ha;
      destruct f as [t | A rho delta e | t rho delta | a1 a2 | q | c | q q' c t u | A rho delta |];
      [| | | | | | | | apply rsup_bot].
    + destruct f'; cbn in Hf; try contradiction; subst; sup_refl.
    + destruct (rsup_ne_inv _ _ _ _ _ _ Hf) as (A2 & rho' & delta' & sg & tau & -> & -> & Hr & Hd).
      destruct Rf as (_ & _ & _ & Rr).
      destruct A as [| A B | A B | A a0 a1 | c T f B | | l | c]; simpl; try reflexivity.
      destruct (readback n A rho delta a) as [u |] eqn:E; [| apply rsup_bot].
      rewrite (Hrb A sg tau rho' rho delta' delta a a' u Rr Hr Hd Ra Ha E).
      apply Hre; [apply erel_econs; assumption | apply env_sup_up; assumption | exact Hd].
    + destruct f' as [| | t' rho' delta' | | | | | |]; cbn in Hf; try contradiction.
      destruct Hf as (sg & tau & -> & Hd & Hr); destruct Rf as (_ & _ & Rr).
      exact (Hev t (up sg) tau (econs a' rho') (econs a rho) delta' delta
               (erel_econs _ _ _ _ Ra Rr) (env_sup_up _ _ _ _ _ _ _ Hr Ha) Hd dvar).
    + destruct f'; cbn in Hf; try contradiction; sup_refl.
    + destruct f'; cbn in Hf; try contradiction; sup_refl.
    + destruct f'; cbn in Hf; try contradiction; sup_refl.
    + destruct f'; cbn in Hf; try contradiction; sup_refl.
    + destruct f'; cbn in Hf; try contradiction; sup_refl.
  - intros p p' r Rp Hp;
      destruct p as [t | A rho delta e | t rho delta | a1 a2 | q | c | q q' c t u | A rho delta |];
      [| | | | | | | | apply rsup_bot].
    + destruct p'; cbn in Hp; try contradiction; subst; sup_refl.
    + destruct (rsup_ne_inv _ _ _ _ _ _ Hp) as (A2 & rho' & delta' & sg & tau & -> & -> & Hr & Hd).
      destruct Rp as (_ & _ & _ & Rr).
      destruct A as [| A B | A B | A a0 a1 | c T f B | | l | c]; simpl; try reflexivity.
      destruct r as [| | j]; [apply (Hev a0 sg tau _ _ _ _ Rr Hr Hd) | apply (Hev a1 sg tau _ _ _ _ Rr Hr Hd) |].
      apply Hre; [exact Rr | apply (env_sup_dlift _ _ _ _ _ _ Hr (dshift_seq _ _)) | apply seq_sim_cons, Hd].
    + destruct p'; cbn in Hp; try contradiction; sup_refl.
    + destruct p'; cbn in Hp; try contradiction; sup_refl.
    + destruct p'; cbn in Hp; try contradiction; apply Hp.
    + destruct p'; cbn in Hp; try contradiction; sup_refl.
    + destruct p'; cbn in Hp; try contradiction; sup_refl.
    + destruct p'; cbn in Hp; try contradiction; sup_refl.
  - intros C sg tau rho rho' delta delta' b b' w1 w1' w2 w2' Rr Hr Hd Rb Hb Rw1 Hw1 Rw2 Hw2; simpl.
    set (CL := ty_subst (up sg) (ty_dsubst tau C)).
    assert (Hneu : forall e, rsup g
      (match readback_ty n C (econs vvar0 (renv S rho')) delta',
             readback n C (econs vtrue rho') delta' w1,
             readback n C (econs vfalse rho') delta' w2 with
       | Some C', Some v1, Some v2 => reflect n C (econs b rho') delta' (tif C' e v1 v2)
       | _, _, _ => RBot end)
      (match readback_ty (n + S g) CL (econs vvar0 (renv S rho)) delta,
             readback (n + S g) CL (econs vtrue rho) delta w1',
             readback (n + S g) CL (econs vfalse rho) delta w2' with
       | Some C', Some v1, Some v2 => reflect (n + S g) CL (econs b' rho) delta (tif C' e v1 v2)
       | _, _, _ => RBot end)).
    { intros e; unfold CL.
      destruct (readback_ty n C (econs vvar0 (renv S rho')) delta') as [C1 |] eqn:E0; [| apply rsup_bot].
      destruct (readback n C (econs vtrue rho') delta' w1) as [u1 |] eqn:E1; [| apply rsup_bot].
      destruct (readback n C (econs vfalse rho') delta' w2) as [u2 |] eqn:E2; [| apply rsup_bot].
      rewrite (Hrt C (up sg) tau (econs vvar0 (renv S rho)) (econs vvar0 (renv S rho')) delta delta' C1
                 (erel_econs _ _ _ _ (vrel_nf (var 0)) (erel_renv S _ _ Rr))
                 (env_sup_up _ _ _ _ _ _ _ (env_sup_renv _ S _ _ _ _ Hr) (vsup_refl _ _)) Hd E0).
      rewrite (Hrb C (up sg) tau (econs vtrue rho) (econs vtrue rho') delta delta' w1 w1' u1
                 (erel_econs _ _ _ _ (vrel_nf ttrue) Rr)
                 (env_sup_up _ _ _ _ _ _ _ Hr (vsup_refl _ _)) Hd Rw1 Hw1 E1).
      rewrite (Hrb C (up sg) tau (econs vfalse rho) (econs vfalse rho') delta delta' w2 w2' u2
                 (erel_econs _ _ _ _ (vrel_nf tfalse) Rr)
                 (env_sup_up _ _ _ _ _ _ _ Hr (vsup_refl _ _)) Hd Rw2 Hw2 E2).
      apply Hre; [apply erel_econs; assumption | apply env_sup_up; assumption | exact Hd]. }
    pose proof (Hb dvar) as Hb0.
    destruct (b dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | q | c | q q' c t u | A1 rho1 delta1 |];
      [| | | | | | | | apply rsup_bot];
      destruct (b' dvar) as [e' | | | | | | | |]; cbn in Hb0; try contradiction; try reflexivity.
    subst e'; destruct e; try solve [apply Hw1 | apply Hw2]; exact (Hneu _).
  - intros C sg tau rho rho' delta delta' wb wb' wl wl' x x' Rr Hr Hd Rwb Hwb Rwl Hwl Rx Hx; simpl.
    set (CL := ty_subst (up sg) (ty_dsubst tau C)).
    assert (Hneu : forall e, rsup g
      (match readback_ty n C (econs vvar0 (renv S rho')) delta',
             readback n C (econs vbase rho') delta' wb,
             readback n C (econs vloop0 (venv dshift rho')) (dcomp dshift delta')
               (fun sigma => vpapp n (wl (dcomp sigma dshift)) (sigma 0)) with
       | Some C', Some b', Some l' => reflect n C (econs x rho') delta' (s1ind C' b' l' e)
       | _, _, _ => RBot end)
      (match readback_ty (n + S g) CL (econs vvar0 (renv S rho)) delta,
             readback (n + S g) CL (econs vbase rho) delta wb',
             readback (n + S g) CL (econs vloop0 (venv dshift rho)) (dcomp dshift delta)
               (fun sigma => vpapp (n + S g) (wl' (dcomp sigma dshift)) (sigma 0)) with
       | Some C', Some b', Some l' => reflect (n + S g) CL (econs x' rho) delta (s1ind C' b' l' e)
       | _, _, _ => RBot end)).
    { intros e; unfold CL.
      destruct (readback_ty n C (econs vvar0 (renv S rho')) delta') as [C1 |] eqn:E0; [| apply rsup_bot].
      destruct (readback n C (econs vbase rho') delta' wb) as [u1 |] eqn:E1; [| apply rsup_bot].
      destruct (readback n C (econs vloop0 (venv dshift rho')) (dcomp dshift delta')
                  (fun sigma => vpapp n (wl (dcomp sigma dshift)) (sigma 0))) as [u2 |] eqn:E2;
        [| apply rsup_bot].
      rewrite (Hrt C (up sg) tau (econs vvar0 (renv S rho)) (econs vvar0 (renv S rho')) delta delta' C1
                 (erel_econs _ _ _ _ (vrel_nf (var 0)) (erel_renv S _ _ Rr))
                 (env_sup_up _ _ _ _ _ _ _ (env_sup_renv _ S _ _ _ _ Hr) (vsup_refl _ _)) Hd E0).
      rewrite (Hrb C (up sg) tau (econs vbase rho) (econs vbase rho') delta delta' wb wb' u1
                 (erel_econs _ _ _ _ (vrel_nf tbase) Rr)
                 (env_sup_up _ _ _ _ _ _ _ Hr (vsup_refl _ _)) Hd Rwb Hwb E1).
      rewrite (Hrb C (up sg) tau (econs vloop0 (venv dshift rho)) (econs vloop0 (venv dshift rho'))
                 (dcomp dshift delta) (dcomp dshift delta') _
                 (fun sigma => vpapp (n + S g) (wl' (dcomp sigma dshift)) (sigma 0)) u2
                 (erel_econs _ _ _ _ vrel_loop0 (erel_venv _ _ _ _ Rr (seq_refl _)))
                 (env_sup_up _ _ _ _ _ _ _ (env_sup_venv g dshift _ _ _ _ Rr Hr) (vsup_refl _ _))
                 (seq_sim_comp _ _ _ _ Hd) (vrel_line (n + S g) wl' Rwl)
                 (fun s => Hpa _ _ _ (vrel_at _ _ Rwl) (Hwl _)) E2).
      apply Hre; [apply erel_econs; assumption | apply env_sup_up; assumption | exact Hd]. }
    pose proof (Hx dvar) as Hx0; pose proof (vrel_at x' dvar Rx) as Rx0.
    destruct (x dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | q | c | q q' c t u | A1 rho1 delta1 |];
      [| | | | | | | | apply rsup_bot];
      destruct (x' dvar) as [e' | | | | | | q2 q2' c2 t2 u2 | |]; cbn in Hx0; try contradiction;
      try reflexivity.
    + subst e'; destruct e; try exact (Hneu _); [apply Hwb |].
      destruct d; try exact (Hneu _); apply Hpa; [apply vrel_at, Rwl | apply Hwl].
    + destruct Hx0 as (<- & <- & <- & Ht & Hu); destruct Rx0 as (_ & _ & _ & Rt & Ru).
      unfold CL; rewrite (ty_dsubst_subst_up delta sg tau delta' C Hd), s1ind_comt_subst.
      pose proof (env_sup_dsubst g delta sg rho dvar rho'
                    (env_sup_seq _ _ _ _ _ _ Hr (seq_sym _ _ (dcomp_id_l delta)))) as H0.
      pose proof (Hev (s1ind_com (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst delta' C)) (var 2)
                         (papp (var 3) (dvar 0)) q q' c (papp (var 1) (dvar 0)) (var 0))
                    (up (up (up (up (fun k => tm_dsubst delta (sg k)))))) dvar
                    (econs u2 (econs (vtube t2) (econs wb' (econs wl' rho))))
                    (econs u (econs (vtube t) (econs wb (econs wl rho')))) dvar dvar
                    (erel_econs _ _ _ _ Ru (erel_econs _ _ _ _ (vrel_tube _ _ Rt)
                       (erel_econs _ _ _ _ Rwb (erel_econs _ _ _ _ Rwl Rr))))
                    (env_sup_up _ _ _ _ _ _ _ (env_sup_up _ _ _ _ _ _ _
                       (env_sup_up _ _ _ _ _ _ _ (env_sup_up _ _ _ _ _ _ _ H0 Hwl) Hwb)
                       (vsup_tube _ _ _ Ht)) Hu)
                    (fun i => eq_refl)) as H.
      rewrite tm_dsubst_id in H; exact (H dvar).
  - intros A sg tau rho rho' delta delta' e Rr Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c]; simpl; try reflexivity;
      try (split; [reflexivity |]; exists sg, tau; split; [reflexivity | split; [exact Hd | exact Hr]]).
    + rewrite (csubst_sim _ _ _ a Hd); destruct (decide _ _); [apply Hre; assumption |].
      split; [reflexivity |]; exists sg, tau; split; [reflexivity | split; [exact Hd | exact Hr]].
    + pose proof (Hev c sg tau rho rho' delta delta' Rr Hr Hd dvar) as Hc.
      pose proof (vrel_at _ dvar (eval_reg (n + S g) (tm_subst sg (tm_dsubst tau c)) rho delta Rr)) as Rc.
      destruct (eval n c rho' delta' dvar); [| | | | | | | | apply rsup_bot];
        destruct (eval (n + S g) (tm_subst sg (tm_dsubst tau c)) rho delta dvar); cbn in Hc;
        try contradiction; try sup_refl.
      destruct Hc as (sg1 & tau1 & -> & Hd1 & Hr1); destruct Rc as (_ & _ & Rr1); apply Hre; assumption.
  - intros a b Ra H;
      destruct a as [t | A rho delta e | t rho delta | a1 a2 | f | c | r r' c t u | A rho delta |];
      [| | | | | | | | apply rsup_bot].
    + destruct b; cbn in H; try contradiction; subst; sup_refl.
    + destruct (rsup_ne_inv _ _ _ _ _ _ H) as (A2 & rho' & delta' & sg & tau & -> & -> & Hr & Hd).
      destruct Ra as (_ & _ & _ & Rr).
      destruct A; simpl; try reflexivity; apply Hre; assumption.
    + destruct b; cbn in H; try contradiction; sup_refl.
    + destruct b; cbn in H; try contradiction; apply H.
    + destruct b; cbn in H; try contradiction; sup_refl.
    + destruct b; cbn in H; try contradiction; sup_refl.
    + destruct b; cbn in H; try contradiction; sup_refl.
    + destruct b; cbn in H; try contradiction; sup_refl.
  - intros a b x y Ra H Rx Hx;
      destruct a as [t | A rho delta e | t rho delta | a1 a2 | f | c | r r' c t u | A rho delta |];
      [| | | | | | | | apply rsup_bot].
    + destruct b; cbn in H; try contradiction; subst; sup_refl.
    + destruct (rsup_ne_inv _ _ _ _ _ _ H) as (A2 & rho' & delta' & sg & tau & -> & -> & Hr & Hd).
      destruct Ra as (_ & _ & _ & Rr).
      destruct A; simpl; try reflexivity.
      apply Hre; [apply erel_econs; assumption | apply env_sup_up; assumption | exact Hd].
    + destruct b; cbn in H; try contradiction; sup_refl.
    + destruct b; cbn in H; try contradiction; apply H.
    + destruct b; cbn in H; try contradiction; sup_refl.
    + destruct b; cbn in H; try contradiction; sup_refl.
    + destruct b; cbn in H; try contradiction; sup_refl.
    + destruct b; cbn in H; try contradiction; sup_refl.
  - intros a b Ra H;
      destruct a as [t | A rho delta e | t rho delta | a1 a2 | f | c | r r' c t u | A rho delta |];
      [| | | | | | | | apply rsup_bot].
    + destruct b; cbn in H; try contradiction; subst; sup_refl.
    + destruct (rsup_ne_inv _ _ _ _ _ _ H) as (A2 & rho' & delta' & sg & tau & -> & -> & Hr & Hd).
      destruct Ra as (_ & _ & _ & Rr).
      destruct A; simpl; try reflexivity.
      rewrite (csubst_sim _ _ _ c Hd); apply Hre; assumption.
    + destruct b; cbn in H; try contradiction; sup_refl.
    + destruct b; cbn in H; try contradiction; sup_refl.
    + destruct b; cbn in H; try contradiction; sup_refl.
    + destruct b; cbn in H; try contradiction; apply H.
    + destruct b; cbn in H; try contradiction; sup_refl.
    + destruct b; cbn in H; try contradiction; sup_refl.
  - intros A sg tau rho rho' delta delta' v v' u Rr Hr Hd Rv Hv E;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c]; simpl in E |- *.
    + exact (rnfo_sup _ _ _ _ (Hv dvar) E).
    + pose proof (erel_renv S _ _ Rr) as RrS; pose proof (env_sup_renv g S _ _ _ _ Hr) as HrS.
      pose proof (RVr (ty_subst sg (ty_dsubst tau A)) rho delta Rr) as RX.
      pose proof (Hvr A sg tau rho rho' delta delta' Rr Hr Hd) as HX.
      set (x := fun sigma => reflect (n + S g) (ty_subst sg (ty_dsubst tau A)) (venv sigma (renv S rho))
                               (dcomp sigma delta) (var 0)) in *.
      assert (RV : vrel (fun s => vapp (n + S g) (rd_ren S (v' s)) (vshift s x))
                     (fun s => vapp (n + S g) (rd_ren S (v' s)) (vshift s x)))
        by (intros s s' Hs; apply Rap; [apply rrel_ren, Rv, Hs | apply vrel_shift; [exact RX | exact Hs]]).
      assert (HV : vsup g (fun s => vapp n (rd_ren S (v s))
                                 (vshift s (fun sigma => reflect n A (venv sigma (renv S rho'))
                                                           (dcomp sigma delta') (var 0))))
                     (fun s => vapp (n + S g) (rd_ren S (v' s)) (vshift s x)))
        by (intros s; apply Hap; [apply rrel_ren, vrel_at, Rv | apply rsup_ren, Hv
                                 | apply vrel_shift; [exact RX | apply seq_refl] | intros s'; apply HX]).
      rb_some E t1 E1; injection E as <-.
      rewrite (Hrb B (up sg) tau _ (econs (fun sigma => reflect n A (venv sigma (renv S rho'))
                                                         (dcomp sigma delta') (var 0)) (renv S rho'))
                 delta delta' _ _ t1 (erel_econs _ _ _ _ RX RrS) (env_sup_up _ _ _ _ _ _ _ HrS HX) Hd
                 RV HV E1).
      reflexivity.
    + assert (RA : vrel (fun s => vfst (n + S g) (v' s)) (fun s => vfst (n + S g) (v' s)))
        by (intros s s' Hs; apply Rfs, Rv, Hs).
      assert (HA : vsup g (fun s => vfst n (v s)) (fun s => vfst (n + S g) (v' s)))
        by (intros s; apply Hfs; [apply vrel_at, Rv | apply Hv]).
      assert (RB : vrel (fun s => vsnd (n + S g) (v' s) (vshift s (fun s => vfst (n + S g) (v' s))))
                     (fun s => vsnd (n + S g) (v' s) (vshift s (fun s => vfst (n + S g) (v' s)))))
        by (intros s s' Hs; apply Rsn; [apply Rv, Hs | apply vrel_shift; [exact RA | exact Hs]]).
      assert (HB : vsup g (fun s => vsnd n (v s) (vshift s (fun s => vfst n (v s))))
                     (fun s => vsnd (n + S g) (v' s) (vshift s (fun s => vfst (n + S g) (v' s)))))
        by (intros s; apply Hsn; [apply vrel_at, Rv | apply Hv | apply vrel_shift; [exact RA | apply seq_refl]
                                 | intros s'; apply HA]).
      rb_some E t1 E1; rb_some E t2 E2; injection E as <-.
      rewrite (Hrb A sg tau rho rho' delta delta' _ _ t1 Rr Hr Hd RA HA E1).
      rewrite (Hrb B (up sg) tau _ (econs (fun s => vfst n (v s)) rho') delta delta' _ _ t2
                 (erel_econs _ _ _ _ RA Rr) (env_sup_up _ _ _ _ _ _ _ Hr HA) Hd RB HB E2).
      reflexivity.
    + rb_some E t1 E1; injection E as <-.
      rewrite (Hrb A (dlift sg) (dup tau) (venv dshift rho) (venv dshift rho')
                 (dscons (dvar 0) (dcomp dshift delta)) (dscons (dvar 0) (dcomp dshift delta'))
                 (fun s => vpapp n (v (dcomp s dshift)) (s 0)) _ t1
                 (erel_venv _ _ _ _ Rr (seq_refl _))
                 (env_sup_dlift _ _ _ _ _ _ (env_sup_venv g dshift _ _ _ _ Rr Hr) (dshift_seq _ _))
                 (seq_sim_cons _ _ _ _ (seq_sim_comp _ _ _ _ Hd)) (vrel_line (n + S g) v' Rv)
                 (fun s => Hpa _ _ _ (vrel_at _ _ Rv) (Hv _)) E1).
      reflexivity.
    + rewrite (csubst_sim _ _ _ a Hd); destruct (decide _ _);
        [exact (Hrb T sg tau rho rho' delta delta' v v' u Rr Hr Hd Rv Hv E) |].
      destruct (rbsys _ _) as [s1 |] eqn:E1 in E; [| discriminate E].
      rb_some E t2 E2; injection E as <-.
      assert (E1' : rbsys (fun e => readback (n + S g) (ty_subst sg (ty_dsubst tau T)) (venv (face_mgu e) rho)
                                     (dcomp (face_mgu e) delta)
                                     (vshift (face_mgu e) v')) (faces (csubst delta' a)) = Some s1).
      { apply (rbsys_mono _ _ _ _) with (2 := E1); intros e x Ex.
        exact (Hrb T sg tau _ _ _ _ _ _ x (erel_venv _ _ _ _ Rr (seq_refl _))
                 (env_sup_venv g _ _ _ _ _ Rr Hr) (seq_sim_comp _ _ _ _ Hd)
                 (vrel_shift _ _ _ _ Rv (seq_refl _)) (fun s => Hv _) Ex). }
      rewrite E1', (Hrb B sg tau rho rho' delta delta'
                     (vunglue_at n a rho' delta' (eval n f rho' delta') v) _
                     t2 Rr Hr Hd (Run _ _ _ _ _ _ _ _ _ Rr (seq_refl _) (eval_reg _ _ _ _ Rr) Rv)
                     (Hun sg tau a _ _ _ _ _ _ _ _ Rr Hr Hd (eval_reg _ _ _ _ Rr)
                        (Hev f sg tau _ _ _ _ Rr Hr Hd) Rv Hv) E2).
      reflexivity.
    + pose proof (Hv dvar) as Hv0; pose proof (vrel_at v' dvar Rv) as Rv0.
      destruct (v dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | q | c | q q' c t w | A1 rho1 delta1 |];
        [| | | | | | | | discriminate E];
        destruct (v' dvar) as [e' | | | | | | q2 q2' c2 t2 w2 | |]; cbn in Hv0; try contradiction;
        try exact E.
      * subst e'; exact E.
      * destruct Hv0 as (<- & <- & <- & Ht & Hw); destruct Rv0 as (_ & _ & _ & Rt & Rw).
        destruct (rsys _ _) as [s1 |] eqn:E1 in E; [| discriminate E].
        rb_some E t3 E3; injection E as <-.
        assert (E1' : rsys (faces c) (fun e => readback (n + S g) TS1 rho delta (vshift (dup (face_mgu e)) t2))
                        = Some s1).
        { apply (rsys_le _ _ _ _) with (2 := E1); intros e x Ex.
          exact (Hrb TS1 sg tau rho rho' delta delta' _ _ x Rr Hr Hd (vrel_shift _ _ _ _ Rt (seq_refl _))
                   (fun s => Ht _) Ex). }
        assert (E3' : readback (n + S g) TS1 rho delta w2 = Some t3)
          by exact (Hrb TS1 sg tau rho rho' delta delta' w w2 t3 Rr Hr Hd Rw Hw E3).
        rewrite E1', E3'; reflexivity.
    + pose proof (Hv dvar) as Hv0; pose proof (vrel_at v' dvar Rv) as Rv0.
      destruct (v dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | q | c | q q' c t w | A1 rho1 delta1 |];
        [| | | | | | | | discriminate E];
        destruct (v' dvar); cbn in Hv0; try contradiction; try exact E.
      * subst; exact E.
      * destruct Hv0 as (sg1 & tau1 & -> & Hd1 & Hr1); destruct Rv0 as (_ & _ & Rr1).
        exact (Hrc l _ sg1 tau1 _ _ _ _ _ Rr1 Hr1 Hd1 E).
    + pose proof (Hev c sg tau rho rho' delta delta' Rr Hr Hd dvar) as Hc.
      pose proof (vrel_at _ dvar (eval_reg (n + S g) (tm_subst sg (tm_dsubst tau c)) rho delta Rr)) as Rc.
      destruct (eval n c rho' delta' dvar); [| | | | | | | | discriminate E];
        destruct (eval (n + S g) (tm_subst sg (tm_dsubst tau c)) rho delta dvar); cbn in Hc;
        try contradiction; try exact E.
      * exact (rnfo_sup _ _ _ _ (Hv dvar) E).
      * destruct Hc as (sg1 & tau1 & -> & Hd1 & Hr1); destruct Rc as (_ & _ & Rr1).
        exact (Hrb _ sg1 tau1 _ _ _ _ _ _ _ Rr1 Hr1 Hd1 Rv Hv E).
  - intros A sg tau rho rho' delta delta' X Rr Hr Hd E;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c]; simpl in E |- *.
    + exact E.
    + pose proof (erel_renv S _ _ Rr) as RrS; pose proof (env_sup_renv g S _ _ _ _ Hr) as HrS.
      pose proof (RVr (ty_subst sg (ty_dsubst tau A)) rho delta Rr) as RX.
      pose proof (Hvr A sg tau rho rho' delta delta' Rr Hr Hd) as HX.
      rb_some E t1 E1; rb_some E t2 E2; injection E as <-.
      rewrite (Hrt A sg tau rho rho' delta delta' t1 Rr Hr Hd E1),
        (Hrt B (up sg) tau _ (econs (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))
                                (renv S rho')) delta delta'
           t2 (erel_econs _ _ _ _ RX RrS) (env_sup_up _ _ _ _ _ _ _ HrS HX) Hd E2).
      reflexivity.
    + pose proof (erel_renv S _ _ Rr) as RrS; pose proof (env_sup_renv g S _ _ _ _ Hr) as HrS.
      pose proof (RVr (ty_subst sg (ty_dsubst tau A)) rho delta Rr) as RX.
      pose proof (Hvr A sg tau rho rho' delta delta' Rr Hr Hd) as HX.
      rb_some E t1 E1; rb_some E t2 E2; injection E as <-.
      rewrite (Hrt A sg tau rho rho' delta delta' t1 Rr Hr Hd E1),
        (Hrt B (up sg) tau _ (econs (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))
                                (renv S rho')) delta delta'
           t2 (erel_econs _ _ _ _ RX RrS) (env_sup_up _ _ _ _ _ _ _ HrS HX) Hd E2).
      reflexivity.
    + pose proof (env_sup_dlift _ _ _ _ _ _ Hr (dshift_seq d0 delta)) as H0.
      pose proof (env_sup_dlift _ _ _ _ _ _ Hr (dshift_seq d1 delta)) as H1.
      rb_some E t1 E1; rb_some E t2 E2; rb_some E t3 E3; injection E as <-.
      rewrite (Hrt A (dlift sg) (dup tau) (venv dshift rho) (venv dshift rho') _
                 (dscons (dvar 0) (dcomp dshift delta')) t1 (erel_venv _ _ _ _ Rr (seq_refl _))
                 (env_sup_dlift _ _ _ _ _ _ (env_sup_venv g dshift _ _ _ _ Rr Hr) (dshift_seq _ _))
                 (seq_sim_cons _ _ _ _ (seq_sim_comp _ _ _ _ Hd)) E1).
      rewrite (Hrb A (dlift sg) (dup tau) rho rho' _ (dscons d0 delta') (eval n a0 rho' delta') _ t2
                 Rr H0 (seq_sim_cons _ _ _ _ Hd) (eval_reg _ _ _ _ Rr) (Hev a0 sg tau _ _ _ _ Rr Hr Hd) E2).
      rewrite (Hrb A (dlift sg) (dup tau) rho rho' _ (dscons d1 delta') (eval n a1 rho' delta') _ t3
                 Rr H1 (seq_sim_cons _ _ _ _ Hd) (eval_reg _ _ _ _ Rr) (Hev a1 sg tau _ _ _ _ Rr Hr Hd) E3).
      reflexivity.
    + rewrite (csubst_sim _ _ _ a Hd); destruct (decide _ _);
        [exact (Hrt T sg tau rho rho' delta delta' X Rr Hr Hd E) |].
      destruct (rbsys_ty _ _) as [S1 |] eqn:E0 in E; [| discriminate E].
      destruct (rbsys _ _) as [s1 |] eqn:E1 in E; [| discriminate E].
      rb_some E t1 E2; injection E as <-.
      pose proof (fun e => erel_venv _ _ (face_mgu e) _ Rr (seq_refl _)) as Re.
      pose proof (fun e => env_sup_venv g (face_mgu e) _ _ _ _ Rr Hr) as He.
      pose proof (fun e => seq_sim_comp (face_mgu e) _ _ _ Hd) as Hs.
      assert (E0' : rbsys_ty (fun e => readback_ty (n + S g) (ty_subst sg (ty_dsubst tau T))
                                        (venv (face_mgu e) rho) (dcomp (face_mgu e) delta))
                      (faces (csubst delta' a)) = Some S1).
      { apply (rbsys_ty_mono _ _ _ _) with (2 := E0); intros e x Ex.
        exact (Hrt T sg tau _ _ _ _ x (Re e) (He e) (Hs e) Ex). }
      assert (E1' : rbsys (fun e => readback (n + S g) (equiv (ty_subst sg (ty_dsubst tau T))
                                                (ty_subst sg (ty_dsubst tau B))) (venv (face_mgu e) rho)
                                     (dcomp (face_mgu e) delta)
                                     (eval (n + S g) (tm_subst sg (tm_dsubst tau f))
                                        (venv (face_mgu e) rho) (dcomp (face_mgu e) delta)))
                      (faces (csubst delta' a)) = Some s1).
      { apply (rbsys_mono _ _ _ _) with (2 := E1); intros e x Ex.
        rewrite <- ty_subst_equiv, <- ty_dsubst_equiv.
        exact (Hrb (equiv T B) sg tau _ _ _ _ _ _ x (Re e) (He e) (Hs e)
                 (eval_reg _ _ _ _ (Re e)) (Hev f sg tau _ _ _ _ (Re e) (He e) (Hs e)) Ex). }
      rewrite E0', E1', (Hrt B sg tau rho rho' delta delta' t1 Rr Hr Hd E2); reflexivity.
    + exact E.
    + exact E.
    + pose proof (Hev c sg tau rho rho' delta delta' Rr Hr Hd dvar) as Hc.
      pose proof (vrel_at _ dvar (eval_reg (n + S g) (tm_subst sg (tm_dsubst tau c)) rho delta Rr)) as Rc.
      destruct (eval n c rho' delta' dvar); [| | | | | | | | discriminate E];
        destruct (eval (n + S g) (tm_subst sg (tm_dsubst tau c)) rho delta dvar); cbn in Hc;
        try contradiction; try exact E.
      * subst; exact E.
      * destruct Hc as (sg1 & tau1 & -> & Hd1 & Hr1); destruct Rc as (_ & _ & Rr1).
        exact (Hrt _ sg1 tau1 _ _ _ _ _ Rr1 Hr1 Hd1 E).
  - intros l A sg tau rho rho' delta delta' X Rr Hr Hd E;
      destruct A as [| A B | A B | A a0 a1 | c T f B | | j | c]; simpl in E |- *.
    + exact E.
    + pose proof (erel_renv S _ _ Rr) as RrS; pose proof (env_sup_renv g S _ _ _ _ Hr) as HrS.
      pose proof (RVr (ty_subst sg (ty_dsubst tau A)) rho delta Rr) as RX.
      pose proof (Hvr A sg tau rho rho' delta delta' Rr Hr Hd) as HX.
      rb_some E t1 E1; rb_some E t2 E2; injection E as <-.
      rewrite (Hrc l A sg tau rho rho' delta delta' t1 Rr Hr Hd E1),
        (Hrc l B (up sg) tau _ (econs (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))
                                  (renv S rho')) delta delta'
           t2 (erel_econs _ _ _ _ RX RrS) (env_sup_up _ _ _ _ _ _ _ HrS HX) Hd E2).
      reflexivity.
    + pose proof (erel_renv S _ _ Rr) as RrS; pose proof (env_sup_renv g S _ _ _ _ Hr) as HrS.
      pose proof (RVr (ty_subst sg (ty_dsubst tau A)) rho delta Rr) as RX.
      pose proof (Hvr A sg tau rho rho' delta delta' Rr Hr Hd) as HX.
      rb_some E t1 E1; rb_some E t2 E2; injection E as <-.
      rewrite (Hrc l A sg tau rho rho' delta delta' t1 Rr Hr Hd E1),
        (Hrc l B (up sg) tau _ (econs (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))
                                  (renv S rho')) delta delta'
           t2 (erel_econs _ _ _ _ RX RrS) (env_sup_up _ _ _ _ _ _ _ HrS HX) Hd E2).
      reflexivity.
    + pose proof (env_sup_dlift _ _ _ _ _ _ Hr (dshift_seq d0 delta)) as H0.
      pose proof (env_sup_dlift _ _ _ _ _ _ Hr (dshift_seq d1 delta)) as H1.
      rb_some E t1 E1; rb_some E t2 E2; rb_some E t3 E3; injection E as <-.
      rewrite (Hrc l A (dlift sg) (dup tau) (venv dshift rho) (venv dshift rho') _
                 (dscons (dvar 0) (dcomp dshift delta')) t1 (erel_venv _ _ _ _ Rr (seq_refl _))
                 (env_sup_dlift _ _ _ _ _ _ (env_sup_venv g dshift _ _ _ _ Rr Hr) (dshift_seq _ _))
                 (seq_sim_cons _ _ _ _ (seq_sim_comp _ _ _ _ Hd)) E1).
      rewrite (Hrb A (dlift sg) (dup tau) rho rho' _ (dscons d0 delta') (eval n a0 rho' delta') _ t2
                 Rr H0 (seq_sim_cons _ _ _ _ Hd) (eval_reg _ _ _ _ Rr) (Hev a0 sg tau _ _ _ _ Rr Hr Hd) E2).
      rewrite (Hrb A (dlift sg) (dup tau) rho rho' _ (dscons d1 delta') (eval n a1 rho' delta') _ t3
                 Rr H1 (seq_sim_cons _ _ _ _ Hd) (eval_reg _ _ _ _ Rr) (Hev a1 sg tau _ _ _ _ Rr Hr Hd) E3).
      reflexivity.
    + rewrite (csubst_sim _ _ _ c Hd); destruct (decide _ _);
        [exact (Hrc l T sg tau rho rho' delta delta' X Rr Hr Hd E) |].
      destruct (rbsys _ _) as [S1 |] eqn:E0 in E; [| discriminate E].
      destruct (rbsys _ _) as [s1 |] eqn:E1 in E; [| discriminate E].
      rb_some E t1 E2; injection E as <-.
      pose proof (fun e => erel_venv _ _ (face_mgu e) _ Rr (seq_refl _)) as Re.
      pose proof (fun e => env_sup_venv g (face_mgu e) _ _ _ _ Rr Hr) as He.
      pose proof (fun e => seq_sim_comp (face_mgu e) _ _ _ Hd) as Hs.
      assert (E0' : rbsys (fun e => readback_code (n + S g) l (ty_subst sg (ty_dsubst tau T))
                                            (venv (face_mgu e) rho) (dcomp (face_mgu e) delta))
                      (faces (csubst delta' c)) = Some S1).
      { apply (rbsys_mono _ _ _ _) with (2 := E0); intros e x Ex.
        exact (Hrc l T sg tau _ _ _ _ x (Re e) (He e) (Hs e) Ex). }
      assert (E1' : rbsys (fun e => readback (n + S g) (equiv (ty_subst sg (ty_dsubst tau T))
                                                (ty_subst sg (ty_dsubst tau B))) (venv (face_mgu e) rho)
                                     (dcomp (face_mgu e) delta)
                                     (eval (n + S g) (tm_subst sg (tm_dsubst tau f))
                                        (venv (face_mgu e) rho) (dcomp (face_mgu e) delta)))
                      (faces (csubst delta' c)) = Some s1).
      { apply (rbsys_mono _ _ _ _) with (2 := E1); intros e x Ex.
        rewrite <- ty_subst_equiv, <- ty_dsubst_equiv.
        exact (Hrb (equiv T B) sg tau _ _ _ _ _ _ x (Re e) (He e) (Hs e)
                 (eval_reg _ _ _ _ (Re e)) (Hev f sg tau _ _ _ _ (Re e) (He e) (Hs e)) Ex). }
      rewrite E0', E1', (Hrc l B sg tau rho rho' delta delta' t1 Rr Hr Hd E2); reflexivity.
    + exact E.
    + exact E.
    + exact (Hrb (TU l) sg tau _ _ _ _ _ _ _ Rr Hr Hd (eval_reg _ _ _ _ Rr) (Hev c sg tau _ _ _ _ Rr Hr Hd) E).
Qed.

(** * Corollaries *)

(** The value of a term under an environment below the substitution's
    values is below the value of the substituted term at a larger fuel. *)
Corollary eval_subst_sup g n t sg rho delta rho' :
  erel rho rho -> env_sup g sg rho delta rho' ->
  vsup g (eval n t rho' delta) (eval (n + S g) (tm_subst sg t) rho delta).
Proof.
  intros Rr Hr; rewrite <- (tm_dsubst_id t) at 2.
  exact (proj1 (eval_sup g n) t sg dvar _ _ _ _ Rr Hr (dcomp_id_r _)).
Qed.

(** * Examples *)

(** [(λ x. y) true] with [y] valued [true] is below the same term with
    [true] substituted for [y]. *)
Example eval_app_true_sup g n :
  vsup g (eval n (app (lam (var 1)) ttrue) (econs vtrue (fun _ => vbot)) dvar)
    (eval (n + S g) (tm_subst (scons ttrue var) (app (lam (var 1)) ttrue)) (fun _ => vbot) dvar).
Proof.
  apply eval_subst_sup; [intros k s s' _; reflexivity |].
  intros [| k] sigma; [destruct g; reflexivity | apply rsup_refl].
Qed.
