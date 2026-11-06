(** C4's evaluation under a substitution of terms against evaluation
    under an environment of the substitution's values, in SubstOrder.v's
    order: at every fuel up to the order's grade, the value of a term
    substituted by [sg] and substituted of dimensions by [τ] is below
    its value under an environment above [sg]'s values and the stage
    composed with [τ]; the operations on values preserve the order, and
    readback of a value defined below another, at a type substituted
    alike, gives the other's normal form. Part (n3d8h3c2) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's EvalSubstOrder.v
    (CartesianCircle), with the cases that C4's EvalSimilar.v adds to
    C3's: composition at a code's decoding and at a universe, the codes
    and their lift, reflection and the projections, which are by fuel,
    and the readback of codes. The abstraction forgets the term parts
    ([ty_abs_subst]), and the parts' values are below by the induction
    ([ty_parts_subst]). C3's order has no regular hypothesis at the
    projections, whose reflection is outside the fuel; here they take
    one, for the environment of a reflected neutral.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.SubstOrderLaws, CartesianUniverses.EvalStageExt,
    CartesianUniverses.Abstraction, CartesianUniverses.Induction,
    CartesianUniverses.ComGlueLaws, CartesianUniverses.ComLaws,
    CartesianUniverses.ComU, CartesianUniverses.SubstLaws,
    CartesianUniverses.SyntaxLaws, CartesianUniverses.Fuel,
    CartesianInterval.Faces, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool Lia.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianUniverses Require Export SubstOrderLaws EvalStageExt.
From Loquat.CartesianUniverses Require Import Abstraction Induction ComGlueLaws ComLaws ComU SubstLaws
  SyntaxLaws Fuel.
Import ListNotations.

(** * The abstraction under a substitution *)

(** A substitution of the variables before [Δ], lifted past [Δ]'s
    binders. *)
Fixpoint upcs (ctx : list bool) (sg : nat -> tm) : nat -> tm :=
  match ctx with
  | [] => sg
  | true :: ctx => up (upcs ctx sg)
  | false :: ctx => dlift (upcs ctx sg)
  end.

Lemma tm_subst_close_ctx ctx sg t :
  tm_subst sg (close_ctx ctx t) = close_ctx ctx (tm_subst (upcs ctx sg) t).
Proof.
  revert t; induction ctx as [| [|] ctx IH]; intros t; simpl; [reflexivity | |];
    rewrite IH; reflexivity.
Qed.

Lemma ty_parts_subst ctx sg A :
  ty_parts ctx (ty_subst (upcs ctx sg) A) = map (tm_subst sg) (ty_parts ctx A).
Proof.
  revert ctx; induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB | | l | t];
    intros ctx; simpl; try reflexivity.
  - rewrite map_app, IHA; f_equal; exact (IHB (true :: ctx)).
  - rewrite map_app, IHA; f_equal; exact (IHB (true :: ctx)).
  - rewrite map_app; f_equal; [exact (IHA (false :: ctx)) |].
    cbn [map]; rewrite !tm_subst_close_ctx; reflexivity.
  - rewrite map_app; cbn [map]; rewrite IHT, IHB, tm_subst_close_ctx; reflexivity.
  - rewrite tm_subst_close_ctx; reflexivity.
Qed.

Lemma ty_parts_subst_length ctx sg A : length (ty_parts ctx (ty_subst sg A)) = length (ty_parts ctx A).
Proof.
  revert ctx sg; induction A; intros ctx sg; simpl; try reflexivity;
    rewrite ?length_app; cbn [length]; rewrite ?IHA1, ?IHA2, ?IHA; reflexivity.
Qed.

(** The abstraction forgets the term parts, so a substitution. *)
Lemma ty_abs_subst ctx j sg A : ty_abs ctx j (ty_subst sg A) = ty_abs ctx j A.
Proof.
  revert ctx j sg; induction A; intros ctx j sg; simpl; try reflexivity;
    rewrite ?ty_parts_subst_length, ?IHA1, ?IHA2, ?IHA; reflexivity.
Qed.

(** * The lift *)

Lemma ty_subst_lift sg A : ty_subst sg (ty_lift A) = ty_lift (ty_subst sg A).
Proof.
  revert sg; induction A; intros sg; simpl; try reflexivity;
    rewrite ?IHA1, ?IHA2, ?IHA; reflexivity.
Qed.

Lemma rsub_lift g a b : rsub g a b -> rsub g (rlift a) (rlift b).
Proof.
  intros H; destruct a, b; cbn in H |- *; try contradiction; try exact I; try exact H;
    try (subst; reflexivity).
  destruct H as (sg & tau & -> & H); exists sg, tau; split; [| exact H].
  rewrite ty_dsubst_lift, ty_subst_lift; reflexivity.
Qed.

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
  intros H s s' Hs; rewrite (Hs 0); apply (proj1 (proj2 (proj2 (proj2 (proj2 (eval_vrel n)))))).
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

(** Pointwise order of environments, as the identity substitution. *)
Lemma env_sub_vars g rho delta rho' : (forall k, vsub g (rho k) (rho' k)) -> env_sub g var rho delta rho'.
Proof.
  intros H k j sigma _; destruct (eval_var_cases j k rho delta sigma) as [-> | ->];
    [apply rsub_bot | apply H].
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
  s1ind_com (ty_ren (up_ren (fun k => 4 + k)) (ty_subst (up sg) C)) (var 2) (papp (var 3) (dvar 0)) r r' a
    (papp (var 1) (dvar 0)) (var 0)
  = tm_subst (up (up (up (up sg))))
      (s1ind_com (ty_ren (up_ren (fun k => 4 + k)) C) (var 2) (papp (var 3) (dvar 0)) r r' a
         (papp (var 1) (dvar 0)) (var 0)).
Proof.
  rewrite tm_subst_s1ind_com; cbn [tm_subst]; f_equal.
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
  | context [readback_code ?n ?l ?X ?r ?d] =>
      destruct (readback_code n l X r d) as [t1 |] eqn:E1; [| cbn in E; discriminate E]
  end.

(** A reflected neutral's type and a code's decoding, with the
    substitutions of the order. *)
Lemma rsub_ne_inv g A rho delta e b :
  rsub g (RNe A rho delta e) b ->
  exists A' rho' delta' sg tau, b = RNe A' rho' delta' e /\
    A = ty_subst sg (ty_dsubst tau A') /\ env_sub g sg rho delta rho' /\ seq (dcomp delta tau) delta'.
Proof.
  destruct b as [| A' rho' delta' e' | | | | | | |]; cbn; try contradiction.
  intros (-> & sg & tau & HA & Hd & Hr); exists A', rho', delta', sg, tau; auto.
Qed.

Lemma rsub_code_inv g A rho delta b :
  rsub g (RCode A rho delta) b ->
  exists A' rho' delta' sg tau, b = RCode A' rho' delta' /\
    A = ty_subst sg (ty_dsubst tau A') /\ env_sub g sg rho delta rho' /\ seq (dcomp delta tau) delta'.
Proof.
  destruct b as [| | | | | | | A' rho' delta' |]; cbn; try contradiction.
  intros (sg & tau & HA & Hd & Hr); exists A', rho', delta', sg, tau; auto.
Qed.

Lemma vsub_code g sg tau A rho rho' delta delta' :
  erel rho rho -> env_sub g sg rho delta rho' -> seq (dcomp delta tau) delta' ->
  vsub g (vcode (ty_subst sg (ty_dsubst tau A)) rho delta) (vcode A rho' delta').
Proof.
  intros Rr Hr Hd sigma; cbn; exists sg, tau; split; [reflexivity | split];
    [apply seq_sim_comp, Hd | apply env_sub_venv; assumption].
Qed.

(** * The theorem *)

(** The order at two readings that reduce to one. *)
Local Ltac sub_refl := first [apply rsub_refl | reflexivity].

Theorem eval_sub g n : n <= g ->
  (forall t sg tau rho rho' delta delta', erel rho rho -> env_sub g sg rho delta rho' ->
     seq (dcomp delta tau) delta' ->
     vsub g (eval n (tm_subst sg (tm_dsubst tau t)) rho delta) (eval n t rho' delta')) /\
  (forall ca ca' c sg tau rho rho' d d' r r' a T T' w w', rrel ca ca -> rsub g ca ca' -> erel rho rho ->
     env_sub g sg rho d rho' -> seq (dcomp d tau) d' -> vrel T T -> vsub g T T' -> vrel w w -> vsub g w w' ->
     rsub g (vcom_el n ca (tm_subst (dlift sg) (tm_dsubst (dup tau) c)) rho d r r' a T w)
       (vcom_el n ca' c rho' d' r r' a T' w')) /\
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
  (forall A sg tau rho rho' delta delta' e, erel rho rho -> env_sub g sg rho delta rho' ->
     seq (dcomp delta tau) delta' ->
     rsub g (reflect n (ty_subst sg (ty_dsubst tau A)) rho delta e) (reflect n A rho' delta' e)) /\
  (forall a b, rrel a a -> rsub g a b -> rsub g (vfst n a) (vfst n b)) /\
  (forall a b x y, rrel a a -> rsub g a b -> vrel x x -> vsub g x y -> rsub g (vsnd n a x) (vsnd n b y)) /\
  (forall a b, rrel a a -> rsub g a b -> rsub g (vunglue n a) (vunglue n b)) /\
  (forall A sg tau rho rho' delta delta' v v' u, erel rho rho -> env_sub g sg rho delta rho' ->
     seq (dcomp delta tau) delta' -> vrel v v -> vsub g v v' ->
     readback n (ty_subst sg (ty_dsubst tau A)) rho delta v = Some u ->
     readback n A rho' delta' v' = Some u) /\
  (forall A sg tau rho rho' delta delta' X, erel rho rho -> env_sub g sg rho delta rho' ->
     seq (dcomp delta tau) delta' ->
     readback_ty n (ty_subst sg (ty_dsubst tau A)) rho delta = Some X ->
     readback_ty n A rho' delta' = Some X) /\
  (forall l A sg tau rho rho' delta delta' X, erel rho rho -> env_sub g sg rho delta rho' ->
     seq (dcomp delta tau) delta' ->
     readback_code n l (ty_subst sg (ty_dsubst tau A)) rho delta = Some X ->
     readback_code n l A rho' delta' = Some X).
Proof.
  induction n as [| n IH]; intros Hn.
  { repeat split; intros; try discriminate; try intros ?; apply rsub_bot. }
  destruct (IH ltac:(lia)) as (Hev & Hce & Hun & Hap & Hpa & Hif & Hs1 & Hre & Hfs & Hsn & Hug & Hrb & Hrt & Hrc).
  destruct (eval_vrel n) as (Rev & Rce & Run & Rap & Rpa & Rif & Rs1 & Rre & Rfs & Rsn & Rug & _ & _ & _).
  (* The variable [0] reflected at every stage, past a binder. *)
  assert (RVr : forall A rho delta, erel rho rho ->
    vrel (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta) (var 0))
         (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta) (var 0))).
  { intros A rho delta Rr s s' Hs; apply Rre;
      [apply erel_venv; [apply erel_renv, Rr | exact Hs] | apply dcomp_seq; [exact Hs | apply seq_refl]]. }
  assert (Hvr : forall A sg tau rho rho' delta delta', erel rho rho -> env_sub g sg rho delta rho' ->
    seq (dcomp delta tau) delta' ->
    vsub g (fun sigma => reflect n (ty_subst sg (ty_dsubst tau A)) (venv sigma (renv S rho))
                           (dcomp sigma delta) (var 0))
           (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))).
  { intros A sg tau rho rho' delta delta' Rr Hr Hd s; apply Hre;
      [apply erel_venv; [apply erel_renv, Rr | apply seq_refl]
      | apply env_sub_venv; [apply erel_renv, Rr | apply env_sub_renv, Hr] | apply seq_sim_comp, Hd]. }
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split;
    [| split; [| split; [| split; [| split; [| split]]]]]]]]]]]].
  - intros t sg tau rho rho' delta delta' Rr Hr Hd.
    assert (HE : forall u, vsub g (eval n (tm_subst sg (tm_dsubst tau u)) rho delta)
                             (eval n u rho' delta'))
      by (intros u; apply Hev; assumption).
    assert (RE : forall u, vrel (eval n u rho delta) (eval n u rho delta))
      by (intros u; apply eval_reg, Rr).
    destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u | a t b
                  | a f h | | r | C b l x | l j | l | l | a b | a b | a a0 a1 | c t f b | a];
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
    + apply Hfs; [apply vrel_at, RE | apply HE].
    + apply Hsn; [apply vrel_at, RE | apply HE | |].
      * intros s s' Hs; apply Rfs, RE, dcomp_seq; [exact Hs | apply seq_refl].
      * intros s; apply Hfs; [apply vrel_at, RE | apply HE].
    + intros r; apply (Hev t (dlift sg) (dup tau) _ _ (dscons r (dcomp sigma delta))
                         (dscons r (dcomp sigma delta')) Rrs
                         (env_sub_dlift _ _ _ _ _ _ Hrs (dshift_seq _ _)) (seq_sim_cons _ _ _ _ Hsd)).
    + rewrite (dsubst_sim _ _ _ r Hd); apply Hpa; [apply vrel_at, RE | apply HE].
    + pose proof (erel_venv _ _ _ _ Rrs (seq_refl dshift)) as Rrt.
      pose proof (env_sub_dlift _ _ _ _ (dup (dcomp sigma delta)) _
                    (env_sub_venv g dshift _ _ _ _ Rrs Hrs) (dshift_seq _ _)) as Hrd.
      pose proof (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hsd)) as Hu.
      destruct A as [| A B | A B | A a0 a1 | c T f B | | l | c]; simpl.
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
    + rewrite (dsubst_sim _ _ _ r Hd); apply rsub_refl.
    + apply Hs1; try assumption; try (apply vrel_shift; [apply RE | apply seq_refl]);
        intros s; [apply (HE b) | apply (HE (plam l)) | apply (HE x)].
    + exact (vsub_code g sg tau (TU j) _ _ _ _ Rr Hr Hd sigma).
    + exact (vsub_code g sg tau TBool _ _ _ _ Rr Hr Hd sigma).
    + exact (vsub_code g sg tau TS1 _ _ _ _ Rr Hr Hd sigma).
    + exact (vsub_code g sg tau (TPi (TEl a) (TEl b)) _ _ _ _ Rr Hr Hd sigma).
    + exact (vsub_code g sg tau (TSigma (TEl a) (TEl b)) _ _ _ _ Rr Hr Hd sigma).
    + exact (vsub_code g sg tau (TPath (TEl a) a0 a1) _ _ _ _ Rr Hr Hd sigma).
    + rewrite (csubst_sim _ _ _ c Hsd); destruct (decide _ _);
        [apply HE | exact (vsub_code g sg tau (TGlue c (TEl t) f (TEl b)) _ _ _ _ Rr Hr Hd sigma)].
    + apply rsub_lift, HE.
  - intros ca ca' c sg tau rho rho' d d' r r' a T T' w w' Rca Hca Rr Hr Hd RT HT Rw Hw;
      destruct ca as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | q | b | q q' c1 t1 u1 | A1 rho1 delta1 |];
      [| | | | | | | | apply rsub_bot]; simpl.
    + destruct ca'; cbn in Hca; try contradiction; subst; simpl.
      pose proof (erel_venv _ _ _ _ Rr (seq_refl dshift)) as Rrt.
      pose proof (env_sub_dlift _ _ _ _ (dup d) _ (env_sub_venv g dshift _ _ _ _ Rr Hr) (dshift_seq _ _)) as Hrd.
      pose proof (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hd)) as Hu.
      destruct (rsys _ _) as [Ts |] eqn:E1; [| apply rsub_bot].
      destruct (readback n (TEl (tm_subst (dlift sg) (tm_dsubst (dup tau) c))) rho (dscons r d) w) as [b0 |] eqn:E2;
        [| apply rsub_bot].
      assert (E1' : rsys (faces a) (fun e' => readback n (TEl c) (venv (dup (face_mgu e')) (venv dshift rho'))
                         (dcomp (dup (face_mgu e')) (dup d')) (vshift (dup (face_mgu e')) T')) = Some Ts).
      { apply (rsys_le _ _ _ _) with (2 := E1); intros e' x Ex.
        exact (Hrb (TEl c) (dlift sg) (dup tau) _ _ _ _ _ _ x
                 (erel_venv _ _ _ _ Rrt (seq_refl _)) (env_sub_venv g _ _ _ _ _ Rrt Hrd)
                 (seq_sim_comp _ _ _ _ Hu) (vrel_shift _ _ _ _ RT (seq_refl _)) (fun s => HT _) Ex). }
      rewrite E1', (Hrb (TEl c) (dlift sg) (dup tau) rho rho' (dscons r d) (dscons r d') w w' b0 Rr
                      (env_sub_dlift _ _ _ _ _ _ Hr (dshift_seq _ _)) (seq_sim_cons r _ _ _ Hd) Rw Hw E2).
      exact (Hre (TEl c) (dlift sg) (dup tau) rho rho' (dscons r' d) (dscons r' d') _ Rr
               (env_sub_dlift _ _ _ _ _ _ Hr (dshift_seq _ _)) (seq_sim_cons r' _ _ _ Hd)).
    + destruct ca'; cbn in Hca; try contradiction; sub_refl.
    + destruct ca'; cbn in Hca; try contradiction; sub_refl.
    + destruct ca'; cbn in Hca; try contradiction; sub_refl.
    + destruct ca'; cbn in Hca; try contradiction; sub_refl.
    + destruct ca'; cbn in Hca; try contradiction; sub_refl.
    + destruct ca'; cbn in Hca; try contradiction; sub_refl.
    + destruct (rsub_code_inv _ _ _ _ _ Hca) as (A2 & rho2 & delta2 & sg1 & tau1 & -> & -> & Hr1 & Hd1).
      destruct Rca as (_ & _ & Rr1); simpl.
      rewrite ty_dsubst_subst, ty_dsubst_comp,
        (ty_dsubst_ext A2 (fun k => dsubst delta1 (tau1 k)) delta2 Hd1), ty_abs_subst.
      set (sg2 := fun k => tm_dsubst delta1 (sg1 k)).
      pose proof (ty_parts_subst nil sg2 (ty_dsubst delta2 A2)) as EP; cbn [upcs] in EP; rewrite EP.
      pose proof (env_sub_dsubst g delta1 sg1 rho1 dvar rho2
                    (env_sub_seq _ _ _ _ _ _ Hr1 (seq_sym _ _ (dcomp_id_l delta1)))) as H0.
      pose proof (Hev (com (ty_abs nil 2 (ty_dsubst delta2 A2)) r r' a (papp (var 1) (dvar 0)) (var 0))
                    var dvar
                    (econs w (econs (vtube T) (fun j => vtube (eval n (nth j
                       (map (tm_subst sg2) (ty_parts nil (ty_dsubst delta2 A2))) abort) rho1 dvar))))
                    (econs w' (econs (vtube T') (fun j => vtube (eval n (nth j
                       (ty_parts nil (ty_dsubst delta2 A2)) abort) rho2 dvar)))) dvar dvar) as H.
      rewrite tm_dsubst_id, tm_subst_id in H.
      refine (H _ _ (fun i => eq_refl) dvar).
      * apply erel_econs; [exact Rw | apply erel_econs; [apply vrel_tube, RT |]].
        intros k; apply vrel_tube, eval_reg; exact Rr1.
      * apply env_sub_vars.
        intros [| [| k]]; cbn [econs]; [exact Hw | apply vsub_tube, HT | apply vsub_tube].
        rewrite (map_nth (tm_subst sg2) _ abort k).
        pose proof (Hev (nth k (ty_parts nil (ty_dsubst delta2 A2)) abort) sg2 dvar rho1 rho2 dvar dvar Rr1 H0
                      (fun i => eq_refl)) as H'.
        rewrite tm_dsubst_id in H'; exact H'.
  - intros sg tau a rho rho' delta delta' wf wf' w w' Rr Hr Hd Rwf Hwf Rw Hw sigma; simpl.
    rewrite (csubst_sim _ _ _ a (seq_sim_comp sigma _ _ _ Hd)).
    destruct (decide _ _); [| apply Hug; [apply vrel_at, Rw | apply Hw]].
    apply Hap; [apply Rfs, vrel_at, Rwf | apply Hfs; [apply vrel_at, Rwf | apply Hwf]
               | apply vrel_shift; [exact Rw | apply seq_refl] | intros s; apply Hw].
  - intros f f' a a' Rf Hf Ra Ha;
      destruct f as [t | A rho delta e | t rho delta | a1 a2 | q | c | q q' c t u | A rho delta |];
      [| | | | | | | | apply rsub_bot].
    + destruct f'; cbn in Hf; try contradiction; subst; sub_refl.
    + destruct (rsub_ne_inv _ _ _ _ _ _ Hf) as (A' & rho' & delta' & sg & tau & -> & -> & Hr & Hd).
      destruct Rf as (_ & _ & _ & Rr).
      destruct A' as [| A B | A B | A a0 a1 | c T f B | | l | c]; simpl; try reflexivity.
      destruct (readback n (ty_subst sg (ty_dsubst tau A)) rho delta a) as [u |] eqn:E;
        [| apply rsub_bot].
      rewrite (Hrb A sg tau rho rho' delta delta' a a' u Rr Hr Hd Ra Ha E).
      apply Hre; [apply erel_econs; assumption | apply env_sub_up; assumption | exact Hd].
    + destruct f' as [| | t' rho' delta' | | | | | |]; cbn in Hf; try contradiction.
      destruct Hf as (sg & tau & -> & Hd & Hr); destruct Rf as (_ & _ & Rr).
      exact (Hev t' (up sg) tau (econs a rho) (econs a' rho') delta delta'
               (erel_econs _ _ _ _ Ra Rr) (env_sub_up _ _ _ _ _ _ _ Hr Ha) Hd dvar).
    + destruct f'; cbn in Hf; try contradiction; sub_refl.
    + destruct f'; cbn in Hf; try contradiction; sub_refl.
    + destruct f'; cbn in Hf; try contradiction; sub_refl.
    + destruct f'; cbn in Hf; try contradiction; sub_refl.
    + destruct f'; cbn in Hf; try contradiction; sub_refl.
  - intros p p' r Rp Hp;
      destruct p as [t | A rho delta e | t rho delta | a1 a2 | q | c | q q' c t u | A rho delta |];
      [| | | | | | | | apply rsub_bot].
    + destruct p'; cbn in Hp; try contradiction; subst; sub_refl.
    + destruct (rsub_ne_inv _ _ _ _ _ _ Hp) as (A' & rho' & delta' & sg & tau & -> & -> & Hr & Hd).
      destruct Rp as (_ & _ & _ & Rr).
      destruct A' as [| A B | A B | A a0 a1 | c T f B | | l | c]; simpl; try reflexivity.
      destruct r as [| | j]; [apply (Hev a0 sg tau _ _ _ _ Rr Hr Hd) | apply (Hev a1 sg tau _ _ _ _ Rr Hr Hd) |].
      apply Hre; [exact Rr | apply (env_sub_dlift _ _ _ _ _ _ Hr (dshift_seq _ _)) | apply seq_sim_cons, Hd].
    + destruct p'; cbn in Hp; try contradiction; sub_refl.
    + destruct p'; cbn in Hp; try contradiction; sub_refl.
    + destruct p'; cbn in Hp; try contradiction; apply Hp.
    + destruct p'; cbn in Hp; try contradiction; sub_refl.
    + destruct p'; cbn in Hp; try contradiction; sub_refl.
    + destruct p'; cbn in Hp; try contradiction; sub_refl.
  - intros C sg tau rho rho' delta delta' b b' w1 w1' w2 w2' Rr Hr Hd Rb Hb Rw1 Hw1 Rw2 Hw2; simpl.
    set (CL := ty_subst (up sg) (ty_dsubst tau C)).
    assert (Hneu : forall e, rsub g
      (match readback_ty n CL (econs vvar0 (renv S rho)) delta,
             readback n CL (econs vtrue rho) delta w1,
             readback n CL (econs vfalse rho) delta w2 with
       | Some C', Some v1, Some v2 => reflect n CL (econs b rho) delta (tif C' e v1 v2)
       | _, _, _ => RBot end)
      (match readback_ty n C (econs vvar0 (renv S rho')) delta',
             readback n C (econs vtrue rho') delta' w1',
             readback n C (econs vfalse rho') delta' w2' with
       | Some C', Some v1, Some v2 => reflect n C (econs b' rho') delta' (tif C' e v1 v2)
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
      apply Hre; [apply erel_econs; assumption | apply env_sub_up; assumption | exact Hd]. }
    pose proof (Hb dvar) as Hb0.
    destruct (b dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | q | c | q q' c t u | A1 rho1 delta1 |];
      [| | | | | | | | apply rsub_bot];
      destruct (b' dvar) as [e' | | | | | | | |]; cbn in Hb0; try contradiction; try reflexivity.
    subst e'; destruct e; try solve [apply Hw1 | apply Hw2]; exact (Hneu _).
  - intros C sg tau rho rho' delta delta' wb wb' wl wl' x x' Rr Hr Hd Rwb Hwb Rwl Hwl Rx Hx; simpl.
    set (CL := ty_subst (up sg) (ty_dsubst tau C)).
    assert (Hneu : forall e, rsub g
      (match readback_ty n CL (econs vvar0 (renv S rho)) delta,
             readback n CL (econs vbase rho) delta wb,
             readback n CL (econs vloop0 (venv dshift rho)) (dcomp dshift delta)
               (fun sigma => vpapp n (wl (dcomp sigma dshift)) (sigma 0)) with
       | Some C', Some b', Some l' => reflect n CL (econs x rho) delta (s1ind C' b' l' e)
       | _, _, _ => RBot end)
      (match readback_ty n C (econs vvar0 (renv S rho')) delta',
             readback n C (econs vbase rho') delta' wb',
             readback n C (econs vloop0 (venv dshift rho')) (dcomp dshift delta')
               (fun sigma => vpapp n (wl' (dcomp sigma dshift)) (sigma 0)) with
       | Some C', Some b', Some l' => reflect n C (econs x' rho') delta' (s1ind C' b' l' e)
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
      apply Hre; [apply erel_econs; assumption | apply env_sub_up; assumption | exact Hd]. }
    pose proof (Hx dvar) as Hx0; pose proof (vrel_at x dvar Rx) as Rx0.
    destruct (x dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | q | c | q q' c t u | A1 rho1 delta1 |];
      [| | | | | | | | apply rsub_bot];
      destruct (x' dvar) as [e' | | | | | | q2 q2' c2 t2 u2 | |]; cbn in Hx0; try contradiction;
      try reflexivity.
    + subst e'; destruct e; try exact (Hneu _); [apply Hwb |].
      destruct d; try exact (Hneu _); apply Hpa; [apply vrel_at, Rwl | apply Hwl].
    + destruct Hx0 as (<- & <- & <- & Ht & Hu); destruct Rx0 as (_ & _ & _ & Rt & Ru).
      unfold CL; rewrite (ty_dsubst_subst_up delta sg tau delta' C Hd), s1ind_comt_subst.
      pose proof (env_sub_dsubst g delta sg rho dvar rho'
                    (env_sub_seq _ _ _ _ _ _ Hr (seq_sym _ _ (dcomp_id_l delta)))) as H0.
      pose proof (Hev (s1ind_com (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst delta' C)) (var 2)
                         (papp (var 3) (dvar 0)) q q' c (papp (var 1) (dvar 0)) (var 0))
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
  - intros A sg tau rho rho' delta delta' e Rr Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c]; simpl; try reflexivity;
      try (split; [reflexivity |]; exists sg, tau; split; [reflexivity | split; [exact Hd | exact Hr]]).
    + rewrite (csubst_sim _ _ _ a Hd); destruct (decide _ _); [apply Hre; assumption |].
      split; [reflexivity |]; exists sg, tau; split; [reflexivity | split; [exact Hd | exact Hr]].
    + pose proof (Hev c sg tau rho rho' delta delta' Rr Hr Hd dvar) as Hc.
      pose proof (vrel_at _ dvar (eval_reg n (tm_subst sg (tm_dsubst tau c)) rho delta Rr)) as Rc.
      destruct (eval n (tm_subst sg (tm_dsubst tau c)) rho delta dvar); [| | | | | | | | apply rsub_bot];
        destruct (eval n c rho' delta' dvar); cbn in Hc; try contradiction; try sub_refl.
      destruct Hc as (sg1 & tau1 & -> & Hd1 & Hr1); destruct Rc as (_ & _ & Rr1); apply Hre; assumption.
  - intros a b Ra H;
      destruct a as [t | A rho delta e | t rho delta | a1 a2 | f | c | r r' c t u | A rho delta |];
      [| | | | | | | | apply rsub_bot].
    + destruct b; cbn in H; try contradiction; subst; sub_refl.
    + destruct (rsub_ne_inv _ _ _ _ _ _ H) as (A' & rho' & delta' & sg & tau & -> & -> & Hr & Hd).
      destruct Ra as (_ & _ & _ & Rr).
      destruct A'; simpl; try reflexivity; apply Hre; assumption.
    + destruct b; cbn in H; try contradiction; sub_refl.
    + destruct b; cbn in H; try contradiction; apply H.
    + destruct b; cbn in H; try contradiction; sub_refl.
    + destruct b; cbn in H; try contradiction; sub_refl.
    + destruct b; cbn in H; try contradiction; sub_refl.
    + destruct b; cbn in H; try contradiction; sub_refl.
  - intros a b x y Ra H Rx Hx;
      destruct a as [t | A rho delta e | t rho delta | a1 a2 | f | c | r r' c t u | A rho delta |];
      [| | | | | | | | apply rsub_bot].
    + destruct b; cbn in H; try contradiction; subst; sub_refl.
    + destruct (rsub_ne_inv _ _ _ _ _ _ H) as (A' & rho' & delta' & sg & tau & -> & -> & Hr & Hd).
      destruct Ra as (_ & _ & _ & Rr).
      destruct A'; simpl; try reflexivity.
      apply Hre; [apply erel_econs; assumption | apply env_sub_up; assumption | exact Hd].
    + destruct b; cbn in H; try contradiction; sub_refl.
    + destruct b; cbn in H; try contradiction; apply H.
    + destruct b; cbn in H; try contradiction; sub_refl.
    + destruct b; cbn in H; try contradiction; sub_refl.
    + destruct b; cbn in H; try contradiction; sub_refl.
    + destruct b; cbn in H; try contradiction; sub_refl.
  - intros a b Ra H;
      destruct a as [t | A rho delta e | t rho delta | a1 a2 | f | c | r r' c t u | A rho delta |];
      [| | | | | | | | apply rsub_bot].
    + destruct b; cbn in H; try contradiction; subst; sub_refl.
    + destruct (rsub_ne_inv _ _ _ _ _ _ H) as (A' & rho' & delta' & sg & tau & -> & -> & Hr & Hd).
      destruct Ra as (_ & _ & _ & Rr).
      destruct A'; simpl; try reflexivity.
      rewrite (csubst_sim _ _ _ c Hd); apply Hre; assumption.
    + destruct b; cbn in H; try contradiction; sub_refl.
    + destruct b; cbn in H; try contradiction; sub_refl.
    + destruct b; cbn in H; try contradiction; sub_refl.
    + destruct b; cbn in H; try contradiction; apply H.
    + destruct b; cbn in H; try contradiction; sub_refl.
    + destruct b; cbn in H; try contradiction; sub_refl.
  - intros A sg tau rho rho' delta delta' v v' u Rr Hr Hd Rv Hv E;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c]; simpl in E |- *.
    + exact (rnfo_sub _ _ _ _ (Hv dvar) E).
    + pose proof (erel_renv S _ _ Rr) as RrS; pose proof (env_sub_renv g S _ _ _ _ Hr) as HrS.
      pose proof (RVr (ty_subst sg (ty_dsubst tau A)) rho delta Rr) as RX.
      pose proof (Hvr A sg tau rho rho' delta delta' Rr Hr Hd) as HX.
      set (x := fun sigma => reflect n (ty_subst sg (ty_dsubst tau A)) (venv sigma (renv S rho))
                               (dcomp sigma delta) (var 0)) in *.
      assert (RV : vrel (fun s => vapp n (rd_ren S (v s)) (vshift s x))
                     (fun s => vapp n (rd_ren S (v s)) (vshift s x)))
        by (intros s s' Hs; apply Rap; [apply rrel_ren, Rv, Hs | apply vrel_shift; [exact RX | exact Hs]]).
      assert (HV : vsub g (fun s => vapp n (rd_ren S (v s)) (vshift s x))
                     (fun s => vapp n (rd_ren S (v' s))
                                 (vshift s (fun sigma => reflect n A (venv sigma (renv S rho'))
                                                           (dcomp sigma delta') (var 0)))))
        by (intros s; apply Hap; [apply rrel_ren, vrel_at, Rv | apply rsub_ren, Hv
                                 | apply vrel_shift; [exact RX | apply seq_refl] | intros s'; apply HX]).
      rb_some E t1 E1; injection E as <-.
      rewrite (Hrb B (up sg) tau _ (econs (fun sigma => reflect n A (venv sigma (renv S rho'))
                                                         (dcomp sigma delta') (var 0)) (renv S rho'))
                 delta delta' _ _ t1 (erel_econs _ _ _ _ RX RrS) (env_sub_up _ _ _ _ _ _ _ HrS HX) Hd
                 RV HV E1).
      reflexivity.
    + assert (RA : vrel (fun s => vfst n (v s)) (fun s => vfst n (v s)))
        by (intros s s' Hs; apply Rfs, Rv, Hs).
      assert (HA : vsub g (fun s => vfst n (v s)) (fun s => vfst n (v' s)))
        by (intros s; apply Hfs; [apply vrel_at, Rv | apply Hv]).
      assert (RB : vrel (fun s => vsnd n (v s) (vshift s (fun s => vfst n (v s))))
                     (fun s => vsnd n (v s) (vshift s (fun s => vfst n (v s)))))
        by (intros s s' Hs; apply Rsn; [apply Rv, Hs | apply vrel_shift; [exact RA | exact Hs]]).
      assert (HB : vsub g (fun s => vsnd n (v s) (vshift s (fun s => vfst n (v s))))
                     (fun s => vsnd n (v' s) (vshift s (fun s => vfst n (v' s)))))
        by (intros s; apply Hsn; [apply vrel_at, Rv | apply Hv | apply vrel_shift; [exact RA | apply seq_refl]
                                 | intros s'; apply HA]).
      rb_some E t1 E1; rb_some E t2 E2; injection E as <-.
      rewrite (Hrb A sg tau rho rho' delta delta' _ _ t1 Rr Hr Hd RA HA E1).
      rewrite (Hrb B (up sg) tau _ (econs (fun s => vfst n (v' s)) rho') delta delta' _ _ t2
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
      destruct (v dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | q | c | q q' c t w | A1 rho1 delta1 |];
        [| | | | | | | | discriminate E];
        destruct (v' dvar) as [e' | | | | | | q2 q2' c2 t2 w2 | |]; cbn in Hv0; try contradiction;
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
    + pose proof (Hv dvar) as Hv0; pose proof (vrel_at v dvar Rv) as Rv0.
      destruct (v dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | q | c | q q' c t w | A1 rho1 delta1 |];
        [| | | | | | | | discriminate E];
        destruct (v' dvar); cbn in Hv0; try contradiction; try exact E.
      * subst; exact E.
      * destruct Hv0 as (sg1 & tau1 & -> & Hd1 & Hr1); destruct Rv0 as (_ & _ & Rr1).
        exact (Hrc l _ sg1 tau1 _ _ _ _ _ Rr1 Hr1 Hd1 E).
    + pose proof (Hev c sg tau rho rho' delta delta' Rr Hr Hd dvar) as Hc.
      pose proof (vrel_at _ dvar (eval_reg n (tm_subst sg (tm_dsubst tau c)) rho delta Rr)) as Rc.
      destruct (eval n (tm_subst sg (tm_dsubst tau c)) rho delta dvar); [| | | | | | | | discriminate E];
        destruct (eval n c rho' delta' dvar); cbn in Hc; try contradiction; try exact E.
      * exact (rnfo_sub _ _ _ _ (Hv dvar) E).
      * destruct Hc as (sg1 & tau1 & -> & Hd1 & Hr1); destruct Rc as (_ & _ & Rr1).
        exact (Hrb _ sg1 tau1 _ _ _ _ _ _ _ Rr1 Hr1 Hd1 Rv Hv E).
  - intros A sg tau rho rho' delta delta' X Rr Hr Hd E;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c]; simpl in E |- *.
    + exact E.
    + pose proof (erel_renv S _ _ Rr) as RrS; pose proof (env_sub_renv g S _ _ _ _ Hr) as HrS.
      pose proof (RVr (ty_subst sg (ty_dsubst tau A)) rho delta Rr) as RX.
      pose proof (Hvr A sg tau rho rho' delta delta' Rr Hr Hd) as HX.
      rb_some E t1 E1; rb_some E t2 E2; injection E as <-.
      rewrite (Hrt A sg tau rho rho' delta delta' t1 Rr Hr Hd E1),
        (Hrt B (up sg) tau _ (econs (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))
                                (renv S rho')) delta delta'
           t2 (erel_econs _ _ _ _ RX RrS) (env_sub_up _ _ _ _ _ _ _ HrS HX) Hd E2).
      reflexivity.
    + pose proof (erel_renv S _ _ Rr) as RrS; pose proof (env_sub_renv g S _ _ _ _ Hr) as HrS.
      pose proof (RVr (ty_subst sg (ty_dsubst tau A)) rho delta Rr) as RX.
      pose proof (Hvr A sg tau rho rho' delta delta' Rr Hr Hd) as HX.
      rb_some E t1 E1; rb_some E t2 E2; injection E as <-.
      rewrite (Hrt A sg tau rho rho' delta delta' t1 Rr Hr Hd E1),
        (Hrt B (up sg) tau _ (econs (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))
                                (renv S rho')) delta delta'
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
    + exact E.
    + pose proof (Hev c sg tau rho rho' delta delta' Rr Hr Hd dvar) as Hc.
      pose proof (vrel_at _ dvar (eval_reg n (tm_subst sg (tm_dsubst tau c)) rho delta Rr)) as Rc.
      destruct (eval n (tm_subst sg (tm_dsubst tau c)) rho delta dvar); [| | | | | | | | discriminate E];
        destruct (eval n c rho' delta' dvar); cbn in Hc; try contradiction; try exact E.
      * subst; exact E.
      * destruct Hc as (sg1 & tau1 & -> & Hd1 & Hr1); destruct Rc as (_ & _ & Rr1).
        exact (Hrt _ sg1 tau1 _ _ _ _ _ Rr1 Hr1 Hd1 E).
  - intros l A sg tau rho rho' delta delta' X Rr Hr Hd E;
      destruct A as [| A B | A B | A a0 a1 | c T f B | | j | c]; simpl in E |- *.
    + exact E.
    + pose proof (erel_renv S _ _ Rr) as RrS; pose proof (env_sub_renv g S _ _ _ _ Hr) as HrS.
      pose proof (RVr (ty_subst sg (ty_dsubst tau A)) rho delta Rr) as RX.
      pose proof (Hvr A sg tau rho rho' delta delta' Rr Hr Hd) as HX.
      rb_some E t1 E1; rb_some E t2 E2; injection E as <-.
      rewrite (Hrc l A sg tau rho rho' delta delta' t1 Rr Hr Hd E1),
        (Hrc l B (up sg) tau _ (econs (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))
                                  (renv S rho')) delta delta'
           t2 (erel_econs _ _ _ _ RX RrS) (env_sub_up _ _ _ _ _ _ _ HrS HX) Hd E2).
      reflexivity.
    + pose proof (erel_renv S _ _ Rr) as RrS; pose proof (env_sub_renv g S _ _ _ _ Hr) as HrS.
      pose proof (RVr (ty_subst sg (ty_dsubst tau A)) rho delta Rr) as RX.
      pose proof (Hvr A sg tau rho rho' delta delta' Rr Hr Hd) as HX.
      rb_some E t1 E1; rb_some E t2 E2; injection E as <-.
      rewrite (Hrc l A sg tau rho rho' delta delta' t1 Rr Hr Hd E1),
        (Hrc l B (up sg) tau _ (econs (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))
                                  (renv S rho')) delta delta'
           t2 (erel_econs _ _ _ _ RX RrS) (env_sub_up _ _ _ _ _ _ _ HrS HX) Hd E2).
      reflexivity.
    + pose proof (env_sub_dlift _ _ _ _ _ _ Hr (dshift_seq d0 delta)) as H0.
      pose proof (env_sub_dlift _ _ _ _ _ _ Hr (dshift_seq d1 delta)) as H1.
      rb_some E t1 E1; rb_some E t2 E2; rb_some E t3 E3; injection E as <-.
      rewrite (Hrc l A (dlift sg) (dup tau) (venv dshift rho) (venv dshift rho') _
                 (dscons (dvar 0) (dcomp dshift delta')) t1 (erel_venv _ _ _ _ Rr (seq_refl _))
                 (env_sub_dlift _ _ _ _ _ _ (env_sub_venv g dshift _ _ _ _ Rr Hr) (dshift_seq _ _))
                 (seq_sim_cons _ _ _ _ (seq_sim_comp _ _ _ _ Hd)) E1).
      rewrite (Hrb A (dlift sg) (dup tau) rho rho' _ (dscons d0 delta') _ (eval n a0 rho' delta') t2
                 Rr H0 (seq_sim_cons _ _ _ _ Hd) (eval_reg _ _ _ _ Rr) (Hev a0 sg tau _ _ _ _ Rr Hr Hd) E2).
      rewrite (Hrb A (dlift sg) (dup tau) rho rho' _ (dscons d1 delta') _ (eval n a1 rho' delta') t3
                 Rr H1 (seq_sim_cons _ _ _ _ Hd) (eval_reg _ _ _ _ Rr) (Hev a1 sg tau _ _ _ _ Rr Hr Hd) E3).
      reflexivity.
    + rewrite (csubst_sim _ _ _ c Hd) in E; destruct (decide _ _);
        [exact (Hrc l T sg tau rho rho' delta delta' X Rr Hr Hd E) |].
      destruct (rbsys _ _) as [S1 |] eqn:E0 in E; [| discriminate E].
      destruct (rbsys _ _) as [s1 |] eqn:E1 in E; [| discriminate E].
      rb_some E t1 E2; injection E as <-.
      pose proof (fun e => erel_venv _ _ (face_mgu e) _ Rr (seq_refl _)) as Re.
      pose proof (fun e => env_sub_venv g (face_mgu e) _ _ _ _ Rr Hr) as He.
      pose proof (fun e => seq_sim_comp (face_mgu e) _ _ _ Hd) as Hs.
      assert (E0' : rbsys (fun e => readback_code n l T (venv (face_mgu e) rho')
                                            (dcomp (face_mgu e) delta')) (faces (csubst delta' c))
                    = Some S1).
      { apply (rbsys_mono _ _ _ _) with (2 := E0); intros e x Ex.
        exact (Hrc l T sg tau _ _ _ _ x (Re e) (He e) (Hs e) Ex). }
      assert (E1' : rbsys (fun e => readback n (equiv T B) (venv (face_mgu e) rho')
                                     (dcomp (face_mgu e) delta')
                                     (eval n f (venv (face_mgu e) rho') (dcomp (face_mgu e) delta')))
                      (faces (csubst delta' c)) = Some s1).
      { apply (rbsys_mono _ _ _ _) with (2 := E1); intros e x Ex.
        rewrite <- ty_subst_equiv, <- ty_dsubst_equiv in Ex.
        exact (Hrb (equiv T B) sg tau _ _ _ _ _ _ x (Re e) (He e) (Hs e)
                 (eval_reg _ _ _ _ (Re e)) (Hev f sg tau _ _ _ _ (Re e) (He e) (Hs e)) Ex). }
      rewrite E0', E1', (Hrc l B sg tau rho rho' delta delta' t1 Rr Hr Hd E2); reflexivity.
    + exact E.
    + exact E.
    + exact (Hrb (TU l) sg tau _ _ _ _ _ _ _ Rr Hr Hd (eval_reg _ _ _ _ Rr) (Hev c sg tau _ _ _ _ Rr Hr Hd) E).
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
