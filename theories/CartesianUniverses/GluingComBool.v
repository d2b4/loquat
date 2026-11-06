(** Composition at [bool] in the relation of C4's gluing family (Gluing.v) at
    it, stage by stage: [gnf_com], from a tube related where its cofibration
    holds and a base related at every stage. A stuck composition reads a
    system of the tube's readings at the faces of its cofibration, related by
    [no_com] ([rstuck_nf_of]). The relation moves along the order on
    computations ([gnf_c0le]), since evaluation reads a composition's parts at
    one fuel less. Part (n4e1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComBool.v (CartesianCircle), whose
    [rglued_com_bool] is this at one stage. Departure: a tube is related at the
    stages [ctube] reads it, as the completeness model's premises have it
    (NbeKanIcomPrem.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingComBase,
    CartesianUniverses.GluingBoolParts, CartesianUniverses.GluingReifyS1,
    CartesianUniverses.NbeKanS1Read, CartesianUniverses.Presupposition,
    CartesianUniverses.SysFaces, CartesianInterval.Faces,
    CartesianInterval.InstanceLaws, CartesianInterval.Entailment,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool Lia.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianInterval Require InstanceLaws Entailment Semantics.
From Loquat.CartesianUniverses Require Export GluingBoolParts GluingComBase.
From Loquat.CartesianUniverses Require Import GluingReifyS1 NbeKanS1Read
  Presupposition SysFaces.
Import ListNotations.

(** * The relations along the order *)

(** A computation below one related to [u] at the identity stage is related to
    [u], where a composition is read stage by stage. *)
Lemma gnf_c0le Gamma T u c d : c0le c d -> gnf Gamma T u d -> gnf Gamma T u c.
Proof.
  intros L H m; destruct (L m) as (m' & V); destruct (H m') as (N & F).
  destruct (d m' dvar) eqn:Ed; cbn in N; try contradiction;
    destruct (c m dvar) eqn:Ec; cbn in V; try contradiction; try discriminate;
    (split; [exact I | intros y Hy; cbn in Hy; try discriminate]).
  injection V as <-; apply F; exact Hy.
Qed.

Lemma gnf_tm_eq Gamma u u' c : wf_ty [] Gamma TBool -> gnf Gamma TBool u c -> tm_eq [] Gamma u u' TBool -> gnf Gamma TBool u' c.
Proof.
  intros HW H E m; destruct (H m) as (N & F); split; [exact N |]; intros t Ht.
  exact (nf_conv _ _ _ _ _ _ (F t Ht) E (TE_refl _ _ _ HW)).
Qed.

(** * A stuck composition at [bool] *)

(** Its reading is a constant where its tube and base read that constant, and
    otherwise the composition of the system of the tube's readings at the
    faces of its cofibration. *)
Section Stuck.

Variables (Delta : list ty) (r r' : dim) (a : cof) (t b : tm) (tv : val) (bv : rd).
Hypotheses (HK : kan_ok [] Delta TBool r r' a t b)
  (Ea : decide [] a = false)
  (Ht : forall e n, In e (faces a) -> rnfo (tv (dup (face_mgu e))) = Some n ->
     nf_of (dctx (dup (face_mgu e)) (dshift_ctx Delta)) TBool (tm_dsubst (dup (face_mgu e)) t) n)
  (Hb : forall n, rnfo bv = Some n -> nf_of Delta TBool b n).

Lemma rstuck_nf_of x : rnfo (rstuck r r' a tv bv) = Some x -> nf_of Delta TBool (com TBool r r' a t b) x.
Proof.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  change (ty_dsubst1 r' TBool) with TBool in Hcom.
  pose proof HK as (_ & Htt & _); cbn [cshift_ctx map] in Htt.
  pose proof (has_ty_wf_ctx _ _ _ _ Hcom) as HD.
  unfold rstuck; cbv zeta.
  set (F := faces a); set (f := fun e => rnfo (tv (dup (face_mgu e)))).
  destruct (rnfo bv) as [bn |] eqn:Ebn; [| discriminate].
  destruct (rsys F f) as [T |] eqn:ET; [| discriminate].
  assert (Hbe : forall c u, bool_eqb c u = true -> u = c /\ (c = ttrue \/ c = tfalse))
    by (intros [] []; cbn; try discriminate; auto).
  pose proof (Hb bn eq_refl) as Ebb.
  intros Hu; destruct (_ && _) eqn:Ec; cbn in Hu; injection Hu as <-.
  - (* A constant tube and base: the constant. *)
    apply andb_true_iff in Ec as [Ec Ecs]; rewrite forallb_forall in Ecs.
    destruct (Hbe _ _ Ec) as [_ Hc].
    assert (Htc : tm_eq [cshift a] (dshift_ctx Delta) t bn TBool).
    { apply (tm_eq_faces cshift (fun e => dup (face_mgu e)) F);
        [exact sys_ok_tube | apply faces_proper | reflexivity | reflexivity | | | exact Htt |].
      - intros e He; specialize (Ecs e He); unfold f in Ecs.
        destruct (rnfo (tv (dup (face_mgu e)))) as [n |] eqn:En; [| discriminate].
        destruct (Hbe _ _ Ecs) as [-> _].
        replace (tm_dsubst _ bn) with bn by (destruct Hc as [-> | ->]; reflexivity).
        exact (nf_of_canon _ _ _ Hc (Ht e _ He En)).
      - exact (entails_shift [a] _ (faces_cover a Ea)).
      - pose proof (has_ty_wf_ctx _ _ _ _ Htt) as HG.
        destruct Hc as [-> | ->]; [apply T_true | apply T_false]; exact HG. }
    pose proof (nf_of_canon _ _ _ Hc Ebb) as Ebc.
    destruct Hc as [Hc | Hc]; rewrite Hc in Htc, Ebc |- *;
      [apply nf_true, E_com_true | apply nf_false, E_com_false]; assumption.
  - (* Otherwise the stuck [com], whose tube is the system of the faces. *)
    apply nf_ne, no_com; [exact Hcom | exact (faces_cover a Ea) | | | exact Ebb].
    + apply (disj_elim _ F); [apply Entailment.E_hyp; now left |].
      intros e He; apply (entails_weaken _ _ (faces_sound _ _ He)).
      intros c [<- | []]; now left.
    + refine (rsys_nfsys _ _ _ f _ _ (faces_proper _) _ ET).
      intros e n He En; exact (Ht e n He En).
Qed.

End Stuck.

(** * The composition at [bool] *)

Section StageBool.

Variables (Delta : list ty) (r r' : dim) (a : cof) (T B : tm) (rho : cenv) (delta : stage) (t b : tm).
Hypotheses (G : cereg rho)
  (HK : kan_ok [] Delta TBool (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     gnf (dctx sigma Delta) TBool (tm_dsubst (dscons x sigma) t) (ctube T rho delta sigma x))
  (Hb : forall sigma, gnf (dctx sigma Delta) TBool (tm_dsubst sigma b) (comp_shift sigma (ceval B rho delta))).

Local Notation c := (ceval (com TBool r r' a T B) rho delta).

Theorem gnf_com sigma :
  gnf (dctx sigma Delta) TBool (tm_dsubst sigma (com TBool (dsubst delta r) (dsubst delta r') (csubst delta a) t b))
    (comp_shift sigma c).
Proof.
  pose proof (kan_ok_dsubst sigma _ _ _ _ _ _ _ _ HK) as HK'; cbn [map ty_dsubst] in HK'.
  rewrite !dsubst_comp, csubst_comp in HK'.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK') as Hcom.
  change (ty_dsubst1 _ TBool) with TBool in Hcom.
  assert (HW : wf_ty [] (dctx sigma Delta) TBool) by exact (W_bool _ _ (has_ty_wf_ctx _ _ _ _ Hcom)).
  pose proof (creg_eval (com TBool r r' a T B) _ delta G) as Rc.
  pose proof (proj1 (creg_shift sigma _ Rc)) as Mc.
  cbn [tm_dsubst ty_dsubst]; rewrite !dsubst_comp, csubst_comp.
  change (fun n : nat => dsubst sigma (delta n)) with (dcomp sigma delta) in *.
  pose proof (seq_dcomp_id delta sigma) as Q.
  destruct (dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')) eqn:Eq.
  { (* The boundary: the base. *)
    apply dim_eqb_spec in Eq; rename Eq into Er.
    assert (E0 : dsubst (dcomp (dcomp dvar sigma) delta) r = dsubst (dcomp (dcomp dvar sigma) delta) r')
      by (rewrite !(dsubst_seq _ _ _ Q); exact Er).
    rewrite <- Er in Hcom |- *.
    refine (gnf_tm_eq _ _ _ _ HW (gnf_c0le _ _ _ _ _ _ (Hb sigma)) _).
    - intros [| n]; [exists 0; exact I | exists (S n)]; cbv [comp_shift vshift].
      rewrite (com_at_refl r r' a T B rho delta _ n E0); unfold ceval; apply eval_le; [lia | apply env_le_refl].
    - exact (E_sym _ _ _ _ _ (E_com_refl _ _ TBool _ _ _ _ _ Hcom (Entailment.E_refl _ _))). }
  assert (Er : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r').
  { intros E; rewrite (proj2 (dim_eqb_spec _ _) E) in Eq; discriminate. }
  assert (Er0 : dsubst (dcomp (dcomp dvar sigma) delta) r <> dsubst (dcomp (dcomp dvar sigma) delta) r')
    by (rewrite !(dsubst_seq _ _ _ Q); exact Er).
  destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:Ea.
  { (* The cofibration holds: the tube at the target. *)
    assert (Sa := proj1 (InstanceLaws.decide_csubst _ _) Ea).
    assert (Sa0 : Semantics.sat (dcomp (dcomp dvar sigma) delta) a) by (apply (proj2 (Semantics.sat_ext _ _ _ Q)), Sa).
    pose proof (Ht sigma (dsubst (dcomp sigma delta) r') Sa) as Gt.
    pose proof (E_com_tube _ _ TBool _ _ _ _ _ Hcom (decide_sound _ _ Ea)) as E.
    rewrite tm_dsubst1_dup in E.
    refine (gnf_tm_eq _ _ _ _ HW (gnf_c0le _ _ _ _ _ _ Gt) (E_sym _ _ _ _ _ E)).
    refine (proj1 (s1_tube_c0cof T rho delta G (dcomp dvar sigma) (dscons (dsubst (dcomp (dcomp dvar sigma) delta) r') dvar) _ _ _ _ _ _ _)).
    - apply (seq_trans _ (dcomp dvar (dcomp dvar sigma))); [apply dcomp_seq; intros i; reflexivity |].
      apply (seq_trans _ _ _ (dcomp_id_l _) (dcomp_id_l _)).
    - apply dsubst_seq, Q.
    - reflexivity.
    - intros n; cbv [comp_shift vshift]; exact (com_at_tube r r' a T B rho delta _ n Er0 Sa0). }
  (* Otherwise stuck: the reading at [σ]. *)
  assert (Sa : ~ Semantics.sat (dcomp sigma delta) a).
  { intros H; rewrite (proj2 (InstanceLaws.decide_csubst _ _) H) in Ea; discriminate. }
  refine (gnf_c0le _ _ _ _ (fun m _ => c m sigma) _ _).
  { intros m; exists m; cbv [comp_shift vshift]; exact (creg_rle _ m _ _ Rc (dcomp_id_l sigma)). }
  intros [| n]; [split; [exact I | discriminate] |]; cbn beta.
  rewrite (com_at_stuck r r' a T B rho delta sigma n Er Sa).
  split; [destruct (rstuck_nf (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r') (csubst (dcomp sigma delta) a)
      (eval n T (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta))) (eval n B (cat rho (S n)) delta sigma)) as [-> | (x & ->)]; exact I |].
  intros x; apply (rstuck_nf_of _ _ _ _ _ _ _ _ HK' Ea).
  - intros e y He Ey.
    pose proof (decide_face_shift _ e He) as Hs.
    pose proof (tube_sat _ _ _ _ Hs) as Hsat.
    pose proof (Ht _ (dup (face_mgu e) 0) Hsat) as Gt.
    rewrite tube_ctx, tube_tm.
    destruct (com_tube_le n T rho delta sigma (dup (face_mgu e)) G) as (_ & L).
    destruct (Gt (S n)) as (_ & F); exact (F y (rnfo_le _ _ _ L Ey)).
  - intros y Ey.
    assert (L : rle (eval n B (cat rho (S n)) delta sigma) (ceval B rho delta (S n) sigma))
      by (unfold ceval; apply eval_le; [lia | apply env_le_refl]).
    destruct (Hb sigma (S n)) as (_ & F).
    refine (F y (rnfo_le _ _ _ _ Ey)).
    cbv [comp_shift vshift].
    eapply rle_trans; [exact L | exact (creg_rle _ (S n) _ _ (creg_eval B _ delta G) (seq_sym _ _ (dcomp_id_l sigma)))].
Qed.

End StageBool.

(** * Examples *)

(** [true] between equal dimensions, under the empty tube, reads as itself. *)
Example gnf_com_true rho : cereg rho ->
  gnf [] TBool (com TBool d0 d0 cbot abort ttrue) (ceval (com TBool d0 d0 cbot abort ttrue) rho dvar).
Proof.
  intros G.
  assert (Hc : entails [cbot] cbot) by (apply Entailment.E_hyp; now left).
  assert (HT : has_ty [] [] ttrue TBool) by (apply T_true, C_nil).
  assert (HK : kan_ok [] [] TBool d0 d0 cbot abort ttrue).
  { split; [apply W_bool, (C_nil _) |]; split; [| split].
    - apply T_abort; [exact Hc | apply W_bool, (C_nil _)].
    - exact HT.
    - apply E_sym, E_absurd; [exact Hc | apply T_true, (C_nil _)]. }
  refine (gnf_c0le _ _ _ _ _ _ (gnf_com [] d0 d0 cbot abort ttrue rho dvar abort ttrue G HK _ _ dvar)).
  - intros m; exists m; exact (creg_rle _ m _ _ (creg_eval _ _ _ G) (seq_sym _ _ (dcomp_id_l dvar))).
  - intros sigma x Hs; cbn in Hs; first [discriminate | inversion Hs].
  - intros sigma [| m]; (split; [exact I | intros t Ht; cbn in Ht; try discriminate]).
    injection Ht as <-; exact (nf_true _ _ (Typing.E_refl _ _ _ _ HT)).
Qed.
