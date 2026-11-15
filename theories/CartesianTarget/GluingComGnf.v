(** Composition in the relation of C5's gluing family (Gluing.v) at the
    types whose clause is [bool]'s, [gnf]: the natural numbers, the empty
    type and unit. At a type that no substitution of dimensions moves and
    whose stuck compositions read normal forms of themselves, a
    composition whose tube and base are related is related at every stage
    ([gnf_com_at]), by [bool]'s proof: it reads its base along a trivial
    direction, its tube at the target where its cofibration holds, and
    otherwise its stuck reading. So at the natural numbers
    ([gnf_com_nat], by GluingComNat.v's [rcom_nat_nf_of]) and the empty
    type ([gnf_com_empty], whose stuck reading is the neutral composition);
    a composition at unit reads [tstar] ([gnf_com_unit]). A part of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingComBool.v ([gnf_com] at
    [bool], whose proof [gnf_com_at] states over the type). C4 has none of
    the three types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export GluingKan.
From Loquat.CartesianTarget Require Import GluingComNat Presupposition GluingReifyS1 NbeRcomNat NbeKanS1Read.
From Loquat.CartesianTarget Require NbeStageCases.
Import ListNotations.

(** * A type whose clause is [bool]'s *)

Section StageAt.

(** A type [X] that no substitution of dimensions moves, and the reading [stuck] of
    its stuck compositions, which reads normal forms of the composition. *)
Variables (X : ty) (stuck : dim -> dim -> cof -> val -> rd -> rd).
Hypotheses (HXs : forall sigma, ty_dsubst sigma X = X)
  (HXw : forall Gamma, wf_ctx [] Gamma -> wf_ty [] Gamma X)
  (Hev : forall n r r' a t b rho delta sigma, eval (S n) (com X r r' a t b) rho delta sigma =
     let d := dcomp sigma delta in
     let T := eval n t (venv dshift (venv sigma rho)) (dup d) in
     if dim_eqb (dsubst d r) (dsubst d r') then eval n b rho delta sigma
     else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
     else stuck (dsubst d r) (dsubst d r') (csubst d a) T (eval n b rho delta sigma))
  (Hsn : forall r r' a tv bv, rnormal (stuck r r' a tv bv))
  (Hso : forall Delta r r' a t b tv bv, kan_ok [] Delta X r r' a t b -> decide [] a = false ->
     (forall C n, In C (nf (cshift (ccanon a))) -> clause_ok C = true -> rnfo (tv (face_mgu C)) = Some n ->
        nf_of (dctx (face_mgu C) (dshift_ctx Delta)) X (tm_dsubst (face_mgu C) t) n) ->
     (forall n, rnfo bv = Some n -> nf_of Delta X b n) ->
     forall x, rnfo (stuck r r' a tv bv) = Some x -> nf_of Delta X (com X r r' a t b) x).

(** One composition, whose tube and base are related at [X]. *)
Variables (Delta : list ty) (r r' : dim) (a : cof) (T B : tm) (rho : cenv) (delta : stage) (t b : tm).
Hypotheses (G : cereg rho)
  (HK : kan_ok [] Delta X (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     gnf (dctx sigma Delta) X (tm_dsubst (dscons x sigma) t) (ctube T rho delta sigma x))
  (Hb : forall sigma, gnf (dctx sigma Delta) X (tm_dsubst sigma b) (comp_shift sigma (ceval B rho delta))).

Local Notation c := (ceval (com X r r' a T B) rho delta).

Lemma com_x_at_refl sigma n : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
  c (S n) sigma = eval n B (cat rho (S n)) delta sigma.
Proof.
  intros E; unfold ceval; rewrite Hev; cbv zeta.
  rewrite E, (proj2 (dim_eqb_spec _ _) eq_refl); reflexivity.
Qed.

Lemma com_x_at_tube sigma n : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  Semantics.sat (dcomp sigma delta) a ->
  c (S n) sigma = eval n T (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta))
                    (dscons (dsubst (dcomp sigma delta) r') dvar).
Proof.
  intros Er Ea; unfold ceval; rewrite Hev; cbv zeta.
  destruct (dim_eqb _ _) eqn:E; [apply dim_eqb_spec in E; contradiction |].
  rewrite (proj2 (NbeStageCases.decide_csat _ _) Ea); reflexivity.
Qed.

Lemma com_x_at_stuck sigma n : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  ~ Semantics.sat (dcomp sigma delta) a ->
  c (S n) sigma = stuck (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
    (csubst (dcomp sigma delta) a)
    (eval n T (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)))
    (eval n B (cat rho (S n)) delta sigma).
Proof.
  intros Er Ea; unfold ceval; rewrite Hev; cbv zeta.
  destruct (dim_eqb _ _) eqn:E; [apply dim_eqb_spec in E; contradiction |].
  destruct (decide [] _) eqn:D; [apply NbeStageCases.decide_csat in D; contradiction |].
  reflexivity.
Qed.

(** The composition is related at [X] at every stage. *)
Theorem gnf_com_at sigma :
  gnf (dctx sigma Delta) X (tm_dsubst sigma (com X (dsubst delta r) (dsubst delta r') (csubst delta a) t b))
    (comp_shift sigma c).
Proof.
  pose proof (kan_ok_dsubst sigma _ _ _ _ _ _ _ _ HK) as HK'; cbn [map] in HK'.
  rewrite HXs, !dsubst_comp, csubst_comp in HK'.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK') as Hcom.
  assert (HW : wf_ty [] (dctx sigma Delta) X) by exact (HXw _ (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Hcom)).
  pose proof (creg_eval (com X r r' a T B) _ delta G) as Rc.
  cbn [tm_dsubst]; rewrite HXs, !dsubst_comp, csubst_comp.
  change (fun n : nat => dsubst sigma (delta n)) with (dcomp sigma delta) in *.
  pose proof (seq_dcomp_id delta sigma) as Q.
  destruct (dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')) eqn:Eq.
  { (* The boundary: the base. *)
    apply dim_eqb_spec in Eq; rename Eq into Er.
    assert (E0 : dsubst (dcomp (dcomp dvar sigma) delta) r = dsubst (dcomp (dcomp dvar sigma) delta) r')
      by (rewrite !(dsubst_seq _ _ _ Q); exact Er).
    rewrite <- Er in Hcom |- *.
    refine (gnf_conv _ _ _ _ _ _ (gnf_c0le _ _ _ _ _ _ (Hb sigma)) (TE_refl _ _ _ HW) _).
    - intros [| n]; [exists 0; exact I | exists (S n)]; cbv [comp_shift vshift].
      rewrite (com_x_at_refl _ n E0); unfold ceval; apply eval_le; [lia | apply env_le_refl].
    - pose proof (E_com_refl _ _ X _ _ _ _ _ Hcom (CartesianInterval_Conj.Entailment.E_refl _ _)) as E.
      unfold ty_dsubst1 in E; rewrite HXs in E; exact (E_sym _ _ _ _ _ E). }
  assert (Er : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r').
  { intros E; rewrite (proj2 (dim_eqb_spec _ _) E) in Eq; discriminate. }
  assert (Er0 : dsubst (dcomp (dcomp dvar sigma) delta) r <> dsubst (dcomp (dcomp dvar sigma) delta) r')
    by (rewrite !(dsubst_seq _ _ _ Q); exact Er).
  destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:Ea.
  { (* The cofibration holds: the tube at the target. *)
    assert (Sa := proj1 (NbeStageCases.decide_csat _ _) Ea).
    assert (Sa0 : Semantics.sat (dcomp (dcomp dvar sigma) delta) a) by (apply (proj2 (Semantics.sat_ext _ _ _ Q)), Sa).
    pose proof (Ht sigma (dsubst (dcomp sigma delta) r') Sa) as Gt.
    pose proof (E_com_tube _ _ X _ _ _ _ _ Hcom (decide_sound _ _ Ea)) as E.
    rewrite tm_dsubst1_dup in E; unfold ty_dsubst1 in E; rewrite HXs in E.
    refine (gnf_conv _ _ _ _ _ _ (gnf_c0le _ _ _ _ _ _ Gt) (TE_refl _ _ _ HW) (E_sym _ _ _ _ _ E)).
    refine (proj1 (s1_tube_c0cof T rho delta G (dcomp dvar sigma) (dscons (dsubst (dcomp (dcomp dvar sigma) delta) r') dvar) _ _ _ _ _ _ _)).
    - apply (seq_trans _ (dcomp dvar (dcomp dvar sigma))); [apply dcomp_seq; intros i; reflexivity |].
      apply (seq_trans _ _ _ (dcomp_id_l _) (dcomp_id_l _)).
    - apply dsubst_seq, Q.
    - reflexivity.
    - intros n; cbv [comp_shift vshift]; exact (com_x_at_tube _ n Er0 Sa0). }
  (* Otherwise stuck: the reading at [σ]. *)
  assert (Sa : ~ Semantics.sat (dcomp sigma delta) a).
  { intros H; rewrite (proj2 (NbeStageCases.decide_csat _ _) H) in Ea; discriminate. }
  refine (gnf_c0le _ _ _ _ (fun m _ => c m sigma) _ _).
  { intros m; exists m; cbv [comp_shift vshift]; exact (creg_rle _ m _ _ Rc (dcomp_id_l sigma)). }
  intros [| n]; [split; [exact I | discriminate] |]; cbn beta.
  rewrite (com_x_at_stuck sigma n Er Sa).
  split; [apply Hsn |].
  intros x; apply (Hso _ _ _ _ _ _ _ _ HK' Ea).
  - intros C y HC Hok Ey.
    pose proof (decide_face_shift _ C HC Hok) as Hs.
    pose proof (tube_sat _ _ _ _ Hs) as Hsat.
    pose proof (Ht _ (face_mgu C 0) Hsat) as Gt.
    rewrite tube_ctx, tube_tm.
    destruct (com_tube_le n T rho delta sigma (face_mgu C) G) as (_ & L).
    destruct (Gt (S n)) as (_ & F); exact (F y (rnfo_le _ _ L _ Ey)).
  - intros y Ey.
    assert (L : rle (eval n B (cat rho (S n)) delta sigma) (ceval B rho delta (S n) sigma))
      by (unfold ceval; apply eval_le; [lia | apply env_le_refl]).
    destruct (Hb sigma (S n)) as (_ & F).
    refine (F y (rnfo_le _ _ _ _ Ey)).
    cbv [comp_shift vshift].
    eapply rle_trans; [exact L | exact (creg_rle _ (S n) _ _ (creg_eval B _ delta G) (seq_sym _ _ (dcomp_id_l sigma)))].
Qed.

End StageAt.

(** * The natural numbers *)

Lemma rstuck_nat_normal r r' a tv bv : rnormal (rstuck_nat r r' a tv bv).
Proof. destruct (rstuck_nat_nf r r' a tv bv) as [-> | (x & ->)]; exact I. Qed.

Lemma rstuck_nat_nf_of Delta r r' a t b tv bv : kan_ok [] Delta TNat r r' a t b -> decide [] a = false ->
  (forall C n, In C (nf (cshift (ccanon a))) -> clause_ok C = true -> rnfo (tv (face_mgu C)) = Some n ->
     nf_of (dctx (face_mgu C) (dshift_ctx Delta)) TNat (tm_dsubst (face_mgu C) t) n) ->
  (forall n, rnfo bv = Some n -> nf_of Delta TNat b n) ->
  forall x, rnfo (rstuck_nat r r' a tv bv) = Some x -> nf_of Delta TNat (com TNat r r' a t b) x.
Proof.
  intros HK Ea Ht Hb x Hx; unfold rstuck_nat in Hx.
  destruct (rnfo bv) as [bn |] eqn:Ebn; [| discriminate].
  destruct (rcom_nat _ _ _ _ bn) as [y |] eqn:Ey; cbn in Hx; [injection Hx as <- | discriminate].
  exact (rcom_nat_nf_of Delta r r' a Ea bn t b _ y HK Ht (Hb _ eq_refl) Ey).
Qed.

Definition gnf_com_nat := gnf_com_at TNat rstuck_nat (fun _ => eq_refl) (fun _ H => W_nat _ _ H)
  eval_com_nat rstuck_nat_normal rstuck_nat_nf_of.

(** * The empty type *)

Lemma rstuck_empty_normal r r' a tv bv : rnormal (rstuck_empty r r' a tv bv).
Proof. unfold rstuck_empty; destruct (rnfo bv); [destruct (rcom_stuck _ _ _ _ _ _) |]; exact I. Qed.

Lemma rstuck_empty_nf_of Delta r r' a t b tv bv : kan_ok [] Delta TEmpty r r' a t b -> decide [] a = false ->
  (forall C n, In C (nf (cshift (ccanon a))) -> clause_ok C = true -> rnfo (tv (face_mgu C)) = Some n ->
     nf_of (dctx (face_mgu C) (dshift_ctx Delta)) TEmpty (tm_dsubst (face_mgu C) t) n) ->
  (forall n, rnfo bv = Some n -> nf_of Delta TEmpty b n) ->
  forall x, rnfo (rstuck_empty r r' a tv bv) = Some x -> nf_of Delta TEmpty (com TEmpty r r' a t b) x.
Proof.
  intros HK Ea Ht Hb x Hx; unfold rstuck_empty, rcom_stuck in Hx.
  destruct (rnfo bv) as [bn |] eqn:Ebn; [| discriminate].
  destruct (rsys _ _) as [s |] eqn:Es; cbn in Hx; [injection Hx as <- | discriminate].
  apply nf_ne_empty, no_com_empty; [exact (has_ty_kan _ _ _ _ _ _ _ _ HK) | exact (proj1 (ccanon_entails a Ea)) |
    exact (proj2 (ccanon_entails a Ea)) | exact (rsys_nfsys _ TEmpty _ _ _ _ Ht Es) | exact (Hb _ eq_refl)].
Qed.

Definition gnf_com_empty := gnf_com_at TEmpty rstuck_empty (fun _ => eq_refl) (fun _ H => W_empty _ _ H)
  eval_com_empty rstuck_empty_normal rstuck_empty_nf_of.

(** * Unit *)

Theorem gnf_com_unit Delta r r' a T B rho delta t b :
  kan_ok [] Delta TUnit (dsubst delta r) (dsubst delta r') (csubst delta a) t b ->
  forall sigma, gnf (dctx sigma Delta) TUnit
    (tm_dsubst sigma (com TUnit (dsubst delta r) (dsubst delta r') (csubst delta a) t b))
    (comp_shift sigma (ceval (com TUnit r r' a T B) rho delta)).
Proof.
  intros HK sigma [| m]; (split; [exact I | intros x Hx; cbn in Hx; try discriminate]).
  injection Hx as <-; apply nf_star.
  pose proof (kan_ok_dsubst sigma _ _ _ _ _ _ _ _ HK) as HK'.
  exact (has_ty_kan _ _ _ _ _ _ _ _ HK').
Qed.
