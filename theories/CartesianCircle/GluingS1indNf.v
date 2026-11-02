(** The rule of [s1ind] in the semantic judgments of C3's gluing
    relation (GluingSemantic.v), at one stage where the scrutinee's
    reading is a normal form or out of fuel, at every motive, Glue
    types included. A normal form glued at the circle (GluingS1.v) is
    [base], [loop] at a dimension variable, or a neutral the scrutinee
    is related to; at [base] the [s1ind] is glued to the branch's value
    by [E_s1ind_base], at [loop] to the branch at [loop]'s value, a
    path, applied at the dimension, by [E_s1ind_loop], and at a neutral
    to the reflection of the [s1ind] of its readbacks, the branch at
    [loop] read back at a fresh dimension, which the [s1ind] is related
    to by the reification of the motive (GluingReifyTy.v) and of the
    branches (GluingReflection.v). Part (d6d4b1) of C3's Dec
    (docs/plans/c3-dec.md); at every motive since part (l4b) of
    docs/plans/c3-plainness.md.

    Source: Written here, after C3's GluingIf.v, whose rule of [if]
    this follows at the circle's normal forms, and C3's
    NbeSemS1indNe.v, whose branch at [loop] is read back at a fresh
    dimension as here.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingIf, CartesianCircle.EvalStageExt,
    CartesianCircle.Functionality,
    CartesianCircle.S1indReadings,
    CartesianCircle.NfOfInv, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingIf.
From Loquat.CartesianCircle Require Import EvalStageExt Functionality S1indReadings NfOfInv.
Import ListNotations.

(** * Normal forms at the circle *)

(** A term with the normal form [base] equals it. *)
Lemma nf_of_s1_base Gamma u : nf_of Gamma TS1 u tbase -> tm_eq [] Gamma u tbase TS1.
Proof.
  intros H; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & (-> & Hr) & E & _).
  exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ E) Hr).
Qed.

(** A term with the normal form [loop] at a dimension variable equals
    it. *)
Lemma nf_of_s1_loop Gamma u j :
  nf_of Gamma TS1 u (tloop (dvar j)) -> tm_eq [] Gamma u (tloop (dvar j)) TS1.
Proof.
  intros H; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & (i & Ei & -> & Hr) & E & _).
  injection Ei as <-; exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ E) Hr).
Qed.

(** A normal form at the circle that selects no branch and is not a
    composition is neutral. *)
Lemma nf_of_s1_ne Gamma u e :
  nf_of Gamma TS1 u e -> ~ s1sel e -> gs1_head e -> ne_of Gamma u e TS1.
Proof.
  intros H Hs Hh; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & Hr & E & EA).
  pose proof (ty_eq_inv _ _ _ _ EA _ Decision.cof_prime_nil (cof_le_refl _)) as Hd.
  destruct e; cbn in Hr; try contradiction;
    try match goal with Hr : match ?T with _ => _ end |- _ => destruct T; cbn in Hr end;
    try (destruct Hr as [[-> | ->] Hr]; [exfalso; exact Hd | exact (no_conv _ _ _ _ _ _ Hr E EA)]);
    repeat match goal with Hr : exists _, _ |- _ => destruct Hr as [? Hr] end;
    repeat match goal with Hr : _ /\ _ |- _ => destruct Hr as [? Hr] end; subst; exfalso;
    try exact Hd.
  - exact Hh.
  - (* A Glue type off its cofibration. *)
    match goal with Hn : ~ entails [] ?c |- _ =>
      unfold head_eq in Hd; cbn [whd] in Hd; destruct (Decision.entails_dec [] c);
        [contradiction | exact Hd] end.
  - apply Hs; left; reflexivity.
  - apply Hs; right; eexists; reflexivity.
Qed.

(** * The motive's binder *)

(** The variable of the circle, glued to its reading at every stage. *)
Lemma glued_vvar0 Delta : wf_ctx [] (TS1 :: Delta) -> glued SS1 (TS1 :: Delta) TS1 (var 0) vvar0.
Proof.
  intros HD sigma; pose proof (has_ty_dsubst sigma _ _ _ (T_var _ _ _ _ HD (in_here _ _))) as H.
  split; [exact H |]; apply gs1_nf; [exact I |]; apply nf_ne_s1, no_var, H.
Qed.

(** Under the binder of [s1ind]'s motive, whose variable evaluation
    reads as the normal form [var 0], with every value renamed past
    it. *)
Lemma glued_env_motive_s1 phi Gamma Delta tau rho delta :
  glued_env phi Gamma Delta tau rho delta ->
  glued_env phi (TS1 :: Gamma) (TS1 :: Delta) (up tau) (econs vvar0 (renv S rho)) delta.
Proof.
  intros Hg; pose proof (wf_ctx_cons_s1 _ _ (proj1 (proj2 Hg))) as HD'.
  pose proof (glued_env_ren S (TS1 :: Delta) _ _ _ _ _ _ Hg (ren_ok_shift _ _) HD') as Hg'.
  exact (glued_env_cons _ _ _ _ _ _ TS1 (var 0) vvar0 Hg' (vrel_nf _) (glued_vvar0 _ HD')).
Qed.

(** * The branch at [loop] at a fresh dimension *)

(** The body of a glued path abstraction, at a fresh dimension, is
    glued to the path's value applied there. *)
Lemma glued_plam_fresh s Delta T1 t0 t1 l v n :
  shape_skel s = shape_skel (shape_of T1) ->
  glued (SPath s) Delta (TPath T1 t0 t1) (plam l) v ->
  glued s (dshift_ctx Delta) T1 l (fun sigma => vpapp n (v (dcomp sigma dshift)) (sigma 0)).
Proof.
  intros Hs G sigma.
  assert (Hp : has_ty [] (dctx (dcomp sigma dshift) Delta)
    (plam (tm_dsubst (dup (dcomp sigma dshift)) l))
    (TPath (ty_dsubst (dup (dcomp sigma dshift)) T1) (tm_dsubst (dcomp sigma dshift) t0)
       (tm_dsubst (dcomp sigma dshift) t1)))
    by exact (proj1 (G (dcomp sigma dshift))).
  assert (H : forall r m, rglued s (dctx (dcomp sigma dshift) Delta)
    (ty_dsubst1 r (ty_dsubst (dup (dcomp sigma dshift)) T1))
    (papp (plam (tm_dsubst (dup (dcomp sigma dshift)) l)) r) (vpapp m (v (dcomp sigma dshift)) r))
    by exact (proj2 (G (dcomp sigma dshift))).
  clear G; specialize (H (sigma 0) n).
  pose proof (E_path_beta _ _ _ _ _ _ (sigma 0) Hp) as Hb.
  assert (E : forall k, dsubst (dscons (sigma 0) dvar) (dup (dcomp sigma dshift) k) = sigma k)
    by (intros [| k]; [reflexivity |]; cbn; destruct (sigma (S k)); reflexivity).
  unfold ty_dsubst1, tm_dsubst1 in H, Hb; rewrite ty_dsubst_comp in H, Hb;
    rewrite tm_dsubst_comp in Hb; rewrite (ty_dsubst_ext _ _ _ E) in H, Hb;
    rewrite (tm_dsubst_ext _ _ _ E) in Hb.
  rewrite (proj2 (ctx_dsubst_shift1 sigma (dcomp sigma dshift) [] Delta (fun k => eq_refl))).
  refine (rglued_tm_eq _ _ _ _ _ _ _ H Hb (proj2 (tm_eq_has_ty _ _ _ _ _ Hb))).
  now rewrite shape_skel_of_dsubst.
Qed.

Lemma vrel_path_fresh n v :
  vrel v v -> vrel (fun sigma => vpapp n (v (dcomp sigma dshift)) (sigma 0))
                (fun sigma => vpapp n (v (dcomp sigma dshift)) (sigma 0)).
Proof.
  intros Hv sigma sigma' E; cbn beta; rewrite (E 0).
  apply (proj1 (proj2 (proj2 (proj2 (eval_vrel n))))), Hv.
  intros k; unfold dcomp; cbn; apply E.
Qed.

(** * Readings of [s1ind] *)

Lemma vs1ind_bot n C rho delta wb wl x :
  x dvar = RBot -> vs1ind (S n) C rho delta wb wl x = RBot.
Proof. intros E; simpl; rewrite E; reflexivity. Qed.

(** At a normal form that selects no branch, the reflection of the
    [s1ind] of the readbacks, where they are defined. *)
Lemma vs1ind_nsel n C rho delta wb wl x e : ~ s1sel e -> x dvar = RNf e ->
  vs1ind (S n) C rho delta wb wl x =
  match readback_ty n C (econs vvar0 (renv S rho)) delta,
        readback n C (econs vbase rho) delta wb,
        readback n C (econs vloop0 (venv dshift rho)) (dcomp dshift delta)
          (fun sigma => vpapp n (wl (dcomp sigma dshift)) (sigma 0)) with
  | Some TC, Some tb, Some tl => rreflect C (econs x rho) delta (s1ind TC tb tl e)
  | _, _, _ => RBot
  end.
Proof.
  intros He E; simpl; rewrite E.
  destruct e; try reflexivity; try (exfalso; apply He; left; reflexivity).
  destruct d; try reflexivity; exfalso; apply He; right; eexists; reflexivity.
Qed.

(** * One stage *)

(** The branches of an [s1ind] at the motive [C0], glued to [wb] and
    [wl], at one stage. *)
Definition s1ind_branches s Delta C0 b0 l0 wb wl : Prop :=
  has_ty [] Delta b0 (ty_subst1 tbase C0) /\
  has_ty [] (dshift_ctx Delta) l0 (ty_subst1 (tloop (dvar 0)) (ty_dshift C0)) /\
  tm_eq [] Delta (tm_dsubst1 d0 l0) b0 (ty_subst1 tbase C0) /\
  tm_eq [] Delta (tm_dsubst1 d1 l0) b0 (ty_subst1 tbase C0) /\
  glued s Delta (ty_subst1 tbase C0) b0 wb /\ vrel wb wb /\
  glued (SPath s) Delta (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C0)) b0 b0) (plam l0) wl /\
  vrel wl wl.

Section Stage.

Variables (s : shape) (Delta : list ty) (C0 : ty) (b0 l0 : tm)
  (C : ty) (rho : nat -> val) (delta : stage) (wb wl : val).

Local Notation T1 := (ty_subst1 (tloop (dvar 0)) (ty_dshift C0)).

Hypotheses (Hs : shape_skel s = shape_skel (shape_of C0))
  (HD : wf_ctx [] Delta) (HC : wf_ty [] (TS1 :: Delta) C0)
  (HB : s1ind_branches s Delta C0 b0 l0 wb wl)
  (GCv : glued_ty s (TS1 :: Delta) C0 C (econs vvar0 (renv S rho)) delta)
  (GCb : glued_ty s Delta (ty_subst1 tbase C0) C (econs vbase rho) delta)
  (GCl : glued_ty s (dshift_ctx Delta) T1 C (econs vloop0 (venv dshift rho)) (dcomp dshift delta)).

Lemma rglued_s1ind_nf n x0 x :
  glued SS1 Delta TS1 x0 x -> glued_ty s Delta (ty_subst1 x0 C0) C (econs x rho) delta ->
  (forall r r' a t u, x dvar <> RHcom r r' a t u) ->
  rglued s Delta (ty_subst1 x0 C0) (s1ind C0 b0 l0 x0) (vs1ind n C rho delta wb wl x).
Proof.
  intros Gx GCx Hx; destruct HB as (Hb & Hl & Hl0 & Hl1 & Gb & Rb & Gl & Rl).
  pose proof (Gx dvar) as G0; rewrite dctx_id, tm_dsubst_id in G0; destruct G0 as [Hx0 Gs].
  cbn [ty_dsubst] in Hx0, Gs.
  pose proof (T_s1ind [] Delta C0 b0 l0 x0 HC Hb Hl Hl0 Hl1 Hx0) as Hty.
  assert (Hsx : forall w, shape_skel s = shape_skel (shape_of (ty_subst1 w C0)))
    by (intros w; rewrite shape_of_subst1; exact Hs).
  destruct n as [| n]; [apply rglued_bot; [symmetry; apply Hsx | exact Hty] |].
  (* A branch, where the scrutinee equals [c]. *)
  assert (Hbranch : forall c v w, tm_eq [] Delta x0 c TS1 -> rglued s Delta (ty_subst1 c C0) v w ->
    tm_eq [] Delta (s1ind C0 b0 l0 c) v (ty_subst1 c C0) ->
    rglued s Delta (ty_subst1 x0 C0) (s1ind C0 b0 l0 x0) w).
  { intros c v w Huc Hv Hred.
    pose proof (ty_eq_subst1_arg _ _ _ _ _ _ HD HC (proj2 (tm_eq_has_ty _ _ _ _ _ Huc))
      (E_sym _ _ _ _ _ Huc)) as Hty'.
    refine (rglued_tm_eq _ _ _ _ _ _ (Hsx _) (rglued_conv _ _ _ _ _ _ _ (Hsx _) (Hsx _) Hv Hty')
      _ Hty).
    apply E_sym; eapply E_trans;
      [apply E_s1ind; [exact Hty | exact (TE_refl _ _ _ HC) | exact (E_refl _ _ _ _ Hb)
         | exact (E_refl _ _ _ _ Hl) | exact Huc] |].
    exact (E_conv _ _ _ _ _ _ Hred Hty'). }
  clear Gx; destruct (x dvar) as [e | | | | | | r r' a t u |] eqn:Ea; inversion Gs; subst.
  2: exfalso; eapply Hx; reflexivity.
  2: rewrite (vs1ind_bot _ _ _ _ _ _ _ Ea); apply rglued_bot; [symmetry; apply Hsx | exact Hty].
  assert (Hk : s1sel e \/ ~ s1sel e).
  { unfold s1sel; destruct e; try (right; intros [H | (j & H)]; discriminate);
      try (left; left; reflexivity); destruct d; try (left; right; eexists; reflexivity);
      right; intros [H | (j & H)]; discriminate. }
  destruct Hk as [[-> | (j & ->)] | Hk].
  - (* [base] *)
    rewrite (vs1ind_base _ _ _ _ _ _ _ Ea).
    apply (Hbranch tbase b0); [exact (nf_of_s1_base _ _ H3) | |].
    + pose proof (Gb dvar) as R; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in R; exact R.
    + apply E_s1ind_base, T_s1ind;
        [exact HC | exact Hb | exact Hl | exact Hl0 | exact Hl1 | apply T_base, HD].
  - (* [loop] at a dimension variable *)
    rewrite (vs1ind_loop _ _ _ _ _ _ _ _ Ea).
    pose proof (Gl dvar) as R; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in R.
    destruct R as [Hp R]; specialize (R (dvar j) n).
    pose proof (E_path_beta _ _ _ _ _ _ (dvar j) Hp) as Hpb.
    assert (ET : ty_dsubst1 (dvar j) T1 = ty_subst1 (tloop (dvar j)) C0)
      by (rewrite ty_dsubst1_subst1, ty_dsubst1_shift; reflexivity).
    rewrite ET in R, Hpb.
    apply (Hbranch (tloop (dvar j)) (papp (plam l0) (dvar j)));
      [exact (nf_of_s1_loop _ _ _ H3) | exact R |].
    eapply E_trans; [| exact (E_sym _ _ _ _ _ Hpb)].
    apply E_s1ind_loop, T_s1ind;
      [exact HC | exact Hb | exact Hl | exact Hl0 | exact Hl1 | apply T_loop, HD].
  - (* A neutral scrutinee: the [s1ind] of the readbacks. *)
    rewrite (vs1ind_nsel _ _ _ _ _ _ _ _ Hk Ea).
    destruct (readback_ty n C _ delta) as [TC |] eqn:EC;
      [| apply rglued_bot; [symmetry; apply Hsx | exact Hty]].
    destruct (readback n C (econs vbase rho) delta wb) as [tb |] eqn:Eb;
      [| apply rglued_bot; [symmetry; apply Hsx | exact Hty]].
    destruct (readback n C (econs vloop0 (venv dshift rho)) _ _) as [tl |] eqn:El;
      [| apply rglued_bot; [symmetry; apply Hsx | exact Hty]].
    assert (HsT : shape_skel s = shape_skel (shape_of T1))
      by (rewrite shape_of_subst1; unfold ty_dshift; rewrite shape_skel_of_dsubst; exact Hs).
    pose proof (glued_reify_ty _ _ _ _ _ _ _ _ Hs GCv EC) as HCn.
    pose proof (glued_reify _ _ _ _ _ _ _ _ _ _ (Hsx _) GCb Gb Rb Eb) as Nb.
    pose proof (glued_reify _ _ _ _ _ _ _ _ _ _ HsT GCl (glued_plam_fresh _ _ _ _ _ _ _ n HsT Gl)
      (vrel_path_fresh n _ Rl) El) as Nl.
    exact (rglued_reflect _ _ _ _ _ _ _ _ (Hsx _) GCx
      (no_s1ind _ _ _ _ _ _ _ _ _ Hty HCn (nf_of_s1_ne _ _ _ H3 Hk H0) Nb Nl)).
Qed.

End Stage.
