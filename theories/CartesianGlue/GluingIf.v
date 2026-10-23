(** The rule of [if] in the semantic judgments of C2's gluing relation
    (GluingSemantic.v), for a motive free of Glue types (Plain.v). The
    scrutinee's value read at the identity stage is out of fuel or a
    normal form the scrutinee is related to (Gluing.v); at [true] or
    [false] the [if] is glued to the branch's value, by its computation
    rule, and at any other normal form, which is then neutral, to the
    reflection of the [if] of its readbacks, which the [if] is related
    to by the reification of the motive (GluingReifyTy.v) and of the
    branches (GluingReflection.v). Part (d6c5b) of C2's Dec
    (docs/plans/c2-dec.md).

    Source: Written here, following C1c's GluingIf.v
    (CartesianPiSigma), after Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §7.4
    (Definition 7.5, the semantic judgments, p. 36), with C1c's
    departures. Departures from C1c: the motive is free of Glue types,
    since readback loses a Glue type's parts (docs/plans/c2-dec.md,
    "Why plain terms"); the neutral [if] is related to its normal form
    by [no_if] rather than equal to a typed one; and a normal form at
    [bool] is inverted by [nf_of_inv] (NfOfInv.v) to a constant the
    scrutinee equals or a neutral it is related to.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.GluingSemantic, CartesianGlue.GluingReflection,
    CartesianGlue.GluingReifyTy, CartesianGlue.EvalStageExt,
    CartesianGlue.IfReadings, CartesianGlue.Functionality,
    CartesianGlue.Injectivity, CartesianGlue.NfOfInv, CartesianGlue.Plain,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export GluingSemantic GluingReflection GluingReifyTy.
From Loquat.CartesianGlue Require Import EvalStageExt IfReadings Functionality Injectivity
  NfOfInv Plain.
Import ListNotations.

(** Close a goal that an instance of a type has the type's skeleton. *)
Local Ltac skel := repeat rewrite ?shape_of_subst1, ?shape_of_subst, ?shape_of_ren,
  ?shape_skel_of_dsubst; reflexivity.

(** * Normal forms at [bool] *)

(** A normal form at [bool] other than a constant is neutral. *)
Lemma nf_of_bool_ne Gamma u c :
  nf_of Gamma TBool u c -> c <> ttrue -> c <> tfalse -> ne_of Gamma u c TBool.
Proof.
  intros H Ht Hf; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & Hr & E & EA).
  destruct c; cbn in Hr; try (destruct Hr as [-> Hr]; exact (no_conv _ _ _ _ _ _ Hr E EA));
    try contradiction;
    pose proof (ty_eq_inv _ _ _ _ EA _ Decision.cof_prime_nil (cof_le_refl _)) as Hh.
  1-2: destruct Hr as (A1 & B1 & -> & _); exfalso; exact Hh.
  destruct Hr as (A1 & a0 & a1 & -> & _); exfalso; exact Hh.
  destruct Hr as (c0 & T & f & B & es & -> & _ & _ & Hn & _).
  unfold head_eq in Hh; cbn [whd] in Hh; exfalso.
  destruct (Decision.entails_dec [] c0); [contradiction | exact Hh].
Qed.

(** A normal form at [bool] that is a constant equals the term. *)
Lemma nf_of_bool_const Gamma u c :
  nf_of Gamma TBool u c -> c = ttrue \/ c = tfalse -> tm_eq [] Gamma u c TBool.
Proof.
  intros H Hc; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & Hr & E & EA).
  destruct Hc as [-> | ->]; cbn in Hr; destruct Hr as [-> Hr];
    exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ E) Hr).
Qed.

(** A normal form fixed by substitutions of dimensions, related to
    itself at every stage, is glued to itself at [bool]. *)
Lemma glued_nf_closed Delta c :
  (forall sigma, tm_dsubst sigma c = c) ->
  (forall sigma, nf_of (dctx sigma Delta) TBool c c) ->
  glued SBool Delta TBool c (fun _ => RNf c).
Proof.
  intros Hc Hn sigma; rewrite Hc; split; [exact (nf_of_typed _ _ _ _ (Hn sigma)) |].
  split; [exact I |]; intros t E; injection E as <-; exact (Hn sigma).
Qed.

(** Under the binder of [if]'s motive, whose variable evaluation reads
    as the normal form [var 0], with every value renamed past it. *)
Lemma glued_env_motive phi Gamma Delta tau rho delta :
  glued_env phi Gamma Delta tau rho delta ->
  glued_env phi (TBool :: Gamma) (TBool :: Delta) (up tau) (econs vvar0 (renv S rho)) delta.
Proof.
  intros Hg; pose proof (wf_ctx_cons_bool _ _ (proj1 (proj2 Hg))) as HD'.
  pose proof (glued_env_ren S (TBool :: Delta) _ _ _ _ _ _ Hg (ren_ok_shift _ _) HD') as Hg'.
  refine (glued_env_cons _ _ _ _ _ _ TBool (var 0) vvar0 Hg' (vrel_nf _) _).
  apply (glued_nf_closed _ _ (fun _ => eq_refl)); intros sigma; apply nf_ne, no_var.
  exact (has_ty_dsubst sigma _ _ _ (T_var _ _ _ _ HD' (in_here _ _))).
Qed.

(** The constants, glued to themselves. *)
Lemma glued_const Delta c : wf_ctx [] Delta -> c = ttrue \/ c = tfalse ->
  glued SBool Delta TBool c (fun _ => RNf c).
Proof.
  intros HD Hc; apply glued_nf_closed; [destruct Hc as [-> | ->]; reflexivity |].
  intros sigma; pose proof (wf_ctx_dsubst sigma _ HD) as HD'.
  destruct Hc as [-> | ->]; [apply nf_true | apply nf_false]; apply E_refl;
    [apply T_true | apply T_false]; exact HD'.
Qed.

(** * The rule of [if] *)

Lemma glued_T_if phi Gamma C u v1 v2 :
  gfree C ->
  wf_ty phi (TBool :: Gamma) C -> has_ty phi Gamma u TBool ->
  has_ty phi Gamma v1 (ty_subst1 ttrue C) -> has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
  glued_wf_ty phi (TBool :: Gamma) C -> glued_has_ty phi Gamma u TBool ->
  glued_has_ty phi Gamma v1 (ty_subst1 ttrue C) ->
  glued_has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
  glued_has_ty phi Gamma (tif C u v1 v2) (ty_subst1 u C).
Proof.
  intros Hfree HC Hu Hv1 Hv2 GC Gu G1 G2.
  pose proof (T_if _ _ _ _ _ _ HC Hu Hv1 Hv2) as Hif0.
  apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_at_bot _ _ _ _ _ _ _ _ _ Hg Hif0) |].
  pose proof Hg as (_ & HD & Hr & _).
  destruct (eval_vrel n) as (Hev & _ & _ & _ & Hvif & _).
  pose proof (Hev u rho rho delta delta Hr (seq_refl _)) as Hbr.
  pose proof (Hev v1 rho rho delta delta Hr (seq_refl _)) as Hw1r.
  pose proof (Hev v2 rho rho delta delta Hr (seq_refl _)) as Hw2r.
  (* The value at the identity stage. *)
  eapply rglued_req.
  { apply rrel_req; cbn [eval].
    exact (Hvif C _ rho _ delta _ _ _ _ _ _ Hr (fun i => dsubst_id _) Hbr Hw1r Hw2r). }
  (* The judgments at the glued substitution. *)
  pose proof (glued_env_motive _ _ _ _ _ _ Hg) as HgM.
  pose proof (glued_env_wf_ty _ _ _ _ _ _ HgM _ HC) as HC'.
  pose proof (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Hu) as Hu'.
  pose proof (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Hv1) as Hv1'.
  pose proof (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Hv2) as Hv2'.
  pose proof (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Hif0) as Hif.
  pose proof (G1 _ _ _ _ Hg n) as G1'; pose proof (G2 _ _ _ _ Hg n) as G2'.
  rewrite ty_dsubst_subst1, ty_subst_subst1 in Hv1', Hv2', Hif, G1', G2' |- *.
  rewrite shape_of_subst1 in G1', G2' |- *.
  cbn [tm_dsubst tm_subst] in Hv1', Hv2', Hif, G1', G2' |- *.
  set (C0 := ty_subst (up tau) (ty_dsubst delta C)) in *.
  assert (Hs : forall w, shape_skel (shape_of C) = shape_skel (shape_of (ty_subst1 w C0)))
    by (intros w; unfold C0; skel).
  (* The motive's closures. *)
  pose proof (Gu _ _ _ _ Hg n) as Gub.
  pose proof (GC _ _ _ _ (glued_env_cons _ _ _ _ _ _ TBool _ _ Hg Hbr Gub)) as GT.
  pose proof (GC _ _ _ _ HgM) as GM.
  pose proof (GC _ _ _ _ (glued_env_cons _ _ _ _ _ _ TBool _ _ Hg (vrel_nf ttrue)
    (glued_const _ _ HD (or_introl eq_refl)))) as GT1.
  pose proof (GC _ _ _ _ (glued_env_cons _ _ _ _ _ _ TBool _ _ Hg (vrel_nf tfalse)
    (glued_const _ _ HD (or_intror eq_refl)))) as GT2.
  rewrite <- ty_subst1_up in GT, GT1, GT2.
  (* A branch, where the scrutinee equals a constant [c]. *)
  assert (Hbranch : forall c v w,
    tm_eq [] Delta (tm_subst tau (tm_dsubst delta u)) c TBool ->
    rglued (shape_of C) Delta (ty_subst1 c C0) v w ->
    tm_eq [] Delta
      (tif C0 c (tm_subst tau (tm_dsubst delta v1)) (tm_subst tau (tm_dsubst delta v2)))
      v (ty_subst1 c C0) ->
    rglued (shape_of C) Delta (ty_subst1 (tm_subst tau (tm_dsubst delta u)) C0)
      (tif C0 (tm_subst tau (tm_dsubst delta u))
         (tm_subst tau (tm_dsubst delta v1)) (tm_subst tau (tm_dsubst delta v2))) w).
  { intros c v w Huc Hv Hred.
    pose proof (ty_eq_subst1_arg _ _ _ _ _ _ HD HC' (proj2 (tm_eq_has_ty _ _ _ _ _ Huc))
      (E_sym _ _ _ _ _ Huc)) as Hty.
    refine (rglued_tm_eq _ _ _ _ _ _ (Hs _)
      (rglued_conv _ _ _ _ _ _ _ (Hs _) (Hs _) Hv Hty) _ Hif).
    apply E_sym; eapply E_trans;
      [apply E_if; [exact (TE_refl _ _ _ HC') | exact Huc | exact (E_refl _ _ _ _ Hv1')
         | exact (E_refl _ _ _ _ Hv2')] |].
    exact (E_conv _ _ _ _ _ _ Hred Hty). }
  destruct n as [| m].
  { apply rglued_bot; [symmetry; apply Hs | exact Hif]. }
  pose proof (Gub dvar) as Gu0; rewrite dctx_id, tm_dsubst_id in Gu0.
  destruct Gu0 as (_ & Hn & Hc).
  destruct (eval (S m) u rho delta dvar) as [c | | | | | |] eqn:Eb; try contradiction.
  2: { replace (vif (S m) C rho delta _ _ _) with RBot by (cbn [vif]; now rewrite Eb).
       apply rglued_bot; [symmetry; apply Hs | exact Hif]. }
  pose proof (Hc c eq_refl) as Hnc.
  assert (Hk : c = ttrue \/ c = tfalse \/ (c <> ttrue /\ c <> tfalse))
    by (destruct c; try (left; reflexivity); try (right; left; reflexivity);
        right; right; split; discriminate).
  destruct Hk as [-> | [-> | Hk]].
  - rewrite (vif_true _ _ _ _ _ _ _ Eb).
    apply (Hbranch ttrue (tm_subst tau (tm_dsubst delta v1)));
      [exact (nf_of_bool_const _ _ _ Hnc (or_introl eq_refl)) | |].
    + pose proof (G1' dvar) as R; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in R; exact R.
    + apply E_if_true, T_if; [exact HC' | apply T_true, HD | exact Hv1' | exact Hv2'].
  - rewrite (vif_false _ _ _ _ _ _ _ Eb).
    apply (Hbranch tfalse (tm_subst tau (tm_dsubst delta v2)));
      [exact (nf_of_bool_const _ _ _ Hnc (or_intror eq_refl)) | |].
    + pose proof (G2' dvar) as R; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in R; exact R.
    + apply E_if_false, T_if; [exact HC' | apply T_false, HD | exact Hv1' | exact Hv2'].
  - (* A neutral scrutinee: the [if] of the readbacks. *)
    destruct (vif_nf m C rho delta _ (eval (S m) v1 rho delta) (eval (S m) v2 rho delta) c Eb)
      as [[E _] | [[E _] | ->]]; [now destruct Hk | now destruct Hk |].
    destruct (readback_ty m C _ delta) as [Cn |] eqn:EC;
      [| apply rglued_bot; [symmetry; apply Hs | exact Hif]].
    destruct (readback m C (econs vtrue rho) delta _) as [n1 |] eqn:E1;
      [| apply rglued_bot; [symmetry; apply Hs | exact Hif]].
    destruct (readback m C (econs vfalse rho) delta _) as [n2 |] eqn:E2;
      [| apply rglued_bot; [symmetry; apply Hs | exact Hif]].
    assert (Hfree' : gfree C0) by (unfold C0; now rewrite gfree_subst, gfree_dsubst).
    assert (Hs0 : shape_skel (shape_of C) = shape_skel (shape_of C0)) by (unfold C0; skel).
    pose proof (glued_reify_ty _ _ _ _ _ _ _ _ Hfree' Hs0 GM EC) as HCn.
    pose proof (glued_reify _ _ _ _ _ _ _ _ _ _ (Hs _) GT1 G1' Hw1r E1) as N1.
    pose proof (glued_reify _ _ _ _ _ _ _ _ _ _ (Hs _) GT2 G2' Hw2r E2) as N2.
    pose proof (nf_of_bool_ne _ _ _ Hnc (proj1 Hk) (proj2 Hk)) as Hne.
    exact (rglued_reflect _ _ _ _ _ _ _ _ (Hs _) GT (no_if _ _ _ _ _ _ _ _ _ HCn Hne N1 N2)).
Qed.

(** * Examples *)

(** [if true then false else true] is glued to its value in the empty
    context. *)
Example glued_if_true n :
  glued SBool [] TBool (tif TBool ttrue tfalse ttrue)
    (eval n (tif TBool ttrue tfalse ttrue) (fun _ => vtrue) dvar).
Proof.
  refine (glued_T_if [] [] TBool ttrue tfalse ttrue I _ _ _ _ (glued_W_bool _ _)
    (glued_T_true _ _) (glued_T_false _ _) (glued_T_true _ _) [] var _ _ glued_env_nil n);
    repeat constructor.
Qed.
