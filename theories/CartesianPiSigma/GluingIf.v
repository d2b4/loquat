(** The rule of [if] in the semantic judgments of C1c's gluing relation
    (GluingSemantic.v). The scrutinee's value read at the identity
    stage is out of fuel or a normal form equal to the scrutinee
    (Gluing.v); at [true] or [false] the [if] is glued to the branch's
    value, by its computation rule, and at any other normal form to the
    reflection of the [if] of its readbacks, which equals it by the
    reification of the motive (GluingReflection.v) and of the branches.

    Source: Written here, following C1b's GluingIf.v (CartesianPaths),
    and through it Hu, Jang and Pientka, Normalization by evaluation
    for modal dependent type theory, JFP 33, 2023, §7.4 (Definition
    7.5, the semantic judgments, p. 36). Departures from C1b's: the
    judgment is shown at the identity stage (GluingSemantic.v), and the
    scrutinee's value is a normal form there by the gluing at [bool],
    not by NbE's model.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingSemantic, CartesianPiSigma.GluingReflection,
    CartesianPiSigma.EvalStage, CartesianPiSigma.ReadingLaws,
    CartesianPiSigma.Renaming, CartesianPiSigma.ContextLaws,
    CartesianPiSigma.DimStability, CartesianPiSigma.SubstLaws,
    CartesianPiSigma.Functionality, CartesianPiSigma.Presupposition, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export GluingSemantic GluingReflection.
From Loquat.CartesianPiSigma Require Import EvalStage ReadingLaws Renaming ContextLaws
  DimStability SubstLaws Functionality Presupposition.
Import ListNotations.

(** A normal form fixed by substitutions of dimensions is glued to
    itself at [bool]. *)
Lemma glue_nf_closed Delta c :
  (forall sigma, tm_dsubst sigma c = c) -> has_ty [] Delta c TBool ->
  glue SBool Delta TBool c (fun _ => RNf c).
Proof.
  intros Hc Ht sigma; pose proof (has_ty_dsubst sigma _ _ _ Ht) as H; rewrite Hc in H.
  rewrite Hc; split; [exact H | split; [exact I |]].
  intros t E; injection E as <-; exact (E_refl _ _ _ _ H).
Qed.

(** Under the binder of [if]'s motive, whose variable evaluation reads
    as the normal form [var 0], with every value renamed past it. *)
Lemma glue_env_motive phi Gamma Delta tau rho delta :
  glue_env phi Gamma Delta tau rho delta ->
  glue_env phi (TBool :: Gamma) (TBool :: Delta) (up tau) (econs vvar0 (renv S rho)) delta.
Proof.
  intros Hg; pose proof (wf_ctx_cons_bool _ _ (proj1 (proj2 Hg))) as HD'.
  pose proof (glue_env_ren S (TBool :: Delta) _ _ _ _ _ _ Hg (ren_ok_shift _ _) HD') as Hg'.
  refine (glue_env_cons _ _ _ _ _ _ TBool (var 0) vvar0 Hg' (vrel_nf _) _).
  exact (glue_nf_closed _ _ (fun _ => eq_refl) (T_var _ _ _ _ HD' (in_here _ _))).
Qed.

(** The readings of an [if] at a normal form of [bool]. *)
Lemma vif_nf m C rho delta b w1 w2 c :
  b dvar = RNf c ->
  (c = ttrue /\ vif (S m) C rho delta b w1 w2 = w1 dvar) \/
  (c = tfalse /\ vif (S m) C rho delta b w1 w2 = w2 dvar) \/
  vif (S m) C rho delta b w1 w2 =
    match readback_ty m C (econs vvar0 (renv S rho)) delta,
          readback m C (econs vtrue rho) delta w1,
          readback m C (econs vfalse rho) delta w2 with
    | Some C', Some v1, Some v2 => rreflect C (econs b rho) delta (tif C' c v1 v2)
    | _, _, _ => RBot
    end.
Proof. intros E; cbn [vif]; rewrite E; destruct c; auto. Qed.

Lemma glued_T_if phi Gamma C u v1 v2 :
  wf_ty phi (TBool :: Gamma) C -> has_ty phi Gamma u TBool ->
  has_ty phi Gamma v1 (ty_subst1 ttrue C) -> has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
  glued_wf_ty phi (TBool :: Gamma) C -> glued_has_ty phi Gamma u TBool ->
  glued_has_ty phi Gamma v1 (ty_subst1 ttrue C) ->
  glued_has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
  glued_has_ty phi Gamma (tif C u v1 v2) (ty_subst1 u C).
Proof.
  intros HC Hu Hv1 Hv2 GC Gu G1 G2.
  pose proof (T_if _ _ _ _ _ _ HC Hu Hv1 Hv2) as Hif0.
  apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_bot _ _ _ _ _ _ _ _ _ Hg Hif0) |].
  pose proof Hg as (_ & HD & Hr & _).
  destruct (eval_vrel n) as (Hev & _ & _ & Hvif & _).
  pose proof (Hev u rho rho delta delta Hr (seq_refl _)) as Hbr.
  pose proof (Hev v1 rho rho delta delta Hr (seq_refl _)) as Hw1r.
  pose proof (Hev v2 rho rho delta delta Hr (seq_refl _)) as Hw2r.
  (* The value at the identity stage. *)
  eapply rglue_req.
  { apply rrel_req; cbn [eval].
    exact (Hvif C _ rho _ delta _ _ _ _ _ _ Hr (fun i => dsubst_id _) Hbr Hw1r Hw2r). }
  (* The judgments at the glued substitution. *)
  pose proof (glue_env_motive _ _ _ _ _ _ Hg) as HgM.
  pose proof (glue_env_wf_ty _ _ _ _ _ _ HgM _ HC) as HC'.
  pose proof (glue_env_has_ty _ _ _ _ _ _ Hg _ _ Hu) as Hu'.
  pose proof (glue_env_has_ty _ _ _ _ _ _ Hg _ _ Hv1) as Hv1'.
  pose proof (glue_env_has_ty _ _ _ _ _ _ Hg _ _ Hv2) as Hv2'.
  pose proof (glue_env_has_ty _ _ _ _ _ _ Hg _ _ Hif0) as Hif.
  pose proof (G1 _ _ _ _ Hg n) as G1'; pose proof (G2 _ _ _ _ Hg n) as G2'.
  rewrite ty_dsubst_subst1, ty_subst_subst1 in Hv1', Hv2', Hif, G1', G2' |- *.
  rewrite shape_of_subst1 in G1', G2' |- *.
  cbn [tm_dsubst tm_subst] in Hv1', Hv2', Hif, G1', G2' |- *.
  (* The motive's closures. *)
  pose proof (Gu _ _ _ _ Hg n) as Gub.
  pose proof (GC _ _ _ _ (glue_env_cons _ _ _ _ _ _ TBool _ _ Hg Hbr Gub)) as GT.
  pose proof (GC _ _ _ _ HgM) as GM.
  pose proof (GC _ _ _ _ (glue_env_cons _ _ _ _ _ _ TBool _ _ Hg (vrel_nf ttrue)
    (glue_nf_closed _ _ (fun _ => eq_refl) (T_true _ _ HD)))) as GT1.
  pose proof (GC _ _ _ _ (glue_env_cons _ _ _ _ _ _ TBool _ _ Hg (vrel_nf tfalse)
    (glue_nf_closed _ _ (fun _ => eq_refl) (T_false _ _ HD)))) as GT2.
  rewrite <- ty_subst1_up in GT, GT1, GT2.
  (* A branch, where the scrutinee equals a constant [c]. *)
  assert (Hbranch : forall c v w,
    tm_eq [] Delta (tm_subst tau (tm_dsubst delta u)) c TBool ->
    rglue (shape_of C) Delta (ty_subst1 c (ty_subst (up tau) (ty_dsubst delta C))) v w ->
    tm_eq [] Delta (tif (ty_subst (up tau) (ty_dsubst delta C)) c
                     (tm_subst tau (tm_dsubst delta v1)) (tm_subst tau (tm_dsubst delta v2)))
      v (ty_subst1 c (ty_subst (up tau) (ty_dsubst delta C))) ->
    rglue (shape_of C) Delta
      (ty_subst1 (tm_subst tau (tm_dsubst delta u)) (ty_subst (up tau) (ty_dsubst delta C)))
      (tif (ty_subst (up tau) (ty_dsubst delta C)) (tm_subst tau (tm_dsubst delta u))
         (tm_subst tau (tm_dsubst delta v1)) (tm_subst tau (tm_dsubst delta v2))) w).
  { intros c v w Huc Hv Hred.
    pose proof (ty_eq_subst1_arg _ _ _ _ _ _ HD HC' (proj2 (tm_eq_has_ty _ _ _ _ _ Huc))
      (E_sym _ _ _ _ _ Huc)) as Hty.
    refine (rglue_tm_eq _ _ _ _ _ _ (rglue_conv _ _ _ _ _ _ Hv Hty) _ Hif).
    apply E_sym; eapply E_trans;
      [apply E_if; [exact (TE_refl _ _ _ HC') | exact Huc | exact (E_refl _ _ _ _ Hv1')
         | exact (E_refl _ _ _ _ Hv2')] |].
    exact (E_conv _ _ _ _ _ _ Hred Hty). }
  destruct n as [| m].
  { apply rglue_bot; [now rewrite shape_of_subst1, shape_of_subst, shape_of_dsubst | exact Hif]. }
  pose proof (Gub dvar) as Gu0; rewrite dctx_id, tm_dsubst_id in Gu0.
  destruct Gu0 as (_ & Hn & Hc).
  destruct (eval (S m) u rho delta dvar) as [c | | | | |] eqn:Eb; try contradiction.
  2: { replace (vif (S m) C rho delta _ _ _) with RBot by (cbn [vif]; now rewrite Eb).
       apply rglue_bot; [now rewrite shape_of_subst1, shape_of_subst, shape_of_dsubst | exact Hif]. }
  pose proof (Hc c eq_refl) as Huc.
  destruct (vif_nf m C rho delta _ (eval (S m) v1 rho delta) (eval (S m) v2 rho delta) c Eb)
    as [[-> ->] | [[-> ->] | ->]].
  - apply (Hbranch ttrue (tm_subst tau (tm_dsubst delta v1))); [exact Huc | |].
    + pose proof (G1' dvar) as R; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in R; exact R.
    + apply E_if_true, T_if; [exact HC' | apply T_true, HD | exact Hv1' | exact Hv2'].
  - apply (Hbranch tfalse (tm_subst tau (tm_dsubst delta v2))); [exact Huc | |].
    + pose proof (G2' dvar) as R; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in R; exact R.
    + apply E_if_false, T_if; [exact HC' | apply T_false, HD | exact Hv1' | exact Hv2'].
  - destruct (readback_ty m C _ delta) as [C0 |] eqn:EC;
      [| apply rglue_bot; [now rewrite shape_of_subst1, shape_of_subst, shape_of_dsubst | exact Hif]].
    destruct (readback m C (econs vtrue rho) delta _) as [n1 |] eqn:E1;
      [| apply rglue_bot; [now rewrite shape_of_subst1, shape_of_subst, shape_of_dsubst | exact Hif]].
    destruct (readback m C (econs vfalse rho) delta _) as [n2 |] eqn:E2;
      [| apply rglue_bot; [now rewrite shape_of_subst1, shape_of_subst, shape_of_dsubst | exact Hif]].
    pose proof (E_if _ _ _ _ _ _ _ _ _ _ (glue_reify_ty _ _ _ _ _ _ _ _ GM EC) Huc
      (glue_reify _ _ _ _ _ _ _ _ _ _ GT1 G1' Hw1r E1)
      (glue_reify _ _ _ _ _ _ _ _ _ _ GT2 G2' Hw2r E2)) as Eif.
    pose proof (rglue_reflect _ _ _ _ _ _ _ GT (proj2 (tm_eq_has_ty _ _ _ _ _ Eif))) as R.
    exact (rglue_tm_eq _ _ _ _ _ _ R (E_sym _ _ _ _ _ Eif) Hif).
Qed.
