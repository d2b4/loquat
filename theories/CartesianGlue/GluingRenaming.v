(** Renaming of C2's gluing relation (Gluing.v): a term glued to a
    reading stays glued, after a renaming of its context, to the
    renamed reading; so a glued value does, and the clause at Π gives
    application at the identity renaming. The clause at [bool] renames
    the normal form with the term (NfOfRen.v). A representative
    (Representatives.v) stays one after renaming, which the clause at
    [bool] needed before part (d6b5) related terms to normal forms
    directly; it is kept, audited. Part (d6c3a) of C2's Dec
    (docs/plans/c2-dec.md), revised in (d6b5).

    Source: Written here, following C1c's GluingRenaming.v
    (CartesianPiSigma), after Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §7.3.1
    (monotonicity, p. 33). Departures: the clause at [bool] renames a
    normal form of the term, and the clause at a Glue type, off
    its cofibration, renames the [unglue] ([rd_ren_unglue]); the
    cofibration, a formula over dimensions, is left alone by renaming.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.GluingConv,
    CartesianGlue.Representatives, CartesianGlue.NfOfRen,
    CartesianGlue.EvalRen,
    CartesianGlue.Renaming, CartesianGlue.DimStability,
    CartesianGlue.ContextLaws, CartesianGlue.SyntaxLaws,
    CartesianGlue.ReadingLaws, CartesianGlue.RenLaws,
    CartesianGlue.Presupposition, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianGlue Require Export GluingConv.
From Loquat.CartesianGlue Require Import Representatives NfOfRen EvalRen Renaming DimStability
  ContextLaws Presupposition SyntaxLaws ReadingLaws RenLaws.
Import ListNotations.

(** * Representatives *)

(** Representatives stay ones after renaming. *)
Lemma rep_ren_all :
  (forall e, rep_ne e -> forall xi, rep_ne (tm_ren xi e)) /\
  (forall v, rep_nf v -> forall xi, rep_nf (tm_ren xi v)) /\
  (forall C, rep_ty C -> forall xi, rep_ty (ty_ren xi C)) /\
  (forall k u es s, rep_sys k u es s -> forall xi, rep_sys k u es (tm_ren xi s)).
Proof.
  apply rep_mut; intros; cbn; try (constructor; auto; fail).
  apply rep_sys_cons; auto.
  match goal with H : tm_dsubst _ _ = _ |- _ => now rewrite tm_dsubst_ren, H end.
Qed.

(** * Renaming *)

Theorem rglued_ren s : forall Delta Delta' xi T u a,
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' -> rglued s Delta T u a ->
  rglued s Delta' (ty_ren xi T) (tm_ren xi u) (rd_ren xi a).
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1 | c0 s1 IH1 s2 IH2];
    intros Delta Delta' xi T u a Hxi HD Hu;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | c T1 f B]; cbn [rglued ty_ren] in *; try easy;
    destruct Hu as [Hu H]; split; try exact (has_ty_ren _ _ _ _ _ _ Hxi HD Hu).
  - split; [destruct a; simpl in *; easy |].
    intros t Ht; rewrite rnfo_ren in Ht.
    destruct (rnfo a) as [t0 |]; simpl in Ht; [| discriminate].
    injection Ht as <-; exact (nf_of_ren _ _ _ _ _ _ Hxi HD (proj2 H t0 eq_refl)).
  - intros zeta Delta'' Hz HD' b x Hxr Hx n.
    rewrite ty_ren_up_comp, tm_ren_comp, ty_ren_comp in *.
    eapply rglued_req; [apply req_vapp, rd_ren_comp |].
    exact (H _ _ (ren_ok_comp _ _ _ _ _ Hxi Hz) HD' _ _ Hxr Hx n).
  - destruct H as [H1 H2]; split.
    + rewrite <- rd_ren_fst; exact (IH1 _ _ _ _ _ _ Hxi HD H1).
    + intros zeta Delta'' Hz HD' x Hxr Hx.
      rewrite ty_ren_up_comp, tm_ren_comp, ty_ren_comp in *.
      eapply rglued_req; [apply req_snd; [apply rd_ren_comp | intros sigma; apply req_refl] |].
      exact (H2 _ _ (ren_ok_comp _ _ _ _ _ Hxi Hz) HD' _ Hxr Hx).
  - intros r n; eapply rglued_req.
    + exact (req_sym _ _ (proj1 (proj2 (proj2 (proj2 (eval_rd_ren n)))) xi a _ r (req_refl _))).
    + rewrite <- ty_ren_dsubst1; exact (IH1 _ _ _ _ _ _ Hxi HD (H r n)).
  - destruct (decide [] c); [exact (IH1 _ _ _ _ _ _ Hxi HD H) |].
    rewrite <- rd_ren_unglue; exact (IH2 _ _ _ _ _ _ Hxi HD H).
Qed.

Corollary glued_ren xi Delta Delta' s T u v :
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' -> glued s Delta T u v ->
  glued s Delta' (ty_ren xi T) (tm_ren xi u) (vren xi v).
Proof.
  intros Hxi HD H sigma; rewrite ty_dsubst_ren, tm_dsubst_ren.
  exact (rglued_ren _ _ _ _ _ _ _ (ren_ok_dsubst sigma _ _ _ Hxi) (wf_ctx_dsubst sigma _ HD)
    (H sigma)).
Qed.

(** * Application *)

(** The clause at Π at the identity renaming. *)
Corollary rglued_app s1 s2 Delta T1 T2 u a b x n :
  rglued (SPi s1 s2) Delta (TPi T1 T2) u a -> vrel x x -> glued s1 Delta T1 b x ->
  rglued s2 Delta (ty_subst1 b T2) (app u b) (vapp n a x).
Proof.
  intros [Hu H] Hxr Hx.
  pose proof (has_ty_wf_ctx _ _ _ _ Hu) as HG.
  eapply rglued_req; [exact (req_vapp _ _ _ _ (req_sym _ _ (rd_ren_id a))) |].
  rewrite <- (ty_ren_up_id T2), <- (tm_ren_id u).
  apply (H _ _ (ren_ok_id _) HG _ _ Hxr); rewrite ty_ren_id; exact Hx.
Qed.

(** * Examples *)

(** The identity on [bool] stays glued to its value after weakening. *)
Example glued_ren_true :
  glued SBool [TBool] TBool (tm_ren S ttrue) (vren S vtrue).
Proof.
  apply (glued_ren S [] [TBool] SBool TBool ttrue vtrue); [| | exact glued_true].
  - intros n A H; inversion H.
  - apply wf_ctx_cons_bool; constructor.
Qed.
