(** Renaming of C1c's gluing relation (Gluing.v): a term glued to a
    reading stays glued, after a renaming of its context, to the
    renamed reading; so a glued value does, and the clause at Π gives
    application at the identity renaming.

    Source: Written here, following C1b's GluingRenaming.v
    (CartesianPaths), whose [rglue_ren] and [glue_ren] these extend
    with Π and Σ; after Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §7.3.1
    (monotonicity, p. 33). Departure: C1b's terms have no binders of
    term variables in their types, so its renaming moves only the
    context; here the clauses at Π and Σ compose the renaming with
    theirs.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingConv, CartesianPiSigma.EvalRen,
    CartesianPiSigma.Renaming, CartesianPiSigma.DimStability,
    CartesianPiSigma.ContextLaws, CartesianPiSigma.SyntaxLaws,
    CartesianPiSigma.ReadingLaws, CartesianPiSigma.RenLaws,
    CartesianPiSigma.Presupposition,
    LibRen.Renamings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibRen Require Import Renamings.
From Loquat.CartesianPiSigma Require Export GluingConv.
From Loquat.CartesianPiSigma Require Import EvalRen Renaming DimStability ContextLaws Presupposition
  SyntaxLaws ReadingLaws RenLaws.
Import ListNotations.

(** * Laws of renaming *)

Lemma req_vapp n f f' x : req f f' -> req (vapp n f x) (vapp n f' x).
Proof.
  intros [H H']; split;
    [exact (proj1 (proj2 (fuel_mono n n (le_n n))) _ _ _ _ H (vle_refl x))
    | exact (proj1 (proj2 (fuel_mono n n (le_n n))) _ _ _ _ H' (vle_refl x))].
Qed.

Lemma ty_ren_up_comp xi zeta B :
  ty_ren (up_ren zeta) (ty_ren (up_ren xi) B) = ty_ren (up_ren (fun n => zeta (xi n))) B.
Proof. rewrite ty_ren_comp; apply ty_ren_ext; intros n; apply up_ren_comp. Qed.

Lemma ty_ren_up_id B : ty_ren (up_ren (fun n => n)) B = B.
Proof.
  rewrite <- (ty_ren_id B) at 2; apply ty_ren_ext; intros [| n]; reflexivity.
Qed.

(** * Renaming *)

Theorem rglue_ren s : forall Delta Delta' xi T u a,
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' -> rglue s Delta T u a ->
  rglue s Delta' (ty_ren xi T) (tm_ren xi u) (rd_ren xi a).
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1];
    intros Delta Delta' xi T u a Hxi HD Hu;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1]; simpl in *; try easy;
    destruct Hu as [Hu H]; split; try exact (has_ty_ren _ _ _ _ _ _ Hxi HD Hu).
  - intros t Ht; rewrite rnfo_ren in Ht.
    destruct (rnfo a) as [t0 |]; simpl in Ht; [| discriminate].
    injection Ht as <-; exact (tm_eq_ren _ _ _ _ _ _ _ Hxi HD (H t0 eq_refl)).
  - intros zeta Delta'' Hz HD' b x Hxr Hx n.
    rewrite ty_ren_up_comp, tm_ren_comp, ty_ren_comp in *.
    eapply rglue_req; [apply req_vapp, rd_ren_comp |].
    exact (H _ _ (ren_ok_comp _ _ _ _ _ Hxi Hz) HD' _ _ Hxr Hx n).
  - destruct H as [H1 H2]; split.
    + rewrite <- rd_ren_fst; exact (IH1 _ _ _ _ _ _ Hxi HD H1).
    + intros zeta Delta'' Hz HD' x Hxr Hx.
      rewrite ty_ren_up_comp, tm_ren_comp, ty_ren_comp in *.
      eapply rglue_req; [apply req_snd; [apply rd_ren_comp | intros sigma; apply req_refl] |].
      exact (H2 _ _ (ren_ok_comp _ _ _ _ _ Hxi Hz) HD' _ Hxr Hx).
  - intros r n; eapply rglue_req.
    + exact (req_sym _ _ (proj1 (proj2 (proj2 (eval_rd_ren n))) xi a _ r (req_refl _))).
    + rewrite <- ty_ren_dsubst1; exact (IH1 _ _ _ _ _ _ Hxi HD (H r n)).
Qed.

Corollary glue_ren xi Delta Delta' s T u v :
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' -> glue s Delta T u v ->
  glue s Delta' (ty_ren xi T) (tm_ren xi u) (vren xi v).
Proof.
  intros Hxi HD H sigma; rewrite ty_dsubst_ren, tm_dsubst_ren.
  exact (rglue_ren _ _ _ _ _ _ _ (ren_ok_dsubst sigma _ _ _ Hxi) (wf_ctx_dsubst sigma _ HD)
    (H sigma)).
Qed.

(** * Application *)

(** The clause at Π at the identity renaming. *)
Corollary rglue_app s1 s2 Delta T1 T2 u a b x n :
  rglue (SPi s1 s2) Delta (TPi T1 T2) u a -> vrel x x -> glue s1 Delta T1 b x ->
  rglue s2 Delta (ty_subst1 b T2) (app u b) (vapp n a x).
Proof.
  intros [Hu H] Hxr Hx.
  pose proof (has_ty_wf_ctx _ _ _ _ Hu) as HG.
  eapply rglue_req; [exact (req_vapp _ _ _ _ (req_sym _ _ (rd_ren_id a))) |].
  rewrite <- (ty_ren_up_id T2), <- (tm_ren_id u).
  apply (H _ _ (ren_ok_id _) HG _ _ Hxr); rewrite ty_ren_id; exact Hx.
Qed.
