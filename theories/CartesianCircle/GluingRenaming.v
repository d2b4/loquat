(** Closure of C3's gluing relation (Gluing.v) under renaming of
    term variables into a well-formed context: a term glued to a
    reading stays glued, renamed, to the renamed reading; so a glued
    value does, and the clause at Π gives application at the identity
    renaming. At the circle, by induction on the clause [gs1], the
    normal forms are renamed (NfOfRen.v), and a stuck composition's
    tube and base with them. Part (d6c3) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingRenaming.v
    (CartesianGlue), without its representatives, which C3 does not
    restate, and through it C1c's GluingRenaming.v (CartesianPiSigma),
    after Hu, Jang and Pientka, Normalization by evaluation for modal
    dependent type theory, JFP 33, 2023, §7.3.1 (p. 33). The case at
    the circle ([gs1_ren]) is new.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingConv, CartesianCircle.NfOfRen,
    CartesianCircle.EvalRen, CartesianCircle.Renaming,
    CartesianCircle.DimStability, CartesianCircle.ContextLaws,
    CartesianCircle.Presupposition, CartesianCircle.SyntaxLaws,
    CartesianCircle.ReadingLaws, CartesianCircle.RenLaws,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export GluingConv.
From Loquat.CartesianCircle Require Import NfOfRen EvalRen Renaming DimStability
  ContextLaws Presupposition SyntaxLaws ReadingLaws RenLaws.
Import ListNotations.

(** * Renaming *)

Lemma gs1_head_ren xi t : gs1_head t -> gs1_head (tm_ren xi t).
Proof.
  destruct t; cbn; try easy.
  match goal with |- context [ty_ren _ ?A] => destruct A; cbn; easy end.
Qed.

(** The clause at the circle, by induction on it. *)
Lemma gs1_ren Delta u a : gs1 Delta u a -> forall xi Delta',
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' -> gs1 Delta' (tm_ren xi u) (rd_ren xi a).
Proof.
  induction 1 as [Delta u Hu | Delta u t Ht Hu | Delta u r r' c t w t' b Hc Hu _ IHt _ IHw];
    intros xi Delta' Hxi HD; cbn [rd_ren].
  - exact (gs1_bot _ _ (has_ty_ren _ _ _ _ _ _ Hxi HD Hu)).
  - exact (gs1_nf _ _ _ (gs1_head_ren xi _ Ht) (nf_of_ren _ _ _ _ _ _ Hxi HD Hu)).
  - apply (gs1_hcom _ _ _ _ _ _ _ (tm_ren xi t') (tm_ren xi b) Hc
      (tm_eq_ren _ _ _ _ _ _ _ Hxi HD Hu)).
    + intros sigma Hs; rewrite tm_dsubst_ren.
      exact (IHt sigma Hs xi _ (ren_ok_dsubst sigma _ _ _ (ren_ok_dshift _ _ _ Hxi))
        (wf_ctx_dsubst sigma _ (wf_ctx_dshift _ _ HD))).
    + intros sigma; rewrite tm_dsubst_ren.
      exact (IHw sigma xi _ (ren_ok_dsubst sigma _ _ _ Hxi) (wf_ctx_dsubst sigma _ HD)).
Qed.


Theorem rglued_ren s : forall Delta Delta' xi T u a,
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' -> rglued s Delta T u a ->
  rglued s Delta' (ty_ren xi T) (tm_ren xi u) (rd_ren xi a).
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1 | c0 s1 IH1 s2 IH2 |];
    intros Delta Delta' xi T u a Hxi HD Hu;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | c T1 f B |]; cbn [rglued ty_ren] in *; try easy;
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
  - exact (gs1_ren _ _ _ H _ _ Hxi HD).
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

(** [base] stays glued to its value after weakening. *)
Example glued_ren_base :
  glued SS1 [TS1] TS1 (tm_ren S tbase) (vren S vbase).
Proof.
  apply (glued_ren S [] [TS1] SS1 TS1 tbase vbase); [| | exact glued_base].
  - intros n A H; inversion H.
  - apply wf_ctx_cons_s1; constructor.
Qed.

(** The identity on [bool] stays glued to its value after weakening. *)
Example glued_ren_true :
  glued SBool [TBool] TBool (tm_ren S ttrue) (vren S vtrue).
Proof.
  apply (glued_ren S [] [TBool] SBool TBool ttrue vtrue); [| | exact glued_true].
  - intros n A H; inversion H.
  - apply wf_ctx_cons_bool; constructor.
Qed.
