(** The filler of a stuck composition in the circle, in C3's gluing
    relation (Gluing.v), as [s1ind] reads it (S1indReadings.v's
    [s1ind_comt]): the composition's line runs through the filler of
    the scrutinee's tube and base, which evaluation reads from an
    environment holding the base and the tube as a path. A term glued
    to a stuck composition [RHcom] (GluingS1.v) equals a composition
    whose tube and base are glued to the reading's ([gs1_hcom_inv]),
    and the filler of those is glued at the circle, along its line, to
    the filler's value in that environment ([glued_fill_s1]), by
    GluingComAt.v's [glued_com_s1_at]. A motive glued at every
    glued environment is glued at the filler's line
    ([glued_ty_motive_fill]). Part (d6d4b2) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, after C3's GluingS1Rules.v, whose
    [glued_T_com_s1] glues a composition in the circle at a glued
    environment as [glued_fill_s1] glues the filler at the environment
    of [s1ind_comt] (by GluingComAt.v since (d6d4b3a)), and C3's
    NbeFillS1.v, which relates the filler in
    the completeness model, for the composition [s1ind] evaluates on a
    stuck composition (Typing.v's [s1ind_com], after Sterling and
    Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingS1indNf, CartesianCircle.GluingComAt,
    CartesianCircle.FillTyping, CartesianCircle.KanTyping,
    CartesianCircle.TypingInversion, CartesianCircle.EvalStageExt,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export GluingS1indNf.
From Loquat.CartesianCircle Require Import GluingComAt FillTyping KanTyping TypingInversion
  EvalStageExt.
Import ListNotations.

(** * A stuck composition's parts *)

(** A term glued to a stuck composition equals a composition whose tube
    and base are glued to the reading's. *)
Lemma gs1_hcom_inv Delta u r r' c tv bv :
  gs1 Delta u (RHcom r r' c tv bv) -> exists t b,
  decide [] c = false /\ tm_eq [] Delta u (com TS1 r r' c t b) TS1 /\
  kan_ok [] Delta TS1 r r' c t b /\
  (forall theta, decide [] (csubst theta (cshift c)) = true ->
     gs1 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (tv theta)) /\
  (forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (bv sigma)).
Proof.
  intros H; inversion H as [| | ? ? ? ? ? ? ? t b Hc Hu Ht Hb]; subst.
  exists t, b; split; [exact Hc | split; [exact Hu | split; [| split; [exact Ht | exact Hb]]]].
  exact (com_inv _ _ _ _ _ _ _ _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ Hu))).
Qed.

(** * The filler *)

(** The filler of a composition in the circle is glued along its line
    to the filler [s1ind_comt] evaluates, under an environment holding
    the base and the tube as a path, when the tube is glued to the
    environment's where the cofibration holds and the base at every
    stage. *)
Lemma glued_fill_s1 Delta r r' c t b tv bv R n :
  kan_ok [] Delta TS1 r r' c t b -> vrel tv tv -> vrel bv bv -> erel R R ->
  (forall theta, decide [] (csubst theta (cshift c)) = true ->
     gs1 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (tv theta)) ->
  (forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (bv sigma)) ->
  glued SS1 (dshift_ctx Delta) TS1 (fill TS1 r c t b)
    (eval n (fill TS1 r c (papp (var 1) (dvar 0)) (var 0))
       (venv dshift (econs bv (econs (vtube tv) R))) (dup dvar)).
Proof.
  intros HK Rt Rb RR Ht Hb.
  (* The filler as a composition at the stage [dup dvar] of its
     evaluation, by GluingComAt.v's [glued_com_s1_at]. *)
  assert (Ed : forall x, dsubst (dup dvar) x = x)
    by (intros x; rewrite (dsubst_ext (dup dvar) dvar), dsubst_id;
        [reflexivity | intros [| i]; reflexivity]).
  assert (Ec : forall a, csubst (dup dvar) a = a)
    by (intros a; rewrite (csubst_ext (dup dvar) dvar), csubst_id;
        [reflexivity | intros [| i]; reflexivity]).
  replace (fill TS1 r c t b) with (com TS1 (dsubst (dup dvar) (dshift_dim r))
    (dsubst (dup dvar) (dvar 0)) (csubst (dup dvar) (cshift c)) (tm_dsubst (dup dshift) t)
    (tm_dshift b)) by (rewrite !Ed, Ec; reflexivity).
  unfold fill; cbn [ty_dsubst].
  apply glued_com_s1_at.
  - exact (erel_venv _ _ _ _ (erel_econs _ _ _ _ Rb (erel_econs _ _ _ _ (vrel_tube _ _ Rt) RR))
             (seq_refl _)).
  - rewrite !Ed, Ec; exact (kan_ok_fill _ _ _ _ _ _ _ _ HK).
  - (* The tube, where the cofibration holds: the path's value there. *)
    intros m sigma theta Ha.
    rewrite (csubst_ext (dcomp sigma (dup dvar)) sigma) in Ha by (intros [| i]; reflexivity).
    apply (gs1_le _ _ (tv (dscons (theta 0) (dcomp (dcomp (dcomp theta dshift) sigma) dshift))));
      [| destruct m as [| [| m]]; [exact I | exact I | apply rle_refl]].
    set (S0 := dscons (theta 0) (dcomp (dcomp (dcomp theta dshift) sigma) dshift)).
    replace (dctx theta (dshift_ctx (dctx sigma (dshift_ctx Delta)))) with (dctx S0 (dshift_ctx Delta)).
    2: { change (dshift_ctx (dctx sigma (dshift_ctx Delta)))
           with (dctx dshift (dctx sigma (dctx dshift Delta))).
         change (dshift_ctx Delta) with (dctx dshift Delta).
         rewrite !dctx_comp; apply map_ext; intros A; apply ty_dsubst_ext; intros k.
         cbn; unfold dcomp; cbn; destruct (sigma (S k)); reflexivity. }
    rewrite !tm_dsubst_comp, (tm_dsubst_ext _ _ S0).
    2: { intros [| k]; [reflexivity |]; cbn; unfold dcomp; cbn; destruct (sigma (S k)); reflexivity. }
    apply Ht, decide_complete.
    unfold cshift in Ha |- *; rewrite csubst_comp; rewrite !csubst_comp in Ha.
    erewrite csubst_ext; [exact Ha |]; intros k; cbn; unfold dcomp; cbn; destruct (sigma (S k));
      reflexivity.
  - (* The base, at every stage. *)
    intros m sigma; apply (gs1_le _ _ (bv (dcomp sigma dshift)));
      [| destruct m as [| m]; [exact I | apply rle_refl]].
    change (dshift_ctx Delta) with (dctx dshift Delta); unfold tm_dshift.
    rewrite dctx_comp, tm_dsubst_comp; exact (Hb _).
Qed.

(** At a term glued to a stuck composition, the filler of the
    composition it equals. *)
Corollary glued_fill_hcom Delta u r r' c tv bv R n :
  gs1 Delta u (RHcom r r' c tv bv) -> vrel tv tv -> vrel bv bv -> erel R R -> exists t b,
  tm_eq [] Delta u (com TS1 r r' c t b) TS1 /\
  glued SS1 (dshift_ctx Delta) TS1 (fill TS1 r c t b)
    (eval n (fill TS1 r c (papp (var 1) (dvar 0)) (var 0))
       (venv dshift (econs bv (econs (vtube tv) R))) (dup dvar)).
Proof.
  intros H Rt Rb RR; destruct (gs1_hcom_inv _ _ _ _ _ _ _ H) as (t & b & _ & Hu & HK & Ht & Hb).
  exists t, b; split; [exact Hu |].
  exact (glued_fill_s1 _ _ _ _ _ _ _ _ _ n HK Rt Rb RR Ht Hb).
Qed.

(** * The motive along the filler *)

(** A motive glued at every glued environment of its context is glued
    along a line of the circle, glued to a value: under the line's
    dimension, at the environment extended by the value. *)
Lemma glued_ty_motive_fill phi Gamma C Delta tau rho delta u v :
  glued_wf_ty phi (TS1 :: Gamma) C -> glued_env phi Gamma Delta tau rho delta ->
  vrel v v -> glued SS1 (dshift_ctx Delta) TS1 u v ->
  glued_ty (shape_of C) (dshift_ctx Delta)
    (ty_subst (scons u (fun k => tm_dshift (tau k))) (ty_dsubst (dcomp dshift delta) C)) C
    (econs v (venv dshift rho)) (dcomp dshift delta).
Proof.
  intros GC Hg Hv Gu.
  exact (GC _ _ _ _ (glued_env_cons _ _ _ _ _ _ TS1 u v (glued_env_dsubst dshift _ _ _ _ _ _ Hg) Hv Gu)).
Qed.

(** * Examples *)

(** The filler of [base] under an empty tube is glued to the filler
    [s1ind_comt] evaluates from [base]'s value and any tube. *)
Example glued_fill_base n :
  glued SS1 [] TS1 (fill TS1 d0 cbot abort tbase)
    (eval n (fill TS1 d0 cbot (papp (var 1) (dvar 0)) (var 0))
       (venv dshift (econs vbase (econs (vtube vbot) (fun _ => vbot)))) (dup dvar)).
Proof.
  assert (Hc : entails [cbot] cbot) by apply Entailment.E_hyp, in_eq.
  refine (glued_fill_s1 [] d0 d1 cbot abort tbase vbot vbase (fun _ => vbot) n _ _ _ _ _ _).
  - split; [apply W_s1, C_nil |]; split; [| split].
    + apply T_abort; [exact Hc | apply W_s1, C_nil].
    + apply T_base, C_nil.
    + apply E_sym, E_absurd; [exact Hc | apply T_base, C_nil].
  - intros s s' _; reflexivity.
  - apply vrel_nf.
  - intros k s s' _; reflexivity.
  - intros theta H; discriminate H.
  - intros sigma; apply gs1_nf; [exact I |]; apply nf_base, E_refl, T_base, C_nil.
Qed.
