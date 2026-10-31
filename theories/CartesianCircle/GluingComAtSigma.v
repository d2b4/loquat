(** The Kan property of C3's gluing relation at one environment
    (GluingComAtLine.v's [glued_com_at]) at Σ lines, from the property
    at the first line, at its filler's line and at the second line at
    each term: a composition at a Σ type is glued to its value when the
    two compositions of [com_sigma] are, the first from the first
    projections of the tube and the base, the second at the second line
    instantiated at the filler of the first, which is glued by the
    property at the filler's line and makes the second line glued by
    GluingSubstOrder.v's [glued_ty_subst1]. Part (d6d4b3c2) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following C3's GluingComSigma.v, whose
    [glued_com_sigma] proves the rule at a Σ line in the glued
    judgments, here at the level of values, and GluingPiSigma.v's
    [glued_T_pair] and [glued_T_snd], for the Kan operation of Σ types
    of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.8
    (Σ types and their Kan operation, p. 445).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComAtLine,
    CartesianCircle.GluingComAtPath, CartesianCircle.GluingPiSigma,
    CartesianCircle.GluingTypeParts, CartesianCircle.ComPiSigmaTyping,
    CartesianCircle.FillTyping, CartesianCircle.Functionality,
    CartesianCircle.Injectivity, CartesianCircle.Induction,
    CartesianCircle.EvalStageExt, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingComAtLine.
From Loquat.CartesianCircle Require Import GluingComAtPath GluingPiSigma GluingTypeParts
  ComPiSigmaTyping FillTyping Functionality Injectivity Induction EvalStageExt.
Import ListNotations.

(** An equation under a cofibration that holds. *)
Lemma tm_eq_cut a G t u T : tm_eq [a] G t u T -> entails [] a -> tm_eq [] G t u T.
Proof. intros H Ha; exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ H [] (cof_le_cut _ _ Ha)). Qed.

(** * Pairs at the level of values *)

(** A pair of glued parts, glued at one stage. *)
Lemma rglued_pair_at s1 s2 G T1 T2 X Y p q :
  shape_skel s1 = shape_skel (shape_of T1) -> shape_skel s2 = shape_skel (shape_of T2) ->
  wf_ty [] G T1 -> wf_ty [] (T1 :: G) T2 -> has_ty [] G X T1 -> has_ty [] G Y (ty_subst1 X T2) ->
  rglued s1 G T1 X p -> rglued s2 G (ty_subst1 X T2) Y q ->
  rglued (SSigma s1 s2) G (TSigma T1 T2) (pair X Y) (RPair p q).
Proof.
  intros Hs1 Hs2 HA HB Hu Hv Gu Gv.
  pose proof (T_pair _ _ _ _ _ _ HA HB Hu Hv) as Hp.
  pose proof (E_fst_beta _ _ _ _ _ _ HA HB Hu Hv) as Hfst.
  pose proof (ty_eq_subst1_arg _ _ _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HB Hu (E_sym _ _ _ _ _ Hfst)) as Hty.
  pose proof (E_conv _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_snd_beta _ _ _ _ _ _ HA HB Hu Hv)) Hty) as Hsnd.
  assert (Hk : forall u, shape_skel s2 = shape_skel (shape_of (ty_subst1 u T2)))
    by (intros u; rewrite shape_of_subst1; exact Hs2).
  pose proof (rglued_tm_eq _ _ _ _ _ _ (Hk _) (rglued_conv _ _ _ _ _ _ _ (Hk _) (Hk _) Gv Hty) Hsnd
    (T_snd _ _ _ _ _ Hp)) as G2.
  apply rglued_sigma_intro; [exact Hp | |].
  - exact (rglued_tm_eq _ _ _ _ _ _ Hs1 Gu (E_sym _ _ _ _ _ Hfst) (T_fst _ _ _ _ _ Hp)).
  - intros xi Delta' Hxi HD x _ _.
    pose proof (rglued_ren _ _ _ _ _ _ _ Hxi HD G2) as G0; rewrite ty_ren_subst1 in G0; exact G0.
Qed.

(** * The parts of a glued pair *)

(** A glued pair's first projection. *)
Lemma glued_fst_eval s1 s2 Delta T1 T2 u t rho delta :
  shape_skel s1 = shape_skel (shape_of T1) ->
  (forall m, glued (SSigma s1 s2) Delta (TSigma T1 T2) u (eval m t rho delta)) ->
  forall m, glued s1 Delta T1 (fst u) (eval m (fst t) rho delta).
Proof.
  intros Hs H [| m] sigma; [| exact (proj1 (proj2 (H m sigma)))].
  apply rglued_bot; [rewrite shape_skel_of_dsubst; congruence |].
  exact (T_fst _ _ _ _ _ (rglued_typed _ _ _ _ _ (H 0 sigma))).
Qed.

(** The tube's first projection, glued where the cofibration holds. *)
Lemma tube_fst s1 s2 Delta A1' B1' C t T rho delta :
  shape_skel s1 = shape_skel (shape_of A1') ->
  has_ty [cshift C] (dshift_ctx Delta) t (TSigma A1' B1') ->
  (forall m tau, entails [] (csubst tau (cshift C)) ->
     rglued (SSigma s1 s2) (dctx tau (dshift_ctx Delta)) (ty_dsubst tau (TSigma A1' B1'))
       (tm_dsubst tau t) (eval m T (venv dshift rho) (dup delta) tau)) ->
  forall m tau, entails [] (csubst tau (cshift C)) ->
  rglued s1 (dctx tau (dshift_ctx Delta)) (ty_dsubst tau A1') (tm_dsubst tau (fst t))
    (eval m (fst T) (venv dshift rho) (dup delta) tau).
Proof.
  intros Hs Ht H [| m] tau Hc; [| exact (proj1 (proj2 (H m tau Hc)))].
  apply rglued_bot; [rewrite shape_skel_of_dsubst; congruence |].
  exact (has_ty_cut _ _ _ _ (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ (T_fst _ _ _ _ _ Ht) tau) Hc).
Qed.

(** The tube's second projection, glued at the family instantiated at
    a term equal to the tube's first projection where the cofibration
    holds. *)
Lemma tube_snd s1 s2 Delta A1' B1' C t T rho delta F' :
  erel rho rho -> shape_skel s2 = shape_skel (shape_of B1') ->
  has_ty [cshift C] (dshift_ctx Delta) t (TSigma A1' B1') ->
  has_ty [cshift C] (dshift_ctx Delta) (snd t) (ty_subst1 F' B1') ->
  tm_eq [cshift C] (dshift_ctx Delta) F' (fst t) A1' ->
  (forall m tau, entails [] (csubst tau (cshift C)) ->
     rglued (SSigma s1 s2) (dctx tau (dshift_ctx Delta)) (ty_dsubst tau (TSigma A1' B1'))
       (tm_dsubst tau t) (eval m T (venv dshift rho) (dup delta) tau)) ->
  forall m tau, entails [] (csubst tau (cshift C)) ->
  rglued s2 (dctx tau (dshift_ctx Delta)) (ty_dsubst tau (ty_subst1 F' B1')) (tm_dsubst tau (snd t))
    (eval m (snd T) (venv dshift rho) (dup delta) tau).
Proof.
  intros Rr Hs Ht Hst HF H m tau Hc.
  pose proof (has_ty_cut _ _ _ _ (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hst tau) Hc) as Hst'.
  assert (Hk : shape_skel s2 = shape_skel (shape_of (ty_dsubst tau (ty_subst1 F' B1'))))
    by (rewrite shape_skel_of_dsubst, shape_of_subst1; exact Hs).
  destruct m as [| m]; [exact (rglued_bot _ _ _ _ (eq_sym Hk) Hst') |].
  pose proof (has_ty_cut _ _ _ _ (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Ht tau) Hc) as Ht'.
  pose proof (has_ty_wf_ty _ _ _ _ Ht') as HS; apply wf_sigma_inv in HS as [HA HB].
  set (E := venv dshift rho) in *; set (D := dup delta) in *.
  set (G := dctx tau (dshift_ctx Delta)) in *.
  pose proof (H m tau Hc) as Gt.
  pose proof (proj1 (eval_vrel m) T E E D D (erel_venv _ _ _ _ Rr (seq_refl _)) (seq_refl _)) as Ha.
  set (x := vshift tau (fun s => vfst (eval m T E D s))).
  assert (Hx : vrel x x)
    by (intros s s' Hs'; apply rrel_fst, Ha; intros i; unfold dcomp; apply dsubst_seq, Hs').
  assert (Hxg : forall sigma, rglued s1 (dctx sigma G) (ty_dsubst sigma (ty_ren (fun k => k) (ty_dsubst tau A1')))
     (tm_dsubst sigma (fst (tm_ren (fun k => k) (tm_dsubst tau t)))) (x sigma)).
  { intros sigma; rewrite ty_ren_id, tm_ren_id.
    assert (Hc' : entails [] (csubst (dcomp sigma tau) (cshift C)))
      by (pose proof (entails_subst _ _ Hc sigma) as Hc'; rewrite csubst_comp in Hc'; exact Hc').
    refine (rglued_eqs _ _ _ _ _ _ _ _ _ (proj1 (proj2 (H m _ Hc'))) _ _ _ (req_refl _)).
    - unfold G; rewrite dctx_comp; reflexivity.
    - rewrite ty_dsubst_comp; reflexivity.
    - cbn [tm_dsubst]; rewrite tm_dsubst_comp; reflexivity. }
  pose proof (proj2 (proj2 Gt) _ _ (ren_ok_id _) (wf_ty_wf_ctx _ _ _ HA) x Hx Hxg) as G2.
  rewrite ty_ren_up_id, tm_ren_id in G2.
  apply (rglued_req _ _ _ _ _ _ (req_snd _ _ _ _ (req_sym _ _ (rd_ren_id _)) (fun s => req_refl _))) in G2.
  rewrite ty_dsubst_subst1.
  refine (rglued_conv _ _ _ _ _ _ _ _ _ G2 _).
  - rewrite shape_of_subst1, shape_skel_of_dsubst; exact Hs.
  - rewrite shape_of_subst1, shape_skel_of_dsubst; exact Hs.
  - apply (ty_eq_subst1_arg _ _ _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HB (T_fst _ _ _ _ _ Ht')).
    exact (E_sym _ _ _ _ _ (tm_eq_cut _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ HF tau) Hc)).
Qed.

(** A glued pair's second projection, glued at the family instantiated
    at a term equal to its first projection. *)
Lemma glued_snd_eval s1 s2 Delta A1 B1 u t rho delta F :
  erel rho rho -> shape_skel s2 = shape_skel (shape_of B1) ->
  has_ty [] Delta u (TSigma A1 B1) -> has_ty [] Delta (snd u) (ty_subst1 F B1) ->
  tm_eq [] Delta F (fst u) A1 ->
  (forall m, glued (SSigma s1 s2) Delta (TSigma A1 B1) u (eval m t rho delta)) ->
  forall m, glued s2 Delta (ty_subst1 F B1) (snd u) (eval m (snd t) rho delta).
Proof.
  intros Rr Hs Hu Hsu HF H m sigma.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hsu sigma) as Hsu'.
  assert (Hk : shape_skel s2 = shape_skel (shape_of (ty_dsubst sigma (ty_subst1 F B1))))
    by (rewrite shape_skel_of_dsubst, shape_of_subst1; exact Hs).
  destruct m as [| m]; [exact (rglued_bot _ _ _ _ (eq_sym Hk) Hsu') |].
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hu sigma) as Hu'.
  pose proof (has_ty_wf_ty _ _ _ _ Hu') as HS; apply wf_sigma_inv in HS as [HA HB].
  set (G := dctx sigma Delta) in *.
  pose proof (proj1 (eval_vrel m) t rho rho delta delta Rr (seq_refl _)) as Ha.
  set (x := vshift sigma (fun s => vfst (eval m t rho delta s))).
  assert (Hx : vrel x x)
    by (intros s s' Hs'; apply rrel_fst, Ha; intros i; unfold dcomp; apply dsubst_seq, Hs').
  assert (Hxg : forall tau, rglued s1 (dctx tau G) (ty_dsubst tau (ty_ren (fun k => k) (ty_dsubst sigma A1)))
     (tm_dsubst tau (fst (tm_ren (fun k => k) (tm_dsubst sigma u)))) (x tau)).
  { intros tau; rewrite ty_ren_id, tm_ren_id.
    refine (rglued_eqs _ _ _ _ _ _ _ _ _ (proj1 (proj2 (H m (dcomp tau sigma)))) _ _ _ (req_refl _)).
    - unfold G; rewrite dctx_comp; reflexivity.
    - rewrite ty_dsubst_comp; reflexivity.
    - cbn [tm_dsubst]; rewrite tm_dsubst_comp; reflexivity. }
  pose proof (proj2 (proj2 (H m sigma)) _ _ (ren_ok_id _) (wf_ty_wf_ctx _ _ _ HA) x Hx Hxg) as G2.
  rewrite ty_ren_up_id, tm_ren_id in G2.
  apply (rglued_req _ _ _ _ _ _ (req_snd _ _ _ _ (req_sym _ _ (rd_ren_id _)) (fun s => req_refl _))) in G2.
  rewrite ty_dsubst_subst1.
  refine (rglued_conv _ _ _ _ _ _ _ _ _ G2 _).
  - rewrite shape_of_subst1, shape_skel_of_dsubst; exact Hs.
  - rewrite shape_of_subst1, shape_skel_of_dsubst; exact Hs.
  - apply (ty_eq_subst1_arg _ _ _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HB (T_fst _ _ _ _ _ Hu')).
    exact (E_sym _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ HF sigma)).
Qed.

(** * The filler *)

(** The tube of a composition, glued at the filler's line. *)
Lemma tube_fill s Delta A' C t T rho delta :
  erel rho rho ->
  (forall m tau, entails [] (csubst tau (cshift C)) ->
     rglued s (dctx tau (dshift_ctx Delta)) (ty_dsubst tau A') (tm_dsubst tau t)
       (eval m T (venv dshift rho) (dup delta) tau)) ->
  forall m tau, entails [] (csubst tau (cshift (cshift C))) ->
  rglued s (dctx tau (dshift_ctx (dshift_ctx Delta))) (ty_dsubst tau (ty_dsubst (dup dshift) A'))
    (tm_dsubst tau (tm_dsubst (dup dshift) t))
    (eval m (tm_dsubst (dup dshift) T) (venv dshift (venv dshift rho)) (dup (dup delta)) tau).
Proof.
  intros Rr Ht m tau Hc.
  assert (Hc1 : entails [] (csubst (dcomp tau (dup dshift)) (cshift C))).
  { replace (csubst (dcomp tau (dup dshift)) (cshift C)) with (csubst tau (cshift (cshift C))); [exact Hc |].
    unfold cshift; rewrite !csubst_comp; apply csubst_ext; intros i; deq. }
  set (E := venv dshift (venv dshift rho)); set (D := dup (dup delta)).
  assert (RE : erel (venv (dup dshift) (venv dshift rho)) E)
    by (apply erel_venv2; [exact Rr | intros i; reflexivity]).
  assert (HD : seq (dcomp D (dup dshift)) (dcomp (dup dshift) (dup delta))) by (intros [| i]; unfold D, dcomp; deq).
  pose proof (Ht m _ Hc1) as Gt.
  refine (rglued_eqs _ _ _ _ _ _ _ _ _ (proj2 (rglued_sim _ _ _ _ _ _ (eval_dsubst_sim m T (dup dshift) E D tau)) _) _ _ _ (req_refl _)).
  - refine (rglued_req _ _ _ _ _ _ (rrel_req _ _ _) Gt).
    apply rrel_sym, eval_restage;
      [apply erel_venv; [exact Rr | apply seq_refl] | exact RE | intros i; symmetry; apply HD].
  - rewrite <- (dctx_dshift Delta), <- (dctx_dshift (dctx dshift Delta)), !dctx_comp;
      apply dctx_ext; intros i; deq.
  - rewrite ty_dsubst_comp; reflexivity.
  - rewrite tm_dsubst_comp; reflexivity.
Qed.

(** The filler of a composition at a line where the Kan property holds
    at the filler's line. *)
Lemma glued_fill_at s1 Delta A1' A1 rho delta r R' c t b T B :
  glued_com_at (ty_dsubst (dup dshift) A1) ->
  shape_skel s1 = shape_skel (shape_of A1) -> shape_skel s1 = shape_skel (shape_of A1') -> erel rho rho ->
  glued_ty s1 (dshift_ctx Delta) A1' A1 (venv dshift rho) (dup delta) ->
  kan_ok [] Delta A1' (dsubst delta r) R' (csubst delta c) t b ->
  (forall m tau, entails [] (csubst tau (cshift (csubst delta c))) ->
     rglued s1 (dctx tau (dshift_ctx Delta)) (ty_dsubst tau A1') (tm_dsubst tau t)
       (eval m T (venv dshift rho) (dup delta) tau)) ->
  (forall m, glued s1 Delta (ty_dsubst1 (dsubst delta r) A1') b (eval m B rho delta)) ->
  forall m, glued s1 (dshift_ctx Delta) A1' (fill A1' (dsubst delta r) (csubst delta c) t b)
    (eval m (fill A1 r c T B) (venv dshift rho) (dup delta)).
Proof.
  intros IH Hs Hs' Rr GL HK Ht Hb m.
  assert (E1 : forall q, dsubst (dup delta) (dshift_dim q) = dshift_dim (dsubst delta q))
    by (intros q; unfold dshift_dim; rewrite !dsubst_comp; apply dsubst_ext; intros; reflexivity).
  assert (E2 : csubst (dup delta) (cshift c) = cshift (csubst delta c))
    by (unfold cshift; rewrite !csubst_comp; apply csubst_ext; intros; reflexivity).
  pose proof (IH s1 (dshift_ctx Delta) (ty_dsubst (dup dshift) A1') (venv dshift rho) (dup delta) (dshift_dim r)
    (dvar 0) (cshift c) (tm_dsubst (dup dshift) t) (tm_dshift b) (tm_dsubst (dup dshift) T) (tm_dshift B) m) as G0.
  rewrite E1, E2 in G0; change (dsubst (dup delta) (dvar 0)) with (dvar 0) in G0.
  rewrite ty_dsubst1_fill in G0; apply G0; clear G0.
  - rewrite shape_skel_of_dsubst; exact Hs.
  - rewrite shape_skel_of_dsubst; exact Hs'.
  - apply erel_venv; [exact Rr | apply seq_refl].
  - pose proof (glued_ty_dsubst (dup dshift) _ _ _ _ _ _ GL) as GL2.
    apply (glued_ty_code_dsubst _ _ _ _ _ _ _ _ ltac:(intros i; reflexivity)).
    replace (dctx (dup dshift) (dshift_ctx Delta)) with (dshift_ctx (dshift_ctx Delta)) in GL2
      by (rewrite <- (dctx_dshift Delta), <- (dctx_dshift (dctx dshift Delta)), !dctx_comp;
          apply dctx_ext; intros i; deq).
    refine (glued_ty_ext _ _ _ _ _ _ _ _ GL2 _ _ _).
    + apply erel_venv; [apply erel_venv; [exact Rr | apply seq_refl] | apply seq_refl].
    + apply env_req_of_erel, erel_venv2; [exact Rr | intros i; deq].
    + intros [| i]; unfold dcomp; deq.
  - exact (kan_ok_fill _ _ _ _ _ _ _ _ HK).
  - exact (tube_fill _ _ _ _ _ _ _ _ Rr Ht).
  - intros k; pose proof (glued_eval_dsubst dshift _ _ _ _ _ _ _ _ (dup delta) k Rr
      (erel_venv _ _ _ _ Rr (seq_refl _)) ltac:(intros i; deq) (Hb k)) as Gs.
    rewrite dctx_dshift in Gs.
    replace (ty_dsubst1 (dshift_dim (dsubst delta r)) (ty_dsubst (dup dshift) A1'))
      with (ty_dsubst dshift (ty_dsubst1 (dsubst delta r) A1')); [exact Gs |].
    unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; deq.
Qed.

(** * The Kan property at Σ lines *)

(** The Kan property at a Σ line, from the property at its first line,
    at the filler's line of the first and at the second line at each
    term. *)
Theorem glued_com_at_sigma A1 B1 :
  glued_com_at A1 -> glued_com_at (ty_dsubst (dup dshift) A1) ->
  (forall u, glued_com_at (ty_subst1 u B1)) -> glued_com_at (TSigma A1 B1).
Proof.
  intros IHA IHF IHB s Delta A' rho delta r r' c t b T B n Hs Hs' Rr GL HK Ht Hb.
  destruct s as [| | s1 s2 | | |]; cbn in Hs; try discriminate; injection Hs as Hs1 Hs2.
  destruct A' as [| | A1' B1' | | |];
    try solve [exfalso; destruct (glued_ty_base _ _ _ _ _ _ GL) as [_ []]].
  cbn in Hs'; injection Hs' as Hs1' Hs2'.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  pose proof (has_ty_wf_ctx _ _ _ _ Hcom) as HG.
  destruct (com_sigma_parts _ _ _ _ _ _ _ _ _ HG HK) as (HAr & HBr & H1 & H2).
  pose proof (T_pair _ _ _ _ _ _ HAr HBr H1 H2) as Hcp.
  refine (glued_tm_eq _ _ _ (com_sigma A1' B1' _ _ _ t b) _ _ _ _
    (E_sym _ _ _ _ _ (E_com_sigma _ _ _ _ _ _ _ _ _ Hcom)) Hcom);
    [unfold ty_dsubst1; cbn; rewrite !shape_skel_of_dsubst; congruence |].
  destruct n as [| [| n]].
  1, 2: intros sigma; apply rglued_bot;
    [unfold ty_dsubst1; cbn; rewrite !shape_skel_of_dsubst; congruence | exact (has_ty_dsubst _ _ _ _ Hcp)].
  pose proof (kan_ok_sigma_fst _ _ _ _ _ _ _ _ _ HK) as HK1.
  pose proof (kan_ok_sigma_snd _ _ _ _ _ _ _ _ _ HG HK) as HK2.
  pose proof (glued_ty_dom0 false _ _ _ _ _ _ _ _ _ GL) as GL1.
  pose proof (tube_fst _ _ _ _ _ _ _ _ _ _ Hs1' (proj1 (proj2 HK)) Ht) as Ht1.
  pose proof (glued_fst_eval s1 s2 Delta (ty_dsubst1 (dsubst delta r) A1') (ty_dsubst1 (dsubst delta r) B1') b B rho delta ltac:(unfold ty_dsubst1; rewrite shape_skel_of_dsubst; exact Hs1') Hb) as Hb1.
  assert (G1 : glued s1 Delta (ty_dsubst1 (dsubst delta r') A1')
      (com A1' (dsubst delta r) (dsubst delta r') (csubst delta c) (fst t) (fst b))
      (eval n (com A1 r r' c (fst T) (fst B)) rho delta))
    by exact (IHA s1 Delta A1' rho delta r r' c (fst t) (fst b) (fst T) (fst B) n Hs1 Hs1' Rr GL1 HK1 Ht1 Hb1).
  pose proof (glued_fill_at s1 Delta A1' A1 rho delta r _ c (fst t) (fst b) (fst T) (fst B)
    IHF Hs1 Hs1' Rr GL1 HK1 Ht1 Hb1) as GF.
  set (F' := fill A1' (dsubst delta r) (csubst delta c) (fst t) (fst b)) in *.
  set (F := fill A1 r c (fst T) (fst B)) in *.
  assert (G2 : glued s2 Delta (ty_dsubst1 (dsubst delta r') (ty_subst1 F' B1'))
      (com (ty_subst1 F' B1') (dsubst delta r) (dsubst delta r') (csubst delta c) (snd t) (snd b))
      (eval n (com (ty_subst1 F B1) r r' c (snd T) (snd B)) rho delta)).
  { apply (IHB F s2 Delta (ty_subst1 F' B1') rho delta r r' c (snd t) (snd b) (snd T) (snd B) n).
    - rewrite shape_of_subst1; exact Hs2.
    - rewrite shape_of_subst1; exact Hs2'.
    - exact Rr.
    - apply glued_ty_subst1; [apply erel_venv; [exact Rr | apply seq_refl] |]; intros m.
      refine (glued_ty_fam0 false s1 s2 _ A1' B1' A1 B1 _ _ _ _ GL _ (GF m)).
      exact (proj1 (eval_vrel m) _ _ _ _ _ (erel_venv _ _ _ _ Rr (seq_refl _)) (seq_refl _)).
    - exact HK2.
    - exact (tube_snd s1 s2 Delta A1' B1' _ t T rho delta F' Rr Hs2' (proj1 (proj2 HK)) (proj1 (proj2 HK2))
        (fill_tube _ _ _ _ _ _ _ _ HK1) Ht).
    - intros m; rewrite ty_dsubst1_subst1.
      pose proof (proj1 (proj2 (proj2 HK2))) as Hsb; rewrite ty_dsubst1_subst1 in Hsb.
      refine (glued_snd_eval s1 s2 Delta _ (ty_dsubst1 (dsubst delta r) B1') b B rho delta _ Rr _
        (proj1 (proj2 (proj2 HK))) Hsb (fill_base _ _ _ _ _ _ _ _ HK1) Hb m).
      unfold ty_dsubst1; rewrite shape_skel_of_dsubst; exact Hs2'. }
  rewrite ty_dsubst1_subst1 in G2; unfold F' in G2; rewrite fill_dsubst1 in G2.
  set (X := com A1' _ _ _ (fst t) (fst b)) in *.
  set (Y := com (ty_subst1 F' B1') _ _ _ (snd t) (snd b)) in *.
  set (X0 := com A1 r r' c (fst T) (fst B)) in *.
  set (Y0 := com (ty_subst1 F B1) r r' c (snd T) (snd B)) in *.
  change (eval (S (S n)) (com (TSigma A1 B1) r r' c T B) rho delta) with (eval (S n) (pair X0 Y0) rho delta).
  intros sigma.
  change (rglued (SSigma s1 s2) (dctx sigma Delta)
    (TSigma (ty_dsubst sigma (ty_dsubst1 (dsubst delta r') A1')) (ty_dsubst sigma (ty_dsubst1 (dsubst delta r') B1')))
    (pair (tm_dsubst sigma X) (tm_dsubst sigma Y))
    (RPair (eval n X0 rho delta sigma) (eval n Y0 rho delta sigma))).
  apply rglued_pair_at.
  - unfold ty_dsubst1; rewrite !shape_skel_of_dsubst; exact Hs1'.
  - unfold ty_dsubst1; rewrite !shape_skel_of_dsubst; exact Hs2'.
  - exact (wf_ty_dsubst _ _ _ HAr).
  - exact (wf_ty_dsubst _ _ _ HBr).
  - exact (has_ty_dsubst _ _ _ _ H1).
  - rewrite <- ty_dsubst_subst1; exact (has_ty_dsubst _ _ _ _ H2).
  - exact (G1 sigma).
  - rewrite <- ty_dsubst_subst1; exact (G2 sigma).
Qed.

Example glued_com_at_sigma_bool : glued_com_at (TSigma TBool TBool).
Proof. exact (glued_com_at_sigma TBool TBool glued_com_at_bool glued_com_at_bool (fun _ => glued_com_at_bool)). Qed.
