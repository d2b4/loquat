(** The Kan property of C3's gluing relation at one environment
    (GluingComAtLine.v's [glued_com_at]) at path lines, from the
    property at the line's part: a composition at a path type is glued
    to its value when the composition under the path's binder in
    [com_path] is, its tube a split of the path's tube applied and the
    endpoints, glued face by face, and its base the base applied. Part
    (d6d4b3c1) of C3's Dec (docs/plans/c3-dec.md), with
    GluingComAtLine.v.

    Source: Written here, following C3's GluingComPath.v, whose
    [glued_com_rule_path] proves the rule at a path line in the glued
    judgments, here at the level of values, and GluingPaths.v's
    [glued_T_plam], for the Kan operation of path types of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.10 (path types and
    their Kan operation, pp. 446–447).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComAtLine,
    CartesianCircle.GluingConv, CartesianCircle.GluingPaths,
    CartesianCircle.GluingTypeParts, CartesianCircle.KanTyping,
    CartesianCircle.ComPathTyping, CartesianCircle.TypingInversion,
    CartesianCircle.CofStability, CartesianCircle.ContextLaws,
    CartesianCircle.SyntaxLaws, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export GluingComAtLine.
From Loquat.CartesianCircle Require Import GluingConv GluingPaths GluingTypeParts KanTyping
  ComPathTyping TypingInversion CofStability ContextLaws SyntaxLaws.
Import ListNotations.

(** * Paths at the level of values *)

Lemma rglued_plam_at s1 G A a0 a1 X f :
  shape_skel s1 = shape_skel (shape_of A) ->
  has_ty [] G (plam X) (TPath A a0 a1) ->
  (forall q, rglued s1 G (ty_dsubst1 q A) (tm_dsubst1 q X) (f q)) ->
  rglued (SPath s1) G (TPath A a0 a1) (plam X) (RPath f).
Proof.
  intros Hs HX H; apply rglued_path_intro; [exact HX |]; intros q [| m].
  - apply rglued_bot; [unfold ty_dsubst1; rewrite shape_skel_of_dsubst; congruence | exact (T_papp _ _ _ _ _ _ q HX)].
  - cbn [vpapp]; refine (rglued_tm_eq _ _ _ _ _ _ _ (H q) (E_sym _ _ _ _ _ (E_path_beta _ _ _ _ _ _ q HX))
      (T_papp _ _ _ _ _ _ q HX)).
    unfold ty_dsubst1; rewrite shape_skel_of_dsubst; congruence.
Qed.

Lemma rglued_path_elim s1 G T1 t0 t1 u a :
  rglued (SPath s1) G (TPath T1 t0 t1) u a ->
  forall q n, rglued s1 G (ty_dsubst1 q T1) (papp u q) (vpapp n a q).
Proof. intros [_ H]; exact H. Qed.

Lemma rglued_path_elim_dsubst s1 G sigma T1 t0 t1 u a :
  rglued (SPath s1) G (ty_dsubst sigma (TPath T1 t0 t1)) u a ->
  forall q n, rglued s1 G (ty_dsubst1 q (ty_dsubst (dup sigma) T1)) (papp u q) (vpapp n a q).
Proof. intros H; exact (rglued_path_elim _ _ _ _ _ _ _ H). Qed.

Lemma rglued_split_l s G T a u b v x : shape_skel s = shape_skel (shape_of T) ->
  has_ty [] G (tsplit a u b v) T -> entails [] a -> rglued s G T u x -> rglued s G T (tsplit a u b v) x.
Proof.
  intros Hs Ht Ha H; exact (rglued_tm_eq _ _ _ _ _ _ Hs H (E_sym _ _ _ _ _ (E_split_l _ _ _ _ _ _ _ Ht Ha)) Ht).
Qed.

Lemma rglued_split_r s G T a u b v x : shape_skel s = shape_skel (shape_of T) ->
  has_ty [] G (tsplit a u b v) T -> entails [] b -> rglued s G T v x -> rglued s G T (tsplit a u b v) x.
Proof.
  intros Hs Ht Hb H; exact (rglued_tm_eq _ _ _ _ _ _ Hs H (E_sym _ _ _ _ _ (E_split_r _ _ _ _ _ _ _ Ht Hb)) Ht).
Qed.

Lemma has_ty_cut a G t T : has_ty [a] G t T -> entails [] a -> has_ty [] G t T.
Proof. intros H Ha; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H [] (cof_le_cut _ _ Ha)). Qed.

Lemma glued_com_path_tube_at s1 Delta A1' a0' a1' A1 a0 a1 rho delta c t T :
  erel rho rho -> shape_skel s1 = shape_skel (shape_of A1') ->
  glued_ty (SPath s1) (dshift_ctx Delta) (TPath A1' a0' a1') (TPath A1 a0 a1) (venv dshift rho) (dup delta) ->
  has_ty [cshift (com_path_cof (csubst delta c))] (dshift_ctx (dshift_ctx Delta))
    (com_path_tube a0' a1' (csubst delta c) t) (ty_dsubst dswap A1') ->
  (forall m tau, entails [] (csubst tau (cshift (csubst delta c))) ->
     rglued (SPath s1) (dctx tau (dshift_ctx Delta)) (ty_dsubst tau (TPath A1' a0' a1')) (tm_dsubst tau t)
       (eval m T (venv dshift rho) (dup delta) tau)) ->
  forall m tau, entails [] (csubst tau (cshift (com_path_cof (csubst delta c)))) ->
  rglued s1 (dctx tau (dshift_ctx (dshift_ctx Delta))) (ty_dsubst tau (ty_dsubst dswap A1'))
    (tm_dsubst tau (com_path_tube a0' a1' (csubst delta c) t))
    (eval m (com_path_tube a0 a1 c T) (venv dshift (venv dshift rho)) (dup (dup delta)) tau).
Proof.
  intros Rr Hsk GL Htube Ht m tau Hc.
  pose proof (has_ty_cut _ _ _ _ (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Htube tau) Hc) as Htt.
  assert (Hsk' : shape_skel s1 = shape_skel (shape_of (ty_dsubst tau (ty_dsubst dswap A1'))))
    by (rewrite !shape_skel_of_dsubst; exact Hsk).
  destruct m as [| m]; [exact (rglued_bot _ _ _ _ (eq_sym Hsk') Htt) |].
  set (E := venv dshift (venv dshift rho)); set (D := dup (dup delta)); set (C := csubst delta c) in *.
  assert (RE : erel (venv dins1 (venv dshift rho)) E)
    by (apply erel_venv2; [exact Rr | intros i; reflexivity]).
  assert (HD : seq (dcomp D dins1) (dcomp dins1 (dup delta))) by (intros [| i]; unfold D, dcomp; deq).
  assert (Hctx : forall G, dctx tau (dctx dins1 (dshift_ctx G)) = dctx tau (dshift_ctx (dshift_ctx G)))
    by (intros G; rewrite <- (dctx_dshift G), <- (dctx_dshift (dctx dshift G)), !dctx_comp;
        apply dctx_ext; intros i; deq).
  assert (Ec : csubst (dcomp tau D) (cshift (cshift c)) = csubst tau (cshift (cshift C)))
    by (unfold C, D, cshift, dcomp; rewrite !csubst_comp; apply csubst_ext; intros i; deq).
  unfold com_path_tube in Htt |- *.
  change (eval (S m) (tsplit (cshift (cshift c)) (papp (tm_dsubst dins1 T) (dvar 1))
      (cor (ceq (dvar 1) d0) (ceq (dvar 1) d1))
      (tsplit (ceq (dvar 1) d0) (tm_dsubst dins1 a0) (ceq (dvar 1) d1) (tm_dsubst dins1 a1))) E D tau)
    with (if decide [] (csubst (dcomp tau D) (cshift (cshift c)))
          then eval m (papp (tm_dsubst dins1 T) (dvar 1)) E D tau
          else eval m (tsplit (ceq (dvar 1) d0) (tm_dsubst dins1 a0) (ceq (dvar 1) d1) (tm_dsubst dins1 a1))
                 E D tau).
  rewrite Ec.
  destruct (split_inv _ _ _ _ _ _ _ Htt) as (_ & Hu & Hv & _).
  destruct (decide [] (csubst tau (cshift (cshift C)))) eqn:Ed.
  - (* The tube, where the cofibration holds. *)
    pose proof (decide_sound _ _ Ed) as Ha.
    apply (rglued_split_l _ _ _ _ _ _ _ _ Hsk' Htt Ha).
    pose proof (has_ty_cut _ _ _ _ Hu Ha) as Hu'.
    destruct m as [| m]; [exact (rglued_bot _ _ _ _ (eq_sym Hsk') Hu') |].
    assert (Hc1 : entails [] (csubst (dcomp tau dins1) (cshift C))).
    { replace (csubst (dcomp tau dins1) (cshift C)) with (csubst tau (cshift (cshift C))); [exact Ha |].
      unfold cshift; rewrite !csubst_comp; apply csubst_ext; intros i; deq. }
    pose proof (Ht m _ Hc1) as Gt.
    assert (Gt' : rglued (SPath s1) (dctx (dcomp tau dins1) (dshift_ctx Delta))
      (ty_dsubst (dcomp tau dins1) (TPath A1' a0' a1')) (tm_dsubst (dcomp tau dins1) t)
      (eval m (tm_dsubst dins1 T) E D tau)).
    { apply (proj2 (rglued_sim _ _ _ _ _ _ (eval_dsubst_sim m T dins1 E D tau))).
      refine (rglued_req _ _ _ _ _ _ (rrel_req _ _ _) Gt).
      apply rrel_sym, eval_restage;
        [apply erel_venv; [exact Rr | apply seq_refl] | exact RE | intros i; symmetry; apply HD]. }
    refine (rglued_eqs _ _ _ _ _ _ _ _ _ (rglued_path_elim_dsubst _ _ _ _ _ _ _ _ Gt' (tau 1) m) _ _ _ (req_refl _)).
    + rewrite <- Hctx, dctx_comp; apply dctx_ext; intros i; reflexivity.
    + unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|i]]; unfold dcomp; deq.
    + change (papp (tm_dsubst (dcomp tau dins1) t) (tau 1) = papp (tm_dsubst tau (tm_dsubst dins1 t)) (tau 1)).
      rewrite tm_dsubst_comp; reflexivity.
  - (* The endpoints, where [x] is [0] or [1]. *)
    destruct (entails_nil_or _ _ Hc) as [Ha | Hor];
      [rewrite (decide_complete [] (csubst tau (cshift (cshift C))) Ha) in Ed; discriminate |].
    apply (rglued_split_r _ _ _ _ _ _ _ _ Hsk' Htt Hor).
    pose proof (has_ty_cut _ _ _ _ Hv Hor) as Hv'.
    destruct m as [| m]; [exact (rglued_bot _ _ _ _ (eq_sym Hsk') Hv') |].
    change (eval (S m) (tsplit (ceq (dvar 1) d0) (tm_dsubst dins1 a0) (ceq (dvar 1) d1) (tm_dsubst dins1 a1))
        E D tau)
      with (if decide [] (ceq (tau 1) d0) then eval m (tm_dsubst dins1 a0) E D tau
            else eval m (tm_dsubst dins1 a1) E D tau).
    destruct (glued_ty_ends _ _ _ _ _ _ _ _ _ _ GL) as [G0 G1].
    destruct (decide [] (ceq (tau 1) d0)) eqn:E0.
    + pose proof (decide_sound _ _ E0) as H0.
      apply (rglued_split_l _ _ _ _ _ _ _ _ Hsk' Hv' H0).
      pose proof (glued_eval_dsubst dins1 _ _ _ _ _ _ _ E D m (erel_venv _ _ _ _ Rr (seq_refl _)) RE HD
        (G0 m) tau) as G.
      refine (rglued_eqs _ _ _ _ _ _ _ _ _ G (Hctx Delta) _ eq_refl (req_refl _)).
      pose proof (entails_nil_eq _ _ H0) as H1.
      unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|i]]; unfold dcomp;
        [cbn; rewrite H1; reflexivity | deq | deq].
    + destruct (entails_nil_or _ _ Hor) as [H0 | H0];
        [rewrite (decide_complete [] (ceq (tau 1) d0) H0) in E0; discriminate |].
      apply (rglued_split_r _ _ _ _ _ _ _ _ Hsk' Hv' H0).
      pose proof (glued_eval_dsubst dins1 _ _ _ _ _ _ _ E D m (erel_venv _ _ _ _ Rr (seq_refl _)) RE HD
        (G1 m) tau) as G.
      refine (rglued_eqs _ _ _ _ _ _ _ _ _ G (Hctx Delta) _ eq_refl (req_refl _)).
      pose proof (entails_nil_eq (tau 1) d1 H0) as H1.
      unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|i]]; unfold dcomp;
        [cbn; rewrite H1; reflexivity | deq | deq].
Qed.

Theorem glued_com_at_path A1 a0 a1 :
  glued_com_at (ty_dsubst dswap A1) -> glued_com_at (TPath A1 a0 a1).
Proof.
  intros IH s Delta A' rho delta r r' c t b T B n Hs Hs' Rr GL HK Ht Hb.
  destruct s as [| | | s1 | |]; cbn in Hs; try discriminate; injection Hs as Hs.
  destruct A' as [| | | A1' a0' a1' | |];
    try solve [exfalso; destruct (glued_ty_base _ _ _ _ _ _ GL) as [_ []]].
  cbn in Hs'; injection Hs' as Hs'.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  pose proof (has_ty_com_path _ _ _ _ _ _ _ _ _ _ HK) as Hcp.
  refine (glued_tm_eq _ _ _ (com_path A1' a0' a1' _ _ _ t b) _ _ _ _
    (E_sym _ _ _ _ _ (E_com_path _ _ _ _ _ _ _ _ _ _ Hcom)) Hcom);
    [cbn; rewrite shape_skel_of_dsubst; congruence |].
  assert (E1 : forall q, dsubst (dup delta) (dshift_dim q) = dshift_dim (dsubst delta q))
    by (intros q; unfold dshift_dim; rewrite !dsubst_comp; apply dsubst_ext; intros; reflexivity).
  assert (E2 : csubst (dup delta) (com_path_cof c) = com_path_cof (csubst delta c))
    by (unfold com_path_cof, cshift; cbn; rewrite !csubst_comp; reflexivity).
  destruct n as [| [| n]].
  1, 2: intros sigma; apply rglued_bot;
    [unfold ty_dsubst1; rewrite !shape_skel_of_dsubst; cbn; congruence | exact (has_ty_dsubst _ _ _ _ Hcp)].
  change (eval (S (S n)) (com (TPath A1 a0 a1) r r' c T B) rho delta)
    with (eval (S n) (plam (com (ty_dsubst dswap A1) (dshift_dim r) (dshift_dim r') (com_path_cof c)
      (com_path_tube a0 a1 c T) (com_path_base B))) rho delta).
  rewrite !com_path_parts in Hcp |- *.
  set (X := com (ty_dsubst dswap A1') _ _ _ _ _) in Hcp |- *.
  set (Y := com (ty_dsubst dswap A1) _ _ _ _ _).
  assert (G : glued s1 (dshift_ctx Delta) (ty_dsubst1 (dshift_dim (dsubst delta r')) (ty_dsubst dswap A1')) X
    (eval n Y (venv dshift rho) (dup delta))).
  { pose proof (IH s1 (dshift_ctx Delta) (ty_dsubst dswap A1') (venv dshift rho) (dup delta) (dshift_dim r)
      (dshift_dim r') (com_path_cof c) (com_path_tube a0' a1' (csubst delta c) t) (com_path_base b)
      (com_path_tube a0 a1 c T) (com_path_base B) n) as G0.
    rewrite !E1, E2 in G0.
    apply G0; [rewrite shape_skel_of_dsubst; congruence | rewrite shape_skel_of_dsubst; congruence
      | apply erel_venv; [exact Rr | apply seq_refl] | | exact (kan_ok_path_body _ _ _ _ _ _ _ _ _ _ HK) | |].
    - pose proof (glued_ty_dsubst dswap _ _ _ _ _ _ (glued_ty_line _ _ _ _ _ _ _ _ _ _ GL)) as GL2.
      rewrite (proj2 (ctx_dsubst_fix2 dswap [] Delta (fun n => eq_refl))) in GL2.
      apply (glued_ty_code_dsubst _ _ _ _ _ _ _ _ ltac:(intros i; reflexivity)).
      refine (glued_ty_ext _ _ _ _ _ _ _ _ GL2 _ _ _).
      + apply erel_venv; [apply erel_venv; [exact Rr | apply seq_refl] | apply seq_refl].
      + apply env_req_of_erel, erel_venv3; [exact Rr | intros i; deq].
      + intros [|[|i]]; unfold dcomp; deq.
    - exact (glued_com_path_tube_at _ _ _ _ _ _ _ _ _ _ _ _ _ Rr Hs' GL
        (proj1 (proj2 (kan_ok_path_body _ _ _ _ _ _ _ _ _ _ HK))) Ht).
    - intros [| m] sigma.
      + apply rglued_bot; [unfold ty_dsubst1; rewrite !shape_skel_of_dsubst; congruence |].
        exact (has_ty_dsubst _ _ _ _ (proj1 (proj2 (proj2 (kan_ok_path_body _ _ _ _ _ _ _ _ _ _ HK))))).
      + pose proof (glued_eval_dsubst dshift _ _ _ _ _ _ _ _ (dup delta) m Rr
          (erel_venv _ _ _ _ Rr (seq_refl _)) ltac:(intros i; deq) (Hb m) sigma)
          as Gs.
        rewrite dctx_dshift in Gs.
        change (ty_dsubst sigma (ty_dsubst dshift (ty_dsubst1 (dsubst delta r) (TPath A1' a0' a1'))))
          with (TPath (ty_dsubst (dup sigma) (ty_dsubst (dup dshift) (ty_dsubst (dup (dscons (dsubst delta r) dvar)) A1')))
            (tm_dsubst sigma (tm_dsubst dshift (tm_dsubst (dscons (dsubst delta r) dvar) a0')))
            (tm_dsubst sigma (tm_dsubst dshift (tm_dsubst (dscons (dsubst delta r) dvar) a1')))) in Gs.
        refine (rglued_eqs _ _ _ _ _ _ _ _ _ (rglued_path_elim _ _ _ _ _ _ _ Gs (sigma 0) m) eq_refl _ _ (req_refl _)).
        * unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|i]]; deq.
        * reflexivity. }
  clear Hcom; intros sigma; cbn [eval].
  pose proof (has_ty_dsubst sigma _ _ _ Hcp) as Hcp'.
  set (R' := dsubst delta r') in *.
  change (ty_dsubst sigma (ty_dsubst1 R' (TPath A1' a0' a1'))) with
    (TPath (ty_dsubst (dup sigma) (ty_dsubst (dup (dscons R' dvar)) A1'))
       (tm_dsubst sigma (tm_dsubst (dscons R' dvar) a0')) (tm_dsubst sigma (tm_dsubst (dscons R' dvar) a1')))
    in Hcp' |- *.
  change (tm_dsubst sigma (plam X)) with (plam (tm_dsubst (dup sigma) X)) in Hcp' |- *.
  assert (Hsk : shape_skel s1 = shape_skel (shape_of (ty_dsubst (dup sigma) (ty_dsubst (dup (dscons R' dvar)) A1'))))
    by (rewrite !shape_skel_of_dsubst; exact Hs').
  apply (rglued_plam_at _ _ _ _ _ _ _ Hsk Hcp').
  intros q.
  pose proof (G (dscons q sigma)) as Gq.
  refine (rglued_eqs _ _ _ _ _ _ _ _ _ Gq _ _ _ _).
  - apply dctx_dscons_dshift.
  - unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|i]]; cbn; unfold dshift_dim; rewrite ?dsubst_comp; try reflexivity; deq.
  - symmetry; apply tm_dsubst1_dup.
  - apply rrel_req, rrel_sym, eval_restage0; [apply erel_venv; [exact Rr | apply seq_refl] | |].
    + apply erel_venv1; [exact Rr | intros [| i]; unfold dcomp; deq].
    + intros [| i]; unfold dcomp; deq.
Qed.

(** * Examples *)

(** The property at a line of paths in [bool], from the property at
    [bool]. *)
Example glued_com_at_path_bool a0 a1 : glued_com_at (TPath TBool a0 a1).
Proof. exact (glued_com_at_path TBool a0 a1 glued_com_at_bool). Qed.
