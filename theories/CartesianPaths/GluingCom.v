(** The gluing of C1b's Kan operation at every shape, at one stage
    (GluingReflection.v's [rglue]): a [com] whose line of types is
    glued, whose tube is glued where its cofibration holds and whose
    base is glued is glued to its value. At [bool] this is
    GluingComBool.v. At a path type, evaluation reads an application
    of [com] at [x] as the [com] in the line at [x] (Evaluation.v's
    [vcom]), whose tube is the tube's application where the
    cofibration holds and the type's endpoints where [x] is [0] or
    [1]; the term equals the [com] of [com_path] there, by the rule of
    [com] at path types and the β rule of paths, and that [com] is
    glued by induction on the shape.

    Source: Written here, toward Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §7.5
    (Theorem 7.4, the fundamental theorem, p. 36, whose proof the paper
    leaves to its Agda development), with the case of path types of
    OpenKan.v's [ocomp_com] and the cases of its tube of OpenKan.v's
    [com_path_tube_ocomp]. The paper has no Kan operation.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.GluingComBool, CartesianPaths.Gluing,
    CartesianPaths.GluingReflection, CartesianPaths.ComPathTyping,
    CartesianPaths.VcomTyping, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianPaths Require Import Gluing GluingReflection GluingComBool KanTyping
  ComPathTyping VcomTyping.
Import ListNotations.

(** * The parts of [com_path] at [x] *)

(** The line of [com_path] at [x], after a substitution [θ] of the
    direction and the dimensions. *)
Lemma ty_line_swap th x B :
  ty_dsubst th (ty_dsubst (dup (dscons x dvar)) (ty_dsubst dswap B))
  = ty_dsubst1 (dsubst th (dshift_dim x)) (ty_dsubst (dup th) B).
Proof.
  unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|n]]; cbn;
    try reflexivity; symmetry; apply csubst1_dshift_dim.
Qed.

Lemma cof_com_path x a :
  csubst (dscons x dvar) (com_path_cof a) = cor a (cor (ceq x d0) (ceq x d1)).
Proof.
  unfold com_path_cof; cbn [csubst].
  change (csubst (dscons x dvar) (cshift a)) with (csubst1 x (cshift a)).
  now rewrite csubst1_shift.
Qed.

Lemma tm_dsubst_dup_ins1 x u : tm_dsubst (dup (dscons x dvar)) (tm_dsubst dins1 u) = u.
Proof.
  rewrite tm_dsubst_comp; etransitivity; [| apply tm_dsubst_id].
  apply tm_dsubst_ext; intros [|n]; reflexivity.
Qed.

Lemma tube_com_path x a0 a1 a t :
  tm_dsubst (dup (dscons x dvar)) (com_path_tube a0 a1 a t)
  = tsplit (cshift a) (papp t (dshift_dim x))
      (cor (ceq (dshift_dim x) d0) (ceq (dshift_dim x) d1))
      (tsplit (ceq (dshift_dim x) d0) a0 (ceq (dshift_dim x) d1) a1).
Proof.
  unfold com_path_tube; cbn [tm_dsubst csubst]; rewrite !tm_dsubst_dup_ins1, csubst_up_shift.
  change (csubst (dscons x dvar) (cshift a)) with (csubst1 x (cshift a)).
  now rewrite csubst1_shift.
Qed.

Lemma base_com_path x b : tm_dsubst (dscons x dvar) (com_path_base b) = papp b x.
Proof.
  unfold com_path_base; cbn [tm_dsubst dsubst dscons].
  change (tm_dsubst (dscons x dvar) (tm_dshift b)) with (tm_dsubst1 x (tm_dshift b)).
  now rewrite tm_dsubst1_shift.
Qed.

(** The [com] of [com_path] at [x] is well typed. *)
Lemma kan_ok_com_path Delta B a0 a1 r r' a t b x :
  kan_ok [] Delta (TPath B a0 a1) r r' a t b ->
  kan_ok [] Delta (ty_dsubst (dup (dscons x dvar)) (ty_dsubst dswap B)) r r'
    (cor a (cor (ceq x d0) (ceq x d1)))
    (tsplit (cshift a) (papp t (dshift_dim x))
       (cor (ceq (dshift_dim x) d0) (ceq (dshift_dim x) d1))
       (tsplit (ceq (dshift_dim x) d0) a0 (ceq (dshift_dim x) d1) a1))
    (papp b x).
Proof.
  intros HK; pose proof (kan_ok_dsubst (dscons x dvar) _ _ _ _ _ _ _ _
    (kan_ok_path_body _ _ _ _ _ _ _ _ _ _ HK)) as K.
  cbn [cshift_ctx map] in K.
  rewrite !csubst1_dshift_dim, cof_com_path, tube_com_path, base_com_path in K.
  rewrite dctx_dscons_dshift, dctx_id in K; exact K.
Qed.

(** Its tube is an endpoint of the line where [x] is one. *)
Lemma tube_com_path_ends Delta B a0 a1 a t x :
  wf_ty [] (dshift_ctx Delta) (TPath B a0 a1) ->
  has_ty [cshift a] (dshift_ctx Delta) t (TPath B a0 a1) ->
  forall c e, (c = d0 /\ e = a0) \/ (c = d1 /\ e = a1) ->
  tm_eq [ceq (dshift_dim x) c; cshift (cor a (cor (ceq x d0) (ceq x d1)))] (dshift_ctx Delta)
    (tsplit (cshift a) (papp t (dshift_dim x))
       (cor (ceq (dshift_dim x) d0) (ceq (dshift_dim x) d1))
       (tsplit (ceq (dshift_dim x) d0) a0 (ceq (dshift_dim x) d1) a1))
    e (ty_dsubst (dup (dscons x dvar)) (ty_dsubst dswap B)).
Proof.
  intros HP Ht c e Hce.
  destruct (com_path_tube_typed [] Delta B a0 a1 a t HP Ht) as (_ & _ & E0 & E1).
  set (tx := tsplit (cshift a) (papp t (dshift_dim x))
    (cor (ceq (dshift_dim x) d0) (ceq (dshift_dim x) d1))
    (tsplit (ceq (dshift_dim x) d0) a0 (ceq (dshift_dim x) d1) a1)).
  assert (G : forall c' e', dsubst (dup (dscons x dvar)) c' = c' ->
    tm_eq (ceq (dvar 1) c' :: cshift (com_path_cof a) :: cshift_ctx (cshift_ctx []))
      (dshift_ctx (dshift_ctx Delta)) (com_path_tube a0 a1 a t) (tm_dsubst dins1 e')
      (ty_dsubst dswap B) ->
    tm_eq [ceq (dshift_dim x) c'; cshift (cor a (cor (ceq x d0) (ceq x d1)))]
      (dshift_ctx Delta) tx e' (ty_dsubst (dup (dscons x dvar)) (ty_dsubst dswap B))).
  { intros c' e' Hc E.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ E (dup (dscons x dvar)))
      as E'.
    cbn [map cshift_ctx csubst] in E'.
    rewrite Hc, csubst_up_shift, cof_com_path, tube_com_path, tm_dsubst_dup_ins1 in E'.
    rewrite <- dshift_ctx_dsubst, dctx_dscons_dshift, dctx_id in E'; exact E'. }
  destruct Hce as [[-> ->] | [-> ->]]; apply G; auto.
Qed.

(** * The gluing of [com] *)

Theorem rglue_com s : forall Delta A r r' a t b T tv bv,
  wf_ctx [] Delta -> kan_ok [] Delta A r r' a t b ->
  (forall theta, rglue_ty s (dctx theta (dshift_ctx Delta)) (ty_dsubst theta A) (T theta)) ->
  (forall theta, entails [] (csubst theta (cshift a)) ->
     rglue s (dctx theta (dshift_ctx Delta)) (ty_dsubst theta A) (tm_dsubst theta t)
       (tv theta)) ->
  rglue s Delta (ty_dsubst1 r A) b (bv dvar) ->
  rglue s Delta (ty_dsubst1 r' A) (com A r r' a t b) (vcom s T r r' a tv bv).
Proof.
  induction s as [| s IH]; intros Delta A r r' a t b T tv bv HD HK HT Ht Hb;
    pose proof (HT dvar) as HA; rewrite ty_dsubst_id in HA;
    destruct A as [| B a0 a1]; cbn [rglue_ty] in HA; try (destruct (T dvar); contradiction).
  - change (ty_dsubst1 r' TBool) with TBool; change (ty_dsubst1 r TBool) with TBool in Hb.
    exact (rglue_com_bool _ _ _ _ _ _ _ _ HD HK Ht Hb T).
  - (* An application at [x] is the [com] of [com_path] in the line at [x]. *)
    clear HA; pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
    unfold ty_dsubst1 at 1; cbn [ty_dsubst rglue vcom]; split; [exact Hcom |].
    intros x; cbn [rapp].
    pose proof (kan_ok_com_path _ _ _ _ _ _ _ _ _ x HK) as Kx.
    set (A' := ty_dsubst (dup (dscons x dvar)) (ty_dsubst dswap B)) in *.
    assert (Hty : ty_dsubst1 x (ty_dsubst (dup (dscons r' dvar)) B) = ty_dsubst1 r' A')
      by (unfold ty_dsubst1 at 2, A'; now rewrite ty_line_swap, csubst1_dshift_dim).
    rewrite Hty; eapply rglue_tm_eq; [apply (IH _ _ _ _ _ _ _ _ _ _ HD Kx) | |]; clear IH.
    + (* The line. *)
      intros th; specialize (HT th); cbn [ty_dsubst rglue_ty] in HT.
      destruct (T th) as [|L e0 e1]; [contradiction |].
      destruct HT as (HL & _); cbn [rline]; unfold A'; rewrite ty_line_swap; apply HL.
    + (* The tube: the tube's application where [α] holds, and the
         line's endpoints where [x] is [0] or [1]. *)
      intros th Hth.
      set (x' := dshift_dim x) in *.
      set (tx := tsplit (cshift a) (papp t x') (cor (ceq x' d0) (ceq x' d1))
        (tsplit (ceq x' d0) a0 (ceq x' d1) a1)) in *.
      pose proof Kx as (_ & Htx & _); cbn [cshift_ctx map] in Htx.
      pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Htx th) as Htx'.
      cbn [map] in Htx'; apply (has_ty_cof_cut _ _ _ _ _ Hth) in Htx'.
      pose proof HK as (HP & Ht0 & _); cbn [cshift_ctx map] in HP, Ht0.
      assert (Hend : forall c e, (c = d0 /\ e = a0) \/ (c = d1 /\ e = a1) ->
        entails [] (ceq (dsubst th x') c) ->
        tm_eq [] (dctx th (dshift_ctx Delta)) (tm_dsubst th tx) (tm_dsubst th e)
          (ty_dsubst th A')).
      { intros c e Hce Hc; pose proof (tube_com_path_ends _ _ _ _ _ _ x HP Ht0 c e Hce) as E.
        pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ E th) as E'.
        apply (tm_eq_cof_le _ _ _ _ _ _ E'); intros c' [<- | [<- | []]]; [| exact Hth].
        destruct Hce as [[-> _] | [-> _]]; exact Hc. }
      pose proof (HT th) as HTh; cbn [ty_dsubst rglue_ty] in HTh.
      destruct (T th) as [|L e0 e1]; [contradiction |].
      destruct HTh as (_ & H0 & H1); cbn [rend0 rend1].
      unfold A' in Htx', Hend |- *; rewrite ty_line_swap in Htx', Hend |- *.
      destruct (decide [] (csubst th (cshift a))) eqn:Ea.
      { destruct (Ht th (decide_sound _ _ Ea)) as [_ Hp]; specialize (Hp (dsubst th x')).
        eapply rglue_tm_eq; [exact Hp | | exact Htx'].
        apply E_sym; unfold tx; cbn [tm_dsubst].
        apply E_split_l; [exact Htx' | now apply decide_sound]. }
      unfold cshift at 1 in Hth; cbn [csubst] in Hth; fold (cshift a) in Hth.
      destruct (decide [] (csubst th (ceq x' d0))) eqn:E0.
      { pose proof (decide_nil_eq _ _ E0) as Ex; cbn [dsubst] in Ex.
        eapply rglue_tm_eq;
          [| apply E_sym, (Hend d0 a0); [now left | now apply decide_sound] | exact Htx'].
        unfold x' in Ex; rewrite Ex; exact H0. }
      destruct (entails_nil_or _ _ Hth) as [Ha | H01];
        [rewrite (decide_complete _ _ Ha) in Ea; discriminate |].
      assert (E0' : decide [] (ceq (dsubst th x') d0) = false) by exact E0.
      destruct (entails_nil_or _ _ H01) as [Hx0 | Hx1];
        [rewrite (decide_complete [] (ceq (dsubst th x') d0) Hx0) in E0'; discriminate |].
      pose proof (decide_nil_eq _ _ (decide_complete _ _ Hx1)) as Ex; cbn [dsubst] in Ex.
      eapply rglue_tm_eq;
        [| apply E_sym, (Hend d1 a1); [now right | exact Hx1] | exact Htx'].
      unfold dshift_dim; rewrite Ex; exact H1.
    + (* The base, applied at [x]. *)
      pose proof Hb as [_ Hbx]; specialize (Hbx x); rewrite dsubst_id.
      unfold ty_dsubst1 at 1, A'; rewrite ty_line_swap, csubst1_dshift_dim; exact Hbx.
    + (* [com] at the path type, applied at [x], is the [com] in the line. *)
      rewrite <- Hty.
      pose proof (E_com_path _ _ _ _ _ _ _ _ _ _ Hcom) as Ecp.
      pose proof (has_ty_com_path _ _ _ _ _ _ _ _ _ _ HK) as Hcp.
      unfold ty_dsubst1 in Ecp, Hcp; cbn [ty_dsubst] in Ecp, Hcp; rewrite com_path_parts in Hcp.
      pose proof (E_path_beta _ _ _ _ _ _ x Hcp) as Ebeta.
      unfold tm_dsubst1 in Ebeta; cbn [tm_dsubst] in Ebeta.
      rewrite !csubst1_dshift_dim, cof_com_path, tube_com_path, base_com_path in Ebeta.
      apply E_sym, E_trans with (papp (com_path B a0 a1 r r' a t b) x);
        [eapply E_papp; [exact Ecp | apply Entailment.E_refl] | exact Ebeta].
    + rewrite <- Hty; unfold ty_dsubst1 in Hcom at 1; cbn [ty_dsubst] in Hcom.
      eapply T_papp; exact Hcom.
Qed.
