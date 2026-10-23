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
    CartesianPaths.VcomTyping, CartesianInterval.Decision,
    CartesianPaths.KanTyping, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianPaths Require Import Gluing GluingReflection GluingComBool KanTyping
  ComPathTyping VcomTyping.
Import ListNotations.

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
      by (unfold ty_dsubst1 at 2, A'; now rewrite ty_line_swap, dsubst_shift_dim).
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
      unfold ty_dsubst1 at 1, A'; rewrite ty_line_swap, dsubst_shift_dim; exact Hbx.
    + (* [com] at the path type, applied at [x], is the [com] in the line. *)
      rewrite <- Hty.
      pose proof (E_com_path _ _ _ _ _ _ _ _ _ _ Hcom) as Ecp.
      pose proof (has_ty_com_path _ _ _ _ _ _ _ _ _ _ HK) as Hcp.
      unfold ty_dsubst1 in Ecp, Hcp; cbn [ty_dsubst] in Ecp, Hcp; rewrite com_path_parts in Hcp.
      pose proof (E_path_beta _ _ _ _ _ _ x Hcp) as Ebeta.
      unfold tm_dsubst1 in Ebeta; cbn [tm_dsubst] in Ebeta.
      rewrite !dsubst_shift_dim, cof_com_path, tube_com_path, base_com_path in Ebeta.
      apply E_sym, E_trans with (papp (com_path B a0 a1 r r' a t b) x);
        [eapply E_papp; [exact Ecp | apply Entailment.E_refl] | exact Ebeta].
    + rewrite <- Hty; unfold ty_dsubst1 in Hcom at 1; cbn [ty_dsubst] in Hcom.
      eapply T_papp; exact Hcom.
Qed.
