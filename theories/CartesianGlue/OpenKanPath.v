(** Computability of C2's Kan operation at path types, for open terms,
    given it at smaller types: [com] is [com_path], whose applications
    to a dimension are [com]s in the line of the path type, with the
    tube of the left side applied on [α] and the endpoints on [x = 0]
    and [x = 1].

    Source: Written here, following C1c's OpenKanPath.v
    (CartesianPiSigma), whose statements hold unchanged over C2's
    judgments, and C1b's OpenKan.v (CartesianPaths), whose case of path
    types C1c's file restates over its terms as a lemma with the
    predicate at smaller types as hypothesis, after Huber, Canonicity
    for Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.19 (1)
    (p. 23).

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.OpenKan, CartesianInterval.Decision,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianGlue Require Export OpenKan.
Import ListNotations.

(** * The tube of [com_path] *)

Lemma dctx_ins1 theta Gamma :
  dctx (fun n => dsubst theta (dins1 n)) (dshift_ctx Gamma)
  = dctx theta (dshift_ctx (dshift_ctx Gamma)).
Proof. rewrite <- (proj2 (ctx_dsubst_ins1 [] Gamma)), dctx_comp; reflexivity. Qed.

Lemma com_path_tube_ocomp Gamma B a0 a1 a t :
  wf_ty [] (dshift_ctx Gamma) (TPath B a0 a1) ->
  has_ty [cshift a] (dshift_ctx Gamma) t (TPath B a0 a1) ->
  ocompty (dshift_ctx Gamma) (TPath B a0 a1) ->
  ocomp_on (cshift a) (dshift_ctx Gamma) (TPath B a0 a1) t ->
  ocomp_on (cshift (com_path_cof a)) (dshift_ctx (dshift_ctx Gamma)) (ty_dsubst dswap B)
    (com_path_tube a0 a1 a t).
Proof.
  intros HP Ht HPc Hton theta Hth.
  rewrite ocompty_path in HPc; destruct HPc as (_ & _ & HcB & Hc0 & Hc1).
  destruct (com_path_tube_typed [] Gamma B a0 a1 a t HP Ht) as (_ & HT & HE0 & HE1).
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ HT theta) as HT'.
  cbn [map] in HT'; apply (has_ty_cof_cut _ _ _ _ _ Hth) in HT'.
  assert (Hcut : forall c u v C, entails [] (csubst theta c) ->
    tm_eq [c; cshift (com_path_cof a)] (dshift_ctx (dshift_ctx Gamma)) u v C ->
    tm_eq [] (dctx theta (dshift_ctx (dshift_ctx Gamma)))
      (tm_dsubst theta u) (tm_dsubst theta v) (ty_dsubst theta C)).
  { intros c u v C Hc H.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H theta) as H'.
    apply (tm_eq_cof_le _ _ _ _ _ _ H'); intros c' [<- | [<- | []]]; assumption. }
  clear HT HP.
  change (csubst theta (cshift (com_path_cof a))) with (cor (csubst theta (cshift (cshift a)))
    (cor (ceq (theta 1) d0) (ceq (theta 1) d1))) in Hth.
  set (nu := fun n => dsubst theta (dins1 n)).
  assert (Hty : ocompty (dctx theta (dshift_ctx (dshift_ctx Gamma)))
                  (ty_dsubst theta (ty_dsubst dswap B))).
  { specialize (HcB nu (theta 1)); unfold nu in HcB; rewrite dctx_ins1 in HcB.
    replace (ty_dsubst theta (ty_dsubst dswap B)) with (ty_dsubst (dscons (theta 1) nu) B);
      [exact HcB |].
    rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|n]]; reflexivity. }
  destruct (entails_nil_or _ _ Hth) as [Ha | H01];
    [| destruct (entails_nil_or _ _ H01) as [H0 | H1]].
  - (* On [α], the tube of the left side applied to [x]. *)
    unfold com_path_tube in HT' |- *; cbn [tm_dsubst] in HT' |- *.
    eapply ocomp_tm_eq; [exact Hty | | apply E_sym, E_split_l; [exact HT' | exact Ha] | exact HT'].
    assert (Hnu : csubst nu (cshift a) = csubst theta (cshift (cshift a)))
      by (unfold cshift; rewrite !csubst_comp; now apply csubst_ext).
    pose proof (Hton nu ltac:(now rewrite Hnu)) as Hn.
    cbn [ty_dsubst] in Hn; rewrite ocomp_path in Hn.
    destruct Hn as [_ Hn]; specialize (Hn dvar (theta 1)); rewrite tm_dsubst_id, dctx_id in Hn.
    unfold nu in Hn; rewrite dctx_ins1 in Hn.
    rewrite tm_dsubst_comp; fold nu.
    replace (ty_dsubst theta (ty_dsubst dswap B))
      with (ty_dsubst (dscons (theta 1) dvar) (ty_dsubst (dup nu) B)); [exact Hn |].
    rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|n]]; cbn; try reflexivity.
    all: apply dsubst_shift_dim.
  - (* On [x = 0], the endpoint [a0]. *)
    pose proof (Hcut (ceq (dvar 1) d0) _ _ _ H0 HE0) as Hq.
    pose proof (entails_nil_eq _ _ H0) as Heq.
    pose proof (ocomp_dsubst nu _ _ _ Hc0) as Hn; unfold nu in Hn; rewrite dctx_ins1 in Hn.
    fold nu in Hn.
    replace (ty_dsubst nu (ty_dsubst1 d0 B)) with (ty_dsubst theta (ty_dsubst dswap B)) in Hn.
    2: { unfold ty_dsubst1, nu; rewrite !ty_dsubst_comp; apply ty_dsubst_ext;
         intros [|[|n]]; cbn; congruence. }
    rewrite tm_dsubst_comp in Hq; fold nu in Hq.
    eapply ocomp_tm_eq; [exact Hty | exact Hn | apply E_sym, Hq |].
    exact HT'.
  - (* On [x = 1], the endpoint [a1]. *)
    pose proof (Hcut (ceq (dvar 1) d1) _ _ _ H1 HE1) as Hq.
    pose proof (entails_nil_eq _ _ H1) as Heq.
    pose proof (ocomp_dsubst nu _ _ _ Hc1) as Hn; unfold nu in Hn; rewrite dctx_ins1 in Hn.
    fold nu in Hn.
    replace (ty_dsubst nu (ty_dsubst1 d1 B)) with (ty_dsubst theta (ty_dsubst dswap B)) in Hn.
    2: { unfold ty_dsubst1, nu; rewrite !ty_dsubst_comp; apply ty_dsubst_ext;
         intros [|[|n]]; cbn; congruence. }
    rewrite tm_dsubst_comp in Hq; fold nu in Hq.
    eapply ocomp_tm_eq; [exact Hty | exact Hn | apply E_sym, Hq |].
    exact HT'.
Qed.

(** * [com] at a path type *)

Theorem kan_comp_path B a0 a1 :
  (forall A, ty_size A < ty_size (TPath B a0 a1) -> kan_comp A) -> kan_comp (TPath B a0 a1).
Proof.
  intros IH Gamma r r' a t b HG HK HtyA Hton Hb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  (* A path type: [com] is [com_path], whose applications are [com]s
     in the line. *)
  pose proof (has_ty_com_path _ _ _ _ _ _ _ _ _ _ HK) as Hcp0.
  pose proof (ocompty_dsubst (dscons r' dvar) _ _ HtyA) as HtyR.
  rewrite dctx_dscons_dshift, dctx_id in HtyR.
  apply ocomp_tm_eq with (com_path B a0 a1 r r' a t b);
    [exact HtyR | | apply E_sym, E_com_path, Hcom | exact Hcom].
  unfold ty_dsubst1; cbn [ty_dsubst]; apply ocomp_path; split; [exact Hcp0 |]; intros rho s.
  rewrite tm_dsubst_com_path, com_path_parts.
  pose proof (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as Kr; cbn [map ty_dsubst] in Kr.
  pose proof (has_ty_com_path _ _ _ _ _ _ _ _ _ _ Kr) as Hcp.
  unfold ty_dsubst1 in Hcp; cbn [ty_dsubst] in Hcp; rewrite com_path_parts in Hcp.
  pose proof (E_path_beta _ _ _ _ _ _ s Hcp) as Hbeta.
  replace (ty_dsubst (dscons s rho) (ty_dsubst (dup (dscons r' dvar)) B))
    with (ty_dsubst1 s (ty_dsubst (dup (dscons (dsubst rho r') dvar))
            (ty_dsubst (dup (dup rho)) B))).
  2: { unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext;
       intros [|[|n]]; cbn; try reflexivity.
       - rewrite !dsubst_comp; apply dsubst_ext; intros m; cbn; apply dsubst_id.
       - rewrite !dsubst_comp; etransitivity; [| apply dsubst_id];
           apply dsubst_ext; intros m; reflexivity. }
  pose proof (T_papp _ _ _ _ _ _ s Hcp) as Hps.
  pose proof (ocompty_dsubst (dup rho) _ _ HtyA) as Hr1; rewrite <- dshift_ctx_dsubst in Hr1.
  pose proof (ocompty_dsubst (dscons (dsubst rho r') dvar) _ _ Hr1) as Hr2.
  rewrite dctx_dscons_dshift, dctx_id in Hr2; cbn [ty_dsubst] in Hr2.
  rewrite ocompty_path in Hr2; destruct Hr2 as (_ & _ & HX & _).
  specialize (HX dvar s); rewrite dctx_id in HX.
  eapply ocomp_tm_eq; [exact HX | | apply E_sym, Hbeta | exact Hps].
  clear Hbeta Hcp Hcom Hps Hcp0 HX Hr1 HtyR.
  pose proof (kan_ok_dsubst (dscons s dvar) _ _ _ _ _ _ _ _
    (kan_ok_path_body _ _ _ _ _ _ _ _ _ _ Kr)) as Kb.
  cbn [map cshift_ctx] in Kb; rewrite dctx_dscons_dshift, dctx_id in Kb.
  unfold tm_dsubst1 at 1; cbn [tm_dsubst].
  replace (ty_dsubst1 s (ty_dsubst (dup (dscons (dsubst rho r') dvar))
             (ty_dsubst (dup (dup rho)) B)))
    with (ty_dsubst1 (dsubst (dscons s dvar) (dshift_dim (dsubst rho r')))
            (ty_dsubst (dup (dscons s dvar)) (ty_dsubst dswap (ty_dsubst (dup (dup rho)) B)))).
  2: { rewrite dsubst_shift_dim; unfold ty_dsubst1; rewrite !ty_dsubst_comp;
       apply ty_dsubst_ext; intros [|[|n]]; cbn; rewrite ?dsubst_shift_dim; try reflexivity.
       rewrite !dsubst_comp; apply dsubst_ext; intros m; reflexivity. }
  apply (IH (ty_dsubst (dup (dscons s dvar)) (ty_dsubst dswap (ty_dsubst (dup (dup rho)) B))));
    [rewrite !ty_size_dsubst; simpl; lia | apply wf_ctx_dsubst, HG | exact Kb | | |].
  + (* The line, an instance of the path type's line. *)
    pose proof HtyA as HP; rewrite ocompty_path in HP; destruct HP as (_ & _ & HB & _).
    specialize (HB (dup rho) (dshift_dim s)); rewrite <- dshift_ctx_dsubst in HB.
    replace (ty_dsubst (dup (dscons s dvar)) (ty_dsubst dswap (ty_dsubst (dup (dup rho)) B)))
      with (ty_dsubst (dscons (dshift_dim s) (dup rho)) B); [exact HB |].
    rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|n]]; cbn; try reflexivity.
    rewrite !dsubst_comp; apply dsubst_ext; intros m; reflexivity.
  + (* The tube, case by case. *)
    assert (Hctx : dshift_ctx (dctx rho Gamma)
        = dctx (dup (dscons s dvar)) (dshift_ctx (dshift_ctx (dctx rho Gamma))))
      by (rewrite <- dshift_ctx_dsubst, dctx_dscons_dshift, dctx_id; reflexivity).
    rewrite Hctx, <- csubst_up_shift; apply ocomp_on_dsubst.
    pose proof (ocomp_on_dsubst _ _ _ _ (dup rho) Hton) as Hr.
    rewrite csubst_up_shift, <- dshift_ctx_dsubst in Hr.
    pose proof (ocompty_dsubst (dup rho) _ _ HtyA) as Hty; rewrite <- dshift_ctx_dsubst in Hty.
    apply com_path_tube_ocomp; [exact (proj1 Kr) | exact (proj1 (proj2 Kr)) | exact Hty | exact Hr].
  + (* The base, an application of the base. *)
    unfold com_path_base; cbn [tm_dsubst dsubst dscons].
    change (tm_dsubst (dscons s dvar) (tm_dshift (tm_dsubst rho b)))
      with (tm_dsubst1 s (tm_dshift (tm_dsubst rho b))).
    rewrite tm_dsubst1_shift, dsubst_shift_dim.
    unfold ty_dsubst1 in Hb; cbn [ty_dsubst] in Hb; rewrite ocomp_path in Hb.
    destruct Hb as [_ Hb]; specialize (Hb rho s).
    replace (ty_dsubst1 (dsubst rho r) (ty_dsubst (dup (dscons s dvar))
               (ty_dsubst dswap (ty_dsubst (dup (dup rho)) B))))
      with (ty_dsubst (dscons s rho) (ty_dsubst (dup (dscons r dvar)) B)); [exact Hb |].
    unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext;
      intros [|[|n]]; cbn; rewrite ?dsubst_shift_dim; try reflexivity.
    * rewrite dsubst_comp; apply dsubst_ext; intros m; reflexivity.
    * rewrite !dsubst_comp; etransitivity; [symmetry; apply dsubst_id |];
        apply dsubst_ext; intros m; reflexivity.
Qed.
