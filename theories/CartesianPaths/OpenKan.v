(** Computability of the Kan operation of C1b for open terms: a [com]
    whose line of types is computable, whose tube is computable where
    its cofibration holds and whose base is computable is computable.
    At [bool], each stage decides between the boundary, the tube, the
    constant of a constant tube and base, and a neutral [com] whose
    tube is a normal system.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), as C1b's
    closed KanComputability.v does, whose case of path types this file
    restates for open terms; of the theorem's (1), [ocomp_com] states
    the first conclusion, the composition computable, from any [r] to
    any [r'] where the theorem's goes from [i0] to [i1], and not the
    second, the composition forced equal to its reduct; and Sterling
    and Angiuli, Normalization for Cubical Type Theory, LICS 2021,
    arXiv 2101.11479v2, Appendix C, Fig. 12 (p. 22), whose [fhcom] in
    the circle, with a tube of normal forms, the neutral [com] at [bool]
    follows, the paper having no [bool]. Departures from the closed file:
    - At [bool] the base is a normal form, not a constant, so the tube
      need not be constant: where it is not, or the base is neutral,
      [com] is a neutral form, with the tube's normal system
      (NormalSystems.v) in place of the tube.
    - A line of types is computable in the sense of
      OpenComputability.v, in the context weakened by the direction of
      composition.

    System: CartesianPaths. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Semantics Stability Decision.
From Loquat.CartesianPaths Require Export NormalSystems ComPathTyping.
From Loquat.CartesianPaths Require Import KanComputability SyntaxDec.
Import ListNotations.

(** * [com] at [bool], at one stage *)

Lemma com_bool_nf Gamma r r' a t b :
  wf_ctx [] Gamma -> kan_ok [] Gamma TBool r r' a t b ->
  ocomp Gamma TBool b -> ocomp_on (cshift a) (dshift_ctx Gamma) TBool t ->
  exists v, nf_tm SBool v /\ tm_eq [] Gamma (com TBool r r' a t b) v TBool.
Proof.
  intros HG HK Hb Hon.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom; change (ty_dsubst1 r' TBool) with TBool in Hcom.
  destruct HK as (_ & Ht & _ & Htb); cbn [cshift_ctx map] in Ht.
  destruct (ocomp_bool_nf _ _ Hb) as (nb & Hnb & Hbnb).
  destruct (dim_dec r r') as [<- | Hr].
  - (* The boundary: [com] is its base. *)
    exists nb; split; [exact Hnb |].
    apply E_trans with b; [| exact Hbnb].
    apply (E_com_refl _ _ TBool r r a t b Hcom), Entailment.E_refl.
  - destruct (entails_dec [] a) as [Ha | Ha].
    + (* The tube holds: [com] is the tube at [r']. *)
      pose proof (Hon (dscons r' dvar)) as Hr'.
      rewrite dctx_dscons_dshift, dctx_id in Hr'.
      destruct (ocomp_bool_nf _ _ (Hr' ltac:(change (entails [] (csubst1 r' (cshift a)));
                         rewrite csubst1_shift; exact Ha)))
        as (v & Hv & Htv).
      exists v; split; [exact Hv |].
      apply E_trans with (tm_dsubst1 r' t); [| exact Htv].
      exact (E_com_tube _ _ TBool r r' a t b Hcom Ha).
    + destruct (tube_sys (dshift_ctx Gamma) (cshift a) t (wf_ctx_dshift _ _ HG) Ht Hon)
        as (T & HT & HtT & Hconst).
      assert (Hdec : {is_bool nb /\ sys_const nb T} + {~ (is_bool nb /\ sys_const nb T)}).
      { destruct (is_bool_dec nb) as [Hc | Hc]; [| right; intros [H _]; contradiction].
        assert (Heq : forall n, {n = nb} + {n <> nb})
          by (destruct nb; try (exfalso; destruct Hc; discriminate);
              [exact tm_eq_true_dec | exact tm_eq_false_dec]).
        destruct (sys_const_dec nb T Heq) as [HcT | HcT]; [now left |].
        right; intros [_ H]; contradiction. }
      destruct Hdec as [[Hc HcT] | Hnc].
      * (* A constant tube and base: [com] is the constant. *)
        exists nb; split; [destruct Hc as [-> | ->]; constructor |].
        pose proof (Hconst nb Hc HcT) as Htc.
        destruct Hc as [-> | ->]; [apply E_com_true | apply E_com_false]; assumption.
      * exists (com TBool r r' a T nb); split.
        -- do 2 constructor; auto.
        -- eapply E_com; try (apply Entailment.E_refl); try (apply E_hyp; now left);
             [exact Hcom | apply TE_refl, W_bool, wf_ctx_dshift, HG | exact HtT | exact Hbnb].
Qed.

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
  rewrite ocompty_path in HPc; destruct HPc as (_ & _ & Hc0 & Hc1).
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
  destruct (entails_nil_or _ _ Hth) as [Ha | H01];
    [| destruct (entails_nil_or _ _ H01) as [H0 | H1]].
  - (* On [α], the tube of the left side applied to [x]. *)
    unfold com_path_tube in HT' |- *; cbn [tm_dsubst] in HT' |- *.
    eapply ocomp_tm_eq; [| apply E_sym, E_split_l; [exact HT' | exact Ha] | exact HT'].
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
    eapply ocomp_tm_eq; [exact Hn | apply E_sym, Hq |].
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
    eapply ocomp_tm_eq; [exact Hn | apply E_sym, Hq |].
    exact HT'.
Qed.

(** * Computability of [com] *)

Theorem ocomp_com Gamma A r r' a t b :
  wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
  ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
  ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b).
Proof.
  revert Gamma r r' a t b; induction A as [[| B a0 a1] IH] using size_ind;
    intros Gamma r r' a t b HG HK HtyA Hton Hb;
    pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  - (* [bool]: at each stage, by [com_bool_nf]. *)
    change (ty_dsubst1 r' TBool) with TBool in *; change (ty_dsubst1 r TBool) with TBool in *.
    split; [exact Hcom |]; intros rho.
    pose proof (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as Kr; cbn [map ty_dsubst] in Kr.
    pose proof (ocomp_on_dsubst _ _ _ _ (dup rho) Hton) as Hr.
    rewrite csubst_up_shift, <- dshift_ctx_dsubst in Hr.
    exact (com_bool_nf _ _ _ _ _ _ (wf_ctx_dsubst rho _ HG) Kr (ocomp_dsubst rho _ _ _ Hb) Hr).
  - (* A path type: [com] is [com_path], whose applications are [com]s
       in the line. *)
    pose proof (has_ty_com_path _ _ _ _ _ _ _ _ _ _ HK) as Hcp0.
    apply ocomp_tm_eq with (com_path B a0 a1 r r' a t b);
      [| apply E_sym, E_com_path, Hcom | exact Hcom].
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
    eapply ocomp_tm_eq; [| apply E_sym, Hbeta | exact Hps]; clear Hbeta Hcp Hcom Hps Hcp0.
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
    apply IH; [rewrite !ty_size_dsubst; simpl; lia | apply wf_ctx_dsubst, HG | exact Kb | | |].
    + (* The line, an instance of the path type's line. *)
      pose proof HtyA as HP; rewrite ocompty_path in HP; destruct HP as (_ & HB & _).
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
