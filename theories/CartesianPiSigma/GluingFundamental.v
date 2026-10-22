(** The fundamental lemma of C1c's gluing relation: at every glued
    substitution (GluingSubst.v), the instance of a well-formed type is
    glued to its evaluation and the type is valid there (GluingValid.v's
    [gkv]), and the instance of a well-typed term is glued to its value
    (GluingSemantic.v), by induction on derivations with the rules of
    GluingSemantic.v, GluingPiSigma.v, GluingPaths.v, GluingIf.v,
    GluingCof.v and GluingCom.v. The motives are stated at instances
    because a path type's validity asks for its endpoints' instances,
    and a Π or Σ type's for its family's instances at glued terms,
    while the glued judgments are not closed under substitution of
    terms. The rule of [com] asks for its line's validity, which the
    motive of the line's formation gives. Judgmental equalities need no
    case of their own: they enter through the gluing relation's closure
    under them. At the identity substitution, the lemma gives the glued
    judgments themselves.

    Source: Written here, following C1b's GluingFundamental.v
    (CartesianPaths) and C1c's OpenFundamental.v, whose motives hold at
    every computable substitution; after Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP 33,
    2023, §7.5 (Theorem 7.4, the fundamental theorem, p. 36, whose proof
    the paper leaves to its Agda development).

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingSubst, CartesianPiSigma.GluingValid,
    CartesianPiSigma.GluingPiSigma, CartesianPiSigma.GluingPaths,
    CartesianPiSigma.GluingIf, CartesianPiSigma.GluingCof,
    CartesianPiSigma.GluingCom, CartesianPiSigma.KanTyping,
    CartesianPiSigma.Induction, CartesianPiSigma.Presupposition,
    CartesianPiSigma.SubstInstances, CartesianPiSigma.SubstLaws,
    CartesianPiSigma.SyntaxLaws, CartesianInterval.Stability,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability Stages.
From Loquat.CartesianPiSigma Require Export GluingSubst GluingValid.
From Loquat.CartesianPiSigma Require Import GluingPiSigma GluingPaths GluingIf GluingCof GluingCom
  KanTyping Induction Presupposition SubstInstances SubstLaws SyntaxLaws.
Import ListNotations.

(** * The motives *)

Definition gv_ty (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  forall Delta zeta sigma, glued_subst phi Gamma Delta zeta sigma ->
  glued_wf_ty (map (csubst zeta) phi) Delta (ty_subst sigma (ty_dsubst zeta A)) /\
  gkv phi Gamma A Delta zeta sigma.

Definition gv_tm (phi : list cof) (Gamma : list ty) (t : tm) (A : ty) : Prop :=
  forall Delta zeta sigma, glued_subst phi Gamma Delta zeta sigma ->
  glued_has_ty (map (csubst zeta) phi) Delta (tm_subst sigma (tm_dsubst zeta t))
    (ty_subst sigma (ty_dsubst zeta A)).

(** The family of a Π or Σ type is valid at its domain's glued terms. *)
Lemma gv_fam phi Gamma A B Delta zeta sigma :
  glued_subst phi Gamma Delta zeta sigma -> gv_ty phi (A :: Gamma) B ->
  forall zeta' xi Delta', ren_ok xi (dctx zeta' Delta) Delta' ->
  wf_ctx (map (csubst (dcomp zeta' zeta)) phi) Delta' ->
  forall u,
  has_ty (map (csubst (dcomp zeta' zeta)) phi) Delta' u
    (ty_ren xi (ty_dsubst zeta' (ty_subst sigma (ty_dsubst zeta A)))) ->
  glued_has_ty (map (csubst (dcomp zeta' zeta)) phi) Delta' u
    (ty_ren xi (ty_dsubst zeta' (ty_subst sigma (ty_dsubst zeta A)))) ->
  gkv phi (A :: Gamma) B Delta' (dcomp zeta' zeta)
    (scons u (fun n => tm_ren xi (tm_dsubst zeta' (sigma n)))).
Proof.
  intros Hs HB zeta' xi Delta' Hxi HD u Hu Gu; rewrite ty_inst_comp in Hu, Gu.
  exact (proj2 (HB _ _ _ (glued_subst_cons _ _ _ _ _ _ _
                            (glued_subst_kripke _ _ _ _ _ _ _ _ Hs Hxi HD) Hu Gu))).
Qed.

(** * The fundamental lemma *)

Theorem glue_fundamental :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> gv_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> gv_tm phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> True) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> True).
Proof.
  apply judg_mut; try (intros; exact I).
  - (* W_bool *) intros phi Gamma _ _ Delta zeta sigma _; exact (conj (glued_W_bool _ _) I).
  - (* W_pi *)
    intros phi Gamma A B HA IHA HB IHB Delta zeta sigma Hs.
    pose proof (wf_ty_gsub _ _ _ _ _ _ HA Hs) as HA'.
    destruct (IHA _ _ _ Hs) as [GA KA].
    destruct (IHB _ _ _ (glued_subst_up _ _ _ _ _ A Hs HA')) as [GB _].
    split; [| exact (conj KA (gv_fam _ _ _ _ _ _ _ Hs IHB))].
    exact (glued_W_pi _ _ _ _ (wf_ty_gsub _ _ _ _ _ _ (W_pi _ _ _ _ HA HB) Hs) GA GB).
  - (* W_sigma *)
    intros phi Gamma A B HA IHA HB IHB Delta zeta sigma Hs.
    pose proof (wf_ty_gsub _ _ _ _ _ _ HA Hs) as HA'.
    destruct (IHA _ _ _ Hs) as [GA KA].
    destruct (IHB _ _ _ (glued_subst_up _ _ _ _ _ A Hs HA')) as [GB _].
    split; [| exact (conj KA (gv_fam _ _ _ _ _ _ _ Hs IHB))].
    exact (glued_W_sigma _ _ _ _ (wf_ty_gsub _ _ _ _ _ _ (W_sigma _ _ _ _ HA HB) Hs) GA GB).
  - (* W_path *)
    intros phi Gamma A a0 a1 HA IHA H0 IH0 H1 IH1 Delta zeta sigma Hs.
    destruct (IHA _ _ _ (glued_subst_dlift _ _ _ _ _ Hs)) as [GA KA].
    pose proof (IH0 _ _ _ Hs) as G0; pose proof (IH1 _ _ _ Hs) as G1.
    split; [| exact (conj KA (conj G0 G1))].
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in G0, G1; rewrite <- cshift_ctx_dsubst in GA.
    exact (glued_W_path _ _ _ _ _ (wf_ty_gsub _ _ _ _ _ _ (W_path _ _ _ _ _ HA H0 H1) Hs) GA G0 G1).
  - (* T_var *) intros phi Gamma n A _ _ Hn Delta zeta sigma (_ & _ & Hg); exact (Hg _ _ Hn).
  - (* T_true *) intros phi Gamma _ _ Delta zeta sigma _; exact (glued_T_true _ _).
  - (* T_false *) intros phi Gamma _ _ Delta zeta sigma _; exact (glued_T_false _ _).
  - (* T_if *)
    intros phi Gamma C u v1 v2 HC IHC Hu IHu Hv1 IHv1 Hv2 IHv2 Delta zeta sigma Hs.
    pose proof (glued_subst_up _ _ _ _ _ TBool Hs (W_bool _ _ (proj1 Hs))) as Hs'.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ Hv1 Hs) as Hv1'.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ Hv2 Hs) as Hv2'.
    pose proof (IHv1 _ _ _ Hs) as G1; pose proof (IHv2 _ _ _ Hs) as G2.
    rewrite ty_dsubst_subst1, ty_subst_subst1 in Hv1', Hv2', G1, G2 |- *.
    exact (glued_T_if _ _ _ _ _ _ (wf_ty_gsub _ _ _ _ _ _ HC Hs') (has_ty_gsub _ _ _ _ _ _ _ Hu Hs)
             Hv1' Hv2' (proj1 (IHC _ _ _ Hs')) (IHu _ _ _ Hs) G1 G2).
  - (* T_lam *)
    intros phi Gamma A B t HA _ Ht IHt Delta zeta sigma Hs.
    pose proof (wf_ty_gsub _ _ _ _ _ _ HA Hs) as HA'.
    pose proof (glued_subst_up _ _ _ _ _ A Hs HA') as Hs'.
    exact (glued_T_lam _ _ _ _ _ HA' (has_ty_gsub _ _ _ _ _ _ _ Ht Hs') (IHt _ _ _ Hs')).
  - (* T_app *)
    intros phi Gamma A B t u Ht IHt Hu IHu Delta zeta sigma Hs.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ (T_app _ _ _ _ _ _ Ht Hu) Hs) as H.
    rewrite ty_dsubst_subst1, ty_subst_subst1 in H |- *.
    exact (glued_T_app _ _ _ _ _ _ (IHt _ _ _ Hs) (IHu _ _ _ Hs) H).
  - (* T_pair *)
    intros phi Gamma A B u v HA _ HB _ Hu IHu Hv IHv Delta zeta sigma Hs.
    pose proof (wf_ty_gsub _ _ _ _ _ _ HA Hs) as HA'.
    pose proof (glued_subst_up _ _ _ _ _ A Hs HA') as Hs'.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ Hv Hs) as Hv'; pose proof (IHv _ _ _ Hs) as Gv.
    rewrite ty_dsubst_subst1, ty_subst_subst1 in Hv', Gv.
    exact (glued_T_pair _ _ _ _ _ _ HA' (wf_ty_gsub _ _ _ _ _ _ HB Hs')
             (has_ty_gsub _ _ _ _ _ _ _ Hu Hs) Hv' (IHu _ _ _ Hs) Gv).
  - (* T_fst *)
    intros phi Gamma A B t Ht IHt Delta zeta sigma Hs.
    exact (glued_T_fst _ _ _ _ _ (IHt _ _ _ Hs)
             (has_ty_gsub _ _ _ _ _ _ _ (T_fst _ _ _ _ _ Ht) Hs)).
  - (* T_snd *)
    intros phi Gamma A B t Ht IHt Delta zeta sigma Hs.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ (T_snd _ _ _ _ _ Ht) Hs) as H.
    rewrite ty_dsubst_subst1, ty_subst_subst1 in H |- *.
    exact (glued_T_snd _ _ _ _ _ (IHt _ _ _ Hs) H).
  - (* T_plam *)
    intros phi Gamma A t a0 a1 Ht IHt H0 _ H1 _ Delta zeta sigma Hs.
    pose proof (IHt _ _ _ (glued_subst_dlift _ _ _ _ _ Hs)) as Gt.
    rewrite <- cshift_ctx_dsubst in Gt.
    exact (glued_T_plam _ _ _ _ _ _
             (has_ty_gsub _ _ _ _ _ _ _ (T_plam _ _ _ _ _ _ Ht H0 H1) Hs) Gt).
  - (* T_papp *)
    intros phi Gamma A a0 a1 t r Ht IHt Delta zeta sigma Hs.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ (T_papp _ _ _ _ _ _ r Ht) Hs) as H.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in H |- *.
    exact (glued_T_papp _ _ _ _ _ _ _ (IHt _ _ _ Hs) H).
  - (* T_com *)
    intros phi Gamma A r r' a t b HA IHA Ht IHt Hb IHb Htb _ Delta zeta sigma Hs.
    pose proof (glued_subst_dlift _ _ _ _ _ Hs) as Hs1.
    pose proof (glued_subst_dlift _ _ _ _ _ (glued_subst_cof _ a _ _ _ _ Hs)) as Hs2.
    pose proof (wf_ty_gsub _ _ _ _ _ _ HA Hs1) as HA'.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ Ht Hs2) as Ht'.
    pose proof (IHt _ _ _ Hs2) as Gt.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ Hb Hs) as Hb'.
    pose proof (IHb _ _ _ Hs) as Gb.
    pose proof (tm_eq_gsub _ _ _ _ _ _ _ _ Htb (glued_subst_cof _ a _ _ _ _ Hs)) as Htb'.
    rewrite <- cshift_ctx_dsubst in HA'.
    change (cshift a :: cshift_ctx phi) with (cshift_ctx (a :: phi)) in Ht', Gt.
    rewrite <- cshift_ctx_dsubst in Ht', Gt.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in Hb', Gb, Htb' |- *.
    rewrite tm_dsubst_dsubst1, tm_subst_dsubst1 in Htb'.
    assert (GL : gline (map (csubst zeta) phi) Delta
                   (ty_subst (dlift sigma) (ty_dsubst (dup zeta) A))).
    { unfold gline.
      apply (gkv_inst A (cshift_ctx phi) _ (dshift_ctx Gamma) _ _ (dup zeta) (dlift sigma) dvar var
               (cshift_ctx_dsubst zeta phi)).
      refine (gkv_ext _ _ _ _ _ _ _ _ _ _ (proj2 (IHA _ _ _ Hs1))); intros n;
        [symmetry; apply dsubst_id | rewrite tm_dsubst_id, tm_subst_id; reflexivity]. }
    exact (glued_com_rule_all _ _ _ GL _ _ _ _ _ (conj HA' (conj Ht' (conj Hb' Htb'))) Gt Gb).
  - (* T_abort *)
    intros phi Gamma A Hb _ _ Delta zeta sigma _.
    exact (glued_T_abort _ _ _ (entails_subst _ _ Hb zeta)).
  - (* T_split *)
    intros phi Gamma A a t b u Hab HA _ Ht IHt Hu IHu Htu _ Delta zeta sigma Hs.
    pose proof (glued_subst_cof _ a _ _ _ _ Hs) as Hsa.
    pose proof (glued_subst_cof _ b _ _ _ _ Hs) as Hsb.
    exact (glued_T_split _ _ _ _ _ _ _ (entails_subst _ _ Hab zeta) (wf_ty_gsub _ _ _ _ _ _ HA Hs)
             (has_ty_gsub _ _ _ _ _ _ _ Ht Hsa) (has_ty_gsub _ _ _ _ _ _ _ Hu Hsb)
             (tm_eq_gsub _ _ _ _ _ _ _ _ Htu (glued_subst_cof _ b _ _ _ _ Hsa))
             (IHt _ _ _ Hsa) (IHu _ _ _ Hsb)).
  - (* T_conv *)
    intros phi Gamma t A B _ IHt HAB _ Delta zeta sigma Hs.
    exact (glued_T_conv _ _ _ _ _ (IHt _ _ _ Hs) (ty_eq_gsub _ _ _ _ _ _ _ HAB Hs)).
Qed.

(** * At the identity *)

Corollary glued_wf_ty_of phi Gamma A : wf_ty phi Gamma A -> glued_wf_ty phi Gamma A.
Proof.
  intros H.
  pose proof (proj1 (proj1 (proj2 glue_fundamental) _ _ _ H _ _ _
                       (glued_subst_id _ _ (wf_ty_wf_ctx _ _ _ H)))) as G.
  rewrite map_csubst_id, ty_dsubst_id, ty_subst_id in G; exact G.
Qed.

Corollary glued_has_ty_of phi Gamma t A : has_ty phi Gamma t A -> glued_has_ty phi Gamma t A.
Proof.
  intros H.
  pose proof (proj1 (proj2 (proj2 glue_fundamental)) _ _ _ _ H _ _ _
                (glued_subst_id _ _ (has_ty_wf_ctx _ _ _ _ H))) as G.
  rewrite map_csubst_id, ty_dsubst_id, ty_subst_id, tm_dsubst_id, tm_subst_id in G; exact G.
Qed.
