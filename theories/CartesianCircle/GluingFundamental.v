(** The fundamental lemma of C3's gluing relation, for plain terms and
    types (Plain.v): at every glued substitution (GluingSubst.v), the
    instance of a well-formed plain type is glued to its evaluation and
    the type is valid there (GluingValid.v's [gkv]), and the instance
    of a well-typed plain term is glued to its value
    (GluingSemantic.v), by induction on derivations: C2's
    GluingFundamental.v, with the cases of the circle's formation,
    [base] and [loop] by GluingS1Rules.v and of [s1ind] by
    GluingS1ind.v, its premises at the substitution by inversion.
    Plainness asks the motive of each [if] and [s1ind] free of Glue
    types, as their rules do. At a Glue type, the type of its
    equivalences is glued valid by GluingEquiv.v's [gw_equiv], as the
    rule of Glue types asks. Judgmental equalities need no case. At
    the identity substitution, the lemma gives the glued judgments
    themselves. Part (d6d4c) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingFundamental.v
    (CartesianGlue), for the circle of Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 2 (p. 4); after Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP
    33, 2023, §7.5 (Theorem 7.4, the fundamental theorem, p. 36).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingSubst, CartesianCircle.GluingCom,
    CartesianCircle.GluingEquiv, CartesianCircle.GluingGlueType, CartesianCircle.GluingPiSigma,
    CartesianCircle.GluingPaths, CartesianCircle.GluingIf,
    CartesianCircle.GluingCof, CartesianCircle.Plain,
    CartesianCircle.KanTyping, CartesianCircle.Induction,
    CartesianCircle.ComGlueLaws, CartesianCircle.SubstInstances,
    CartesianCircle.SubstLaws, CartesianCircle.SyntaxLaws,
    CartesianCircle.GluingS1Rules, CartesianCircle.GluingS1ind,
    CartesianCircle.CircleTyping, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability.
From Loquat.CartesianCircle Require Export GluingSubst GluingCom.
From Loquat.CartesianCircle Require Import GluingEquiv GluingGlueType GluingPiSigma GluingPaths GluingIf GluingCof
  Plain KanTyping Induction ComGlueLaws SubstInstances SubstLaws SyntaxLaws GluingS1Rules
  GluingS1ind CircleTyping.
Import ListNotations.

(** * The motives *)

(** The motive at terms is GluingEquiv.v's [gw_tm]. *)

Definition gv_ty (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  forall psi Delta zeta sigma, glued_subst phi Gamma psi Delta zeta sigma ->
  glued_wf_ty psi Delta (ty_subst sigma (ty_dsubst zeta A)) /\ gkv psi A Delta zeta sigma.

(** The family of a Π or Σ type is valid at its domain's glued terms,
    under stronger cofibrations. *)
Lemma gv_fam phi Gamma A B psi Delta zeta sigma :
  glued_subst phi Gamma psi Delta zeta sigma -> gv_ty phi (A :: Gamma) B ->
  forall zeta' xi psi' Delta', cof_le psi' (map (csubst zeta') psi) ->
  ren_ok xi (dctx zeta' Delta) Delta' -> wf_ctx psi' Delta' ->
  forall u,
  has_ty psi' Delta' u (ty_ren xi (ty_dsubst zeta' (ty_subst sigma (ty_dsubst zeta A)))) ->
  glued_has_ty psi' Delta' u (ty_ren xi (ty_dsubst zeta' (ty_subst sigma (ty_dsubst zeta A)))) ->
  gkv psi' B Delta' (dcomp zeta' zeta) (scons u (fun n => tm_ren xi (tm_dsubst zeta' (sigma n)))).
Proof.
  intros Hs HB zeta' xi psi' Delta' Hle Hxi HD u Hu Gu; rewrite ty_inst_comp in Hu, Gu.
  exact (proj2 (HB _ _ _ _ (glued_subst_cons _ _ _ _ _ _ _ _
                              (glued_subst_kripke _ _ _ _ _ _ _ _ _ _ Hs Hle Hxi HD) Hu Gu))).
Qed.

(** * The fundamental lemma *)

Theorem glue_fundamental :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> plain_ty A -> gv_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> plain_tm t -> gw_tm phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> True) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> True).
Proof.
  apply judg_mut; try (intros; exact I).
  - (* W_bool *) intros phi Gamma _ _ _ psi Delta zeta sigma _; exact (conj (glued_W_bool _ _) I).
  - (* W_pi *)
    intros phi Gamma A B HA IHA HB IHB (PA & PB) psi Delta zeta sigma Hs.
    pose proof (wf_ty_gsub _ _ _ _ _ _ _ HA Hs) as HA'.
    destruct (IHA PA _ _ _ _ Hs) as [GA KA].
    destruct (IHB PB _ _ _ _ (glued_subst_up _ _ _ _ _ _ A Hs HA')) as [GB _].
    split; [| exact (conj KA (gv_fam _ _ _ _ _ _ _ _ Hs (IHB PB)))].
    exact (glued_W_pi _ _ _ _ (wf_ty_gsub _ _ _ _ _ _ _ (W_pi _ _ _ _ HA HB) Hs) GA GB).
  - (* W_sigma *)
    intros phi Gamma A B HA IHA HB IHB (PA & PB) psi Delta zeta sigma Hs.
    pose proof (wf_ty_gsub _ _ _ _ _ _ _ HA Hs) as HA'.
    destruct (IHA PA _ _ _ _ Hs) as [GA KA].
    destruct (IHB PB _ _ _ _ (glued_subst_up _ _ _ _ _ _ A Hs HA')) as [GB _].
    split; [| exact (conj KA (gv_fam _ _ _ _ _ _ _ _ Hs (IHB PB)))].
    exact (glued_W_sigma _ _ _ _ (wf_ty_gsub _ _ _ _ _ _ _ (W_sigma _ _ _ _ HA HB) Hs) GA GB).
  - (* W_path *)
    intros phi Gamma A a0 a1 HA IHA H0 IH0 H1 IH1 (PA & P0 & P1) psi Delta zeta sigma Hs.
    destruct (IHA PA _ _ _ _ (glued_subst_dlift _ _ _ _ _ _ Hs)) as [GA KA].
    pose proof (IH0 P0 _ _ _ _ Hs) as G0; pose proof (IH1 P1 _ _ _ _ Hs) as G1.
    split; [| exact (conj KA (conj G0 G1))].
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in G0, G1.
    exact (glued_W_path _ _ _ _ _ (wf_ty_gsub _ _ _ _ _ _ _ (W_path _ _ _ _ _ HA H0 H1) Hs) GA G0 G1).
  - (* W_glue *)
    intros phi Gamma a T f B HB IHB HT IHT Hf IHf (PT & Pf & PB) psi Delta zeta sigma Hs.
    pose proof (glued_subst_cof _ a _ _ _ _ _ Hs) as Hsa.
    destruct (IHT PT _ _ _ _ Hsa) as [GT KT]; destruct (IHB PB _ _ _ _ Hs) as [GB KB].
    pose proof (IHf Pf _ _ _ _ Hsa) as Gf.
    pose proof (gw_equiv _ _ _ _ (has_ty_wf_ty _ _ _ _ Hf)
      (fun _ _ _ _ H => proj1 (IHT PT _ _ _ _ H))
      (fun _ _ _ _ H => proj1 (IHB PB _ _ _ _ (glued_subst_cof_tl _ _ _ _ _ _ _ H))) _ _ _ _ Hsa) as GE.
    split; [| exact (conj KT (conj KB Gf))].
    rewrite ty_dsubst_equiv, ty_subst_equiv in Gf, GE.
    exact (glued_W_glue _ _ _ _ _ _ (wf_ty_gsub _ _ _ _ _ _ _ (W_glue _ _ _ _ _ _ HB HT Hf) Hs)
             GT Gf GE GB).
  - (* W_s1 *) intros phi Gamma _ _ _ psi Delta zeta sigma _; exact (conj (glued_W_s1 _ _) I).
  - (* T_var *)
    intros phi Gamma n A _ _ Hn _ psi Delta zeta sigma (_ & _ & _ & Hg); exact (Hg _ _ Hn).
  - (* T_true *) intros phi Gamma _ _ _ psi Delta zeta sigma _; exact (glued_T_true _ _).
  - (* T_false *) intros phi Gamma _ _ _ psi Delta zeta sigma _; exact (glued_T_false _ _).
  - (* T_if *)
    intros phi Gamma C u v1 v2 HC IHC Hu IHu Hv1 IHv1 Hv2 IHv2 (FC & PC & Pu & P1 & P2)
      psi Delta zeta sigma Hs.
    pose proof (glued_subst_up _ _ _ _ _ _ TBool Hs (W_bool _ _ (proj1 (proj2 Hs)))) as Hs'.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ _ Hv1 Hs) as Hv1'.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ _ Hv2 Hs) as Hv2'.
    pose proof (IHv1 P1 _ _ _ _ Hs) as G1; pose proof (IHv2 P2 _ _ _ _ Hs) as G2.
    rewrite ty_dsubst_subst1, ty_subst_subst1 in Hv1', Hv2', G1, G2 |- *.
    assert (FC' : gfree (ty_subst (up sigma) (ty_dsubst zeta C)))
      by (rewrite gfree_subst, gfree_dsubst; exact FC).
    exact (glued_T_if _ _ _ _ _ _ FC' (wf_ty_gsub _ _ _ _ _ _ _ HC Hs')
             (has_ty_gsub _ _ _ _ _ _ _ _ Hu Hs) Hv1' Hv2' (proj1 (IHC PC _ _ _ _ Hs'))
             (IHu Pu _ _ _ _ Hs) G1 G2).
  - (* T_lam *)
    intros phi Gamma A B t HA _ Ht IHt Pt psi Delta zeta sigma Hs.
    pose proof (wf_ty_gsub _ _ _ _ _ _ _ HA Hs) as HA'.
    pose proof (glued_subst_up _ _ _ _ _ _ A Hs HA') as Hs'.
    exact (glued_T_lam _ _ _ _ _ HA' (has_ty_gsub _ _ _ _ _ _ _ _ Ht Hs') (IHt Pt _ _ _ _ Hs')).
  - (* T_app *)
    intros phi Gamma A B t u Ht IHt Hu IHu (Pt & Pu) psi Delta zeta sigma Hs.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ _ (T_app _ _ _ _ _ _ Ht Hu) Hs) as H.
    rewrite ty_dsubst_subst1, ty_subst_subst1 in H |- *.
    exact (glued_T_app _ _ _ _ _ _ (IHt Pt _ _ _ _ Hs) (IHu Pu _ _ _ _ Hs) H).
  - (* T_pair *)
    intros phi Gamma A B u v HA _ HB _ Hu IHu Hv IHv (Pu & Pv) psi Delta zeta sigma Hs.
    pose proof (wf_ty_gsub _ _ _ _ _ _ _ HA Hs) as HA'.
    pose proof (glued_subst_up _ _ _ _ _ _ A Hs HA') as Hs'.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ _ Hv Hs) as Hv'; pose proof (IHv Pv _ _ _ _ Hs) as Gv.
    rewrite ty_dsubst_subst1, ty_subst_subst1 in Hv', Gv.
    exact (glued_T_pair _ _ _ _ _ _ HA' (wf_ty_gsub _ _ _ _ _ _ _ HB Hs')
             (has_ty_gsub _ _ _ _ _ _ _ _ Hu Hs) Hv' (IHu Pu _ _ _ _ Hs) Gv).
  - (* T_fst *)
    intros phi Gamma A B t Ht IHt Pt psi Delta zeta sigma Hs.
    exact (glued_T_fst _ _ _ _ _ (IHt Pt _ _ _ _ Hs)
             (has_ty_gsub _ _ _ _ _ _ _ _ (T_fst _ _ _ _ _ Ht) Hs)).
  - (* T_snd *)
    intros phi Gamma A B t Ht IHt Pt psi Delta zeta sigma Hs.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ _ (T_snd _ _ _ _ _ Ht) Hs) as H.
    rewrite ty_dsubst_subst1, ty_subst_subst1 in H |- *.
    exact (glued_T_snd _ _ _ _ _ (IHt Pt _ _ _ _ Hs) H).
  - (* T_plam *)
    intros phi Gamma A t a0 a1 Ht IHt H0 _ H1 _ Pt psi Delta zeta sigma Hs.
    pose proof (IHt Pt _ _ _ _ (glued_subst_dlift _ _ _ _ _ _ Hs)) as Gt.
    exact (glued_T_plam _ _ _ _ _ _
             (has_ty_gsub _ _ _ _ _ _ _ _ (T_plam _ _ _ _ _ _ Ht H0 H1) Hs) Gt).
  - (* T_papp *)
    intros phi Gamma A a0 a1 t r Ht IHt Pt psi Delta zeta sigma Hs.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ _ (T_papp _ _ _ _ _ _ r Ht) Hs) as H.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in H |- *.
    exact (glued_T_papp _ _ _ _ _ _ _ (IHt Pt _ _ _ _ Hs) H).
  - (* T_com *)
    intros phi Gamma A r r' a t b HA IHA Ht IHt Hb IHb Htb _ (PA & Pt & Pb) psi Delta zeta sigma Hs.
    pose proof (glued_subst_dlift _ _ _ _ _ _ Hs) as Hs1.
    pose proof (glued_subst_dlift _ _ _ _ _ _ (glued_subst_cof _ a _ _ _ _ _ Hs)) as Hs2.
    pose proof (wf_ty_gsub _ _ _ _ _ _ _ HA Hs1) as HA'.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ _ Ht Hs2) as Ht'.
    pose proof (IHt Pt _ _ _ _ Hs2) as Gt.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ _ Hb Hs) as Hb'.
    pose proof (IHb Pb _ _ _ _ Hs) as Gb.
    pose proof (tm_eq_gsub _ _ _ _ _ _ _ _ _ Htb (glued_subst_cof _ a _ _ _ _ _ Hs)) as Htb'.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in Hb', Gb, Htb' |- *.
    rewrite tm_dsubst_dsubst1, tm_subst_dsubst1 in Htb'.
    assert (GL : gline psi Delta (ty_subst (dlift sigma) (ty_dsubst (dup zeta) A))).
    { unfold gline.
      apply (gkv_inst A _ _ (dup zeta) (dlift sigma) dvar var).
      refine (gkv_ext _ _ _ _ _ _ _ _ _ (proj2 (IHA PA _ _ _ _ Hs1))); intros n;
        [symmetry; apply dsubst_id | rewrite tm_dsubst_id, tm_subst_id; reflexivity]. }
    exact (glued_com_rule_all _ _ _ GL _ _ _ _ _ (conj HA' (conj Ht' (conj Hb' Htb'))) Gt Gb).
  - (* T_glue *)
    intros phi Gamma a T f B t u HW _ Hu IHu Ht IHt Htu _ (Pt & Pu) psi Delta zeta sigma Hs.
    pose proof (glued_subst_cof _ a _ _ _ _ _ Hs) as Hsa.
    exact (glued_T_glue _ _ _ _ _ _ _ _ (wf_ty_gsub _ _ _ _ _ _ _ HW Hs)
             (has_ty_gsub _ _ _ _ _ _ _ _ Hu Hs) (has_ty_gsub _ _ _ _ _ _ _ _ Ht Hsa)
             (tm_eq_gsub _ _ _ _ _ _ _ _ _ Htu Hsa) (IHt Pt _ _ _ _ Hsa) (IHu Pu _ _ _ _ Hs)).
  - (* T_unglue *)
    intros phi Gamma a T f B g Hf IHf Hg IHg (Pf & Pg) psi Delta zeta sigma Hs.
    pose proof (glued_subst_cof _ a _ _ _ _ _ Hs) as Hsa.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ _ Hf Hsa) as Hf'; pose proof (IHf Pf _ _ _ _ Hsa) as Gf.
    rewrite ty_dsubst_equiv, ty_subst_equiv in Hf', Gf.
    exact (glued_T_unglue _ _ _ _ _ _ _ Hf' (has_ty_gsub _ _ _ _ _ _ _ _ Hg Hs) Gf
             (IHg Pg _ _ _ _ Hs)).
  - (* T_base *) intros phi Gamma _ _ _ psi Delta zeta sigma _; exact (glued_T_base _ _).
  - (* T_loop *) intros phi Gamma r _ _ _ psi Delta zeta sigma _; exact (glued_T_loop _ _ _).
  - (* T_s1ind *)
    intros phi Gamma C b l x HC IHC Hb IHb Hl IHl H0 _ H1 _ Hx IHx (FC & PC & Pb & Pl & Px)
      psi Delta zeta sigma Hs.
    pose proof (glued_subst_up _ _ _ _ _ _ TS1 Hs (W_s1 _ _ (proj1 (proj2 Hs)))) as Hs'.
    pose proof (has_ty_gsub _ _ _ _ _ _ _ _ (T_s1ind _ _ _ _ _ _ HC Hb Hl H0 H1 Hx) Hs) as H.
    pose proof (IHb Pb _ _ _ _ Hs) as Gb.
    pose proof (IHl Pl _ _ _ _ (glued_subst_dlift _ _ _ _ _ _ Hs)) as Gl.
    rewrite ty_dsubst_subst1, ty_subst_subst1 in H, Gb |- *.
    rewrite ty_dsubst_subst1, ty_dsubst_up_shift, ty_subst_subst1 in Gl.
    cbn [tm_subst tm_dsubst ty_subst ty_dsubst dsubst dup dscons] in H, Gb, Gl |- *.
    rewrite ty_subst_up_dlift, ty_subst_dshift in Gl.
    destruct (s1ind_inv _ _ _ _ _ _ _ H) as (HC' & Hb' & Hl' & H0' & H1' & Hx').
    assert (FC' : gfree (ty_subst (up sigma) (ty_dsubst zeta C)))
      by (rewrite gfree_subst, gfree_dsubst; exact FC).
    exact (glued_T_s1ind _ _ _ _ _ _ FC' HC' Hb' Hl' H0' H1' Hx' (proj1 (IHC PC _ _ _ _ Hs'))
             Gb Gl (IHx Px _ _ _ _ Hs)).
  - (* T_abort *)
    intros phi Gamma A Hb _ _ _ psi Delta zeta sigma (Hle & _).
    exact (glued_T_abort _ _ _ (entails_le _ _ _ (entails_subst _ _ Hb zeta) Hle)).
  - (* T_split *)
    intros phi Gamma A a t b u Hab HA _ Ht IHt Hu IHu Htu _ (Pt & Pu) psi Delta zeta sigma Hs.
    pose proof (glued_subst_cof _ a _ _ _ _ _ Hs) as Hsa.
    pose proof (glued_subst_cof _ b _ _ _ _ _ Hs) as Hsb.
    exact (glued_T_split _ _ _ _ _ _ _
             (entails_le _ _ _ (entails_subst _ _ Hab zeta) (proj1 Hs))
             (wf_ty_gsub _ _ _ _ _ _ _ HA Hs)
             (has_ty_gsub _ _ _ _ _ _ _ _ Ht Hsa) (has_ty_gsub _ _ _ _ _ _ _ _ Hu Hsb)
             (tm_eq_gsub _ _ _ _ _ _ _ _ _ Htu (glued_subst_cof _ b _ _ _ _ _ Hsa))
             (IHt Pt _ _ _ _ Hsa) (IHu Pu _ _ _ _ Hsb)).
  - (* T_conv *)
    intros phi Gamma t A B _ IHt HAB _ Pt psi Delta zeta sigma Hs.
    exact (glued_T_conv _ _ _ _ _ (IHt Pt _ _ _ _ Hs) (ty_eq_gsub _ _ _ _ _ _ _ _ HAB Hs)).
Qed.

(** * At the identity *)

Corollary glued_wf_ty_of phi Gamma A :
  wf_ty phi Gamma A -> plain_ty A -> glued_wf_ty phi Gamma A.
Proof.
  intros H P.
  pose proof (proj1 (proj1 (proj2 glue_fundamental) _ _ _ H P _ _ _ _
                       (glued_subst_id _ _ (wf_ty_wf_ctx _ _ _ H)))) as G.
  rewrite ty_dsubst_id, ty_subst_id in G; exact G.
Qed.

Corollary glued_has_ty_of phi Gamma t A :
  has_ty phi Gamma t A -> plain_tm t -> glued_has_ty phi Gamma t A.
Proof.
  intros H P.
  pose proof (proj1 (proj2 (proj2 glue_fundamental)) _ _ _ _ H P _ _ _ _
                (glued_subst_id _ _ (has_ty_wf_ctx _ _ _ _ H))) as G.
  rewrite ty_dsubst_id, ty_subst_id, tm_dsubst_id, tm_subst_id in G; exact G.
Qed.
