(** The rule [T_com] of C3 at a Σ line in the glued judgments
    (GluingSemantic.v), from the rules at its first line, at the line
    of the filler of the first components, and at its second line
    instantiated at any term (GluingComPath.v's [glued_com_rule]).
    Evaluation reads a [com] at a Σ type as [com_sigma] (Evaluation.v),
    which the term equals by [E_com_sigma]: the pair of the [com] of the
    first components and the [com] of the second components in the
    second line instantiated at the filler [F]. A valid Σ line
    (GluingValid.v) gives its first line's validity, the filler's
    line's, and the second line's at [F] once [F] is glued; so the
    second line's instance [B[F/x]] needs no substitution lemma of
    evaluation. Part (d6d3) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingComSigma.v
    (CartesianGlue), unchanged but for its imports, and through it C1c's
    GluingComSigma.v (CartesianPiSigma), over C2's terms and its
    validity of lines indexed by the cofibrations of the instance
    (GluingValid.v), and Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §7.5
    (Theorem 7.4, the fundamental theorem, p. 36, whose proof the paper
    leaves to its Agda development), with the case of Σ types of C2's
    NbeKanSigma.v. The paper has no Kan operation.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComPath,
    CartesianCircle.ComPiSigmaTyping, CartesianCircle.Induction,
    CartesianCircle.GluingPiSigma, CartesianCircle.GluingTypes,
    CartesianCircle.Injectivity,
    CartesianCircle.Functionality, CartesianCircle.DimStability,
    CartesianCircle.CofStability, CartesianCircle.ContextLaws,
    CartesianCircle.Presupposition, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingComPath.
From Loquat.CartesianCircle Require Import ComPiSigmaTyping Induction GluingPiSigma GluingTypes
  Injectivity Functionality DimStability CofStability ContextLaws Presupposition.
Import ListNotations.

(** * The lines of a Σ line *)

Lemma gline_sigma_fst phi Gamma A B : gline phi Gamma (TSigma A B) -> gline phi Gamma A.
Proof. intros H; exact (proj1 H). Qed.

(** The family of a Π or Σ line, renamed by [ξ] and instantiated at a
    glued term of the domain. *)
Lemma gline_fam k xi phi Gamma Gamma' A B u :
  gline phi Gamma (tbind k A B) -> ren_ok xi Gamma Gamma' ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma') u (ty_ren xi A) ->
  glued_has_ty (cshift_ctx phi) (dshift_ctx Gamma') u (ty_ren xi A) ->
  gline phi Gamma' (ty_subst (scons u (fun n => var (xi n))) B).
Proof.
  intros H Hxi Hu Gu; unfold gline in *.
  assert (Hle : cof_le (cshift_ctx phi) (map (csubst dvar) (cshift_ctx phi)))
    by (rewrite map_csubst_id; apply cof_le_refl).
  assert (EA : ty_ren xi (ty_dsubst dvar (ty_subst var (ty_dsubst dvar A))) = ty_ren xi A)
    by now rewrite ty_dsubst_id, ty_subst_id, ty_dsubst_id.
  assert (Hxi' : ren_ok xi (dctx dvar (dshift_ctx Gamma)) (dshift_ctx Gamma'))
    by (rewrite dctx_id; exact (ren_ok_dshift _ _ _ Hxi)).
  pose proof (has_ty_wf_ctx _ _ _ _ Hu) as HD.
  rewrite <- EA in Hu, Gu.
  assert (K : gkv (cshift_ctx phi) B (dshift_ctx Gamma') (dcomp dvar dvar)
                (scons u (fun n => tm_ren xi (tm_dsubst dvar (var n)))))
    by (destruct k; exact (proj2 H dvar xi _ _ Hle Hxi' HD u Hu Gu)).
  rewrite <- (ty_dsubst_id B); apply (gkv_inst B).
  refine (gkv_ext _ _ _ _ _ _ _ _ _ K); [intros n; reflexivity |].
  intros [| n]; cbn [scons]; [now rewrite tm_dsubst_id, tm_subst_id | reflexivity].
Qed.

(** The second line of a Σ line, instantiated at a glued term of the
    first. *)
Corollary gline_sigma_snd phi Gamma A B u :
  gline phi Gamma (TSigma A B) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) u A ->
  glued_has_ty (cshift_ctx phi) (dshift_ctx Gamma) u A ->
  gline phi Gamma (ty_subst1 u B).
Proof.
  intros H Hu Gu; rewrite <- (ty_ren_id A) in Hu, Gu.
  exact (gline_fam false _ _ _ _ _ _ _ H (ren_ok_id _) Hu Gu).
Qed.

(** The line of a filler. *)
Lemma gline_fill phi Gamma A :
  wf_ctx (cshift_ctx phi) (dshift_ctx Gamma) -> gline phi Gamma A ->
  gline (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst (dup dshift) A).
Proof.
  intros HD H; unfold gline in *.
  apply (gkv_dsubst (dup dshift) _ _ _ _ _ H);
    [rewrite <- cshift_ctx_dsubst; apply cof_le_refl | rewrite <- dshift_ctx_dsubst; apply ren_ok_id |
     exact (wf_ctx_dshift _ _ HD)].
Qed.

(** * The rule at a Σ line *)

(** A [com] at a Σ type is glued when the [com]s of [com_sigma] are. *)
Lemma glued_com_sigma phi Gamma A B r r' a t b :
  kan_ok phi Gamma (TSigma A B) r r' a t b ->
  glued_has_ty phi Gamma (com A r r' a (fst t) (fst b)) (ty_dsubst1 r' A) ->
  glued_has_ty phi Gamma (com (ty_subst1 (fill A r a (fst t) (fst b)) B) r r' a (snd t) (snd b))
    (ty_dsubst1 r' (ty_subst1 (fill A r a (fst t) (fst b)) B)) ->
  glued_has_ty phi Gamma (com (TSigma A B) r r' a t b) (ty_dsubst1 r' (TSigma A B)).
Proof.
  intros HK G1 G2; pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  pose proof (has_ty_wf_ctx _ _ _ _ Hcom) as HG.
  apply (glued_has_ty_unfold _ _ _ (com_sigma A B r r' a t b) _ Hcom
    (E_com_sigma _ _ _ _ _ _ _ _ _ Hcom)); [intros n rho delta; reflexivity |].
  destruct (com_sigma_parts _ _ _ _ _ _ _ _ _ HG HK) as (HAr & HBr & H1 & H2).
  rewrite ty_dsubst1_subst1, fill_dsubst1 in G2.
  unfold ty_dsubst1 at 1; cbn [ty_dsubst]; unfold com_sigma.
  exact (glued_T_pair _ _ _ _ _ _ HAr HBr H1 H2 G1 G2).
Qed.

(** The rule at a Σ line from the rules at its first line, at the
    filler's line of the first, and at the second line instantiated at
    each glued term of the first. *)
Theorem glued_com_rule_sigma_of phi Gamma A B :
  glued_com_rule phi Gamma A ->
  glued_com_rule (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst (dup dshift) A) ->
  (forall u, has_ty (cshift_ctx phi) (dshift_ctx Gamma) u A ->
   glued_has_ty (cshift_ctx phi) (dshift_ctx Gamma) u A -> glued_com_rule phi Gamma (ty_subst1 u B)) ->
  glued_com_rule phi Gamma (TSigma A B).
Proof.
  intros IHA IHF IHB r r' a t b HK Gt Gb.
  pose proof HK as (HS & Ht & Hb & _).
  pose proof (has_ty_wf_ctx _ _ _ _ Hb) as HG; pose proof (wf_ty_wf_ctx _ _ _ HS) as HG'.
  pose proof (wf_ty_dsubst1 _ _ _ r HS) as HSr.
  apply wf_sigma_inv in HS as [HA HB].
  unfold ty_dsubst1 in Hb, Gb, HSr; cbn [ty_dsubst] in Hb, Gb, HSr.
  apply wf_sigma_inv in HSr as [_ HBr].
  pose proof (kan_ok_sigma_fst _ _ _ _ _ _ _ _ _ HK) as K1.
  pose proof K1 as (_ & Ht1 & Hb1 & _).
  (* The first components. *)
  pose proof (glued_T_fst _ _ _ _ _ Gt Ht1) as Gt1.
  pose proof (glued_T_fst _ _ _ _ _ Gb Hb1) as Gb1.
  pose proof (IHA _ _ _ _ _ K1 Gt1 Gb1) as G1.
  (* The filler. *)
  pose proof (kan_ok_fill _ _ _ _ _ _ _ _ K1) as KF.
  pose proof (glued_has_ty_dsubst (dup dshift) _ _ _ _ Gt1) as GtF.
  cbn [map] in GtF; rewrite csubst_up_shift, <- cshift_ctx_dsubst, <- dshift_ctx_dsubst in GtF.
  pose proof (glued_has_ty_dsubst dshift _ _ _ _ Gb1) as GbF.
  change (ty_dsubst (dscons r dvar) A) with (ty_dsubst1 r A) in GbF.
  rewrite dctx_dshift, ty_dsubst_dsubst1 in GbF.
  pose proof (IHF _ _ _ _ _ KF GtF GbF) as GF.
  rewrite ty_dsubst1_fill in GF.
  set (F := fill A r a (fst t) (fst b)).
  change (glued_has_ty (cshift_ctx phi) (dshift_ctx Gamma) F A) in GF.
  pose proof (has_ty_fill _ _ _ _ _ _ _ _ K1) as HF.
  (* The second components, in the second line at the filler. *)
  apply (glued_com_sigma _ _ _ _ _ _ _ _ _ HK G1).
  apply (IHB F HF GF _ _ _ _ _
    (kan_ok_sigma_snd _ _ _ _ _ _ _ _ _ HG HK)).
  - apply (glued_T_conv _ _ _ (ty_subst1 (fst t) B));
      [exact (glued_T_snd _ _ _ _ _ Gt (T_snd _ _ _ _ _ Ht)) |].
    apply ty_eq_subst1_arg with A;
      [now apply wf_ctx_cof_weaken | now apply wf_ty_cof_cons | eapply T_fst, Ht |].
    exact (E_sym _ _ _ _ _ (fill_tube _ _ _ _ _ _ _ _ K1)).
  - rewrite ty_dsubst1_subst1.
    apply (glued_T_conv _ _ _ (ty_subst1 (fst b) (ty_dsubst (dscons r dvar) B)));
      [exact (glued_T_snd _ _ _ _ _ Gb (T_snd _ _ _ _ _ Hb)) |].
    apply ty_eq_subst1_arg with (ty_dsubst1 r A); [exact HG | exact HBr | eapply T_fst, Hb |].
    exact (E_sym _ _ _ _ _ (fill_base _ _ _ _ _ _ _ _ K1)).
Qed.

Theorem glued_com_rule_sigma phi Gamma A B :
  gline phi Gamma (TSigma A B) ->
  (gline phi Gamma A -> glued_com_rule phi Gamma A) ->
  (gline (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst (dup dshift) A) ->
   glued_com_rule (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst (dup dshift) A)) ->
  (forall u, gline phi Gamma (ty_subst1 u B) -> glued_com_rule phi Gamma (ty_subst1 u B)) ->
  glued_com_rule phi Gamma (TSigma A B).
Proof.
  intros HL IHA IHF IHB r r' a t b HK.
  pose proof HK as (HS & _); pose proof (wf_ty_wf_ctx _ _ _ HS) as HG'.
  revert r r' a t b HK; apply glued_com_rule_sigma_of;
    [exact (IHA (gline_sigma_fst _ _ _ _ HL)) |
     exact (IHF (gline_fill _ _ _ HG' (gline_sigma_fst _ _ _ _ HL))) |
     intros u Hu Gu; exact (IHB u (gline_sigma_snd _ _ _ _ _ HL Hu Gu))].
Qed.

(** * Examples *)

(** The rule at the line of pairs of booleans, from the rule at [bool]. *)
Example glued_com_rule_sigma_bool phi Gamma :
  gline phi Gamma (TSigma TBool TBool) -> glued_com_rule phi Gamma (TSigma TBool TBool).
Proof. intros HL; apply (glued_com_rule_sigma _ _ _ _ HL); intros; apply glued_com_rule_bool. Qed.
