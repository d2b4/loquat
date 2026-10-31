(** The rule [T_com] of C3 at a Π line in the glued judgments
    (GluingSemantic.v), from the rules at its domain weakened past an
    argument, at the line of the filler of that argument's coercion, and
    at its family's instances (GluingComPath.v's [glued_com_rule]).
    Evaluation reads a [com] at a Π type as [com_pi] (Evaluation.v),
    which the term equals by [E_com_pi]: the [λ] of a [com] in the
    family at the filler [F] of the coercion of the argument, whose tube
    is the tube applied to [F] and whose base is the base applied to the
    coercion of the argument. A valid Π line (GluingValid.v) gives its
    domain's validity, the filler's line's, and the family's at [F] once
    [F] is glued; so the family's instance needs no substitution lemma
    of evaluation. Part (d6d3) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingComPi.v (CartesianGlue),
    unchanged but for its imports, and through it C1c's GluingComPi.v
    (CartesianPiSigma), over C2's terms and its validity of lines
    indexed by the cofibrations of the instance (GluingValid.v), and
    through it Hu, Jang and Pientka, Normalization by evaluation for
    modal dependent type theory, JFP 33, 2023, §7.5 (Theorem 7.4, the
    fundamental theorem, p. 36, whose proof the paper leaves to its Agda
    development), with the case of Π types of C2's NbeKanPi.v. The paper
    has no Kan operation.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComSigma,
    CartesianCircle.ComPiSigmaTyping, CartesianCircle.Induction,
    CartesianCircle.GluingPiSigma, CartesianCircle.GluingCof,
    CartesianCircle.Injectivity, CartesianCircle.DimStability,
    CartesianCircle.ContextLaws, CartesianCircle.Presupposition,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingComSigma.
From Loquat.CartesianCircle Require Import ComPiSigmaTyping Induction GluingPiSigma GluingCof
  Injectivity DimStability ContextLaws Presupposition.
Import ListNotations.

(** * The lines of a Π line *)

(** A valid line, renamed. *)
Lemma gline_ren xi phi Gamma Gamma' A :
  ren_ok xi Gamma Gamma' -> wf_ctx (cshift_ctx phi) (dshift_ctx Gamma') ->
  gline phi Gamma A -> gline phi Gamma' (ty_ren xi A).
Proof.
  intros Hxi HD H; unfold gline in *.
  assert (Hle : cof_le (cshift_ctx phi) (map (csubst dvar) (cshift_ctx phi)))
    by (rewrite map_csubst_id; apply cof_le_refl).
  assert (Hxi' : ren_ok xi (dctx dvar (dshift_ctx Gamma)) (dshift_ctx Gamma'))
    by (rewrite dctx_id; exact (ren_ok_dshift _ _ _ Hxi)).
  pose proof (gkv_kripke _ _ _ _ _ H dvar xi _ _ Hle Hxi' HD) as K.
  replace (ty_ren xi A) with (ty_subst (fun n => var (xi n)) (ty_dsubst dvar A))
    by (rewrite ty_dsubst_id, <- (ty_subst_id (ty_ren xi A)), ty_subst_ren; reflexivity).
  apply (gkv_inst A).
  refine (gkv_ext _ _ _ _ _ _ _ _ _ K); intros n; reflexivity.
Qed.

(** * The rule at a Π line *)

(** A [com] at a Π type is glued when the [com] under [λ] in [com_pi]
    is. *)
Lemma glued_com_pi phi Gamma A B r r' a t b :
  kan_ok phi Gamma (TPi A B) r r' a t b ->
  let F := fill (ty_ren S A) r' cbot abort (var 0) in
  glued_has_ty phi (ty_dsubst1 r' A :: Gamma)
    (com (ty_subst (scons F (fun n => var (S n))) B) r r' a
       (app (tm_ren S t) F) (app (tm_ren S b) (coe (ty_ren S A) r' r (var 0))))
    (ty_dsubst1 r' (ty_subst (scons F (fun n => var (S n))) B)) ->
  glued_has_ty phi Gamma (com (TPi A B) r r' a t b) (ty_dsubst1 r' (TPi A B)).
Proof.
  intros HK F G; pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  pose proof (has_ty_wf_ctx _ _ _ _ Hcom) as HG.
  apply (glued_has_ty_unfold _ _ _ (com_pi A B r r' a t b) _ Hcom
    (E_com_pi _ _ _ _ _ _ _ _ _ Hcom)); [intros n rho delta; reflexivity |].
  pose proof (has_ty_pi_body _ _ _ _ _ _ _ _ _ HG HK) as Hbody; cbv zeta in Hbody.
  pose proof (glued_T_conv _ _ _ _ _ G (ty_eq_pi_body _ _ _ _ _ _ _ _ _ HG HK)) as Gbody.
  destruct HK as (HP & _); pose proof (wf_ty_dsubst1 _ _ _ r' HP) as HPr.
  unfold ty_dsubst1 in HPr; cbn [ty_dsubst] in HPr; apply wf_pi_inv in HPr as [HAr _].
  unfold ty_dsubst1 at 1; cbn [ty_dsubst]; unfold com_pi; cbv zeta.
  exact (glued_T_lam _ _ _ _ _ HAr Hbody Gbody).
Qed.

Theorem glued_com_rule_pi phi Gamma A B :
  gline phi Gamma (TPi A B) ->
  (forall C, gline phi (C :: Gamma) (ty_ren S A) -> glued_com_rule phi (C :: Gamma) (ty_ren S A)) ->
  (forall C, gline (cshift_ctx phi) (dshift_ctx (C :: Gamma)) (ty_dsubst (dup dshift) (ty_ren S A)) ->
   glued_com_rule (cshift_ctx phi) (dshift_ctx (C :: Gamma))
     (ty_dsubst (dup dshift) (ty_ren S A))) ->
  (forall C u, gline phi (C :: Gamma) (ty_subst (scons u (fun n => var (S n))) B) ->
   glued_com_rule phi (C :: Gamma) (ty_subst (scons u (fun n => var (S n))) B)) ->
  glued_com_rule phi Gamma (TPi A B).
Proof.
  intros HL IHA IHF IHB r r' a t b HK Gt Gb.
  pose proof HK as (HP & Ht & Hb & _).
  pose proof (has_ty_wf_ctx _ _ _ _ Hb) as HG.
  pose proof (wf_ty_dsubst1 _ _ _ r' HP) as HPr.
  unfold ty_dsubst1 in HPr; cbn [ty_dsubst] in HPr; apply wf_pi_inv in HPr as [HAr _].
  fold (ty_dsubst1 r' A) in HAr; set (C := ty_dsubst1 r' A) in *.
  pose proof (C_cons _ _ _ HG HAr) as HG1; pose proof (wf_ctx_dshift _ _ HG1) as HG1'.
  pose proof (gline_ren S _ _ (C :: Gamma) _ (ren_ok_shift _ _) HG1'
    (proj1 HL : gline phi Gamma A)) as HLA.
  (* The argument, and its coercion to [r]. *)
  pose proof (kan_ok_pi_arg _ _ _ _ _ _ r _ _ _ HG HK) as KA.
  assert (Gv : glued_has_ty phi (C :: Gamma) (var 0) (ty_dsubst1 r' (ty_ren S A)))
    by (rewrite <- ty_ren_dsubst1; apply glued_T_var; constructor).
  pose proof (IHA C HLA _ _ _ _ _ KA ltac:(apply glued_T_abort, E_hyp; now left) Gv) as GC.
  (* The filler of the coercion. *)
  pose proof (kan_ok_fill _ _ _ _ _ _ _ _ KA) as KF.
  pose proof (glued_has_ty_dsubst dshift _ _ _ _ Gv) as GvF.
  rewrite dctx_dshift, ty_dsubst_dsubst1 in GvF.
  pose proof (IHF C (gline_fill _ _ _ HG1' HLA) _ _ _ _ _ KF
    ltac:(apply glued_T_abort, E_hyp; now left) GvF) as GF.
  rewrite ty_dsubst1_fill in GF.
  set (F := fill (ty_ren S A) r' cbot abort (var 0)).
  change (glued_has_ty (cshift_ctx phi) (dshift_ctx (C :: Gamma)) F (ty_ren S A)) in GF.
  pose proof (has_ty_fill _ _ _ _ _ _ _ _ KA) as HF.
  (* The [com] under [λ], in the family at the filler. *)
  pose proof (kan_ok_pi_body _ _ _ _ _ _ _ _ _ HG HK) as KB; cbv zeta in KB.
  pose proof KB as (_ & HtB & HbB & _).
  apply (glued_com_pi _ _ _ _ _ _ _ _ _ HK).
  apply (IHB C F (gline_fam true _ _ _ _ _ _ _ HL (ren_ok_shift _ _) HF GF) _ _ _ _ _ KB).
  - (* The tube applied to the filler. *)
    rewrite ty_subst_scons_shift in HtB |- *.
    apply (glued_T_app _ _ (ty_ren S A)); [| | exact HtB].
    + exact (glued_has_ty_ren S _ _ _ _ _ Gt (ren_ok_shift _ _)).
    + exact (glued_has_ty_cof_le _ _ _ _ _ GF (cof_le_tl _ _)).
  - (* The base applied to the coercion. *)
    rewrite ty_subst_scons_shift, ty_dsubst1_subst1, <- ty_ren_dsubst1 in HbB |- *.
    unfold F; rewrite fill_dsubst1 in HbB |- *.
    apply (glued_T_app _ _ (ty_ren S (ty_dsubst1 r A))); [| | exact HbB].
    + exact (glued_has_ty_ren S _ _ _ _ _ Gb (ren_ok_shift _ _)).
    + rewrite ty_ren_dsubst1; exact GC.
Qed.

(** * Examples *)

(** The rule at the line of functions on booleans, from the rule at
    [bool]. *)
Example glued_com_rule_pi_bool phi Gamma :
  gline phi Gamma (TPi TBool TBool) -> glued_com_rule phi Gamma (TPi TBool TBool).
Proof. intros HL; apply (glued_com_rule_pi _ _ _ _ HL); intros; apply glued_com_rule_bool. Qed.
