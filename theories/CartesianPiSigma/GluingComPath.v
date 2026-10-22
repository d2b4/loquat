(** The rule [T_com] of C1c at a path line in the glued judgments
    (GluingSemantic.v), from the rule at the line of the [com] under
    [Λx] in [com_path] (Typing.v). Evaluation reads a [com] at a path
    type as [com_path] (Evaluation.v), which the term equals by
    [E_com_path]; [com_path] is a [plam] whose body is a [com] at the
    line with its two dimensions exchanged, whose tube is the tube's
    application where the cofibration holds and the type's endpoints
    where [x] is [0] or [1], and whose base is the base's application.
    A valid path line (GluingValid.v) gives that line's validity and
    the endpoints' gluing, and glued tube and base give the body's.

    Source: Written here, following C1b's GluingCom.v (CartesianPaths),
    and through it Hu, Jang and Pientka, Normalization by evaluation
    for modal dependent type theory, JFP 33, 2023, §7.5 (Theorem 7.4,
    the fundamental theorem, p. 36, whose proof the paper leaves to its
    Agda development). The paper has no Kan operation. Departure from
    C1b: evaluation unfolds [com_path] as syntax, so the rule is stated
    on glued judgments, with the rule at the inner line as a premise
    for the induction on the size of the line.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingValid, CartesianPiSigma.GluingComBool,
    CartesianPiSigma.ComPathTyping, CartesianPiSigma.TypingInversion,
    CartesianPiSigma.GluingPaths, CartesianPiSigma.GluingCof,
    CartesianPiSigma.CofStability, CartesianPiSigma.ContextLaws,
    CartesianPiSigma.Presupposition, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export GluingValid GluingComBool.
From Loquat.CartesianPiSigma Require Import ComPathTyping TypingInversion GluingPaths GluingCof
  CofStability ContextLaws Presupposition.
Import ListNotations.

(** * The rule at a line *)

(** [glued_com_rule φ Γ A]: the rule [T_com] at the line [A] of [Γ]
    under [φ] holds in the glued judgments. *)
Definition glued_com_rule (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  forall r r' a t b, kan_ok phi Gamma A r r' a t b ->
  glued_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  glued_has_ty phi Gamma b (ty_dsubst1 r A) ->
  glued_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).

Lemma glued_com_rule_bool phi Gamma : glued_com_rule phi Gamma TBool.
Proof. intros r r' a t b HK Gt Gb; exact (glued_T_com_bool _ _ _ _ _ _ _ HK Gt Gb). Qed.

(** * The parts of [com_path] *)

(** The line of the [com] under [Λx] is valid. *)
Lemma gline_com_path phi Gamma A a0 a1 :
  wf_ctx (cshift_ctx phi) (dshift_ctx Gamma) -> gline phi Gamma (TPath A a0 a1) ->
  gline (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst dswap A).
Proof.
  intros HD H; unfold gline in H; cbn [gkv] in H; destruct H as (H & _ & _).
  assert (H' : gkv (cshift_ctx (cshift_ctx phi)) (dshift_ctx (dshift_ctx Gamma)) A
                 (dshift_ctx (dshift_ctx Gamma)) dvar var)
    by (refine (gkv_ext _ _ _ _ _ _ _ _ _ _ H); intros [| n]; reflexivity).
  destruct (ctx_dsubst_fix2 dswap phi Gamma (fun n => eq_refl)) as [Hsw1 Hsw2].
  assert (HD' : wf_ctx (map (csubst (dcomp dswap dvar)) (cshift_ctx (cshift_ctx phi)))
                  (dshift_ctx (dshift_ctx Gamma)))
    by (change (dcomp dswap dvar) with dswap; rewrite Hsw1; exact (wf_ctx_dshift _ _ HD)).
  assert (Hxi : ren_ok (fun n => n) (dctx dswap (dshift_ctx (dshift_ctx Gamma)))
                  (dshift_ctx (dshift_ctx Gamma)))
    by (rewrite Hsw2; apply ren_ok_id).
  pose proof (gkv_kripke _ _ _ _ _ _ H' dswap _ _ Hxi HD') as K.
  unfold gline; rewrite <- (ty_subst_id (ty_dsubst dswap A)).
  apply (gkv_inst A _ _ (dshift_ctx (dshift_ctx Gamma)) _ _ _ _ _ _ (eq_sym Hsw1)).
  refine (gkv_ext _ _ _ _ _ _ _ _ _ _ K); intros n; [symmetry; apply dsubst_id | reflexivity].
Qed.

(** The tube of the [com] under [Λx] is glued. *)
Lemma glued_com_path_tube phi Gamma A a0 a1 a t :
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (TPath A a0 a1) ->
  has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (TPath A a0 a1) ->
  glued_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (TPath A a0 a1) ->
  glued_has_ty (cshift_ctx phi) (dshift_ctx Gamma) a0 (ty_dsubst1 d0 A) ->
  glued_has_ty (cshift_ctx phi) (dshift_ctx Gamma) a1 (ty_dsubst1 d1 A) ->
  glued_has_ty (cshift (com_path_cof a) :: cshift_ctx (cshift_ctx phi))
    (dshift_ctx (dshift_ctx Gamma)) (com_path_tube a0 a1 a t) (ty_dsubst dswap A).
Proof.
  intros HP Ht Gt G0 G1.
  destruct (com_path_tube_typed _ _ _ _ _ _ _ HP Ht) as (HA & HT & _).
  destruct (ctx_dsubst_ins1 phi Gamma) as [Hin1 Hin2].
  pose proof (glued_has_ty_dsubst dins1 _ _ _ _ Gt) as Gt'.
  pose proof (glued_has_ty_dsubst dins1 _ _ _ _ G0) as G0'.
  pose proof (glued_has_ty_dsubst dins1 _ _ _ _ G1) as G1'.
  cbn [map ty_dsubst] in Gt'; rewrite Hin1, Hin2 in Gt', G0', G1'.
  rewrite ty_dsubst_dsubst1 in G0', G1'; cbn [dsubst] in G0', G1'.
  assert (Hc : csubst dins1 (cshift a) = cshift (cshift a))
    by (unfold cshift; rewrite !csubst_comp; now apply csubst_ext).
  rewrite Hc in Gt'.
  set (psi := cshift (com_path_cof a) :: cshift_ctx (cshift_ctx phi)) in *.
  assert (Hi : forall c c', incl (cshift_ctx (cshift_ctx phi)) (c :: c' :: psi))
    by (intros c c' x Hx; right; right; right; exact Hx).
  assert (HA' : forall c, wf_ty (c :: psi) (dshift_ctx (dshift_ctx Gamma)) (ty_dsubst dswap A))
    by (intros c; apply (proj1 (proj2 judg_cof_le) _ _ _ HA), cof_le_incl;
        intros x Hx; right; right; exact Hx).
  unfold com_path_tube in HT |- *.
  destruct (split_inv _ _ _ _ _ _ _ HT) as (Hc1 & Hp & Hs & Hps).
  destruct (split_inv _ _ _ _ _ _ _ Hs) as (Hc2 & H0 & H1 & H01).
  apply (glued_T_split _ _ _ _ _ _ _ Hc1
    (proj1 (proj2 judg_cof_le) _ _ _ HA _ (cof_le_tl _ _)) Hp Hs Hps).
  - (* The tube's application, where [α] holds. *)
    replace (ty_dsubst dswap A) with (ty_dsubst1 (dvar 1) (ty_dsubst (dup dins1) A))
      in Hp |- * by dext.
    exact (glued_T_papp _ _ _ _ _ _ _ (glued_has_ty_cof_le _ _ _ _ _ Gt' (cof_le_mid _ _ _)) Hp).
  - (* The endpoints, where [x] is [0] or [1]. *)
    apply (glued_T_split _ _ _ _ _ _ _ Hc2 (HA' _) H0 H1 H01).
    + apply (glued_T_conv _ _ _ _ _ (glued_has_ty_cof_le _ _ _ _ _ G0' (cof_le_incl _ _ (Hi _ _)))).
      apply (ty_eq_com_path_end phi); [exact HA | exact (Hi _ _) | apply E_hyp; now left].
    + apply (glued_T_conv _ _ _ _ _ (glued_has_ty_cof_le _ _ _ _ _ G1' (cof_le_incl _ _ (Hi _ _)))).
      apply (ty_eq_com_path_end phi); [exact HA | exact (Hi _ _) | apply E_hyp; now left].
Qed.

(** The base of the [com] under [Λx] is glued. *)
Lemma glued_com_path_base phi Gamma A a0 a1 r b :
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) (com_path_base b)
    (ty_dsubst1 (dshift_dim r) (ty_dsubst dswap A)) ->
  glued_has_ty phi Gamma b (ty_dsubst1 r (TPath A a0 a1)) ->
  glued_has_ty (cshift_ctx phi) (dshift_ctx Gamma) (com_path_base b)
    (ty_dsubst1 (dshift_dim r) (ty_dsubst dswap A)).
Proof.
  intros Hb Gb; pose proof (glued_has_ty_dsubst dshift _ _ _ _ Gb) as G.
  rewrite dctx_dshift in G; change (map (csubst dshift) phi) with (cshift_ctx phi) in G.
  unfold ty_dsubst1 in G; cbn [ty_dsubst] in G; unfold com_path_base in Hb |- *.
  replace (ty_dsubst1 (dshift_dim r) (ty_dsubst dswap A))
    with (ty_dsubst1 (dvar 0) (ty_dsubst (dup dshift) (ty_dsubst (dup (dscons r dvar)) A)))
    in Hb |- * by dext.
  exact (glued_T_papp _ _ _ _ _ _ _ G Hb).
Qed.

(** * The rule at a path line *)

(** A [com] at a path type is glued when the [com] under [Λx] in
    [com_path] is. *)
Lemma glued_com_path phi Gamma A a0 a1 r r' a t b :
  kan_ok phi Gamma (TPath A a0 a1) r r' a t b ->
  glued_has_ty (cshift_ctx phi) (dshift_ctx Gamma)
    (com (ty_dsubst dswap A) (dshift_dim r) (dshift_dim r') (com_path_cof a)
       (com_path_tube a0 a1 a t) (com_path_base b))
    (ty_dsubst1 (dshift_dim r') (ty_dsubst dswap A)) ->
  glued_has_ty phi Gamma (com (TPath A a0 a1) r r' a t b) (ty_dsubst1 r' (TPath A a0 a1)).
Proof.
  intros HK G; pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  apply (glued_has_ty_unfold _ _ _ (com_path A a0 a1 r r' a t b) _ Hcom
    (E_com_path _ _ _ _ _ _ _ _ _ _ Hcom)); [intros n rho delta; reflexivity |].
  pose proof (has_ty_com_path _ _ _ _ _ _ _ _ _ _ HK) as Hcp.
  unfold ty_dsubst1 at 1 in Hcp; unfold ty_dsubst1 at 1; cbn [ty_dsubst] in Hcp |- *.
  rewrite com_path_parts in Hcp |- *; apply (glued_T_plam _ _ _ _ _ _ Hcp).
  replace (ty_dsubst (dup (dscons r' dvar)) A)
    with (ty_dsubst1 (dshift_dim r') (ty_dsubst dswap A)) by dext.
  exact G.
Qed.

Theorem glued_com_rule_path phi Gamma A a0 a1 :
  gline phi Gamma (TPath A a0 a1) ->
  (gline (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst dswap A) ->
   glued_com_rule (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst dswap A)) ->
  glued_com_rule phi Gamma (TPath A a0 a1).
Proof.
  intros HL IH r r' a t b HK Gt Gb.
  apply (glued_com_path _ _ _ _ _ _ _ _ _ _ HK).
  pose proof (kan_ok_path_body _ _ _ _ _ _ _ _ _ _ HK) as HK'.
  pose proof HK as (HP & Ht & _); pose proof HK' as (_ & _ & Hb' & _).
  pose proof (gline_com_path _ _ _ _ _ (wf_ty_wf_ctx _ _ _ HP) HL) as HL'.
  unfold gline in HL; cbn [gkv] in HL; destruct HL as (_ & G0 & G1).
  assert (Ep : map (csubst dvar) (cshift_ctx phi) = cshift_ctx phi)
    by (erewrite map_ext; [apply map_id | intros; apply csubst_id]).
  rewrite Ep, tm_dsubst_id, tm_subst_id, ty_dsubst_id, ty_subst_id in G0, G1.
  apply (IH HL' _ _ _ _ _ HK'); [| exact (glued_com_path_base _ _ _ _ _ _ _ Hb' Gb)].
  exact (glued_com_path_tube _ _ _ _ _ _ _ HP Ht Gt G0 G1).
Qed.

(** * Examples *)

(** The rule at a line of paths in [bool], from the rule at [bool]. *)
Example glued_com_rule_path_bool phi Gamma a0 a1 :
  gline phi Gamma (TPath TBool a0 a1) -> glued_com_rule phi Gamma (TPath TBool a0 a1).
Proof. intros HL; apply (glued_com_rule_path _ _ _ _ _ HL); intros _; apply glued_com_rule_bool. Qed.
