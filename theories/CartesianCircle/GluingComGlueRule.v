(** The rule of [com] at a Glue line in C3's glued judgments
    (GluingSemantic.v). Evaluation reads [com] at a Glue line as [com]
    at its [T] at the stages where its cofibration holds all along the
    line ([call a]), where the line is [T]'s by [TE_glue_face], and as
    the right side of [E_com_glue], [com_glue], elsewhere
    (Evaluation.v); so the [com] is glued when both readings are, the
    second by GluingComGlue.v's [glued_com_glue]. Part (d6d3) of C3's
    Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingComGlueRule.v
    (CartesianGlue), unchanged but for its imports, and through it C2's
    GluingComGlue.v and Evaluation.v, for the Kan operation of Glue
    types of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.11 (pp. 448–449), toward Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP 33,
    2023, §7.5 (Theorem 7.4, the fundamental theorem, p. 36).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComGlue, CartesianCircle.ComGlueTyping,
    CartesianInterval.Entailment, CartesianInterval.InstanceLaws,
    CartesianInterval.NormalEquiv, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Entailment InstanceLaws NormalEquiv.
From Loquat.CartesianCircle Require Export GluingComGlue.
From Loquat.CartesianCircle Require Import ComGlueTyping.
Import ListNotations.

(** * Evaluation at a Glue line *)

(** Where [∀z.α] holds, [com] at the Glue line equals [com] at [T]. *)
Lemma tm_eq_com_glue_all phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  tm_eq (call a :: phi) Gamma (com (TGlue a T f B) r r' c t b) (com T r r' c t b)
    (ty_dsubst1 r' (TGlue a T f B)).
Proof.
  intros Hk; pose proof Hk as (HL & Ht & Hb & _).
  pose proof (has_ty_cof_weaken _ (call a) _ _ _ (has_ty_kan _ _ _ _ _ _ _ _ Hk)) as Hcom.
  apply (Typing.E_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcom).
  - apply TE_glue_face; [eapply wf_ty_incl; [exact HL | inc] | apply entails_all_shift].
  - apply Entailment.E_refl.
  - apply Entailment.E_refl.
  - apply E_hyp; now left.
  - apply E_hyp; now left.
  - apply Typing.E_refl; eapply has_ty_incl; [exact Ht | inc].
  - apply Typing.E_refl; eapply has_ty_incl; [exact Hb | inc].
Qed.

(** [com] at a Glue line is glued when [com] at [T] is where [∀z.α]
    holds, and [com_glue] is. *)
Lemma glued_com_glue_eval phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  glued_has_ty (call a :: phi) Gamma (com T r r' c t b) (ty_dsubst1 r' T) ->
  glued_has_ty phi Gamma (com_glue a T f B r r' c t b) (ty_dsubst1 r' (TGlue a T f B)) ->
  glued_has_ty phi Gamma (com (TGlue a T f B) r r' c t b) (ty_dsubst1 r' (TGlue a T f B)).
Proof.
  intros Hk G1 G2; pose proof (has_ty_kan _ _ _ _ _ _ _ _ Hk) as Hcom.
  pose proof Hk as (HL & _).
  apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_at_bot _ _ _ _ _ _ _ _ _ Hg Hcom) |].
  pose proof Hg as (Hs & HD & Hr & H); cbn [eval].
  assert (Hsk : shape_skel (shape_of (ty_dsubst1 r' (TGlue a T f B))) =
    shape_skel (shape_of (ty_subst tau (ty_dsubst delta (ty_dsubst1 r' (TGlue a T f B))))))
    by now rewrite shape_of_subst, shape_skel_of_dsubst.
  rewrite (csubst_ext (dcomp dvar delta) delta (call a)) by (intros i; apply dsubst_id).
  destruct (split_stage _ _ (call a) ctop Hs (E_or_r _ _ _ (Entailment.E_refl _ _)))
    as [[E Hc] | [E _]]; rewrite E.
  - (* Where [∀z.α] holds: [com] at [T], in the Glue type by its face rule. *)
    assert (Hg' : glued_env (call a :: phi) Gamma Delta tau rho delta)
      by exact (conj Hc (conj HD (conj Hr H))).
    assert (G1' : glued_has_ty (call a :: phi) Gamma (com T r r' c t b)
      (ty_dsubst1 r' (TGlue a T f B))).
    { apply (glued_T_conv _ _ _ _ _ G1), TE_sym, TE_glue_face;
        [eapply wf_ty_incl; [exact (wf_ty_dsubst1 _ _ _ r' HL) | inc] |].
      apply E_all_elim, E_hyp; now left. }
    pose proof (has_ty_cof_weaken _ (call a) _ _ _ Hcom) as Hcom'.
    pose proof (glued_env_tm_eq _ _ _ _ _ _ Hg' _ _ _ (tm_eq_com_glue_all _ _ _ _ _ _ _ _ _ _ _ Hk))
      as Eq.
    exact (rglued_tm_eq _ _ _ _ _ _ Hsk (glued_at _ _ _ _ _ _ _ _ n G1' Hg') (E_sym _ _ _ _ _ Eq)
      (glued_env_has_ty _ _ _ _ _ _ Hg' _ _ Hcom')).
  - (* Elsewhere: [com_glue]. *)
    pose proof (glued_env_tm_eq _ _ _ _ _ _ Hg _ _ _ (E_com_glue _ _ _ _ _ _ _ _ _ _ _ Hcom)) as Eq.
    exact (rglued_tm_eq _ _ _ _ _ _ Hsk (glued_at _ _ _ _ _ _ _ _ n G2 Hg) (E_sym _ _ _ _ _ Eq)
      (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Hcom)).
Qed.

(** * The rule at a Glue line *)

(** The rule of [com] at a valid Glue line, given the rule at [T]
    where [∀z.α] holds, at the line of [T]'s filler there, at [B], at
    the constant lines of [B⟨r'/z⟩] and at the constant lines of the
    fibers of [f⟨r'/z⟩] over glued points. *)
Theorem glued_com_rule_glue_of phi Gamma a T f B :
  gline phi Gamma (TGlue a T f B) ->
  glued_com_rule (call a :: phi) Gamma T ->
  glued_com_rule (cshift_ctx (call a :: phi)) (dshift_ctx Gamma) (ty_dsubst (dup dshift) T) ->
  glued_com_rule phi Gamma B ->
  (forall r', glued_com_rule phi Gamma (ty_dshift (ty_dsubst1 r' B))) ->
  (forall r' v, has_ty (csubst1 r' a :: phi) Gamma v (ty_dsubst1 r' B) ->
     glued_has_ty (csubst1 r' a :: phi) Gamma v (ty_dsubst1 r' B) ->
     glued_com_rule (csubst1 r' a :: phi) Gamma
       (ty_dshift (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v))) ->
  glued_com_rule phi Gamma (TGlue a T f B).
Proof.
  intros HL RT RTF RB RB' RF r r' c t b Hk Gt Gb.
  pose proof Hk as (HG & _ & _).
  (* the equivalence, glued under [α] *)
  assert (Gf : glued_has_ty (a :: cshift_ctx phi) (dshift_ctx Gamma) f (equiv T B)).
  { unfold gline in HL; cbn [gkv] in HL; destruct HL as (_ & _ & G).
    now rewrite csubst_id, tm_dsubst_id, tm_subst_id, ty_dsubst_id, ty_subst_id in G. }
  apply (glued_com_glue_eval _ _ _ _ _ _ _ _ _ _ _ Hk);
    [| exact (glued_com_glue _ _ _ _ _ _ _ _ _ _ _ Hk Gf Gt Gb RTF RB (RB' r') (RF r'))].
  (* where [∀z.α] holds, the tube and the base in [T] by its face rule *)
  apply (RT _ _ _ _ _ (kan_ok_glue_line _ _ _ _ _ _ _ _ _ _ _ Hk)).
  - apply (glued_T_conv _ _ _ _ _
      (glued_has_ty_cof_le _ (cshift c :: cshift_ctx (call a :: phi)) _ _ _ Gt ltac:(cle))).
    apply TE_glue_face; [eapply wf_ty_incl; [exact HG | inc] |].
    apply (entails_le _ _ _ (entails_all_shift _ (cshift_ctx phi))), cof_le_incl; inc.
  - apply (glued_T_conv _ _ _ _ _ (glued_has_ty_cof_le _ (call a :: phi) _ _ _ Gb ltac:(cle))).
    apply TE_glue_face; [eapply wf_ty_incl; [exact (wf_ty_dsubst1 _ _ _ r HG) | inc] |].
    apply E_all_elim, E_hyp; now left.
Qed.
