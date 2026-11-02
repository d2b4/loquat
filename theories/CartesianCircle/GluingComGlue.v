(** The incoherent and the aligned compositions of C3's Glue types
    ([icom_glue] and [com_glue], ComGlue.v) in the glued judgments
    (GluingSemantic.v), toward the rule of [com] at a Glue line:
    ComGlueTyping.v's typing read in the glued judgments. The
    composition [b'] of the [unglue]s is glued by the rule of [com] at
    the line [B]; the tube at the target, the contraction of the fiber
    over [b'] and the fiber of that tube are glued by GluingFiber.v;
    their extension is glued by the rule at the constant line of the
    fiber, and the weak glue of the extension by the rule at the
    constant line of [B⟨r'/z⟩]. The aligned composition is the
    incoherent one with the tube widened by [T]'s filler where [∀z.α]
    holds, glued by the rule at the filler's line. Part (d6d3) of C3's
    Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingComGlue.v
    (CartesianGlue), unchanged but for its imports, and through it C2's
    ComGlueTyping.v, for the Kan operation of Glue types of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.7 ([adjust_com], p.
    443) and §2.11 (pp. 448–449), toward Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP 33,
    2023, §7.5 (Theorem 7.4, the fundamental theorem, p. 36).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingFiber, CartesianCircle.ComGlueTyping,
    CartesianCircle.GluingGlue, CartesianCircle.GluingCof,
    CartesianCircle.GluingSim, CartesianCircle.DimStability,
    CartesianCircle.ComGlueLaws, CartesianInterval.Stability,
    CartesianInterval.NormalEquiv, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability NormalEquiv.
From Loquat.CartesianCircle Require Export GluingFiber.
From Loquat.CartesianCircle Require Import ComGlueTyping GluingGlue GluingCof GluingSim DimStability
  ComGlueLaws.
Import ListNotations.

(** * Instances at a dimension *)

Lemma glued_has_ty_dsubst1 phi Gamma t A r :
  glued_has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  glued_has_ty phi Gamma (tm_dsubst1 r t) (ty_dsubst1 r A).
Proof.
  intros G; pose proof (glued_has_ty_dsubst (dscons r dvar) _ _ _ _ G) as G'.
  now rewrite cshift_ctx_dsubst1, dshift_ctx_dsubst1 in G'.
Qed.

(** * The incoherent composition *)

(** [icom_glue] is glued in the Glue type at [r'] when the
    composition's tube, base and equivalence are glued and the rule of
    [com] holds at [B], at the constant line of [B⟨r'/z⟩], and at the
    constant line of each fiber of [f⟨r'/z⟩] over a glued point. *)
Lemma glued_icom_glue phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  glued_has_ty (a :: cshift_ctx phi) (dshift_ctx Gamma) f (equiv T B) ->
  glued_has_ty (cshift c :: cshift_ctx phi) (dshift_ctx Gamma) t (TGlue a T f B) ->
  glued_has_ty phi Gamma b (ty_dsubst1 r (TGlue a T f B)) ->
  glued_com_rule phi Gamma B ->
  glued_com_rule phi Gamma (ty_dshift (ty_dsubst1 r' B)) ->
  (forall v, has_ty (csubst1 r' a :: phi) Gamma v (ty_dsubst1 r' B) ->
     glued_has_ty (csubst1 r' a :: phi) Gamma v (ty_dsubst1 r' B) ->
     glued_com_rule (csubst1 r' a :: phi) Gamma
       (ty_dshift (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v))) ->
  glued_has_ty phi Gamma (icom_glue a T f B r r' c t b) (ty_dsubst1 r' (TGlue a T f B)).
Proof.
  intros Hk Gf Gt Gb RB RB' RF.
  destruct (icom_glue_parts _ _ _ _ _ _ _ _ _ _ _ Hk) as (HkB & Hg & Eu & Hx).
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HkB) as Hb'.
  pose proof Hk as (HL & Ht & Hb & Etb).
  destruct (wf_glue_inv _ _ _ _ _ _ HL) as (HB & HT & Hf).
  assert (HG' : wf_ty phi Gamma
    (TGlue (csubst1 r' a) (ty_dsubst1 r' T) (tm_dsubst1 r' f) (ty_dsubst1 r' B)))
    by exact (wf_ty_dsubst1 _ _ _ r' HL).
  assert (HGr : wf_ty phi Gamma
    (TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B)))
    by exact (wf_ty_dsubst1 _ _ _ r HL).
  destruct (wf_glue_inv _ _ _ _ _ _ HG') as (HB' & HT' & Hf').
  destruct (wf_glue_inv _ _ _ _ _ _ HGr) as (HBr & HTr & Hfr).
  (* the equivalence at each dimension *)
  assert (Gfs : forall s, glued_has_ty (csubst1 s a :: phi) Gamma (tm_dsubst1 s f)
    (equiv (ty_dsubst1 s T) (ty_dsubst1 s B))).
  { intros s; pose proof (glued_has_ty_dsubst (dscons s dvar) _ _ _ _ Gf) as G.
    cbn [map] in G; rewrite cshift_ctx_dsubst1, dshift_ctx_dsubst1 in G.
    unfold ty_dsubst1, tm_dsubst1, csubst1; rewrite <- ty_dsubst_equiv; exact G. }
  (* the composition [b'] of the [unglue]s *)
  assert (GbB : glued_has_ty phi Gamma
    (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)) (ty_dsubst1 r' B)).
  { apply (RB _ _ _ _ _ HkB).
    - apply (glued_T_unglue _ _ _ T); [eapply has_ty_incl; [exact Hf | inc] | exact Ht | | exact Gt].
      eapply glued_has_ty_cof_le; [exact Gf | cle].
    - apply (glued_T_unglue _ _ _ (ty_dsubst1 r T)); [exact Hfr | exact Hb | exact (Gfs r) | exact Gb]. }
  (* the tube [g] of the incoherent composition *)
  assert (Gg : glued_has_ty (cor c (ceq r r') :: phi) Gamma (tsplit c (tm_dsubst1 r' t) (ceq r r') b)
    (TGlue (csubst1 r' a) (ty_dsubst1 r' T) (tm_dsubst1 r' f) (ty_dsubst1 r' B))).
  { destruct (split_inv _ _ _ _ _ _ _ Hg) as (Hcd & Ht1 & Hb1 & Etb1).
    apply glued_T_split; [exact Hcd | eapply wf_ty_incl; [exact HG' | inc] | exact Ht1 | exact Hb1 |
      exact Etb1 | |].
    - eapply glued_has_ty_cof_le; [exact (glued_has_ty_dsubst1 (c :: phi) _ _ _ r' Gt) | cle].
    - apply (glued_T_conv _ _ _ (ty_dsubst1 r (TGlue a T f B)));
        [eapply glued_has_ty_cof_le; [exact Gb | cle] |].
      change (TGlue (csubst1 r' a) (ty_dsubst1 r' T) (tm_dsubst1 r' f) (ty_dsubst1 r' B))
        with (ty_dsubst1 r' (TGlue a T f B)).
      apply (ty_eq_dim _ _ _ _ (E_hyp _ _ (in_eq _ _))).
      eapply wf_ty_incl; [exact HL | apply incl_map; inc]. }
  set (a' := csubst1 r' a) in *.
  set (b' := com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)) in *.
  set (d := cor c (ceq r r')) in *; set (g := tsplit c (tm_dsubst1 r' t) (ceq r r') b) in *.
  (* the fiber of the tube, its contraction and their extension *)
  assert (Gx : glued_has_ty (d :: a' :: phi) Gamma (glue_to_fiber a' (tm_dsubst1 r' f) g)
    (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) b')).
  { apply glued_glue_to_fiber; [eapply wf_ty_incl; [exact HG' | inc] | apply E_hyp; simpl; tauto |
      eapply has_ty_incl; [exact Hg | inc] | eapply has_ty_incl; [exact Hb' | inc] |
      eapply tm_eq_incl; [exact Eu | inc] | eapply glued_has_ty_cof_le; [exact (Gfs r') | cle] |
      eapply glued_has_ty_cof_le; [exact Gg | cle]]. }
  assert (Hb'a : has_ty (a' :: phi) Gamma b' (ty_dsubst1 r' B))
    by (eapply has_ty_incl; [exact Hb' | inc]).
  assert (Gb'a : glued_has_ty (a' :: phi) Gamma b' (ty_dsubst1 r' B))
    by (eapply glued_has_ty_cof_le; [exact GbB | cle]).
  pose proof (glued_equiv_contr _ _ _ _ _ _ Hf' Hb'a (Gfs r') Gb'a) as Gc.
  assert (HA : wf_ty (a' :: phi) Gamma
    (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) b')).
  { apply hfiber_wf; [exact HT' | eapply wf_ty_incl; [exact HB' | inc] |
      exact (T_fst _ _ _ _ _ Hf') | exact Hb'a]. }
  pose proof (has_ty_equiv_contr _ _ _ _ _ _ Hf' Hb'a) as Hc.
  destruct (has_ty_contr_extend _ _ _ _ _ _ HA Hc Hx) as [Hh Eh].
  pose proof (glued_contr_extend _ _ _ _ _ _ HA Hc Hx Gc Gx (RF b' Hb'a Gb'a)) as Gh.
  exact (glued_wglue _ _ _ _ _ _ _ _ _ _ HG' Hh Hb' Hg Eu Eh (Gfs r') Gh GbB Gg RB').
Qed.

(** * The aligned composition *)

(** A filler is glued where the rule of [com] holds at its line. *)
Lemma glued_fill phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  glued_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  glued_has_ty phi Gamma b (ty_dsubst1 r A) ->
  glued_com_rule (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst (dup dshift) A) ->
  glued_has_ty (cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) A.
Proof.
  intros K Gt Gb R.
  pose proof (kan_ok_fill _ _ _ _ _ _ _ _ K) as KF.
  pose proof (glued_has_ty_dsubst (dup dshift) _ _ _ _ Gt) as GtF.
  cbn [map] in GtF; rewrite csubst_up_shift, <- cshift_ctx_dsubst, <- dshift_ctx_dsubst in GtF.
  pose proof (glued_has_ty_dsubst dshift _ _ _ _ Gb) as GbF.
  rewrite dctx_dshift, ty_dsubst_dsubst1 in GbF.
  pose proof (R _ _ _ _ _ KF GtF GbF) as GF.
  rewrite ty_dsubst1_fill in GF; exact GF.
Qed.

(** [com_glue] is glued in the Glue type at [r'] when, besides the
    premises of [glued_icom_glue], the rule of [com] holds at the line
    of [T]'s filler where [∀z.α] holds. *)
Lemma glued_com_glue phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  glued_has_ty (a :: cshift_ctx phi) (dshift_ctx Gamma) f (equiv T B) ->
  glued_has_ty (cshift c :: cshift_ctx phi) (dshift_ctx Gamma) t (TGlue a T f B) ->
  glued_has_ty phi Gamma b (ty_dsubst1 r (TGlue a T f B)) ->
  glued_com_rule (cshift_ctx (call a :: phi)) (dshift_ctx Gamma) (ty_dsubst (dup dshift) T) ->
  glued_com_rule phi Gamma B ->
  glued_com_rule phi Gamma (ty_dshift (ty_dsubst1 r' B)) ->
  (forall v, has_ty (csubst1 r' a :: phi) Gamma v (ty_dsubst1 r' B) ->
     glued_has_ty (csubst1 r' a :: phi) Gamma v (ty_dsubst1 r' B) ->
     glued_com_rule (csubst1 r' a :: phi) Gamma
       (ty_dshift (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v))) ->
  glued_has_ty phi Gamma (com_glue a T f B r r' c t b) (ty_dsubst1 r' (TGlue a T f B)).
Proof.
  intros Hk Gf Gt Gb RT RB RB' RF.
  pose proof (kan_ok_com_glue _ _ _ _ _ _ _ _ _ _ _ Hk) as Hk'.
  pose proof (kan_ok_glue_line _ _ _ _ _ _ _ _ _ _ _ Hk) as HkT.
  apply (glued_icom_glue _ _ _ _ _ _ _ _ _ _ _ Hk' Gf); [| exact Gb | exact RB | exact RB' | exact RF].
  pose proof Hk as (HL & _); pose proof Hk' as (_ & Hu & _).
  assert (HGr : wf_ty phi Gamma
    (TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B)))
    by exact (wf_ty_dsubst1 _ _ _ r HL).
  assert (Ha : entails (cshift (call a) :: cshift (cor c (call a)) :: cshift_ctx phi) a)
    by (apply (entails_le _ _ _ (entails_all_shift _ (cshift_ctx phi))), cof_le_incl; inc).
  destruct (split_inv _ _ _ _ _ _ _ Hu) as (Hcd & Ht1 & Hu1 & Etu).
  apply glued_T_split; [exact Hcd | eapply wf_ty_incl; [exact HL | inc] | exact Ht1 | exact Hu1 |
    exact Etu | eapply glued_has_ty_cof_le; [exact Gt | cle] |].
  (* where [∀z.α] holds, [T]'s filler, in the Glue type by its face rule *)
  assert (Gt' : glued_has_ty (cshift c :: cshift_ctx (call a :: phi)) (dshift_ctx Gamma) t T).
  { apply (glued_T_conv _ _ _ _ _
      (glued_has_ty_cof_le _ (cshift c :: cshift_ctx (call a :: phi)) _ _ _ Gt ltac:(cle))).
    apply TE_glue_face; [eapply wf_ty_incl; [exact HL | inc] |].
    apply (entails_le _ _ _ (entails_all_shift _ (cshift_ctx phi))), cof_le_incl; inc. }
  assert (Gb' : glued_has_ty (call a :: phi) Gamma b (ty_dsubst1 r T)).
  { apply (glued_T_conv _ _ _ _ _ (glued_has_ty_cof_le _ (call a :: phi) _ _ _ Gb ltac:(cle))).
    apply TE_glue_face; [eapply wf_ty_incl; [exact HGr | inc] |].
    apply E_all_elim, E_hyp; now left. }
  pose proof (glued_fill _ _ _ _ _ _ _ _ HkT Gt' Gb' RT) as GF.
  apply (glued_T_conv _ _ _ T); [eapply glued_has_ty_cof_le; [exact GF | cle] |].
  apply TE_sym, TE_glue_face; [eapply wf_ty_incl; [exact HL | inc] | exact Ha].
Qed.
