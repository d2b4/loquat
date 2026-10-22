(** The typing of the right side of C2's Kan equation of Glue types:
    when the left side has the premises of a [com], the incoherent
    composition [icom_glue] and the aligned composition [com_glue] have
    the type of the left side.

    Source: Written here, for the equation of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 ([adjust_com], p. 443)
    and §2.11 (pp. 448–449), which states it with the typing of its
    left side only. The tube of the incoherent composition is the
    left side's tube at [r'] and its base where [r = r']; there the
    [unglue]s of the base at [r] and at [r'] are equal, by
    [TypingInversion.v]'s argument for a term under the line's
    cofibration. Where [∀z.α] holds, the line is [T] all along.

    System: CartesianGlue. Layer: syntactic metatheory.
    Dependencies: CartesianGlue.WeakGlueTyping,
    CartesianGlue.TypingInversion, CartesianGlue.ComGlueLaws,
    CartesianInterval.Stability, CartesianInterval.NormalEquiv,
    CartesianInterval.Entailment, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability NormalEquiv Entailment.
From Loquat.CartesianGlue Require Export WeakGlueTyping TypingInversion.
From Loquat.CartesianGlue Require Import ComGlueLaws.
Import ListNotations.

(** * The incoherent composition *)

(** [TypingInversion.v]'s [tm_eq_dim] for a term of a line typed under
    a cofibration [α] of the line: under [α⟨r/z⟩] and [r = r'], its
    instances at [r] and [r'] are equal. Under [x = r] at a fresh [x],
    [α⟨r/z⟩] weakened is [α] at [x]. *)
Lemma tm_eq_dim_cof phi Gamma r r' a t A :
  entails phi (ceq r r') ->
  has_ty (a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  tm_eq (csubst1 r a :: phi) Gamma (tm_dsubst1 r t) (tm_dsubst1 r' t) (ty_dsubst1 r A).
Proof.
  intros Hr Ht; set (phi0 := csubst1 r a :: phi).
  assert (Hr0 : entails phi0 (ceq r r')) by (eapply entails_le; [exact Hr | apply cof_le_tl]).
  set (psi := ceq (dvar 0) (dshift_dim r) :: cshift_ctx phi0).
  assert (Ha : entails psi a).
  { rewrite <- (csubst1_var0_up_shift a).
    apply (E_transport _ _ (dshift_dim r)); [apply dim_conv_sym, E_hyp; now left |].
    apply E_hyp; right; left; unfold cshift; now rewrite csubst_csubst1. }
  assert (Ht' : has_ty psi (dshift_ctx Gamma) t A).
  { apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht).
    intros x [<- | Hx]; [exact Ha | apply E_hyp; right; right; exact Hx]. }
  pose proof (tm_eq_dsubst_conv _ _ _ _ _ Ht' (fresh_unifier _ _ _ (fresh_r phi0 r))) as E1.
  pose proof (tm_eq_dsubst_conv _ _ _ _ _ Ht' (fresh_unifier _ _ _ (fresh_r' _ _ _ Hr0))) as E2.
  rewrite tm_dsubst_fresh in E1, E2.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _
    (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ E1) E2) (dscons r dvar)) as E.
  rewrite dshift_ctx_dsubst1, !tm_dsubst_dscons_dshift, !tm_dsubst_id in E.
  exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ E _ (psi_at_r _ _)).
Qed.

(** The incoherent composition has the type of the composition. *)
Lemma has_ty_icom_glue phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  has_ty phi Gamma (icom_glue a T f B r r' c t b) (ty_dsubst1 r' (TGlue a T f B)).
Proof.
  intros Hk; pose proof Hk as (HL & Ht & Hb & Etb).
  destruct (wf_glue_inv _ _ _ _ _ _ HL) as (HB & HT & Hf).
  assert (HGr : wf_ty phi Gamma
    (TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B)))
    by exact (wf_ty_dsubst1 _ _ _ r HL).
  set (a' := csubst1 r' a); set (f' := tm_dsubst1 r' f); set (B' := ty_dsubst1 r' B);
    set (T' := ty_dsubst1 r' T).
  assert (HG' : wf_ty phi Gamma (TGlue a' T' f' B')) by exact (wf_ty_dsubst1 _ _ _ r' HL).
  destruct (wf_glue_inv _ _ _ _ _ _ HGr) as (HBr & HTr & Hfr).
  destruct (wf_glue_inv _ _ _ _ _ _ HG') as (HB' & HT' & Hf').
  unfold icom_glue; cbv zeta; fold a' f' B' T'.
  set (b' := com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)).
  set (d := cor c (ceq r r')); set (g := tsplit c (tm_dsubst1 r' t) (ceq r r') b).
  (* the composition [b'] of the [unglue]s *)
  assert (Hb' : has_ty phi Gamma b' B').
  { apply T_com; [exact HB | apply (T_unglue _ _ _ T); [eapply has_ty_incl; [exact Hf | inc] | exact Ht] |
      exact (T_unglue _ _ _ _ _ _ _ Hfr Hb) |].
    change (tm_dsubst1 r (unglue a f t)) with
      (unglue (csubst1 r a) (tm_dsubst1 r f) (tm_dsubst1 r t)).
    eapply E_unglue; [exact (has_ty_dsubst1 (c :: phi) _ _ _ r Ht) |
      apply E_hyp; now left | apply E_hyp; now left |
      apply Typing.E_refl; eapply has_ty_incl; [exact Hfr | inc] | exact Etb]. }
  (* the tube [g] of the incoherent composition *)
  assert (Hrr : forall psi, incl phi psi -> entails psi (ceq r r') ->
    ty_eq psi Gamma (ty_dsubst1 r (TGlue a T f B)) (ty_dsubst1 r' (TGlue a T f B))).
  { intros psi Hi Hr; apply (ty_eq_dim _ _ _ _ Hr).
    eapply wf_ty_incl; [exact HL | now apply incl_map]. }
  assert (Hg : has_ty (d :: phi) Gamma g (TGlue a' T' f' B')).
  { apply T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HG' | inc] |
      eapply has_ty_incl; [exact (has_ty_dsubst1 (c :: phi) _ _ _ r' Ht) | inc] |
      apply (T_conv _ _ _ _ _ (has_ty_incl phi (ceq r r' :: d :: phi) _ _ _ Hb ltac:(inc)));
      apply Hrr; [inc | apply E_hyp; now left] |].
    set (psi := ceq r r' :: c :: d :: phi).
    assert (Hr : entails psi (ceq r r')) by (apply E_hyp; now left).
    apply (E_conv _ _ _ _ (ty_dsubst1 r (TGlue a T f B))); [| apply Hrr; [inc | exact Hr]].
    apply (E_trans _ _ _ (tm_dsubst1 r t)); [apply E_sym, (tm_eq_dim _ _ _ _ Hr) |
      eapply tm_eq_incl; [exact Etb | inc]].
    eapply has_ty_incl; [exact Ht | inc]. }
  assert (Eu : tm_eq (d :: phi) Gamma (unglue a' f' g) b' B').
  { apply (tm_eq_or _ _ c (ceq r r')); [apply E_hyp; now left | eapply wf_ty_incl; [exact HB' | inc] |
      apply (T_unglue _ _ _ T'); [eapply has_ty_incl; [exact Hf' | inc] | exact Hg] |
      eapply has_ty_incl; [exact Hb' | inc] | |].
    - apply (E_trans _ _ _ (unglue a' f' (tm_dsubst1 r' t))).
      + eapply E_unglue; [eapply has_ty_incl; [exact Hg | inc] | apply E_hyp; now left |
          apply E_hyp; now left | apply Typing.E_refl; eapply has_ty_incl; [exact Hf' | inc] |].
        apply E_split_l; [eapply has_ty_incl; [exact Hg | inc] | apply E_hyp; now left].
      + change (unglue a' f' (tm_dsubst1 r' t)) with (tm_dsubst1 r' (unglue a f t)).
        apply E_sym, (E_com_tube _ _ _ _ _ _ _ _
          (has_ty_incl phi (c :: d :: phi) _ _ _ Hb' ltac:(inc))); apply E_hyp; now left.
    - set (psi := ceq r r' :: d :: phi).
      assert (Hr : entails psi (ceq r r')) by (apply E_hyp; now left).
      apply (E_trans _ _ _ (unglue a' f' b)).
      + eapply E_unglue; [eapply has_ty_incl; [exact Hg | inc] | apply E_hyp; now left |
          apply E_hyp; now left | apply Typing.E_refl; eapply has_ty_incl; [exact Hf' | inc] |].
        apply E_split_r; [eapply has_ty_incl; [exact Hg | inc] | exact Hr].
      + apply (E_trans _ _ _ (unglue (csubst1 r a) (tm_dsubst1 r f) b)).
        * apply E_sym, (E_conv _ _ _ _ (ty_dsubst1 r B));
            [| apply (ty_eq_dim _ _ _ _ Hr); eapply wf_ty_incl; [exact HB | inc]].
          eapply E_unglue; [exact (has_ty_incl phi psi _ _ _ Hb ltac:(inc)) | | |
            | apply Typing.E_refl; exact (has_ty_incl phi psi _ _ _ Hb ltac:(inc))].
          -- apply (E_transport _ _ r); [apply E_hyp; right; now left | apply E_hyp; now left].
          -- apply (E_transport _ _ r'); [apply dim_conv_sym, E_hyp; right; now left |
               apply E_hyp; now left].
          -- pose proof (tm_eq_dim_cof _ _ _ _ _ _ _ Hr
               (has_ty_incl _ (a :: cshift_ctx psi) _ _ _ Hf ltac:(inc))) as E.
             unfold ty_dsubst1 at 1 in E; rewrite ty_dsubst_equiv in E; exact E.
        * apply E_sym, E_com_refl; [eapply has_ty_incl; [exact Hb' | inc] | exact Hr]. }
  assert (HA : wf_ty (a' :: phi) Gamma (hfiber T' B' (equiv_fun f') b')).
  { apply hfiber_wf; [exact HT' | eapply wf_ty_incl; [exact HB' | inc] |
      exact (T_fst _ _ _ _ _ Hf') | eapply has_ty_incl; [exact Hb' | inc]]. }
  assert (Hx : has_ty (d :: a' :: phi) Gamma (glue_to_fiber a' f' g)
    (hfiber T' B' (equiv_fun f') b')).
  { apply has_ty_glue_to_fiber; [eapply wf_ty_incl; [exact HG' | inc] | apply E_hyp; simpl; tauto |
      eapply has_ty_incl; [exact Hg | inc] | eapply has_ty_incl; [exact Hb' | inc] |
      eapply tm_eq_incl; [exact Eu | inc]]. }
  destruct (has_ty_contr_extend _ _ _ _ _ _ HA
    (has_ty_equiv_contr _ _ _ _ _ _ Hf' (has_ty_incl phi (a' :: phi) _ _ _ Hb' ltac:(inc))) Hx) as [Hh Eh].
  exact (has_ty_wglue _ _ _ _ _ _ _ _ _ _ HG' Hh Hb' Hg Eu Eh).
Qed.

(** * The aligned composition *)

(** The right side of the Kan equation of Glue types has the type of
    its left side. Where [∀z.α] holds, the line is [T] all along, the
    tube's second part is [T]'s filler, and both parts are in the Glue
    type by its face rule. *)
Theorem has_ty_com_glue phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  has_ty phi Gamma (com_glue a T f B r r' c t b) (ty_dsubst1 r' (TGlue a T f B)).
Proof.
  intros Hk; unfold com_glue; apply has_ty_icom_glue.
  pose proof Hk as (HL & Ht & Hb & Etb).
  destruct (wf_glue_inv _ _ _ _ _ _ HL) as (HB & HT & Hf).
  assert (HGr : wf_ty phi Gamma
    (TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B)))
    by exact (wf_ty_dsubst1 _ _ _ r HL).
  assert (Hall : forall psi, entails (cshift (call a) :: psi) a).
  { intros psi; pose proof (E_all_elim (cshift (call a) :: psi) (csubst (dup dshift) a) (dvar 0)
      (E_hyp _ _ (in_eq _ _))) as H.
    now rewrite csubst1_var0_up_shift in H. }
  set (phi1 := call a :: phi).
  assert (Hra : forall psi, incl phi1 psi -> entails psi (csubst1 r a))
    by (intros psi Hi; apply E_all_elim, E_hyp, Hi; now left).
  assert (HkT : kan_ok phi1 Gamma T r r' c t b).
  { split; [apply (proj1 (proj2 judg_cof_le) _ _ _ HT);
      apply cof_le_cons_r; [apply cof_le_tl | apply Hall] |].
    split; [apply (T_conv _ _ _ _ _ (has_ty_incl _ (cshift c :: cshift_ctx phi1) _ _ _ Ht ltac:(inc)));
      apply TE_glue_face; [eapply wf_ty_incl; [exact HL | inc] |];
      apply (entails_le _ _ _ (Hall (cshift_ctx phi))), cof_le_incl; inc |].
    split; [apply (T_conv _ _ _ _ _ (has_ty_incl _ phi1 _ _ _ Hb ltac:(inc)));
      apply TE_glue_face; [eapply wf_ty_incl; [exact HGr | inc] | apply Hra; inc] |].
    apply (E_conv _ _ _ _ _ _ (tm_eq_incl _ (c :: phi1) _ _ _ _ Etb ltac:(inc))).
    apply TE_glue_face; [eapply wf_ty_incl; [exact HGr | inc] | apply Hra; inc]. }
  set (u := tsplit (cshift c) t (cshift (call a)) (fill T r c t b)).
  assert (Hu : has_ty (cshift (cor c (call a)) :: cshift_ctx phi) (dshift_ctx Gamma) u
    (TGlue a T f B)).
  { apply T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HL | inc] |
      eapply has_ty_incl; [exact Ht | inc] | |].
    - apply (T_conv _ _ _ T);
        [eapply has_ty_incl; [exact (has_ty_fill _ _ _ _ _ _ _ _ HkT) | inc] |].
      apply TE_sym, TE_glue_face; [eapply wf_ty_incl; [exact HL | inc] |].
      apply (entails_le _ _ _ (Hall (cshift_ctx phi))), cof_le_incl; inc.
    - apply E_sym, (E_conv _ _ _ _ T);
        [eapply tm_eq_incl; [exact (fill_tube _ _ _ _ _ _ _ _ HkT) | inc] |].
      apply TE_sym, TE_glue_face; [eapply wf_ty_incl; [exact HL | inc] |].
      apply (entails_le _ _ _ (Hall (cshift_ctx phi))), cof_le_incl; inc. }
  split; [exact HL |]; split; [exact Hu |]; split; [exact Hb |].
  pose proof (has_ty_dsubst1 (cor c (call a) :: phi) _ _ _ r Hu) as Hur.
  unfold u in Hur |- *; rewrite tm_dsubst1_split in Hur |- *.
  apply (tm_eq_or _ _ c (call a)); [apply E_hyp; now left | eapply wf_ty_incl; [exact HGr | inc] |
    exact Hur | eapply has_ty_incl; [exact Hb | inc] | |].
  - apply (E_trans _ _ _ (tm_dsubst1 r t)); [| eapply tm_eq_incl; [exact Etb | inc]].
    apply E_split_l; [eapply has_ty_incl; [exact Hur | inc] | apply E_hyp; now left].
  - apply (E_trans _ _ _ (tm_dsubst1 r (fill T r c t b))).
    + apply E_split_r; [eapply has_ty_incl; [exact Hur | inc] | apply E_hyp; now left].
    + apply (E_conv _ _ _ _ (ty_dsubst1 r T));
        [eapply tm_eq_incl; [exact (fill_base _ _ _ _ _ _ _ _ HkT) | inc] |].
      apply TE_sym, TE_glue_face; [eapply wf_ty_incl; [exact HGr | inc] | apply Hra; inc].
Qed.
