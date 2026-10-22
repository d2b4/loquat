(** The typing of the right side of C4's Kan equation of Glue types:
    when the left side has the premises of a [com], the incoherent
    composition [icom_glue] and the aligned composition [com_glue] have
    the type of the left side.

    Source: Written here, following C3's ComGlueTyping.v
    (CartesianCircle), whose statements and proofs hold unchanged over
    C4's judgments, and through it C2's ComGlueTyping.v (CartesianGlue),
    itself written for the equation of Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.7 ([adjust_com], p. 443) and §2.11 (pp.
    448–449), which states it with the typing of its left side only. The
    tube of the incoherent composition is the left side's tube at [r']
    and its base where [r = r']; there the [unglue]s of the base at [r]
    and at [r'] are equal, by [TypingInversion.v]'s argument for a term
    under the line's cofibration. Where [∀z.α] holds, the line is [T]
    all along.

    System: CartesianUniverses. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses.WeakGlueTyping,
    CartesianUniverses.TypingInversion, CartesianUniverses.ComGlueLaws,
    CartesianInterval.Stability, CartesianInterval.NormalEquiv,
    CartesianInterval.Entailment, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability NormalEquiv Entailment.
From Loquat.CartesianUniverses Require Export WeakGlueTyping TypingInversion.
From Loquat.CartesianUniverses Require Import ComGlueLaws.
Import ListNotations.

(** * The incoherent composition *)

(** The premises of the steps of the incoherent composition: the
    [com] of the [unglue]s, the tube [g] and its [unglue], and the
    fiber of [g]. *)
Lemma icom_glue_parts phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  kan_ok phi Gamma B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b) /\
  has_ty (cor c (ceq r r') :: phi) Gamma (tsplit c (tm_dsubst1 r' t) (ceq r r') b)
    (TGlue (csubst1 r' a) (ty_dsubst1 r' T) (tm_dsubst1 r' f) (ty_dsubst1 r' B)) /\
  tm_eq (cor c (ceq r r') :: phi) Gamma
    (unglue (csubst1 r' a) (tm_dsubst1 r' f) (tsplit c (tm_dsubst1 r' t) (ceq r r') b))
    (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)) (ty_dsubst1 r' B) /\
  has_ty (cor c (ceq r r') :: csubst1 r' a :: phi) Gamma
    (glue_to_fiber (csubst1 r' a) (tm_dsubst1 r' f) (tsplit c (tm_dsubst1 r' t) (ceq r r') b))
    (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f))
       (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b))).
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
  set (b' := com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)).
  set (d := cor c (ceq r r')); set (g := tsplit c (tm_dsubst1 r' t) (ceq r r') b).
  (* the composition [b'] of the [unglue]s *)
  assert (HkB : kan_ok phi Gamma B r r' c (unglue a f t)
    (unglue (csubst1 r a) (tm_dsubst1 r f) b)).
  { split; [exact HB |]; split; [apply (T_unglue _ _ _ T); [eapply has_ty_incl; [exact Hf | inc] | exact Ht] |
      split; [exact (T_unglue _ _ _ _ _ _ _ Hfr Hb) |]].
    change (tm_dsubst1 r (unglue a f t)) with
      (unglue (csubst1 r a) (tm_dsubst1 r f) (tm_dsubst1 r t)).
    eapply E_unglue; [exact (has_ty_dsubst1 (c :: phi) _ _ _ r Ht) |
      apply E_hyp; now left | apply E_hyp; now left |
      apply Typing.E_refl; eapply has_ty_incl; [exact Hfr | inc] | exact Etb]. }
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HkB) as Hb'; fold b' in Hb'.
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
  assert (Hx : has_ty (d :: a' :: phi) Gamma (glue_to_fiber a' f' g)
    (hfiber T' B' (equiv_fun f') b')).
  { apply has_ty_glue_to_fiber; [eapply wf_ty_incl; [exact HG' | inc] | apply E_hyp; simpl; tauto |
      eapply has_ty_incl; [exact Hg | inc] | eapply has_ty_incl; [exact Hb' | inc] |
      eapply tm_eq_incl; [exact Eu | inc]]. }
  split; [exact HkB | split; [exact Hg | split; [exact Eu | exact Hx]]].
Qed.

(** The incoherent composition has the type of the composition. *)
Lemma has_ty_icom_glue phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  has_ty phi Gamma (icom_glue a T f B r r' c t b) (ty_dsubst1 r' (TGlue a T f B)).
Proof.
  intros Hk; destruct (icom_glue_parts _ _ _ _ _ _ _ _ _ _ _ Hk) as (HkB & Hg & Eu & Hx).
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HkB) as Hb'.
  pose proof (wf_ty_dsubst1 _ _ _ r' (proj1 Hk)) as HG'.
  destruct (wf_glue_inv _ _ _ _ _ _ HG') as (HB' & HT' & Hf').
  assert (HA : wf_ty (csubst1 r' a :: phi) Gamma
    (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f))
       (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)))).
  { apply hfiber_wf; [exact HT' | eapply wf_ty_incl; [exact HB' | inc] |
      exact (T_fst _ _ _ _ _ Hf') | eapply has_ty_incl; [exact Hb' | inc]]. }
  destruct (has_ty_contr_extend _ _ _ _ _ _ HA
    (has_ty_equiv_contr _ _ _ _ _ _ Hf' (has_ty_incl phi (_ :: phi) _ _ _ Hb' ltac:(inc))) Hx)
    as [Hh Eh].
  exact (has_ty_wglue _ _ _ _ _ _ _ _ _ _ HG' Hh Hb' Hg Eu Eh).
Qed.

(** * The aligned composition *)

(** Where [∀z.α] holds, [α] holds at the fresh dimension. *)
Lemma entails_all_shift a psi : entails (cshift (call a) :: psi) a.
Proof.
  pose proof (E_all_elim (cshift (call a) :: psi) (csubst (dup dshift) a) (dvar 0)
    (E_hyp _ _ (in_eq _ _))) as H.
  now rewrite csubst1_var0_up_shift in H.
Qed.

(** Where [∀z.α] holds, the line is [T] all along, and the composition's
    premises hold in [T]. *)
Lemma kan_ok_glue_line phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b -> kan_ok (call a :: phi) Gamma T r r' c t b.
Proof.
  intros Hk; pose proof Hk as (HL & Ht & Hb & Etb).
  destruct (wf_glue_inv _ _ _ _ _ _ HL) as (HB & HT & Hf).
  assert (HGr : wf_ty phi Gamma
    (TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B)))
    by exact (wf_ty_dsubst1 _ _ _ r HL).
  set (phi1 := call a :: phi).
  assert (Hra : forall psi, incl phi1 psi -> entails psi (csubst1 r a))
    by (intros psi Hi; apply E_all_elim, E_hyp, Hi; now left).
  split; [apply (proj1 (proj2 judg_cof_le) _ _ _ HT);
    apply cof_le_cons_r; [apply cof_le_tl | apply entails_all_shift] |].
  split; [apply (T_conv _ _ _ _ _ (has_ty_incl _ (cshift c :: cshift_ctx phi1) _ _ _ Ht ltac:(inc)));
    apply TE_glue_face; [eapply wf_ty_incl; [exact HL | inc] |];
    apply (entails_le _ _ _ (entails_all_shift _ (cshift_ctx phi))), cof_le_incl; inc |].
  split; [apply (T_conv _ _ _ _ _ (has_ty_incl _ phi1 _ _ _ Hb ltac:(inc)));
    apply TE_glue_face; [eapply wf_ty_incl; [exact HGr | inc] | apply Hra; inc] |].
  apply (E_conv _ _ _ _ _ _ (tm_eq_incl _ (c :: phi1) _ _ _ _ Etb ltac:(inc))).
  apply TE_glue_face; [eapply wf_ty_incl; [exact HGr | inc] | apply Hra; inc].
Qed.

(** The premises of the incoherent composition that [com_glue] is: the
    tube's second part is [T]'s filler where [∀z.α] holds, in the Glue
    type by its face rule. *)
Lemma kan_ok_com_glue phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  kan_ok phi Gamma (TGlue a T f B) r r' (cor c (call a))
    (tsplit (cshift c) t (cshift (call a)) (fill T r c t b)) b.
Proof.
  intros Hk; pose proof (kan_ok_glue_line _ _ _ _ _ _ _ _ _ _ _ Hk) as HkT.
  pose proof Hk as (HL & Ht & Hb & Etb).
  assert (HGr : wf_ty phi Gamma
    (TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B)))
    by exact (wf_ty_dsubst1 _ _ _ r HL).
  assert (Hra : forall psi, incl (call a :: phi) psi -> entails psi (csubst1 r a))
    by (intros psi Hi; apply E_all_elim, E_hyp, Hi; now left).
  set (u := tsplit (cshift c) t (cshift (call a)) (fill T r c t b)).
  assert (Hu : has_ty (cshift (cor c (call a)) :: cshift_ctx phi) (dshift_ctx Gamma) u
    (TGlue a T f B)).
  { apply T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HL | inc] |
      eapply has_ty_incl; [exact Ht | inc] | |].
    - apply (T_conv _ _ _ T);
        [eapply has_ty_incl; [exact (has_ty_fill _ _ _ _ _ _ _ _ HkT) | inc] |].
      apply TE_sym, TE_glue_face; [eapply wf_ty_incl; [exact HL | inc] |].
      apply (entails_le _ _ _ (entails_all_shift _ (cshift_ctx phi))), cof_le_incl; inc.
    - apply E_sym, (E_conv _ _ _ _ T);
        [eapply tm_eq_incl; [exact (fill_tube _ _ _ _ _ _ _ _ HkT) | inc] |].
      apply TE_sym, TE_glue_face; [eapply wf_ty_incl; [exact HL | inc] |].
      apply (entails_le _ _ _ (entails_all_shift _ (cshift_ctx phi))), cof_le_incl; inc. }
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

(** The right side of the Kan equation of Glue types has the type of
    its left side. *)
Theorem has_ty_com_glue phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  has_ty phi Gamma (com_glue a T f B r r' c t b) (ty_dsubst1 r' (TGlue a T f B)).
Proof.
  intros Hk; apply has_ty_icom_glue; exact (kan_ok_com_glue _ _ _ _ _ _ _ _ _ _ _ Hk).
Qed.
