(** The semantic rule of C4's code of a Glue type. Where its cofibration holds
    the code equals its part, whose judgment gives it; off it the code decodes to
    the Glue type of its parts' decodings, and reads back as the code of the
    systems of its part and of its equivalence at the cofibration's faces and of
    its base's readback (GluingCodeGlueGiven.v, at one closure). Part (n4d8d) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeSemCodesGlue.v, the same rule in the
    completeness model. C4-SNe has no Glue types, and C3 (CartesianCircle) has no
    universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianInterval Require Entailment.
From Loquat.CartesianUniverses Require Export GluingUniv GluingGlueRules GluingCodeGlueGiven.
From Loquat.CartesianUniverses Require Import Presupposition.
Import ListNotations.

(** The universe's clause at any level above it. *)
Lemma guniv_tm_lvl j k k' rho delta Gamma T u c : j < k -> j < k' ->
  guniv_tm (gels k) j rho delta Gamma T u c -> guniv_tm (gels k') j rho delta Gamma T u c.
Proof.
  intros Hk Hk' (B & R & K & N); split; [exact B | split; [exact R | split; [| exact N]]].
  intros A' d' H; apply gels_lt; [exact Hk' |]; exact (proj1 (gels_lt _ _ Hk _ _ _ _ _) (K _ _ H)).
Qed.

(** * The rule *)

Theorem gsem_T_cglue phi Gamma l c t f b :
  has_ty phi Gamma b (TU l) -> has_ty (c :: phi) Gamma t (TU l) ->
  has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
  gsem_tm phi Gamma b (TU l) -> gsem_tm (c :: phi) Gamma t (TU l) ->
  gsem_tm (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
  gsem_tm phi Gamma (cglue c t f b) (TU l).
Proof.
  intros Hb Ht Hf Gb Gt Gf; pose proof (T_cglue _ _ _ _ _ _ _ Hb Ht Hf) as Tc.
  apply (gsem_tm_intro _ _ _ _ (S l)); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & HD & Gr & _).
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Tc) as Ti; cbn [ty_dsubst ty_subst] in Ti.
  eexists; eexists; split; [apply glu_univ; [lia | apply gty_same_refl | apply gtm_same_refl] |].
  cbn [ty_dsubst ty_subst].
  pose proof (creg_eval (cglue c t f b) _ delta Gr) as Rc.
  destruct (decide [] (csubst delta c)) eqn:Hd.
  - (* On the cofibration, the code is its part. *)
    pose proof (genv_cof _ _ _ _ _ _ _ Hg Hd) as Hc.
    pose proof (E_sym _ _ _ _ _ (E_cglue_face _ _ _ _ _ _ _ (has_ty_cof_weaken _ c _ _ _ Hb) (has_ty_cof_weaken _ c _ _ _ Ht)
      (has_ty_cof_weaken _ c _ _ _ Hf) (Entailment.entails_head _ _))) as Eq.
    destruct (gsem_tm_inst _ _ _ _ (gsem_W_U _ _ _) Gt _ _ _ _ Hc) as (k & G).
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (W_U (c :: phi) Gamma l (wf_ctx_cof_weaken _ c _ (has_ty_wf_ctx _ _ _ _ Hb)))) Hc) as (k' & C).
    pose proof (genv_tm_eq _ _ _ _ _ _ Hc _ _ _ Eq) as Es; cbn [ty_dsubst ty_subst] in Es.
    pose proof (gl_conv _ _ _ _ _ _ _ _ _ _ Gr
      (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C (genv_tm_eq_cper _ _ _ _ _ _ _ _ _ Eq Hc) G)
      (tm_eq_ty_refl _ _ _ _ Es) Es) as G'.
    destruct (gl_univ _ _ _ _ _ _ _ _ Gr Rc G') as (Hj & Hu).
    exact (guniv_tm_lvl _ _ _ _ _ _ _ _ _ Hj (Nat.lt_succ_diag_r l) Hu).
  - (* Off it, the code is the Glue type's. *)
    pose proof (W_glue _ _ _ _ _ _ (W_El _ _ _ _ Hb) (W_El _ _ _ _ Ht) Hf) as WG.
    destruct (gglue_setup _ _ _ _ _ _ WG (gsem_W_El _ _ _ _ Hb Gb) (gsem_W_El _ _ _ _ Ht Gt) Gf) as (Tf & IF & k & Hl).
    destruct (Hl k (Nat.le_refl k)) as (Ib & It & Ie).
    pose proof (genv_ty_rel _ _ _ _ _ _ _ WG Hg) as HR; cbn [ty_dsubst ty_subst] in HR.
    refine (gcode_glue_given _ k _ _ _ _ _ _ _ _ _ _ Gr Ti (gglue_given_genv _ _ _ _ _ _ _ Tf It Ie IF _ _ _ _ Hg)
      (gsem_univ_read _ _ _ _ _ _ _ _ Hb Gb Hg) _ Hd (genv_tm_cper _ _ _ _ _ _ _ _ Tc Hg) (Ib _ _ _ _ Hg) HR).
    intros s Ho; pose proof (genv_cof c _ _ _ _ _ _ (genv_stage s _ _ _ _ _ _ Hg) Ho) as Hge.
    destruct (gsem_univ_read _ _ _ _ _ _ _ _ Ht Gt Hge) as (x & U & N).
    rewrite <- tm_later, tm_ren_id in N; exists x; split; [| exact N].
    refine (urb_eq _ _ _ _ (proj1 (creg_eval _ _ _ (cereg_shift _ _ Gr))) _ U).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_ren_id _) (seq_refl _)).
Qed.

(** * Examples *)

(** A code of a Glue type at the false cofibration is glued, its part and
    equivalence reached by no substitution. *)
Example gsem_T_cglue_bot t f : has_ty [ceq d0 d1] [] t (TU 0) ->
  has_ty [ceq d0 d1] [] f (equiv (TEl t) (TEl (cbool 0))) ->
  gsem_tm [] [] (cglue (ceq d0 d1) t f (cbool 0)) (TU 0).
Proof.
  intros Ht Tf.
  assert (No : forall Delta tau rho delta, ~ genv [ceq d0 d1] [] Delta tau rho delta).
  { intros Delta tau rho delta (Hs & _).
    pose proof (entails_nil_eq _ _ (Hs _ (or_introl eq_refl))) as E; discriminate E. }
  apply (gsem_T_cglue _ _ _ _ _ _ _ (T_cbool _ _ _ (C_nil _)) Ht Tf (gsem_T_cbool _ _ _ (C_nil _)));
    intros Delta tau rho delta Hg; destruct (No _ _ _ _ Hg).
Qed.
