(** The semantic rules of [glue] and [unglue] in C4's gluing family
    (GluingSemantic.v). Unlike the eliminators of Π, Σ and paths, whose terms
    name no part of their type, [unglue] names its cofibration and its
    equivalence, and no inversion of type equality relates these to the parts a
    clause names. So both rules take the parts' judgments, and state the clause
    at the instance's own parts ([gglue_at_parts]). Where the cofibration holds,
    a [glue] is its part in [T] and an [unglue] the equivalence's function
    ([gl_unglue]); elsewhere a [glue] is related to its base through
    [E_unglue_beta] in the model. Part (n4d6d) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingGlue.v (CartesianCircle).
    Departures: the rules take the parts' judgments, by the decision of
    2026-11-06 in docs/process/decisions.md on [unglue]; and a computation moves
    by the model ([gl_model]), where C3's reads the term's value at one fuel.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingGlueForm,
    CartesianUniverses.GluingReflectPath, CartesianUniverses.GluingUnglue,
    CartesianUniverses.NbeGlueEval, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingGlueForm GluingUnglue.
From Loquat.CartesianUniverses Require Import GluingReflectPath NbeGlueEval.
Import ListNotations.

(** * [unglue] *)

Theorem gsem_T_unglue phi Gamma a T f B g : wf_ty phi Gamma (TGlue a T f B) ->
  has_ty phi Gamma g (TGlue a T f B) ->
  gsem_ty phi Gamma B -> gsem_ty (a :: phi) Gamma T -> gsem_tm (a :: phi) Gamma f (equiv T B) ->
  gsem_tm phi Gamma g (TGlue a T f B) -> gsem_tm phi Gamma (unglue a f g) B.
Proof.
  intros HT Tg IB IT If Ig Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (gglue_setup _ _ _ _ _ _ HT IB IT If) as (Tf & WF & IF & l0 & Hl).
  destruct (gsem_W_glue _ _ _ _ _ _ HT IB IT If) as (lg & IG).
  destruct (Ig _ _ _ _ Hg) as (k & X & Hu).
  pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr (IG _ _ _ _ Hg) Hu) as Hi.
  destruct (Hl (max k l0) (Nat.le_max_r _ _)) as (Ib & It & Ie).
  pose proof (gl_cumu _ _ _ _ _ _ _ _ _ (Nat.le_max_l k l0) Hi) as Hi'.
  pose proof (fun s => gty_stage (max k l0) B rho delta Delta _ s Gr (Ib _ _ _ _ Hg)) as HB.
  pose proof (gglue_at_parts _ _ _ _ _ _ _ Tf WF It Ie IF _ _ _ _ Hg (fun s => proj2 (HB s))) as Pa.
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ HT) as HX; cbn [ty_dsubst ty_subst] in HX, Hi', Pa |- *.
  pose proof (gl_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr (fun s => proj1 (HB s))
    (fun s H => proj1 (gglue_on_ty _ _ _ _ _ It _ _ _ _ Hg s H))
    (fun s H => gglue_on_equiv _ _ _ _ _ _ Ie _ _ _ _ Hg s H)
    (fun s H => gglue_on_cper _ _ _ _ _ _ Tf _ _ _ _ Hg s H)
    (genv_tm_cper _ _ _ _ _ _ _ _ Tg Hg) (TE_refl _ _ _ HX) Pa Hi'
    (genv_tm_tie _ _ _ _ _ _ _ _ Tg Hg)) as G.
  (* [unglue]'s evaluation reads as the computation the model names. *)
  destruct (wf_glue_inv _ _ _ _ _ _ HT) as (WB & _).
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WB) Hg) as (k' & C).
  pose proof (cper_l_ccof _ _ _ _ _ _ Gr (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gr) (creg_eval _ _ _ Gr))
    (ccof_eval_unglue _ _ _ _ _ Gr) (genv_tm_cper _ _ _ _ _ _ _ _ (T_unglue _ _ _ _ _ _ _ HT Tf Tg) Hg)) as Pc.
  eexists; eexists; cbn [tm_dsubst tm_subst]; exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C Pc G).
Qed.

(** * [glue] *)

Theorem gsem_T_glue phi Gamma a T f B t u : wf_ty phi Gamma (TGlue a T f B) ->
  has_ty phi Gamma u B -> has_ty (a :: phi) Gamma t T ->
  tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
  gsem_ty phi Gamma B -> gsem_ty (a :: phi) Gamma T -> gsem_tm (a :: phi) Gamma f (equiv T B) ->
  gsem_tm (a :: phi) Gamma t T -> gsem_tm phi Gamma u B ->
  gsem_tm phi Gamma (glue a t u) (TGlue a T f B).
Proof.
  intros HT Tu Tt Htu IB IT If Gt Gu.
  destruct (gglue_setup _ _ _ _ _ _ HT IB IT If) as (Tf & WF & IF & l & Hl).
  destruct (Hl l (Nat.le_refl l)) as (Ib & It & Ie).
  destruct (gsem_W_glue _ _ _ _ _ _ HT IB IT If) as (lg & IG).
  destruct (wf_glue_inv _ _ _ _ _ _ HT) as (WB & WT & _).
  pose proof (T_glue _ _ _ _ _ _ _ _ HT Tu Tt Htu) as Tg.
  pose proof (E_unglue_beta _ _ _ _ _ _ _ _ HT Tu Tt Htu) as Eb.
  apply (gsem_tm_intro _ _ _ _ l); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & HD & Gr & _).
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Tg) as Tg'.
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ HT) as HX.
  pose proof (creg_eval (glue a t u) _ delta Gr) as Rg.
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Tg', HX |- *.
  destruct (decide [] (csubst delta a)) eqn:Hd.
  - (* Where the cofibration holds, the [glue] is its part in [T]. *)
    pose proof (genv_cof _ _ _ _ _ _ _ Hg Hd) as Hg1.
    destruct (gty_at _ _ _ _ _ _ Gr (It _ _ _ _ Hg1)) as (P & E & D & _).
    exists P, E; split; [exact (glu_glue_on _ _ _ _ _ _ _ _ _ _ Hd D) |].
    destruct (Gt _ _ _ _ Hg1) as (k & Y & Hy).
    pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr (It _ _ _ _ Hg1) Hy) as Hi.
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WT) Hg1) as (k' & C).
    pose proof (cper_r_ccof _ _ _ _ _ _ Gr Rg (ccof_sym _ _ (ccof_glue_on _ _ _ _ _ Gr Hd))
      (genv_tm_cper _ _ _ _ _ _ _ _ Tt Hg1)) as Pc.
    pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C Pc Hi) as G.
    pose proof (TE_glue_face _ _ _ _ _ _ HX (decide_sound _ _ Hd)) as EX.
    pose proof (E_conv _ _ _ _ _ _ (E_glue_face _ _ _ _ _ _ _ _ Tg' (decide_sound _ _ Hd)) EX) as Ee.
    exact (gl_self _ _ _ _ _ _ _ _ _ _ _ Gr Rg D
      (gl_conv _ _ _ _ _ _ _ _ _ _ Gr G (TE_sym _ _ _ _ EX) (E_sym _ _ _ _ _ Ee))).
  - (* Elsewhere, its [unglue] is its base, in the terms and in the model. *)
    pose proof (fun s => gty_stage l B rho delta Delta _ s Gr (Ib _ _ _ _ Hg)) as HB.
    pose proof (gglue_at_parts _ _ _ _ _ _ _ Tf WF It Ie IF _ _ _ _ Hg (fun s => proj2 (HB s))) as Pa.
    eexists; eexists; split.
    + exact (glu_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd (fun s => proj1 (HB s))
        (fun s H => proj1 (gglue_on_ty _ _ _ _ _ It _ _ _ _ Hg s H))
        (fun s H => gglue_on_equiv _ _ _ _ _ _ Ie _ _ _ _ Hg s H) (gty_same_refl _) (gtm_same_refl _)).
    + destruct (gty_at _ _ _ _ _ _ Gr (IG _ _ _ _ Hg)) as (P0 & E0 & D0 & Hp0).
      split; [exact (conj Rg (conj Tg' (glu_tyof _ _ _ _ _ _ _ D0 Gr _ _ Hp0))) |].
      do 4 eexists; split; [exact (TE_refl _ _ _ HX) | split; [exact Pa |]].
      destruct (Gu _ _ _ _ Hg) as (k & Y & Hy).
      pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr (Ib _ _ _ _ Hg) Hy) as Hi.
      destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WB) Hg) as (k' & C).
      pose proof (genv_tm_eq _ _ _ _ _ _ Hg _ _ _ Eb) as Eb'; cbn [tm_dsubst tm_subst] in Eb'.
      pose proof (cper_r_ccof _ _ _ _ _ _ Gr (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gr) Rg)
        (ccof_eval_unglue _ _ _ _ _ Gr) (cper_sym _ _ _ _ _ Gr (genv_tm_eq_cper _ _ _ _ _ _ _ _ _ Eb Hg))) as Pc.
      pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C Pc Hi) as G.
      pose proof (gl_conv _ _ _ _ _ _ _ _ _ _ Gr G (TE_refl _ _ _ (genv_wf_ty _ _ _ _ _ _ Hg _ WB)) (E_sym _ _ _ _ _ Eb')) as G2.
      pose proof (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) Gr (ceenv_shift_dvar _ Gr) (dcomp_id_l _) (proj1 (HB dvar))) as DB.
      exact (gl_self _ _ _ _ _ _ _ _ _ _ _ Gr (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gr) Rg) DB G2).
Qed.

(** * Examples *)

(** A [glue] at the false cofibration needs nothing of its part in [T], no
    substitution reaching it. *)
Example gsem_glue_term_bot f t : has_ty [ceq d0 d1] [] f (equiv TBool TBool) ->
  has_ty [ceq d0 d1] [] t TBool -> tm_eq [ceq d0 d1] [] (app (equiv_fun f) t) ttrue TBool ->
  gsem_tm [] [] (glue (ceq d0 d1) t ttrue) (TGlue (ceq d0 d1) TBool f TBool).
Proof.
  intros Tf Tt Ee.
  assert (Vac : forall A (Q : Prop), (forall Delta tau rho delta, genv [ceq d0 d1] A Delta tau rho delta -> Q)).
  { intros A Q Delta tau rho delta (Hs & _).
    pose proof (entails_nil_eq _ _ (Hs _ (or_introl eq_refl))) as E; discriminate E. }
  pose proof (W_bool [] [] (C_nil [])) as WB.
  pose proof (W_bool [ceq d0 d1] [] (C_nil [ceq d0 d1])) as WT.
  refine (gsem_T_glue _ _ _ _ _ _ _ _ (W_glue _ _ _ _ _ _ WB WT Tf) (T_true _ _ (C_nil _)) Tt Ee
    (gsem_W_bool _ _) (gsem_W_bool _ _) _ _ (gsem_T_true _ _));
    intros Delta tau rho delta Hg; exact (Vac _ _ _ _ _ _ Hg).
Qed.
