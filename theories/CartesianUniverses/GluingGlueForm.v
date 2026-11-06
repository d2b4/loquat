(** The semantic formation rule of C4's Glue types (GluingSemantic.v). Under a
    glued substitution off the cofibration, the type's clause holds the parts of
    GluingGlueAt.v. On the cofibration the type is its [T]. Part (n4d6c) of C4's
    Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingGlue.v (CartesianCircle).
    Departures: levels stand where C3 has shapes, and the parts are relations
    over stages, by the decision of 2026-11-05 in docs/process/decisions.md on
    how gluing supplies a type's reading.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingGlueAt,
    CartesianUniverses.GluingReflect, CartesianUniverses.GluingTeq,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingGlueAt.
From Loquat.CartesianUniverses Require Import GluingReflect GluingTeq.
Import ListNotations.

(** * Formation *)

Theorem gsem_W_glue phi Gamma a T f B : wf_ty phi Gamma (TGlue a T f B) ->
  gsem_ty phi Gamma B -> gsem_ty (a :: phi) Gamma T -> gsem_tm (a :: phi) Gamma f (equiv T B) ->
  gsem_ty phi Gamma (TGlue a T f B).
Proof.
  intros HT IB IT If.
  destruct (gglue_setup _ _ _ _ _ _ HT IB IT If) as (Tf & WF & IF & l & Hl).
  destruct (Hl l (Nat.le_refl l)) as (Ib & It' & Ie').
  apply (gsem_ty_intro _ _ _ l); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & HD & Gr & _).
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ HT) as HX; cbn [ty_dsubst ty_subst] in HX |- *.
  destruct (decide [] (csubst delta a)) eqn:Hd.
  - (* On the cofibration, the type is its [T]. *)
    pose proof (It' _ _ _ _ (genv_cof _ _ _ _ _ _ _ Hg Hd)) as H.
    destruct (gty_at _ _ _ _ _ _ Gr H) as (P & E & D & Hp).
    exists P, E; split; [exact (glu_glue_on _ _ _ _ _ _ _ _ _ _ Hd D) |].
    refine (proj1 (glu_conv l (gels l) (fun k _ => gels_conv l k) _ _ _ _ _ D Gr) _ _ _ Hp _).
    exact (TE_sym _ _ _ _ (TE_glue_face _ _ _ _ _ _ HX (decide_sound _ _ Hd))).
  - (* Off it, its parts' total relations. *)
    pose proof (fun s => gty_stage l B rho delta Delta _ s Gr (Ib _ _ _ _ Hg)) as HB.
    pose proof (gglue_at_parts _ _ _ _ _ _ _ Tf WF It' Ie' IF _ _ _ _ Hg (fun s => proj2 (HB s))) as Hp.
    eexists; eexists; split.
    + exact (glu_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd (fun s => proj1 (HB s))
        (fun s H => proj1 (gglue_on_ty _ _ _ _ _ It' _ _ _ _ Hg s H))
        (fun s H => gglue_on_equiv _ _ _ _ _ _ Ie' _ _ _ _ Hg s H) (gty_same_refl _) (gtm_same_refl _)).
    + split; [| do 4 eexists; split; [exact (TE_refl _ _ _ HX) | exact Hp]].
      destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ HT) Hg) as (k & C).
      destruct (cteq_crbty _ _ _ _ _ _ _ Gr Gr C) as (N & Rn & _).
      destruct (gglue_parts_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Hd (fun s => proj1 (HB s))
        (fun s H => proj1 (gglue_on_ty _ _ _ _ _ It' _ _ _ _ Hg s H)) HX Rn Hp) as (S' & s & X & E & Ng).
      subst N; eexists; split; [exact Rn | split; [exact (nt_glue _ _ _ _ _ _ _ _ _ Ng) |]].
      exact (gty_rel_nbety _ _ _ _ _ _ Gr HD (genv_ty_rel _ _ _ _ _ _ _ HT Hg) Rn).
Qed.

(** * Examples *)

(** A Glue type at the false cofibration needs nothing of its equivalence's
    judgment, no substitution reaching it. *)
Example gsem_glue_bot f : has_ty [ceq d0 d1] [] f (equiv TBool TBool) ->
  gsem_ty [] [] (TGlue (ceq d0 d1) TBool f TBool).
Proof.
  intros Tf.
  pose proof (W_bool [] [] (C_nil [])) as WB.
  pose proof (W_bool [ceq d0 d1] [] (C_nil [ceq d0 d1])) as WT.
  apply (gsem_W_glue _ _ _ _ _ _ (W_glue _ _ _ _ _ _ WB WT Tf) (gsem_W_bool _ _) (gsem_W_bool _ _)).
  intros Delta tau rho delta (Hs & _).
  pose proof (entails_nil_eq _ _ (Hs _ (or_introl eq_refl))) as E; discriminate E.
Qed.
