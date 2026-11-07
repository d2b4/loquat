(** A Glue clause of C4's gluing family (Gluing.v) at later stages: the
    parts that one stage's clause names, restaged, are parts of the clause
    at any derivation of a later stage, as GluingPartsStage.v's [gfam_dsubst]
    is at Π and Σ; and they hold the base and the equivalence at every stage.
    Part (n4c4c) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, for the clauses of GluingClauses.v.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Entailment FacesCanon Semantics StageDecisions.
From Loquat.CartesianUniverses Require Export GluingLevels.
From Loquat.CartesianUniverses Require Import NbeShiftLaws.
Import ListNotations.

(** * Later stages *)

Lemma entails1_csubst tau x y : entails [x] y -> entails [csubst tau x] (csubst tau y).
Proof.
  intros E; apply entails_complete; intros s Hs; apply sat_csubst.
  apply (entails_sound _ _ E); intros c [<- | []]; apply sat_csubst, Hs; left; reflexivity.
Qed.

(** A cofibration entailing and entailed by the closure's holds at each
    stage where the closure's does. *)
Lemma entails_at_stage a a' delta s : entails [a'] (csubst delta a) -> entails [csubst delta a] a' ->
  decide [] (csubst (dcomp s delta) a) = true -> entails [] (csubst s a').
Proof.
  intros H1 H2 Hs.
  pose proof (entails1_csubst s _ _ H1) as E1; pose proof (entails1_csubst s _ _ H2) as E2.
  rewrite csubst_comp in E1, E2.
  apply decide_sound; rewrite (decide_agree _ _ E1 E2); exact Hs.
Qed.

Lemma decide_later a delta s : decide [] (csubst delta a) = true -> decide [] (csubst (dcomp s delta) a) = true.
Proof.
  intros H; pose proof (decide_dsubst s _ H) as H'; unfold dcomp; rewrite <- csubst_comp; exact H'.
Qed.

(** * A Glue clause's parts at later stages *)

Section Parts.
  Variables (l : nat) (a : cof) (T : ty) (f : tm) (B : ty) (rho : cenv) (delta : stage)
    (PB : stage -> gtype) (EB : stage -> gterm) (PT : stage -> gtype) (ET : stage -> gterm)
    (PF : stage -> gtype) (EF : stage -> gterm).
  Hypothesis Gr : cereg rho.
  Hypothesis HB : forall s, glu l B (cenv_shift s rho) (dcomp s delta) (PB s) (EB s).
  Hypothesis HT : forall s, decide [] (csubst (dcomp s delta) a) = true ->
    glu l T (cenv_shift s rho) (dcomp s delta) (PT s) (ET s).
  Hypothesis HF : forall s, decide [] (csubst (dcomp s delta) a) = true ->
    glu l (equiv T B) (cenv_shift s rho) (dcomp s delta) (PF s) (EF s).

  Let Er tau s : ceenv (cenv_shift (dcomp s tau) rho) (cenv_shift s (cenv_shift tau rho)) :=
    ceenv_sym _ _ (ceenv_shift_comp s tau rho Gr).
  Let Sd (tau s : stage) : seq (dcomp (dcomp s tau) delta) (dcomp s (dcomp tau delta)) :=
    dcomp_assoc s tau delta.
  Let Rs tau s : cereg (cenv_shift (dcomp s tau) rho) := cereg_shift _ _ Gr.
  Let Rs' tau s : cereg (cenv_shift s (cenv_shift tau rho)) := cereg_shift _ _ (cereg_shift _ _ Gr).

  (** The base at every stage. *)
  Lemma gglue_parts_gty Gamma a' T' f' B' :
    gglue_parts a T f B rho delta PB PT EF Gamma a' T' f' B' -> gty l B rho delta Gamma B'.
  Proof. intros (_ & _ & H & _) s; exists (PB s), (EB s); split; [exact (HB s) | exact (H s)]. Qed.

  (** The part at every stage where the cofibration holds. *)
  Lemma gglue_parts_part Gamma a' T' f' B' tau :
    gglue_parts a T f B rho delta PB PT EF Gamma a' T' f' B' ->
    decide [] (csubst (dcomp tau delta) a) = true ->
    gty l T (cenv_shift tau rho) (dcomp tau delta) (dctx tau Gamma) (ty_dsubst tau T').
  Proof.
    intros (_ & _ & _ & H) Hon s.
    assert (Hs : decide [] (csubst (dcomp (dcomp s tau) delta) a) = true)
      by exact (decide_comp_on _ _ _ _ (decide_later _ _ s Hon)).
    destruct (H _ Hs) as (Ht & _).
    exists (PT (dcomp s tau)), (ET (dcomp s tau)).
    split; [exact (glu_ext _ _ _ _ _ _ _ _ (Rs tau s) (Rs' tau s) (Er tau s) (Sd tau s) (HT _ Hs)) |].
    rewrite dctx_comp, ty_dsubst_comp; exact Ht.
  Qed.

  (** The equivalence at every stage where the cofibration holds. *)
  Lemma gglue_parts_equiv Gamma a' T' f' B' tau :
    gglue_parts a T f B rho delta PB PT EF Gamma a' T' f' B' ->
    decide [] (csubst (dcomp tau delta) a) = true ->
    gl l (equiv T B) (cenv_shift tau rho) (dcomp tau delta) (dctx tau Gamma)
      (ty_dsubst tau (equiv T' B')) (tm_dsubst tau f') (ceval f (cenv_shift tau rho) (dcomp tau delta)).
  Proof.
    intros (_ & _ & _ & H) Hon s.
    assert (Hs : decide [] (csubst (dcomp (dcomp s tau) delta) a) = true)
      by exact (decide_comp_on _ _ _ _ (decide_later _ _ s Hon)).
    destruct (H _ Hs) as (_ & He & _).
    exists (PF (dcomp s tau)), (EF (dcomp s tau)).
    pose proof (glu_ext _ _ _ _ _ _ _ _ (Rs tau s) (Rs' tau s) (Er tau s) (Sd tau s) (HF _ Hs)) as D.
    split; [exact D |].
    rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
    refine (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ (HF _ Hs) (Rs tau s) _ _ He).
    - exact (creg_shift _ _ (creg_eval _ _ _ (cereg_shift _ _ Gr))).
    - refine (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ (cereg_shift _ _ Gr)) _)).
      exact (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ (Er tau s)) (seq_sym _ _ (Sd tau s))).
  Qed.

  (** A clause's parts restaged, at any derivations of the later stage. *)
  Variables (tau : stage) (PB1 : stage -> gtype) (EB1 : stage -> gterm) (PT1 : stage -> gtype)
    (ET1 : stage -> gterm) (PF1 : stage -> gtype) (EF1 : stage -> gterm).
  Hypothesis HB1 : forall s, glu l B (cenv_shift s (cenv_shift tau rho)) (dcomp s (dcomp tau delta)) (PB1 s) (EB1 s).
  Hypothesis HT1 : forall s, decide [] (csubst (dcomp s (dcomp tau delta)) a) = true ->
    glu l T (cenv_shift s (cenv_shift tau rho)) (dcomp s (dcomp tau delta)) (PT1 s) (ET1 s).
  Hypothesis HF1 : forall s, decide [] (csubst (dcomp s (dcomp tau delta)) a) = true ->
    glu l (equiv T B) (cenv_shift s (cenv_shift tau rho)) (dcomp s (dcomp tau delta)) (PF1 s) (EF1 s).

  Lemma gglue_parts_dsubst Gamma a' T' f' B' :
    gglue_parts a T f B rho delta PB PT EF Gamma a' T' f' B' ->
    gglue_parts a T f B (cenv_shift tau rho) (dcomp tau delta) PB1 PT1 EF1 (dctx tau Gamma) (csubst tau a')
      (ty_dsubst tau T') (tm_dsubst tau f') (ty_dsubst tau B').
  Proof.
    intros (H1 & H2 & H3 & H4); split; [| split; [| split]].
    - pose proof (entails1_csubst tau _ _ H1) as H; unfold dcomp; rewrite <- csubst_comp; exact H.
    - pose proof (entails1_csubst tau _ _ H2) as H; unfold dcomp; rewrite <- csubst_comp; exact H.
    - intros s; rewrite dctx_comp, ty_dsubst_comp.
      pose proof (glu_ext _ _ _ _ _ _ _ _ (Rs tau s) (Rs' tau s) (Er tau s) (Sd tau s) (HB (dcomp s tau))) as D.
      exact (proj1 (proj1 (glu_irrel _ _ _ _ _ _ _ _ D (HB1 s) (Rs' tau s)) _ _) (H3 _)).
    - intros s Hon.
      assert (Hs : decide [] (csubst (dcomp (dcomp s tau) delta) a) = true)
        by exact (decide_comp_on _ _ _ _ Hon).
      destruct (H4 _ Hs) as (Ht & Hf & Hg & Hn); split; [| split; [| split]].
      + rewrite dctx_comp, ty_dsubst_comp.
        pose proof (glu_ext _ _ _ _ _ _ _ _ (Rs tau s) (Rs' tau s) (Er tau s) (Sd tau s) (HT _ Hs)) as D.
        exact (proj1 (proj1 (glu_irrel _ _ _ _ _ _ _ _ D (HT1 s Hon) (Rs' tau s)) _ _) Ht).
      + rewrite <- ty_dsubst_equiv, dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
        pose proof (glu_ext _ _ _ _ _ _ _ _ (Rs tau s) (Rs' tau s) (Er tau s) (Sd tau s) (HF _ Hs)) as D.
        refine (proj1 (proj2 (glu_irrel _ _ _ _ _ _ _ _ D (HF1 s Hon) (Rs' tau s)) _ _ _ _) _).
        refine (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D (Rs' tau s) (creg_eval _ _ _ (Rs' tau s)) _ Hf).
        exact (comp_eq_eval _ _ _ _ _ (Er tau s) (Sd tau s)).
      + rewrite <- ty_dsubst_equiv, dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
        exact (gequiv_tie_eenv _ _ _ _ _ _ _ _ _ _ (Rs tau s) (Rs' tau s) (Er tau s) (Sd tau s) Hg).
      + rewrite <- ty_dsubst_equiv, dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
        exact (gequiv_nf_eenv _ _ _ _ _ _ _ _ _ _ (Er tau s) (Sd tau s) Hn).
  Qed.
End Parts.


(** * Examples *)

(** An entailment of a cofibration by itself, at a later stage. *)
Example entails1_csubst_self tau x : entails [csubst tau x] (csubst tau x).
Proof. exact (entails1_csubst tau x x (entails_head _ _)). Qed.
