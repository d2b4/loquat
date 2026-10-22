(** Laws of C2's computability predicates for open terms at Glue
    types (OpenComputability.v), for closure under judgmental equality
    (OpenConversion.v) and reflection (Reflection.v): judgments at an
    instance of dimensions that satisfies their cofibrations; a Glue
    type whose cofibration holds has the computable elements of its
    [T]; an
    annotation of [unglue] survives a substitution of dimensions and
    moves along an equality of Glue types; [unglue] at an annotation is
    typed and congruent; and the function of a computable equivalence
    sends computable elements to computable ones.

    Source: Written here, following C1c's OpenSubst.v
    (CartesianPiSigma), whose judgments at an instance these restate
    for C2, and Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, §3, Case Gl-C (p. 8), whose
    quantification over the annotations of [unglue] these laws serve,
    and rule Gl-E (p. 7), as Injectivity.v's [glue_eq] states it.

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.OpenStability,
    CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianGlue Require Export OpenStability.
From Loquat.CartesianInterval Require Export Instances.
Import ListNotations.

(** * Judgments at an instance *)

(** As C1c's OpenSubst.v states them, at an instance of dimensions that
    satisfies the cofibrations (CartesianInterval's Instances.v). *)

Lemma entails_holds a rho : entails [] a -> entails [] (csubst rho a).
Proof. intros H; exact (entails_subst _ _ H rho). Qed.

(** A cofibration that holds at an instance is satisfied there. *)
Lemma sat_one rho a : entails [] (csubst rho a) -> sat rho [a].
Proof. intros H; exact (sat_cons _ _ _ (sat_nil rho) H). Qed.

(** From one hypothesis to an equivalent one. *)
Lemma entails_swap a b c : entails [a] b -> entails [b] c -> entails [a] c.
Proof.
  intros Hab Hbc; apply (entails_cut _ _ _ Hab).
  apply (entails_le _ _ _ Hbc), cof_le_incl; intros x [<- | []]; now left.
Qed.

Lemma wf_ty_inst phi Gamma A rho :
  wf_ty phi Gamma A -> sat rho phi -> wf_ty [] (dctx rho Gamma) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj1 (proj2 judg_cof_le) _ _ _
    (proj1 (proj2 judg_dsubst) _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma has_ty_inst phi Gamma t A rho :
  has_ty phi Gamma t A -> sat rho phi ->
  has_ty [] (dctx rho Gamma) (tm_dsubst rho t) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _
    (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma ty_eq_inst phi Gamma A B rho :
  ty_eq phi Gamma A B -> sat rho phi ->
  ty_eq [] (dctx rho Gamma) (ty_dsubst rho A) (ty_dsubst rho B).
Proof.
  intros H Hs; exact (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _
    (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma tm_eq_inst phi Gamma t u A rho :
  tm_eq phi Gamma t u A -> sat rho phi ->
  tm_eq [] (dctx rho Gamma) (tm_dsubst rho t) (tm_dsubst rho u) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _
    (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma wf_ty_hyp a Gamma A : wf_ty [] Gamma A -> wf_ty [a] Gamma A.
Proof. intros H; exact (proj1 (proj2 judg_cof_le) _ _ _ H _ (cof_le_tl _ _)). Qed.

Lemma wf_ctx_hyp a Gamma : wf_ctx [] Gamma -> wf_ctx [a] Gamma.
Proof. intros H; exact (proj1 judg_cof_le _ _ H _ (cof_le_tl _ _)). Qed.

(** * Glue types *)

(** Where its cofibration holds, a Glue type has the elements of its
    [T]. *)
Lemma ocomp_glue_holds Gamma a T f B u :
  entails [] a -> has_ty [] Gamma u (TGlue a T f B) -> ocomp Gamma T u ->
  ocomp Gamma (TGlue a T f B) u.
Proof.
  intros Ha Hu HT; rewrite ocomp_glue; split; [exact Hu | split].
  - intros rho _; exact (ocomp_dsubst rho _ _ _ HT).
  - intros rho xi Delta _ _ Hn; exfalso; exact (Hn (entails_holds _ rho Ha)).
Qed.

(** A type is a Glue type whose cofibration holds, or is its own head. *)
Lemma whd_cases A :
  (exists a T f B, A = TGlue a T f B /\ entails [] a) \/ whd [] A = A.
Proof.
  destruct A as [| | | | a T f B]; try (now right).
  destruct (Decision.entails_dec [] a) as [Ha | Ha];
    [left; now exists a, T, f, B | right; now apply whd_glue_out].
Qed.

(** An annotation of [unglue] moved along an equality of Glue types, at
    a stage and a renaming. *)
Lemma glue_ann_move Gamma Delta a T f B a' T' f' B' rho xi a'' f'' :
  glue_eq [] Gamma a T f B a' T' f' B' ->
  ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
  glue_ann Delta (csubst rho a') (ty_ren xi (ty_dsubst rho T'))
    (tm_ren xi (tm_dsubst rho f')) (ty_ren xi (ty_dsubst rho B')) a'' f'' ->
  glue_ann Delta (csubst rho a) (ty_ren xi (ty_dsubst rho T))
    (tm_ren xi (tm_dsubst rho f)) (ty_ren xi (ty_dsubst rho B)) a'' f''.
Proof.
  intros (Haa' & Ha'a & _ & _ & EE & Ef) Hxi HD (H1 & H2 & H3 & H4).
  pose proof (entails_subst _ _ Haa' rho) as Haa''; cbn [map] in Haa''.
  pose proof (entails_subst _ _ Ha'a rho) as Ha'a''; cbn [map] in Ha'a''.
  assert (Ha''a : entails [a''] (csubst rho a)) by exact (entails_swap _ _ _ H2 Ha'a'').
  assert (EE' : forall c, cof_le [c] [csubst rho a] ->
    ty_eq [c] Delta (equiv (ty_ren xi (ty_dsubst rho T)) (ty_ren xi (ty_dsubst rho B)))
      (equiv (ty_ren xi (ty_dsubst rho T')) (ty_ren xi (ty_dsubst rho B')))).
  { intros c Hc.
    pose proof (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ EE rho) as E.
    cbn [map] in E; rewrite !ty_dsubst_equiv in E.
    apply (ty_eq_ren _ _ Delta xi _ _ Hxi (wf_ctx_hyp _ _ HD)) in E.
    rewrite !ty_ren_equiv in E.
    exact (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ E _ Hc). }
  split; [exact (entails_swap _ _ _ Haa'' H1) | split; [exact Ha''a | split]].
  - pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Ef rho) as E1.
    cbn [map] in E1; rewrite ty_dsubst_equiv in E1.
    apply (tm_eq_ren _ _ Delta xi _ _ _ Hxi (wf_ctx_hyp _ _ HD)) in E1.
    rewrite ty_ren_equiv in E1.
    apply E_trans with (tm_ren xi (tm_dsubst rho f')); [exact E1 |].
    apply E_conv with (equiv (ty_ren xi (ty_dsubst rho T')) (ty_ren xi (ty_dsubst rho B')));
      [| apply TE_sym, EE', cof_le_refl].
    exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ H3 _
             (cof_le_swap _ _ _ Haa'')).
  - apply T_conv with (equiv (ty_ren xi (ty_dsubst rho T')) (ty_ren xi (ty_dsubst rho B')));
      [exact H4 | apply TE_sym, EE', (cof_le_swap _ _ _ Ha''a)].
Qed.

(** An annotation after a substitution of dimensions. *)
Lemma glue_ann_dsubst sigma Delta a T f B a' f' :
  glue_ann Delta a T f B a' f' ->
  glue_ann (dctx sigma Delta) (csubst sigma a) (ty_dsubst sigma T) (tm_dsubst sigma f)
    (ty_dsubst sigma B) (csubst sigma a') (tm_dsubst sigma f').
Proof.
  intros (H1 & H2 & H3 & H4).
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H3 sigma) as H3'.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H4 sigma) as H4'.
  cbn [map] in H3', H4'; rewrite ty_dsubst_equiv in H3', H4'.
  split; [exact (entails_subst _ _ H1 sigma) |
    split; [exact (entails_subst _ _ H2 sigma) | split; [exact H3' | exact H4']]].
Qed.

(** [unglue] at an annotation equal to the type's is typed, and
    congruent. *)
Lemma has_ty_unglue_ann Delta a T f B a' f' g :
  wf_ty [] Delta (TGlue a T f B) -> glue_ann Delta a T f B a' f' ->
  has_ty [] Delta g (TGlue a T f B) -> has_ty [] Delta (unglue a' f' g) B.
Proof.
  intros Hw (H1 & H2 & H3 & H4) Hg.
  destruct (wf_glue_inv _ _ _ _ _ _ Hw) as (_ & HwT & _).
  eapply T_unglue; [exact H4 |]; apply T_conv with (TGlue a T f B); [exact Hg |].
  apply TE_glue; [exact Hw | exact H1 | exact H2 | now apply TE_refl | exact H3 |].
  apply TE_refl; exact (proj1 (wf_glue_inv _ _ _ _ _ _ Hw)).
Qed.

Lemma tm_eq_unglue_ann Delta a T f B a' f' g g' :
  glue_ann Delta a T f B a' f' -> has_ty [] Delta g (TGlue a T f B) ->
  tm_eq [] Delta g g' (TGlue a T f B) ->
  tm_eq [] Delta (unglue a' f' g) (unglue a' f' g') B.
Proof.
  intros (H1 & H2 & H3 & _) Hg Hgg.
  apply E_trans with (unglue a f g).
  - apply E_sym; eapply E_unglue; [exact Hg | exact H1 | exact H2 | exact H3 |].
    now apply Typing.E_refl.
  - eapply E_unglue; [exact Hg | exact H1 | exact H2 | exact H3 | exact Hgg].
Qed.

(** Where the cofibration holds, [unglue] at an annotation is the
    function of the type's equivalence. *)
Lemma tm_eq_unglue_face Delta a T f B a' f' g :
  glue_ann Delta a T f B a' f' -> has_ty [] Delta g (TGlue a T f B) -> entails [] a ->
  tm_eq [] Delta (unglue a' f' g) (app (equiv_fun f) g) B.
Proof.
  intros (H1 & H2 & H3 & _) Hg Ha.
  apply E_trans with (unglue a f g); [| exact (E_unglue_face _ _ _ _ _ _ _ Hg Ha)].
  apply E_sym; eapply E_unglue; [exact Hg | exact H1 | exact H2 | exact H3 |].
  now apply Typing.E_refl.
Qed.

(** * Equivalences *)

Lemma ty_subst1_shift v B : ty_subst1 v (ty_ren S B) = B.
Proof. unfold ty_subst1; rewrite ty_subst_ren; apply ty_subst_id. Qed.

(** The function of a computable equivalence applied to a computable
    element. *)
Lemma ocomp_equiv_app Delta T B F g :
  ocomp Delta (equiv T B) F -> wf_ctx [] Delta -> ocomp Delta T g ->
  ocomp Delta B (app (equiv_fun F) g).
Proof.
  unfold equiv; intros HF HD Hg.
  destruct (ocomp_proj _ _ _ _ HF) as [H1 _].
  assert (Hg' : ocomp Delta (ty_ren (fun n => n) T) g) by (rewrite ty_ren_id; exact Hg).
  pose proof (ocomp_app _ _ _ _ _ (fun n => n) g H1 (ren_ok_id _) HD Hg') as H.
  rewrite tm_ren_id, (ty_ren_ext _ _ (fun n => n)), ty_ren_id, ty_subst1_shift in H;
    [exact H | now intros [|n]].
Qed.
