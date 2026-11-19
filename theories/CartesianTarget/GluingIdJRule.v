(** The rule of C5's [idJ] in the semantic judgments (GluingSemantic.v):
    [gsem_T_idJ]. Under a glued substitution, the glued substitution
    extended by the scrutinee's glued computation has a head that reads
    a pair or a neutral (GluingGuardRead.v's [gid_head_guard]). At a
    pair, the guarded glued substitution consing its path gives [idJ]
    glued at the motive's instance at the scrutinee (GluingIdJPair.v's
    [gidJ_pair]); at a neutral, related to a neutral form of the
    scrutinee's instance, [idJ] is the reflection of the [idJ] of the
    readbacks (GluingIdJNe.v's [gidJ_ne]). The model's premises of
    [gidJ_pair] come from NbE's fundamental lemma (NbeFundamental.v's
    [cfundamental]). Part (n5d5e4c6) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingSumrecRule.v
    ([gsem_T_sumrec]), whose header gives the sources. C4 has no
    identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import GluingIdJPair GluingIdJNe GluingGuardRead GluingGuardIdJ
  GluingGuardSigma GluingIdRules GluingPiSigma GluingReflectPath GluingWeaken NbeKanUGlueOff Presupposition.

(** * The rule *)

Theorem gsem_T_idJ phi Gamma A a0 a1 C c s :
  has_ty phi Gamma s (TId A a0 a1) -> wf_ty phi Gamma A -> wf_ty phi Gamma (singleton A a1) ->
  wf_ty phi (singleton A a1 :: Gamma) C -> has_ty phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C) ->
  gsem_ty phi Gamma A -> gsem_tm phi Gamma a0 A -> gsem_tm phi Gamma a1 A ->
  gsem_ty phi (singleton A a1 :: Gamma) C -> gsem_tm phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C) ->
  gsem_tm phi Gamma s (TId A a0 a1) ->
  gsem_tm phi Gamma (idJ A C c s) (ty_subst1 (pair a0 s) C).
Proof.
  intros Ts WA HS WC Tc IA I0 I1 IC Ic Is.
  destruct (wf_id_inv _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Ts)) as (_ & T0 & T1).
  (* The model's premises of [gidJ_pair], by NbE's fundamental lemma. *)
  pose proof (proj1 (proj2 cfundamental)) as FW; pose proof (proj1 (proj2 (proj2 cfundamental))) as FT.
  pose proof (proj1 (FT _ _ _ _ T0)) as H0; pose proof (proj1 (FT _ _ _ _ T1)) as H1.
  pose proof (proj1 (FT _ _ _ _ Tc)) as Hc.
  pose proof (ckp_tyeq _ _ _ _ (cv_tyeq_refl _ _ _ (FW _ _ _ WA))) as KA.
  pose proof (ckp_tyeq _ _ _ _ (cv_tyeq_refl _ _ _ (FW _ _ _ WC))) as KC.
  (* The singleton type, the motive at the scrutinee and at reflexivity, glued. *)
  assert (IS : gsem_ty phi Gamma (singleton A a1))
    by (unfold singleton; exact (gsem_W_sigma _ _ _ _ HS IA (gsem_singleton_fam _ _ _ _ HS T1 IA I1))).
  pose proof (gsem_ty_subst1 _ _ _ _ _ HS WC (has_ty_pair_end _ _ _ _ _ _ WA HS Ts) IS IC
    (gsem_pair_end _ _ _ _ _ _ WA HS Ts IA I0 I1 Is)) as IT.
  assert (Tr : has_ty phi Gamma (pair a1 (trefl a1)) (singleton A a1))
    by (apply has_ty_pair_singleton; [exact HS | exact T1 | now apply has_ty_trefl]).
  pose proof (gsem_ty_subst1 _ _ _ _ _ HS WC Tr IS IC (gsem_pair_refl _ _ _ _ HS T1 IA I1)) as IB.
  pose proof IT as (L & HL).
  apply (gsem_tm_intro _ _ _ _ L); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (gty_at _ _ _ _ _ _ Gr (HL _ _ _ _ Hg)) as (P & E & D & _).
  exists P, E; split; [exact D |].
  (* The glued substitution extended by the scrutinee's glued computation. *)
  pose proof (has_ty_wf_ty _ _ _ _ Ts) as WI.
  destruct (gsem_tm_inst _ _ _ _ (gsem_W_id _ _ _ _ _ WI IA I0 I1) Is _ _ _ _ Hg) as (lu & Gu).
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Ts Hg) as Px.
  pose proof (genv_cons _ _ _ _ _ _ _ _ _ _ Hg WI Px (genv_tm_tie _ _ _ _ _ _ _ _ Ts Hg) Gu) as Hg1.
  (* By the cases of its head: a pair or a neutral. *)
  destruct (gid_head_guard _ _ _ _ _ _ _ _ _ _ _ Hg1 IA I0 I1)
    as [(cf & cf' & p & Hx & F1 & F2 & Eu & Gg) | (e & Ne & Hne)].
  - destruct (gidJ_pair _ _ _ _ _ _ _ _ cuhyps_kan_all WA T0 T1 IA I0 I1 H0 H1 KA HS KC WC IC Tc Ic Hc Ts IT
      _ _ _ _ cf cf' p Hg Hx F1 F2 Eu Gg) as (l & G).
    exact (gl_self _ _ _ _ _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) D G).
  - rewrite ty_inst_subst1.
    exact (gidJ_ne _ _ _ _ _ _ _ _ WA HS WC Ts Tc H1 IA I0 I1 IS IC IB Ic Is _ _ _ _ Hg e _ _ _ Ne Hne D).
Qed.

(** * Examples *)

(** [idJ] at a motive constant over the singleton type is glued at the
    motive. *)
Example gsem_idJ_const phi Gamma A a0 a1 B c s :
  has_ty phi Gamma s (TId A a0 a1) -> wf_ty phi Gamma A -> wf_ty phi Gamma (singleton A a1) ->
  wf_ty phi Gamma B -> has_ty phi Gamma c B ->
  gsem_ty phi Gamma A -> gsem_tm phi Gamma a0 A -> gsem_tm phi Gamma a1 A -> gsem_ty phi Gamma B ->
  gsem_tm phi Gamma c B -> gsem_tm phi Gamma s (TId A a0 a1) ->
  gsem_tm phi Gamma (idJ A (ty_ren S B) c s) B.
Proof.
  intros Ts WA HS WB Tc IA I0 I1 IB Ic Is.
  pose proof (has_ty_wf_ctx _ _ _ _ Ts) as HG.
  assert (HC : wf_ty phi (singleton A a1 :: Gamma) (ty_ren S B)).
  { apply (wf_ty_ren _ _ _ _ _ (ren_ok_shift _ (singleton A a1))); [constructor; [exact HG | exact HS] | exact WB]. }
  pose proof (gsem_T_idJ phi Gamma A a0 a1 (ty_ren S B) c s Ts WA HS HC) as R.
  rewrite !ty_subst1_shift in R.
  exact (R Tc IA I0 I1 (gsem_ty_wk _ _ _ _ WB IB) Ic Is).
Qed.
