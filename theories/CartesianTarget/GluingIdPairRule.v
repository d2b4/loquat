(** The rule of pairs of identity types in C5's semantic judgments
    (GluingSemantic.v). A pair's computation reads a pair whose
    cofibration is the instance's; its path, glued to its own computation
    at the path type, is glued at every later stage to the path read off
    the pair's ([gout_ccof] of GluingSumRules.v, by
    [ccof_cidpath_idpair]); and the rule's equation under the cofibration
    holds at the glued substitution under the cofibration's instance
    ([genv_tm_eq_cof]), as [gid_tm] asks of a pair. The identity type's
    parts come from GluingIdRules.v's [gid_at_intro]. Part (n5d5e4b) of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingSumRules.v ([gsem_T_sinj],
    an injection's payload moved along the model) and GluingIdRules.v
    ([gsem_W_id]), whose headers give the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingIdRules.
From Loquat.CartesianTarget Require Import GluingSumRules GluingPathRules GluingWeaken NbeIdJPair.
Import ListNotations.

(** * Judgments under a cofibration at a glued substitution *)

(** An equation under a further cofibration holds at a glued substitution
    under that cofibration's instance. *)
Lemma genv_tm_eq_cof a phi Gamma Delta tau rho delta t u A : genv phi Gamma Delta tau rho delta ->
  tm_eq (a :: phi) Gamma t u A ->
  tm_eq [csubst delta a] Delta (tm_subst tau (tm_dsubst delta t)) (tm_subst tau (tm_dsubst delta u))
    (ty_subst tau (ty_dsubst delta A)).
Proof.
  intros Hg H; pose proof Hg as (Hs & _ & HD & _).
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H delta) as H1.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ H1 [csubst delta a]
    (cof_le_cons _ _ _ (csat_le _ _ Hs))) as H2.
  assert (Ok : subst_ok [csubst delta a] tau (dctx delta Gamma) Delta)
    by (intros n B Hn; exact (has_ty_cof_weaken _ _ _ _ _ (genv_ok _ _ _ _ _ _ Hg n B Hn))).
  exact (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _ H2 _ _ Ok (wf_ctx_cof_weaken _ _ _ HD)).
Qed.

(** * Pairs *)

(** The rule of pairs: a path constant under the cofibration makes a
    pair. *)
Theorem gsem_T_idpair phi Gamma A a0 a1 a p : wf_ty phi Gamma (TId A a0 a1) ->
  has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  tm_eq (a :: phi) Gamma p (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1) ->
  gsem_ty phi Gamma A -> gsem_tm phi Gamma a0 A -> gsem_tm phi Gamma a1 A ->
  gsem_tm phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  gsem_tm phi Gamma (idpair a p) (TId A a0 a1).
Proof.
  intros HT Tp Ep IA I0 I1 Ip.
  pose proof (T_idpair _ _ _ _ _ _ _ HT Tp Ep) as Ts.
  destruct (wf_id_inv _ _ _ _ _ HT) as (WA & T0 & T1).
  assert (WP : wf_ty phi Gamma (TPath (ty_dshift A) a0 a1)).
  { apply W_path; [exact (wf_ty_dshift _ _ _ WA) | rewrite ty_dsubst1_shift; exact T0 | rewrite ty_dsubst1_shift; exact T1]. }
  assert (IP : gsem_ty phi Gamma (TPath (ty_dshift A) a0 a1)).
  { apply (gsem_W_path _ _ _ _ _ WP (gsem_ty_dshift _ _ _ WA IA)); rewrite ty_dsubst1_shift; assumption. }
  destruct (gid_at_intro _ _ _ _ _ HT IA I0 I1) as (l & H).
  apply (gsem_tm_intro _ _ _ _ l); intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ Hg) as (TA & TP & Hp & Hy & _).
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Ts) as Tl.
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ HT) as HT'.
  pose proof (creg_eval (idpair a p) _ delta Gr) as Rc.
  pose proof (gsem_tm_inst _ _ _ _ IP Ip _ _ _ _ Hg) as Gp.
  pose proof (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WP) Hg) as C.
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tp Hg) as Pp.
  pose proof (genv_tm_eq_cof _ _ _ _ _ _ _ _ _ _ Hg Ep) as Ep'.
  pose proof (gout_ccof _ _ _ _ _ _ _ _ _ _ _ Gr (creg_idpath _ Rc)
    (ccof_sym _ _ (ccof_cidpath_idpair a p rho delta Gr)) TP C Pp Gp) as Go.
  eexists; eexists; split; [exact (glu_id _ _ _ _ _ _ _ _ _ _ _ _ _ TA TP (gty_same_refl _) (gtm_same_refl _)) |].
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Tl, HT', Ep', Go |- *.
  rewrite ?ty_dsubst_up_shift, ?ty_subst_dshift, ?tm_dsubst_up_shift, ?tm_subst_dshift in Ep', Go.
  split; [exact (Logic.conj Rc (Logic.conj Tl Hy)) |].
  do 3 eexists; split; [exact (TE_refl _ _ _ HT') | split; [exact Hp |]].
  left; exists (csubst delta a), (csubst (dcomp dvar delta) a), (tm_subst tau (tm_dsubst delta p)).
  split; [exists 1; eexists; reflexivity |].
  rewrite (csubst_ext _ _ a (dcomp_id_l delta)).
  rewrite tm_dsubst_up_shift, tm_subst_dshift in Ep'.
  split; [exact (entails_head [] _) | split; [exact (entails_head [] _) |]].
  split; [exact (Typing.E_refl _ _ _ _ Tl) | split; [exact Ep' | exact Go]].
Qed.

(** * Examples *)

(** The constant pair at [true], under the true cofibration, is glued at
    the identity type of [true] and [true] in [bool]. *)
Example gsem_T_idpair_true : gsem_tm [] [] (idpair ctop (plam ttrue)) (TId TBool ttrue ttrue).
Proof.
  pose proof (W_bool [] [] (C_nil [])) as HB.
  pose proof (T_true [] [] (C_nil [])) as Tt.
  pose proof (Typing.E_refl _ _ _ _ Tt) as Et.
  assert (Tp : has_ty [] [] (plam ttrue) (TPath (ty_dshift TBool) ttrue ttrue))
    by (apply T_plam; assumption).
  apply (gsem_T_idpair _ _ _ _ _ _ _ (W_id _ _ _ _ _ HB Tt Tt) Tp
    (Typing.E_refl _ _ _ _ (has_ty_cof_weaken _ _ _ _ _ Tp))
    (gsem_W_bool _ _) (gsem_T_true _ _) (gsem_T_true _ _)).
  apply gsem_T_plam; try assumption.
  - exact (gsem_W_bool _ _).
  - exact (gsem_T_true _ _).
Qed.
