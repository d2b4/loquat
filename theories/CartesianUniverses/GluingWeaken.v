(** C4's semantic judgments (GluingSemantic.v) weakened by a variable and by a
    dimension: a glued substitution at a longer context gives one at the shorter
    ([genv_tail], [genv_dshift]), and the closures of the weakened type and term
    are those of the type and term at it, in the model. The type of equivalences
    is stated under such weakenings (GluingEquivTy.v), which asks a term weakened
    only by a variable. Part (n4d6a) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, after the weakening lemmas of NbeSemEquiv.v, which
    state the same for the completeness model through its substitutions; a
    glued substitution has no such form, so these read its environment directly.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingPathParts.
From Loquat.CartesianUniverses Require Import ContextLaws CtxConv NbeKanFiber NbeSemDsubst NbeSubstWk
  Presupposition Renaming SubstLaws SyntaxLaws.
Import ListNotations.

(** * By a variable *)

Lemma csub_per_tail Gamma delta rho : cereg rho -> forall v u,
  csub_per Gamma delta (fun k => var (u (v k))) rho (fun k => var (u (v k))) rho ->
  csub_per Gamma delta (fun k => var (v k)) (fun k => rho (u k)) (fun k => var (v k)) (fun k => rho (u k)).
Proof.
  intros Gr; induction Gamma as [| A Gamma IH]; intros v u H; [exact I |].
  destruct H as (H1 & H2); split; [exact (IH (fun k => v (S k)) u H1) |].
  assert (Gu : cereg (fun k => rho (u k))) by (intros k; apply Gr).
  assert (Gt : cereg (fun k => rho (u (v (S k))))) by (intros k; apply Gr).
  unfold stl in H2 |- *.
  rewrite ty_subst_var_ren in H2 |- *.
  apply (proj1 (cper_ty_ren _ _ _ _ _ _ Gr)) in H2.
  apply (proj2 (cper_ty_ren _ _ _ _ _ _ Gu)).
  pose proof (ccof_trans _ _ _ (ccof_var (u (v 0)) _ delta Gr) (ccof_sym _ _ (ccof_var (v 0) _ delta Gu))) as C.
  exact (cper_l_ccof _ _ _ _ _ _ Gt (creg_eval _ _ _ Gu) C (cper_r_ccof _ _ _ _ _ _ Gt (creg_eval _ _ _ Gu) C H2)).
Qed.

Theorem genv_tail phi Gamma Delta tau rho delta A : genv phi (A :: Gamma) Delta tau rho delta ->
  genv phi Gamma Delta (stl tau) (fun k => rho (S k)) delta.
Proof.
  intros Hg; pose proof Hg as (Hs & HG & HD & Gr & Hp & H).
  assert (Gt : cereg (fun k => rho (S k))) by (intros k; apply Gr).
  inversion HG as [| ? ? ? HG' WA]; subst.
  split; [exact Hs | split; [exact HG' | split; [exact HD | split; [exact Gt | split]]]].
  - exact (csub_per_tail _ _ _ Gr (fun k => k) S (proj1 Hp)).
  - intros n B Hn.
    assert (Hn' : in_ctx (A :: Gamma) (S n) (ty_ren S B)) by exact (in_there _ _ _ _ Hn).
    destruct (H _ _ Hn') as (Hy & l & Hl).
    rewrite ty_dsubst_ren, ty_subst_ren in Hy, Hl.
    split; [exact Hy |].
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (in_ctx_wf _ _ _ _ HG Hn')) Hg) as (k & C).
    exists (max l k).
    refine (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gt (proj1 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gr Gr) C) _ Hl).
    exact (proj1 (cper_ty_ren _ _ _ _ _ _ Gr) (genv_cper _ _ _ _ _ _ _ _ Hn' Hg)).
Qed.

Theorem gsem_ty_wk phi Gamma A X : wf_ty phi Gamma X -> gsem_ty phi Gamma X -> gsem_ty phi (A :: Gamma) (ty_ren S X).
Proof.
  intros WX (la & IX).
  destruct (genv_cteq_lvl _ _ _ _ (TE_refl _ _ _ WX)) as (k & Hk).
  exists (max la k); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (genv_tail _ _ _ _ _ _ _ Hg) as Ht; pose proof Ht as (_ & _ & _ & Gt & _).
  rewrite ty_dsubst_ren, ty_subst_ren.
  exact (gty_model _ _ _ _ _ _ _ _ _ _ Gt Gr (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gt Gr) (Hk _ _ _ _ Ht)) (IX _ _ _ _ Ht)).
Qed.

Theorem gsem_tm_wk phi Gamma A t X : has_ty phi Gamma t X -> gsem_tm phi Gamma t X ->
  gsem_tm phi (A :: Gamma) (tm_ren S t) (ty_ren S X).
Proof.
  intros Tt It Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (genv_tail _ _ _ _ _ _ _ Hg) as Ht; pose proof Ht as (_ & _ & _ & Gt & _).
  destruct (It _ _ _ _ Ht) as (l & T & G).
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Tt)) Ht) as (k & C).
  pose proof (proj2 (cper_ty_ren _ _ _ _ _ _ Gr) (genv_tm_cper _ _ _ _ _ _ _ _ Tt Ht)) as P.
  exists (max l k), T; rewrite tm_dsubst_ren, tm_subst_ren.
  exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gt Gr (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gt Gr) C)
    (cper_r_sim _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (csim_ren_eval _ _ _ _) P) G).
Qed.

(** * By a dimension *)

Lemma csub_per_dshift_inv Gamma delta rho : cereg rho -> forall w,
  csub_per (dshift_ctx Gamma) delta (fun k => var (w k)) rho (fun k => var (w k)) rho ->
  csub_per Gamma (dcomp delta dshift) (fun k => var (w k)) rho (fun k => var (w k)) rho.
Proof.
  intros Gr; induction Gamma as [| A Gamma IH]; intros w H; [exact I |].
  destruct H as (H1 & H2); split; [exact (IH (fun k => w (S k)) H1) |].
  unfold stl in H2 |- *.
  rewrite ty_subst_var_ren in H2 |- *.
  rewrite ty_ren_dshift in H2; apply (proj1 (cper_ty_dsubst _ _ _ _ _ _ Gr)) in H2.
  pose proof (ccof_trans _ _ _ (ccof_var (w 0) _ delta Gr) (ccof_sym _ _ (ccof_var (w 0) _ (dcomp delta dshift) Gr))) as C.
  exact (cper_l_ccof _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) C (cper_r_ccof _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) C H2)).
Qed.

(** A closure weakened by a dimension is the closure at the shorter stage. *)
Lemma cteq_dshift_at k B rho delta : cereg rho -> cteq k (ty_dshift B) rho delta (ty_dshift B) rho delta ->
  cteq k B rho (dcomp delta dshift) (ty_dshift B) rho delta.
Proof.
  intros Gr C.
  exact (cteq_dsubst_r _ _ _ _ _ dshift rho delta Gr Gr (proj1 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ Gr Gr) C)).
Qed.

Theorem genv_dshift phi Gamma Delta tau rho delta : wf_ctx phi Gamma ->
  genv (cshift_ctx phi) (dshift_ctx Gamma) Delta tau rho delta ->
  genv phi Gamma Delta tau rho (dcomp delta dshift).
Proof.
  intros HG Hg; pose proof Hg as (Hs & HG1 & HD & Gr & Hp & H).
  split.
  { intros c Hc; pose proof (Hs (cshift c) (in_map _ _ _ Hc)) as E.
    unfold cshift in E; rewrite csubst_comp in E; exact E. }
  split; [exact HG | split; [exact HD | split; [exact Gr | split]]].
  - exact (csub_per_dshift_inv _ _ _ Gr (fun k => k) Hp).
  - intros n B Hn.
    assert (Hn' : in_ctx (dshift_ctx Gamma) n (ty_dshift B)) by (rewrite <- dctx_dshift; exact (in_ctx_dsubst _ _ _ _ Hn)).
    destruct (H _ _ Hn') as (Hy & l & Hl).
    unfold ty_dshift in Hy; rewrite ty_dsubst_comp in Hy.
    split; [exact Hy |].
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (in_ctx_wf _ _ _ _ HG1 Hn')) Hg) as (k & C).
    exists (max l k).
    unfold ty_dshift at 2 in Hl; rewrite ty_dsubst_comp in Hl.
    refine (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr (cteq_sym _ _ _ _ _ _ _ Gr Gr (cteq_dshift_at _ _ _ _ Gr C)) _ Hl).
    exact (proj1 (cper_ty_dsubst _ _ _ _ _ _ Gr) (genv_cper _ _ _ _ _ _ _ _ Hn' Hg)).
Qed.

Theorem gsem_ty_dshift phi Gamma X : wf_ty phi Gamma X -> gsem_ty phi Gamma X ->
  gsem_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift X).
Proof.
  intros WX (la & IX).
  pose proof (wf_ty_dshift _ _ _ WX) as WX'.
  destruct (genv_cteq_lvl _ _ _ _ (TE_refl _ _ _ WX')) as (k & Hk).
  exists (max la k); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (genv_dshift _ _ _ _ _ _ (wf_ty_wf_ctx _ _ _ WX) Hg) as Ht.
  unfold ty_dshift at 2; rewrite ty_dsubst_comp.
  exact (gty_model _ _ _ _ _ _ _ _ _ _ Gr Gr (cteq_dshift_at _ _ _ _ Gr (Hk _ _ _ _ Hg)) (IX _ _ _ _ Ht)).
Qed.

Theorem gsem_tm_dshift phi Gamma t X : has_ty phi Gamma t X -> gsem_tm phi Gamma t X ->
  gsem_tm (cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift t) (ty_dshift X).
Proof.
  intros Tt It Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (has_ty_dshift _ _ _ _ Tt) as Tt'.
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Tt')) Hg) as (k & C).
  destruct (It _ _ _ _ (genv_dshift _ _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Tt) Hg)) as (l & T & G).
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tt' Hg) as P.
  apply (proj1 (cper_l_dsubst _ _ _ _ _ _ _ _ _ Gr Gr (creg_eval _ _ _ Gr) (seq_refl _))) in P.
  exists (max l k), T; unfold tm_dshift at 1; rewrite tm_dsubst_comp.
  exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr (cteq_dshift_at _ _ _ _ Gr C) P G).
Qed.

(** * Examples *)

(** [bool] weakened by a variable and a dimension stays judged. *)
Example gsem_bool_wk : gsem_ty (cshift_ctx []) (dshift_ctx [TBool]) (ty_dshift (ty_ren S TBool)).
Proof.
  pose proof (W_bool [] [] (C_nil [])) as HB.
  pose proof (W_bool [] [TBool] (C_cons _ _ _ (C_nil []) HB)) as HB1.
  exact (gsem_ty_dshift _ _ _ HB1 (gsem_ty_wk _ _ _ _ HB (gsem_W_bool _ _))).
Qed.
