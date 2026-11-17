(** Weakening under one binder in C5's semantic judgments
    (GluingSemantic.v): a glued substitution at a context with an entry
    inserted under its first drops that entry ([genv_drop1_at]), so a
    semantic type or term over [T :: Γ], weakened past an entry inserted
    under [T], is one over [T :: U :: Γ] ([gsem_ty_up_wk1],
    [gsem_tm_up_wk1]). GluingNatrecWk.v derives its case at the natural
    numbers from these; GluingS1indIh.v, identical in C4, restates it at
    the circle.
    A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingNatrecWk.v
    ([genv_step_drop], [gsem_step_wk], and the proofs it then had of
    [genv_drop1_nat] and [gsem_ty_up_wk_nat]), whose header gives the
    sources. C4 has no such weakening.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingWeaken Presupposition.
Import ListNotations.

(** A glued substitution at a context with an entry inserted under its
    first drops that entry. *)
Lemma genv_drop1_at phi Gamma Delta T U tau rho delta : wf_ty phi Gamma T ->
  genv phi (ty_ren S T :: U :: Gamma) Delta tau rho delta ->
  genv phi (T :: Gamma) Delta (scons (tau 0) (fun k => tau (S (S k)))) (ccons (rho 0) (fun k => rho (S (S k)))) delta.
Proof.
  intros WT Hg; pose proof Hg as (_ & HG & _ & Gr & _ & H).
  pose proof (genv_tail _ _ _ _ _ _ _ (genv_tail _ _ _ _ _ _ _ Hg)) as Ht; pose proof Ht as (_ & _ & _ & Gt & _).
  pose proof (in_here (U :: Gamma) (ty_ren S T)) as Hn.
  destruct (H 0 _ Hn) as (Y & l & Gl).
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (in_ctx_wf _ _ _ _ HG Hn)) Hg) as (k & Ck).
  pose proof (proj1 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gr Gr) Ck) as Ck1.
  pose proof (proj1 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gr (fun n => Gr (S n))) Ck1) as Q.
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gt Q) (genv_cper _ _ _ _ _ _ _ _ Hn Hg)) as P.
  assert (EC : ty_subst tau (ty_dsubst delta (ty_ren S (ty_ren S T)))
               = ty_subst (fun k => tau (S (S k))) (ty_dsubst delta T))
    by (rewrite !ty_dsubst_ren, !ty_subst_ren; reflexivity).
  rewrite EC in Y, Gl.
  exact (genv_cons _ _ _ _ _ _ _ _ _ _ Ht WT P Y (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gt Q P Gl)).
Qed.

(** A semantic type over [T :: Γ], weakened under its binder. *)
Theorem gsem_ty_up_wk1 phi Gamma T U C : wf_ty phi Gamma T -> wf_ty phi (T :: Gamma) C ->
  gsem_ty phi (T :: Gamma) C -> gsem_ty phi (ty_ren S T :: U :: Gamma) (ty_ren (up_ren S) C).
Proof.
  intros WT WC (la & IC).
  destruct (genv_cteq_lvl _ _ _ _ (TE_refl _ _ _ WC)) as (k & Hk).
  exists (max la k); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (genv_drop1_at _ _ _ _ U _ _ _ WT Hg) as Ht; pose proof Ht as (_ & _ & _ & Gt & _).
  assert (Gu : cereg (fun k => rho (up_ren S k))) by (intros n; apply Gr).
  assert (Eu : ceenv (ccons (rho 0) (fun k => rho (S (S k)))) (fun k => rho (up_ren S k)))
    by (intros [| n]; apply comp_eq_refl).
  rewrite ty_dsubst_ren, ty_subst_ren.
  rewrite (ty_subst_ext _ _ (scons (tau 0) (fun k => tau (S (S k))))) by (intros [| n]; reflexivity).
  refine (gty_model _ _ _ _ _ _ _ _ _ _ Gt Gr (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gt Gr) _) (IC _ _ _ _ Ht)).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gt Gt Gt Gu (ceenv_refl _) (seq_refl _) Eu (seq_refl _) (Hk _ _ _ _ Ht)).
Qed.

(** A semantic term over [T :: Γ], weakened under its binder. *)
Theorem gsem_tm_up_wk1 phi Gamma T U t X : wf_ty phi Gamma T -> has_ty phi (T :: Gamma) t X ->
  gsem_tm phi (T :: Gamma) t X ->
  gsem_tm phi (ty_ren S T :: U :: Gamma) (tm_ren (up_ren S) t) (ty_ren (up_ren S) X).
Proof.
  intros WT Tt It Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (genv_drop1_at _ _ _ _ U _ _ _ WT Hg) as Ht; pose proof Ht as (_ & _ & _ & Gt & _).
  destruct (It _ _ _ _ Ht) as (l & T0 & G).
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Tt)) Ht) as (k & Ck).
  assert (Gx : cereg (fun k => rho (up_ren S k))) by (intros n; apply Gr).
  assert (Ex : ceenv (ccons (rho 0) (fun k => rho (S (S k)))) (fun k => rho (up_ren S k)))
    by (intros [| n]; apply comp_eq_refl).
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gt Gt Gt Gx (ceenv_refl _) (seq_refl _) Ex (seq_refl _) Ck) as Ck'.
  pose proof (cper_eenv _ _ _ _ _ _ _ Gt Gx Ex (seq_refl _) (genv_tm_cper _ _ _ _ _ _ _ _ Tt Ht)) as P0.
  pose proof (cper_r_ccof _ _ _ _ _ _ Gx (creg_eval _ _ _ Gx)
    (ccof_comp_eq _ _ (comp_eq_eval t _ _ _ _ Ex (seq_refl _))) P0) as P1.
  pose proof (proj2 (cper_ty_ren _ _ _ _ _ _ Gr) P1) as P.
  exists (max l k), T0; rewrite tm_dsubst_ren, tm_subst_ren.
  rewrite (tm_subst_ext _ _ (scons (tau 0) (fun k => tau (S (S k))))) by (intros [| n]; reflexivity).
  exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gt Gr (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gt Gr) Ck')
    (cper_r_sim _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (csim_ren_eval _ _ _ _) P) G).
Qed.

(** * Examples *)

(** [bool] over [bool], weakened past a second [bool]. *)
Example gsem_ty_up_wk1_bool : gsem_ty [] [TBool; TBool] (ty_ren (up_ren S) TBool).
Proof.
  pose proof (C_nil []) as Hc; pose proof (W_bool [] [] Hc) as HB.
  assert (HB1 : wf_ty [] [TBool] TBool) by (apply W_bool; constructor; [exact Hc | exact HB]).
  exact (gsem_ty_up_wk1 [] [] TBool TBool TBool HB HB1 (gsem_W_bool _ _)).
Qed.
