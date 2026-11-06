(** What a Glue type's parts in C4's gluing family (GluingClauses.v) hold of
    its equivalence, at a stage where its cofibration holds: the closure's
    equivalence reads back to a normal form of the term naming it. A normal
    Glue type keeps that normal form at the faces of its cofibration, and
    reification at the equivalence would ask [gtie] of the whole term, which
    the parts hold only of its function ([gfun_tie], GluingTie.v). Here: the
    relation, and its moves along equal environments, renamings and related
    equivalences. Part of (n4d2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, by the decision of 2026-11-05 in
    docs/process/decisions.md on a Glue type's equivalence under reification.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeAgree, CartesianUniverses.NbeCperStat, CartesianUniverses.NfOfRen,
    CartesianUniverses.EvalRen, CartesianUniverses.NbeRenLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import EvalRen NbeAgree NbeCperStat NbeRenLaws NfOfRen.
Import ListNotations.

(** A readback moves along a renaming. *)
Lemma crb_ren xi A rho delta c t : crb A rho delta c t -> crb A (cenv_ren xi rho) delta (cren xi c) (tm_ren xi t).
Proof.
  intros (m & Hm); exists m.
  change (readback m A (renv xi (cat rho m)) delta (vren xi (c m)) = Some (tm_ren xi t)).
  rewrite readback_vren, Hm; reflexivity.
Qed.

(** [ceval f] at the closure reads back to a normal form of [u] at [X]. *)
Definition gequiv_nf (T : ty) (f : tm) (B : ty) (rho : cenv) (delta : stage) (Gamma : list ty) (X : ty) (u : tm) : Prop :=
  exists t, crb (equiv T B) rho delta (ceval f rho delta) t /\ nf_of Gamma X u t.

Lemma gequiv_nf_read T f B rho delta Gamma X u t : cereg rho ->
  gequiv_nf T f B rho delta Gamma X u -> crb (equiv T B) rho delta (ceval f rho delta) t -> nf_of Gamma X u t.
Proof.
  intros Gr (t0 & Ct & Hn) Hc.
  rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 (creg_eval f _ delta Gr)) Hc Ct); exact Hn.
Qed.

Lemma gequiv_nf_eenv T f B rho rho' delta delta' Gamma X u : ceenv rho rho' -> seq delta delta' ->
  gequiv_nf T f B rho delta Gamma X u -> gequiv_nf T f B rho' delta' Gamma X u.
Proof.
  intros Er Ed (t & Ct & Hn); exists t; split; [| exact Hn].
  exact (crb_move _ _ _ _ _ _ _ _ Er Ed (comp_eq_eval _ _ _ _ _ Er Ed) Ct).
Qed.

Lemma gequiv_nf_ren xi T f B rho delta Gamma Delta X u : ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  gequiv_nf T f B rho delta Gamma X u ->
  gequiv_nf T f B (cenv_ren xi rho) delta Delta (ty_ren xi X) (tm_ren xi u).
Proof.
  intros Hxi HD (t & Ct & Hn); exists (tm_ren xi t); split; [| exact (nf_of_ren _ _ _ _ _ _ Hxi HD Hn)].
  exact (crb_move _ _ _ _ _ _ _ _ (ceenv_refl _) (seq_refl _) (comp_eq_ren_eval _ _ _ _) (crb_ren xi _ _ _ _ _ Ct)).
Qed.

(** It moves along related equivalences, which read back alike. *)
Theorem gequiv_nf_agree l T B E D T' B' E' D' R f f' Gamma X u : cereg E -> cereg E' ->
  teq l (equiv T B) E D (equiv T' B') E' D' R -> R (ceval f E D) (ceval f' E' D') ->
  gequiv_nf T f B E D Gamma X u <-> gequiv_nf T' f' B' E' D' Gamma X u.
Proof.
  intros G G' DA Hf.
  destruct (cper_crb l _ _ _ _ _ _ _ _ G G' (ex_intro _ _ DA) (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ G G' DA) Hf))
    as (t0 & C & C').
  split; intros (t & Ct & Hn).
  - exists t; split; [| exact Hn].
    rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ G) (proj1 (creg_eval f _ D G)) Ct C); exact C'.
  - exists t; split; [| exact Hn].
    rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ G') (proj1 (creg_eval f' _ D' G')) Ct C'); exact C.
Qed.

(** * Examples *)

(** The relation is what a reading at the closure gives of a normal form. *)
Example gequiv_nf_of T f B rho delta Gamma X u t :
  crb (equiv T B) rho delta (ceval f rho delta) t -> nf_of Gamma X u t -> gequiv_nf T f B rho delta Gamma X u.
Proof. intros C N; exact (ex_intro _ t (conj C N)). Qed.
