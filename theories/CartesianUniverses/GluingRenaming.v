(** The readings of C4's gluing family (Gluing.v) are closed under
    renaming of term variables into a well-formed context: the clause at
    the circle, the relation to a normal form and a type's reading at the
    renamed environment. The family's own closure under renaming reads
    them. Part (n4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingRenaming.v and
    GluingTypesRen.v (CartesianCircle), with the reading [tyof] renamed by
    [nbety_ren] (NfOfNbe.v) and [nf_of_ren] (NfOfRen.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.Gluing, CartesianUniverses.NfOfNbe,
    CartesianUniverses.NfOfRen, CartesianUniverses.NbeRenLaws,
    CartesianUniverses.EvalRen, CartesianUniverses.RenLaws, CartesianUniverses.Renaming,
    CartesianUniverses.ContextLaws, CartesianUniverses.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export Gluing.
From Loquat.CartesianUniverses Require Import NfOfNbe NfOfRen NbeRenLaws EvalRen
  RenLaws Renaming ContextLaws SyntaxLaws.
Import ListNotations.

(** * Readings *)

Lemma gs1_head_ren xi t : gs1_head t -> gs1_head (tm_ren xi t).
Proof.
  destruct t; cbn; try easy.
  match goal with |- context [ty_ren _ ?A] => destruct A; cbn; easy end.
Qed.

(** The clause at the circle, by induction on it. *)
Lemma gs1_ren Delta u c : gs1 Delta u c -> forall xi Delta',
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' -> gs1 Delta' (tm_ren xi u) (cren xi c).
Proof.
  induction 1 as [Delta u c t Hc Ht Hu | Delta u c r r' a a0 t' b Hc Ha E1 E2 Hu _ IHt _ IHw];
    intros xi Delta' Hxi HD.
  - exact (gs1_nf _ _ _ _ (crnf_ren _ _ _ Hc) (gs1_head_ren xi _ Ht) (nf_of_ren _ _ _ _ _ _ Hxi HD Hu)).
  - apply (gs1_hcom _ _ _ _ _ _ _ (tm_ren xi t') (tm_ren xi b) (chcom_ren _ _ _ _ _ Hc) Ha E1 E2
      (tm_eq_ren _ _ _ _ _ _ _ Hxi HD Hu)).
    + intros sigma Hs; rewrite tm_dsubst_ren.
      refine (gs1_ext _ _ _ (IHt sigma Hs xi _ (ren_ok_dsubst sigma _ _ _ (ren_ok_dshift _ _ _ Hxi))
        (wf_ctx_dsubst sigma _ (wf_ctx_dshift _ _ HD))) _ _).
      exact (proj1 (comp_eq_tube_base_ren _ _ _)).
    + intros sigma; rewrite tm_dsubst_ren.
      refine (gs1_ext _ _ _ (IHw sigma xi _ (ren_ok_dsubst sigma _ _ _ Hxi) (wf_ctx_dsubst sigma _ HD)) _ _).
      exact (proj2 (comp_eq_tube_base_ren _ _ _)).
Qed.

Lemma rnormal_ren xi a : rnormal a -> rnormal (rd_ren xi a).
Proof. destruct a; cbn; easy. Qed.

Lemma gnf_ren xi Gamma Delta T u c : ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  gnf Gamma T u c -> gnf Delta (ty_ren xi T) (tm_ren xi u) (cren xi c).
Proof.
  intros Hxi HD H m; destruct (H m) as [Hn Ht]; split; [exact (rnormal_ren xi _ Hn) |].
  intros t Hr; unfold cren, vren in Hr; rewrite rnfo_ren in Hr.
  destruct (rnfo (c m dvar)) as [t0 |]; cbn in Hr; [| discriminate].
  injection Hr as <-; exact (nf_of_ren _ _ _ _ _ _ Hxi HD (Ht t0 eq_refl)).
Qed.

Lemma tyof_ren xi A rho delta Gamma Delta T : ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  tyof A rho delta Gamma T -> tyof A (cenv_ren xi rho) delta Delta (ty_ren xi T).
Proof.
  intros Hxi HD (N & (m & Hm) & HN & Hb); exists (ty_ren xi N); split; [| split].
  - exists m; change (readback_ty m A (renv xi (cat rho m)) delta = Some (ty_ren xi N)).
    rewrite readback_ty_renv, Hm; reflexivity.
  - exact (proj1 (proj2 (proj2 nf_of_ren_all)) _ _ _ HN _ _ Hxi HD).
  - exact (nbety_ren _ _ _ _ _ Hxi (nfty_of_wf _ _ _ HN) Hb).
Qed.

(** * Examples *)

(** A term with no variables stays related to its normal form under a weakening. *)
Example gnf_true_ren : gnf [TBool] (ty_ren S TBool) (tm_ren S ttrue) (cren S (fun _ _ => RNf ttrue)).
Proof.
  apply (gnf_ren S [] [TBool]).
  - intros n T Hn; inversion Hn.
  - apply C_cons; [apply C_nil | apply W_bool, C_nil].
  - intros m; split; [exact I |]; intros t Ht; injection Ht as <-; exact nf_of_true.
Qed.
