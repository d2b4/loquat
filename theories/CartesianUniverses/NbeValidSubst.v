(** Validity at every substitution of dimensions ([ckv],
    NbeKanValid.v) under semantic substitutions (NbeCsemSubst.v) in
    C4's completeness model, for the Kan predicate at every valid line
    (C4's Norm, part (n3d8g7b3), docs/plans/c4-norm.md). A substitution
    [σ] from [Γ] to [Δ] is semantic when it takes substitutions related
    at [Γ] to substitutions related at [Δ]. A pair valid at every
    substitution of dimensions stays so under a substitution semantic at
    every substitution of dimensions: the instance at one term,
    weakening, and context conversion. A
    substitution of terms leaves cofibrations alone, so it commutes with
    the right side's head ([ty_head_at]); a decoding stays a decoding,
    so the clauses against a decoding take the substitution in each
    component valid with itself and in the decoding's term, of a
    universe ([cuniv_tm_subst]), and the clauses at two Glue types off
    their cofibration take it under the cofibration, where it is still
    semantic, and the equivalences' equality by the closure of the
    semantic judgments of terms.

    Source: Written here, following C3's NbeValidSubst.v
    (CartesianCircle), with the cases of C4's [ckv] at the universes and
    at decodings, and C4's semantic judgments at a level. C3's file
    follows C2's NbeValidSubst.v (CartesianGlue), with the circle's case;
    C2's file follows C1c's NbeValidSubst.v (CartesianPiSigma), whose
    lemmas C2's restates for its [ckv], with its clauses at Glue types,
    for the Glue types of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.11 (p. 448); C1c's file follows the validity
    of substitutions of LogRel-Coq's logical relation (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), read in the completeness model of NbeSemJudg.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanValidDsubst,
    CartesianUniverses.NbeCsemSubst, CartesianUniverses.ComGlueLaws,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeKanValidDsubst NbeCsemSubst.
From Loquat.CartesianUniverses Require Import ComGlueLaws.
Import ListNotations.

(** * Validity under a semantic substitution *)

(** A substitution of terms commutes with the head under [φ]. *)
Lemma ty_head_at_subst phi sigma A : ty_head_at phi (ty_subst sigma A) = ty_subst sigma (ty_head_at phi A).
Proof.
  induction A as [| | | | a T IHT f B _ | | |]; cbn [ty_subst ty_head_at]; try reflexivity.
  destruct (decide phi a); [exact IHT | reflexivity].
Qed.

(** A term of a universe at every substitution of dimensions is one
    after a substitution that is semantic at every one. *)
Lemma cuniv_tm_subst phi Gamma sigma Delta t : csem_subst_dc phi Gamma sigma Delta ->
  cuniv_tm phi Delta t -> cuniv_tm phi Gamma (tm_subst sigma t).
Proof. intros S (j & Ht); exists j; exact (csem_tm_subst_dc _ _ _ _ _ _ (TU j) S Ht). Qed.

Lemma ckv_subst B : forall phi Gamma sigma Delta B', csem_subst_dc phi Gamma sigma Delta ->
  ckv phi Delta B B' -> ckv phi Gamma (ty_subst sigma B) (ty_subst sigma B').
Proof.
  induction B as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB | | j | t];
    intros phi Gamma sigma Delta B' S (H & K); (split; [exact (csem_ty_subst_dc _ _ _ _ _ _ S H) |]);
    cbn [ckv ty_subst] in K |- *; try exact I.
  8: exact (cuniv_tm_subst _ _ _ _ _ S K).
  all: rewrite ty_head_at_subst.
  1-4, 6, 7: destruct (ty_head_at phi B'); cbn [ty_subst]; try contradiction; try exact I;
    try exact (cuniv_tm_subst _ _ _ _ _ S K).
  1-4: assert (HA := IHA _ _ _ _ _ S (proj1 K)); split; [exact HA |];
    assert (SA : csem_subst_dc phi (ty_subst sigma A :: Gamma) (up sigma) (A :: Delta))
      by exact (csem_subst_dc_up _ _ _ _ _ S (fun zeta => csem_ty_wf_l _ _ _ _ (ckv_csv _ _ _ _ HA zeta))).
  1, 3: exact (IHB _ _ _ (A :: Delta) _ SA (proj2 K)).
  1, 2: exact (conj (IHB _ _ _ (A :: Delta) _ SA (proj1 (proj2 K))) (cuniv_tm_subst _ _ _ _ _ S (proj2 (proj2 K)))).
  1: exact (IHA _ _ _ _ _ (csem_subst_dc_dlift _ _ _ _ S) K).
  1: exact (conj (IHA _ _ _ _ _ (csem_subst_dc_dlift _ _ _ _ S) (proj1 K)) (cuniv_tm_subst _ _ _ _ _ S (proj2 K))).
  destruct (decide phi a) eqn:Ha.
  { exact (IHT _ _ _ _ _ S K). }
  pose proof (csem_subst_dc_le _ _ _ _ _ (cof_le_tl phi a) S) as Sa.
  destruct (ty_head_at phi B') as [| | | | a' T' f' B'' | | | t'] eqn:Eh; try contradiction; cbn [ty_subst].
  - destruct K as (E1 & E2 & KT & KB & Hf).
    split; [exact E1 |]; split; [exact E2 |]; split; [exact (IHT _ _ _ _ _ Sa KT) |].
    split; [exact (IHB _ _ _ _ _ S KB) |].
    rewrite <- ty_subst_equiv; exact (csem_tm_subst_dc _ _ _ _ _ _ _ Sa Hf).
  - destruct K as (KT & KB & Hf & Ht).
    split; [exact (IHT _ _ _ _ _ Sa KT) |]; split; [exact (IHB _ _ _ _ _ S KB) |].
    split; [| exact (cuniv_tm_subst _ _ _ _ _ S Ht)].
    rewrite <- ty_subst_equiv; exact (csem_tm_subst_dc _ _ _ _ _ _ _ Sa Hf).
Qed.

(** ** The instance at one term *)

Lemma csem_subst_one phi Gamma A u : csem_has_ty phi Gamma u A ->
  csem_subst phi Gamma (scons u var) (A :: Gamma).
Proof.
  intros ((HG & _) & H); split; [exact HG |]; intros delta tau rho tau' rho' Hs G G' E.
  split; [exact E | exact (H _ _ _ _ _ Hs G G' E)].
Qed.

(** ** A family at equal terms, and a substitution extended by a term *)

(** A semantic family at semantically equal terms. *)
Lemma csem_ty_subst1_eq phi Gamma A C C' u u' : csem_ty_eq phi (A :: Gamma) C C' ->
  csem_tm_eq phi Gamma u u' A -> csem_ty_eq phi Gamma (ty_subst1 u C) (ty_subst1 u' C').
Proof.
  intros HC Hu; destruct (csem_motive_scons _ _ _ _ _ HC) as (l & HC').
  split; [exact (proj1 (proj1 Hu)) |]; exists l; intros delta tau rho tau' rho' Hs G G' E.
  rewrite !ty_subst_subst1, !ty_subst1_up.
  exact (HC' _ _ _ _ _ _ _ Hs G G' E (proj2 Hu _ _ _ _ _ Hs G G' E)).
Qed.

(** A semantic substitution extended by a semantic term. *)
Lemma csem_subst_cons phi Gamma sigma Delta A u : csem_subst phi Gamma sigma Delta ->
  csem_has_ty phi Gamma u (ty_subst sigma A) -> csem_subst phi Gamma (scons u sigma) (A :: Delta).
Proof.
  intros (HG & H) Hu; split; [exact HG |]; intros delta tau rho tau' rho' Hs G G' E.
  split; [exact (H _ _ _ _ _ Hs G G' E) |].
  pose proof (proj2 Hu _ _ _ _ _ Hs G G' E) as P; rewrite ty_subst_comp in P; exact P.
Qed.

(** ** Weakening *)

Lemma csem_subst_wk phi Gamma A : csem_wf_ty phi Gamma A ->
  csem_subst phi (A :: Gamma) (fun k => var (S k)) Gamma.
Proof.
  intros HA; split; [exact (csem_ctx_cons _ _ _ (proj1 HA) HA) |].
  intros delta tau rho tau' rho' Hs G G' E; exact (proj1 E).
Qed.

(** ** Context conversion *)

Lemma csem_subst_conv phi Gamma A A' : csem_ty_eq phi Gamma A A' ->
  csem_subst phi (A' :: Gamma) var (A :: Gamma).
Proof.
  intros HA; pose proof (csem_ty_wf_r _ _ _ _ HA) as HA'; pose proof (proj1 HA') as HG.
  split; [exact (csem_ctx_cons _ _ _ HG HA') |].
  intros delta tau rho tau' rho' Hs G G' (E1 & E2); split; [exact E1 |].
  destruct HA as (_ & l & H).
  refine (proj2 (cper_teq _ _ _ _ _ _ _ _ _ G G (H _ _ _ _ _ Hs G G _)) E2).
  exact (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs) G G' E1).
Qed.

Corollary ckv_ctx_conv phi Gamma A A' B B' :
  (forall zeta, csem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A) (ty_dsubst zeta A')) ->
  ckv phi (A :: Gamma) B B' -> ckv phi (A' :: Gamma) B B'.
Proof.
  intros HA K; rewrite <- (ty_subst_id B), <- (ty_subst_id B').
  refine (ckv_subst _ _ _ _ _ _ _ K); intros zeta.
  refine (csem_subst_sext _ _ _ _ _ _ (csem_subst_conv _ _ _ _ (HA zeta))); intros n; reflexivity.
Qed.
