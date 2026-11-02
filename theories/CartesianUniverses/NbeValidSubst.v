(** Semantic substitutions for C4's completeness model, and validity
    at every substitution of dimensions ([ckv], NbeKanValid.v) under
    them, for the Kan predicate at every valid line (C4's Norm, part
    (n3d8g7b3), docs/plans/c4-norm.md). A substitution [σ] from [Γ] to
    [Δ] is semantic when it takes substitutions related at [Γ] to
    substitutions related at [Δ]; the semantic judgments of types and
    terms are closed under it by composition of substitutions, at the
    level the judgment chose, without evaluating a substituted term. A
    pair valid at every substitution of dimensions stays so under a
    substitution semantic at every substitution of dimensions: the
    instance at one term, weakening, and context conversion. A
    substitution of terms leaves cofibrations alone, so it commutes with
    the right side's head ([ty_head_at]); a decoding stays a decoding,
    so the clauses against a decoding take the substitution in each
    component valid with itself, and the clauses at two Glue types off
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
    CartesianUniverses.NbeSemMotive, CartesianUniverses.ComGlueLaws,
    CartesianUniverses.ContextLaws, CartesianUniverses.SubstLaws,
    CartesianUniverses.SyntaxLaws, CartesianInterval.Decision,
    CartesianInterval.InstanceLaws, CartesianInterval.Stability,
    CartesianInterval.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianInterval Require Syntax InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanValidDsubst.
From Loquat.CartesianUniverses Require Import NbeSemMotive ComGlueLaws ContextLaws SubstLaws SyntaxLaws.
Import ListNotations.

(** * Semantic substitutions *)

(** [σ] takes substitutions related at [Γ] to substitutions related at
    [Δ], at each stage that satisfies [φ]. *)
Definition csem_subst (phi : list cof) (Gamma : list ty) (sigma : nat -> tm) (Delta : list ty) : Prop :=
  csem_ctx phi Gamma /\
  forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
    csub_per Gamma delta tau rho tau' rho' ->
    csub_per Delta delta (fun k => tm_subst tau (sigma k)) rho (fun k => tm_subst tau' (sigma k)) rho'.

(** Related substitutions along pointwise equal substitutions. *)
Lemma csub_per_sext Gamma delta tau1 tau2 rho tau1' tau2' rho' :
  (forall n, tau1 n = tau2 n) -> (forall n, tau1' n = tau2' n) ->
  csub_per Gamma delta tau1 rho tau1' rho' -> csub_per Gamma delta tau2 rho tau2' rho'.
Proof.
  revert tau1 tau2 tau1' tau2'; induction Gamma as [| A Gamma IH];
    intros tau1 tau2 tau1' tau2' E E' H; [exact I |].
  destruct H as (H1 & H2); split.
  - apply (IH (stl tau1) _ (stl tau1')); [intros n; apply E | intros n; apply E' | exact H1].
  - simpl; rewrite <- (ty_subst_ext A (stl tau1) (stl tau2)), <- E, <- E'; [exact H2 |].
    intros n; apply E.
Qed.

Lemma csem_subst_sext phi Gamma sigma sigma' Delta : (forall n, sigma n = sigma' n) ->
  csem_subst phi Gamma sigma Delta -> csem_subst phi Gamma sigma' Delta.
Proof.
  intros E (HG & H); split; [exact HG |]; intros delta tau rho tau' rho' Hs G G' S.
  refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ (H _ _ _ _ _ Hs G G' S)); intros n; now rewrite E.
Qed.

(** The semantic judgments of types under a semantic substitution. *)
Lemma csem_ty_subst phi Gamma sigma Delta A B :
  csem_subst phi Gamma sigma Delta -> csem_ty_eq phi Delta A B ->
  csem_ty_eq phi Gamma (ty_subst sigma A) (ty_subst sigma B).
Proof.
  intros (HG & Hs) (_ & l & H); split; [exact HG |]; exists l.
  intros delta tau rho tau' rho' Hd G G' E; rewrite !ty_subst_comp.
  exact (H _ _ _ _ _ Hd G G' (Hs _ _ _ _ _ Hd G G' E)).
Qed.

(** The semantic judgments of terms under a semantic substitution. *)
Lemma csem_tm_subst phi Gamma sigma Delta t u A :
  csem_subst phi Gamma sigma Delta -> csem_tm_eq phi Delta t u A ->
  csem_tm_eq phi Gamma (tm_subst sigma t) (tm_subst sigma u) (ty_subst sigma A).
Proof.
  intros S (HA & H); split; [exact (csem_ty_subst _ _ _ _ _ _ S HA) |].
  destruct S as (_ & Hs); intros delta tau rho tau' rho' Hd G G' E; rewrite ty_subst_comp, !tm_subst_comp.
  exact (H _ _ _ _ _ Hd G G' (Hs _ _ _ _ _ Hd G G' E)).
Qed.

(** A semantic substitution under hypotheses is one under any that
    entail them. *)
Lemma csem_subst_le psi phi Gamma sigma Delta : cof_le psi phi ->
  csem_subst phi Gamma sigma Delta -> csem_subst psi Gamma sigma Delta.
Proof.
  intros Hle (HG & H); split; [exact (csem_ctx_le _ _ _ Hle HG) |].
  intros delta tau rho tau' rho' Hs; exact (H _ _ _ _ _ (InstanceLaws.sat_cof_le _ _ _ Hle Hs)).
Qed.

(** The lifted substitution, at a domain valid after substitution. *)
Lemma csem_subst_up phi Gamma sigma Delta A :
  csem_subst phi Gamma sigma Delta -> csem_wf_ty phi Gamma (ty_subst sigma A) ->
  csem_subst phi (ty_subst sigma A :: Gamma) (up sigma) (A :: Delta).
Proof.
  intros (HG & H) HA; split; [exact (csem_ctx_cons _ _ _ HG HA) |].
  intros delta tau rho tau' rho' Hs G G' (E1 & E2); split.
  - refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ (H _ _ _ _ _ Hs G G' E1));
      intros n; unfold stl, up, scons; rewrite tm_subst_ren; reflexivity.
  - cbn [stl up scons]; rewrite (ty_subst_ext A _ (fun n => tm_subst (stl tau) (sigma n)))
      by (intros n; unfold stl, up, scons; rewrite tm_subst_ren; reflexivity).
    rewrite <- ty_subst_comp; exact E2.
Qed.

(** * At every substitution of dimensions *)

Definition csem_subst_dc (phi : list cof) (Gamma : list ty) (sigma : nat -> tm) (Delta : list ty) : Prop :=
  forall zeta, csem_subst (map (csubst zeta) phi) (dctx zeta Gamma) (fun k => tm_dsubst zeta (sigma k))
    (dctx zeta Delta).

Lemma csem_ty_subst_dc phi Gamma sigma Delta A A' : csem_subst_dc phi Gamma sigma Delta ->
  (forall zeta, csem_ty_eq (map (csubst zeta) phi) (dctx zeta Delta) (ty_dsubst zeta A) (ty_dsubst zeta A')) ->
  forall zeta, csem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma)
    (ty_dsubst zeta (ty_subst sigma A)) (ty_dsubst zeta (ty_subst sigma A')).
Proof. intros S H zeta; rewrite !ty_dsubst_subst; exact (csem_ty_subst _ _ _ _ _ _ (S zeta) (H zeta)). Qed.

Lemma csem_tm_subst_dc phi Gamma sigma Delta t u A : csem_subst_dc phi Gamma sigma Delta ->
  (forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Delta) (tm_dsubst zeta t) (tm_dsubst zeta u)
    (ty_dsubst zeta A)) ->
  forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma)
    (tm_dsubst zeta (tm_subst sigma t)) (tm_dsubst zeta (tm_subst sigma u)) (ty_dsubst zeta (ty_subst sigma A)).
Proof.
  intros S H zeta; rewrite !tm_dsubst_subst, ty_dsubst_subst; exact (csem_tm_subst _ _ _ _ _ _ _ (S zeta) (H zeta)).
Qed.

Lemma csem_subst_dc_le psi phi Gamma sigma Delta : cof_le psi phi ->
  csem_subst_dc phi Gamma sigma Delta -> csem_subst_dc psi Gamma sigma Delta.
Proof. intros Hle S zeta; exact (csem_subst_le _ _ _ _ _ (cof_le_csubst _ _ zeta Hle) (S zeta)). Qed.

Lemma csem_subst_dc_up phi Gamma sigma Delta A : csem_subst_dc phi Gamma sigma Delta ->
  (forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta (ty_subst sigma A))) ->
  csem_subst_dc phi (ty_subst sigma A :: Gamma) (up sigma) (A :: Delta).
Proof.
  intros S HA zeta; simpl; specialize (HA zeta); rewrite ty_dsubst_subst in HA |- *.
  refine (csem_subst_sext _ _ _ _ _ _ (csem_subst_up _ _ _ _ _ (S zeta) HA)).
  intros [| n]; [reflexivity |]; symmetry; apply tm_dsubst_ren.
Qed.

Lemma csem_subst_dc_dlift phi Gamma sigma Delta : csem_subst_dc phi Gamma sigma Delta ->
  csem_subst_dc (cshift_ctx phi) (dshift_ctx Gamma) (dlift sigma) (dshift_ctx Delta).
Proof.
  intros S zeta; set (z := fun n => dsubst zeta (dshift n)).
  assert (Ec : map (csubst zeta) (cshift_ctx phi) = map (csubst z) phi).
  { unfold cshift_ctx, cshift; rewrite map_map; apply map_ext; intros a; apply Syntax.csubst_comp. }
  rewrite Ec, <- (dctx_dshift Gamma), <- (dctx_dshift Delta), (dctx_comp dshift zeta Gamma),
    (dctx_comp dshift zeta Delta).
  refine (csem_subst_sext _ _ _ _ _ _ (S z)); intros n; unfold dlift, tm_dshift.
  symmetry; apply tm_dsubst_comp.
Qed.

(** * Validity under a semantic substitution *)

(** A substitution of terms commutes with the head under [φ]. *)
Lemma ty_head_at_subst phi sigma A : ty_head_at phi (ty_subst sigma A) = ty_subst sigma (ty_head_at phi A).
Proof.
  induction A as [| | | | a T IHT f B _ | | |]; cbn [ty_subst ty_head_at]; try reflexivity.
  destruct (decide phi a); [exact IHT | reflexivity].
Qed.

Lemma ckv_subst B : forall phi Gamma sigma Delta B', csem_subst_dc phi Gamma sigma Delta ->
  ckv phi Delta B B' -> ckv phi Gamma (ty_subst sigma B) (ty_subst sigma B').
Proof.
  induction B as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB | | j | t];
    intros phi Gamma sigma Delta B' S (H & K); (split; [exact (csem_ty_subst_dc _ _ _ _ _ _ S H) |]);
    cbn [ckv ty_subst] in K |- *; try exact I; rewrite ty_head_at_subst.
  1-4, 6, 7: destruct (ty_head_at phi B'); cbn [ty_subst]; try contradiction; try exact I;
    try (assert (HA := IHA _ _ _ _ _ S (proj1 K)); split; [exact HA |];
      refine (IHB _ _ _ (A :: Delta) _ _ (proj2 K));
      exact (csem_subst_dc_up _ _ _ _ _ S (fun zeta => csem_ty_wf_l _ _ _ _ (ckv_csv _ _ _ _ HA zeta))));
    exact (IHA _ _ _ _ _ (csem_subst_dc_dlift _ _ _ _ S) K).
  destruct (decide phi a) eqn:Ha.
  { exact (IHT _ _ _ _ _ S K). }
  pose proof (csem_subst_dc_le _ _ _ _ _ (cof_le_tl phi a) S) as Sa.
  destruct (ty_head_at phi B') as [| | | | a' T' f' B'' | | | t'] eqn:Eh; try contradiction; cbn [ty_subst].
  - destruct K as (E1 & E2 & KT & KB & Hf).
    split; [exact E1 |]; split; [exact E2 |]; split; [exact (IHT _ _ _ _ _ Sa KT) |].
    split; [exact (IHB _ _ _ _ _ S KB) |].
    rewrite <- ty_subst_equiv; exact (csem_tm_subst_dc _ _ _ _ _ _ _ Sa Hf).
  - destruct K as (KT & KB & Hf).
    split; [exact (IHT _ _ _ _ _ Sa KT) |]; split; [exact (IHB _ _ _ _ _ S KB) |].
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
