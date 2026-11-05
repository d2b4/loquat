(** The Kan predicate of C4's completeness model stated over a family
    of derivations (C4's Norm, part (n3d8g7c5b1), docs/plans/c4-norm.md):
    [ckan_rel E] is NbeKan.v's [ckan_at l] with the derivations [E] in
    place of [cteq l], and their relations [eper E] in place of [cper],
    which ranges over every level. The relation at a universe is
    defined from one level's derivations alone ([urel] in NbePer.v), so
    it can state [ckan_rel] but not [ckan_at]; the decision of
    2026-11-05 on how part (n3d8g7c5b) reaches the predicate at the
    decodings of codes makes it a clause of that relation. At the
    derivations of a level, [ckan_rel] is [ckan_at] at that level
    ([ckan_rel_iff]), by NbeCtx.v's [cper_iff]. The definitions are in
    NbeKanClause.v, before the relation, which states the clause.

    Source: Written here, for C4's relations; C3's universe-free model
    has no counterpart.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKan,
    CartesianUniverses.NbeLineInstance, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeKan.
From Loquat.CartesianUniverses Require Import NbeLineInstance.
Import ListNotations.

(** * At the derivations of a level *)

Lemma eper_cper l A rho delta c c' : eper (teq l) A rho delta c c' -> cper A rho delta c c'.
Proof. intros (R & D & H); exists l, R; split; [exact D | exact H]. Qed.

(** Where the closure has a derivation at [l], [cper] at it is
    [eper (teq l)]. *)
Lemma cper_eper l A rho delta A' rho' delta' c c' : cereg rho -> cereg rho' ->
  cteq l A rho delta A' rho' delta' -> cper A rho delta c c' -> eper (teq l) A rho delta c c'.
Proof.
  intros G G' (R & D) H; exists R; split; [exact (teq_refl_lvl _ _ _ _ _ _ _ _ G G' D) |].
  exact (proj1 (cper_iff _ _ _ _ _ _ _ _ c c' G G' D) H).
Qed.

(** [ckan_at l] is [ckan_rel (teq l)]. *)
Theorem ckan_rel_iff l A A' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l A A' rho rho' delta <-> ckan_rel (teq l) A A' rho rho' delta.
Proof.
  intros G G'.
  assert (Gs : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, G).
  assert (Gs' : forall sigma, cereg (cenv_shift sigma rho')) by (intros; apply cereg_shift, G').
  split; intros K r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb;
    assert (HA0 : forall x, cteq l A rho (dscons x delta) A' rho' (dscons x delta))
      by (intros x; exact (cteq_line_dvar _ _ _ _ _ _ _ G G' (HA dvar x))).
  - destruct (K r r1 r' r1' a a' t t' b b' Er Er' Ea HA (eper_cper _ _ _ _ _ _ Hb)
      (fun sigma x Ha => eper_cper _ _ _ _ _ _ (Ht sigma x Ha))
      (fun sigma Ha => eper_cper _ _ _ _ _ _ (Htb sigma Ha))) as (P & Q & S).
    split; [| split].
    + exact (cper_eper _ _ _ _ _ _ _ _ _ G G' (HA0 _) P).
    + intros Ha; exact (cper_eper _ _ _ _ _ _ _ _ _ G G' (HA0 _) (Q Ha)).
    + intros E; exact (cper_eper _ _ _ _ _ _ _ _ _ G G' (HA0 _) (S E)).
  - destruct (K r r1 r' r1' a a' t t' b b' Er Er' Ea HA
      (cper_eper _ _ _ _ _ _ _ _ _ G G' (HA0 _) Hb)
      (fun sigma x Ha => cper_eper _ _ _ _ _ _ _ _ _ (Gs _) (Gs' _) (HA sigma x) (Ht sigma x Ha))
      (fun sigma Ha => cper_eper _ _ _ _ _ _ _ _ _ (Gs _) (Gs' _) (HA _ _) (Htb sigma Ha)))
      as (P & Q & S).
    split; [| split].
    + exact (eper_cper _ _ _ _ _ _ P).
    + intros Ha; exact (eper_cper _ _ _ _ _ _ (Q Ha)).
    + intros E; exact (eper_cper _ _ _ _ _ _ (S E)).
Qed.
