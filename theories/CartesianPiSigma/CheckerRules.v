(** The cases of C1c's type checker for the eliminations ([app],
    [fst], [snd], path application and [com]), path abstraction, and
    the introductions that are only checked: [λ], pairs, [abort] and
    systems.

    Source: Written here, following C1b's [Checker.v], [CheckerSound.v]
    and [CheckerComplete.v] (CartesianPaths), for the rules of
    [Typing.v], which follow Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §§2.4–2.13. An elimination infers its head's
    type and reads its parts from it, which is complete since equal
    types of a binding or path head have equal parts (Inversion.v).
    Departures from C1b: [λ] and pairs carry no types in C1c, so they
    are checked, never inferred; a system is checked only, where C1b
    infers its type by gluing its sides' types.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.CheckerCases,
    CartesianPiSigma.TypingInversion, CartesianPiSigma.CofStability,
    CartesianPiSigma.Renaming, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianPiSigma Require Export CheckerCases.
From Loquat.CartesianPiSigma Require Import TypingInversion CofStability Renaming.
Import ListNotations.

(** * Eliminations *)

Definition infer_app t u : infers t -> checks u -> infers (app t u).
Proof.
  intros it cu phi Gamma HG.
  destruct (it _ _ HG) as [[T HTp] | N];
    [| right; intros X (Y & (A & B & Ht & _) & _)%has_ty_inv; exact (N _ Ht)].
  pose proof (proj1 HTp) as HT; pose proof (proj2 HTp) as Hp.
  destruct (pi_view T) as [(A & B & ->) | NP].
  - pose proof (proj1 (wf_pi_inv _ _ _ _ (has_ty_wf_ty _ _ _ _ HT))) as HA.
    destruct (cu _ _ A HG HA) as [Hu | N].
    + left; exists (ty_subst1 u B); split; [exact (T_app _ _ _ _ _ _ HT Hu) |].
      intros X (Y & (A' & B' & Ht & Hu' & ->) & E)%has_ty_inv.
      destruct (pi_inj _ _ _ _ _ _ (Hp _ Ht)) as [EA EB].
      exact (TE_trans _ _ _ _ _ (ty_eq_subst1 _ _ _ _ _ _ HG EB Hu) E).
    + right; intros X (Y & (A' & B' & Ht & Hu' & _) & _)%has_ty_inv.
      destruct (pi_inj _ _ _ _ _ _ (Hp _ Ht)) as [EA _].
      exact (N (T_conv _ _ _ _ _ Hu' (TE_sym _ _ _ _ EA))).
  - destruct (entails_dec phi cbot) as [Hbot | Hc].
    + destruct (cu _ _ TBool HG (W_bool _ _ HG)) as [Hu | N].
      * left; exists TBool; apply principal_absurd; [exact Hbot |].
        exact (T_app _ _ _ TBool _ _ (has_ty_absurd _ _ _ _ _ Hbot HT (wf_pi_bool _ _ HG)) Hu).
      * right; intros X (Y & (A' & B' & Ht & Hu' & _) & _)%has_ty_inv.
        exact (N (has_ty_absurd _ _ _ _ _ Hbot Hu' (W_bool _ _ HG))).
    + right; intros X (Y & (A' & B' & Ht & _) & _)%has_ty_inv.
      destruct (eq_pi_head _ _ _ _ _ Hc (Hp _ Ht)) as (A1 & B1 & E); exact (NP _ _ E).
Defined. (* computes: a decider, run by reduction *)

Definition infer_fst t : infers t -> infers (fst t).
Proof.
  intros it phi Gamma HG.
  destruct (it _ _ HG) as [[T HTp] | N];
    [| right; intros X (Y & (B & Ht) & _)%has_ty_inv; exact (N _ Ht)].
  pose proof (proj1 HTp) as HT; pose proof (proj2 HTp) as Hp.
  destruct (sigma_view T) as [(A & B & ->) | NS].
  - left; exists A; split; [exact (T_fst _ _ _ _ _ HT) |].
    intros X (Y & (B' & Ht) & E)%has_ty_inv.
    exact (TE_trans _ _ _ _ _ (proj1 (sigma_inj _ _ _ _ _ _ (Hp _ Ht))) E).
  - destruct (entails_dec phi cbot) as [Hbot | Hc].
    + left; exists TBool; apply principal_absurd; [exact Hbot |].
      exact (T_fst _ _ _ TBool _ (has_ty_absurd _ _ _ _ _ Hbot HT (wf_sigma_bool _ _ HG))).
    + right; intros X (Y & (B & Ht) & _)%has_ty_inv.
      destruct (eq_sigma_head _ _ _ _ _ Hc (Hp _ Ht)) as (A1 & B1 & E); exact (NS _ _ E).
Defined. (* computes: a decider, run by reduction *)

Definition infer_snd t : infers t -> infers (snd t).
Proof.
  intros it phi Gamma HG.
  destruct (it _ _ HG) as [[T HTp] | N];
    [| right; intros X (Y & (A & B & Ht & _) & _)%has_ty_inv; exact (N _ Ht)].
  pose proof (proj1 HTp) as HT; pose proof (proj2 HTp) as Hp.
  destruct (sigma_view T) as [(A & B & ->) | NS].
  - left; exists (ty_subst1 (fst t) B); split; [exact (T_snd _ _ _ _ _ HT) |].
    intros X (Y & (A' & B' & Ht & ->) & E)%has_ty_inv.
    destruct (sigma_inj _ _ _ _ _ _ (Hp _ Ht)) as [_ EB].
    exact (TE_trans _ _ _ _ _ (ty_eq_subst1 _ _ _ _ _ _ HG EB (T_fst _ _ _ _ _ HT)) E).
  - destruct (entails_dec phi cbot) as [Hbot | Hc].
    + left; exists TBool; apply principal_absurd; [exact Hbot |].
      exact (T_snd _ _ TBool TBool _ (has_ty_absurd _ _ _ _ _ Hbot HT (wf_sigma_bool _ _ HG))).
    + right; intros X (Y & (A & B & Ht & _) & _)%has_ty_inv.
      destruct (eq_sigma_head _ _ _ _ _ Hc (Hp _ Ht)) as (A1 & B1 & E); exact (NS _ _ E).
Defined. (* computes: a decider, run by reduction *)

Definition infer_papp t r : infers t -> infers (papp t r).
Proof.
  intros it phi Gamma HG.
  destruct (it _ _ HG) as [[T HTp] | N];
    [| right; intros X (Y & (A & a0 & a1 & Ht & _) & _)%has_ty_inv; exact (N _ Ht)].
  pose proof (proj1 HTp) as HT; pose proof (proj2 HTp) as Hp.
  destruct (path_view T) as [(A & a0 & a1 & ->) | NP].
  - left; exists (ty_dsubst1 r A); split; [exact (T_papp _ _ _ _ _ _ _ HT) |].
    intros X (Y & (A' & b0 & b1 & Ht & ->) & E)%has_ty_inv.
    refine (TE_trans _ _ _ _ _ _ E).
    destruct (ty_eq_inv _ _ _ _ (Hp _ Ht)) as [Hbot | (EA & _)]; [| now apply ty_eq_dsubst1].
    pose proof (has_ty_wf_ty _ _ _ _ HT) as (HA & _)%wf_path_inv.
    pose proof (has_ty_wf_ty _ _ _ _ Ht) as (HA' & _)%wf_path_inv.
    apply TE_absurd; [exact Hbot | apply wf_ty_dsubst1, HA | apply wf_ty_dsubst1, HA'].
  - destruct (entails_dec phi cbot) as [Hbot | Hc].
    + left; exists TBool; apply principal_absurd; [exact Hbot |].
      exact (T_papp _ _ TBool ttrue ttrue _ r
               (has_ty_absurd _ _ _ _ _ Hbot HT (wf_path_bool _ _ HG))).
    + right; intros X (Y & (A & a0 & a1 & Ht & _) & _)%has_ty_inv.
      destruct (eq_path_head _ _ _ _ _ _ Hc (Hp _ Ht)) as (A1 & b0 & b1 & E); exact (NP _ _ _ E).
Defined. (* computes: a decider, run by reduction *)

Definition infer_com A r r' a t b :
  forms A -> checks t -> checks b -> infers (com A r r' a t b).
Proof.
  intros fA ct cb phi Gamma HG; pose proof (wf_ctx_dshift _ _ HG) as HG'.
  destruct (fA _ _ HG') as [HA | N];
    [| right; intros X H; apply com_inv in H; destruct H as (? & ? & ? & ?); tauto].
  destruct (ct (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) A (wf_ctx_cof_weaken _ _ _ HG')
              (wf_ty_cof_cons _ _ _ _ HA)) as [Ht | N];
    [| right; intros X H; apply com_inv in H; destruct H as (? & ? & ? & ?); tauto].
  destruct (cb _ _ (ty_dsubst1 r A) HG (wf_ty_dsubst1 _ _ _ r HA)) as [Hb | N];
    [| right; intros X H; apply com_inv in H; destruct H as (? & ? & ? & ?); tauto].
  destruct (tm_eq_hyp_dec (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)
              (wf_ty_cof_cons _ _ _ _ (wf_ty_dsubst1 _ _ _ r HA))
              (has_ty_dsubst1 (a :: phi) _ _ _ r Ht) (has_ty_cof_weaken _ _ _ _ _ Hb))
    as [E | N]; [| right; intros X H; apply com_inv in H; destruct H as (? & ? & ? & ?); tauto].
  left; exists (ty_dsubst1 r' A); split; [now apply T_com |].
  intros X (Y & [_ ->] & E')%has_ty_inv; exact E'.
Defined. (* computes: a decider, run by reduction *)

(** * Path abstraction *)

Definition infer_plam t : infers t -> infers (plam t).
Proof.
  intros it phi Gamma HG.
  destruct (it _ _ (wf_ctx_dshift _ _ HG)) as [[A HAp] | N];
    [| right; intros X (Y & (A & a0 & a1 & _ & Ht & _) & _)%has_ty_inv; exact (N _ Ht)].
  pose proof (proj1 HAp) as HA; pose proof (proj2 HAp) as Hp.
  left; exists (TPath A (tm_dsubst1 d0 t) (tm_dsubst1 d1 t)); split.
  - apply T_plam; [exact HA | apply E_refl, has_ty_dsubst1, HA | apply E_refl, has_ty_dsubst1, HA].
  - intros X (Y & (A' & a0 & a1 & -> & Ht & E0 & E1) & E)%has_ty_inv.
    refine (TE_trans _ _ _ _ _ (TE_path _ _ _ _ _ _ _ _ (Hp _ Ht) _ _) E).
    + apply (E_conv _ _ _ _ (ty_dsubst1 d0 A')); [exact E0 |].
      apply ty_eq_dsubst1, TE_sym, Hp, Ht.
    + apply (E_conv _ _ _ _ (ty_dsubst1 d1 A')); [exact E1 |].
      apply ty_eq_dsubst1, TE_sym, Hp, Ht.
Defined. (* computes: a decider, run by reduction *)

Definition check_plam t : checks t -> checks (plam t).
Proof.
  intros ct phi Gamma A HG HA; pose proof (wf_ctx_dshift _ _ HG) as HG'.
  destruct (path_view A) as [(A1 & a0 & a1 & ->) | NP].
  - pose proof (proj1 (wf_path_inv _ _ _ _ _ HA)) as HA1.
    pose proof (proj1 (proj2 (wf_path_inv _ _ _ _ _ HA))) as H0.
    pose proof (proj2 (proj2 (wf_path_inv _ _ _ _ _ HA))) as H1.
    destruct (ct _ _ A1 HG' HA1) as [Ht | N];
      [| right; intros H; exact (N (proj1 (plam_inv _ _ _ _ _ _ H)))].
    destruct (tm_eq_hyp_dec phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A1)
                (wf_ty_dsubst1 _ _ _ _ HA1) (has_ty_dsubst1 _ _ _ _ _ Ht) H0) as [E0 | N];
      [| right; intros H; exact (N (proj1 (proj2 (plam_inv _ _ _ _ _ _ H))))].
    destruct (tm_eq_hyp_dec phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A1)
                (wf_ty_dsubst1 _ _ _ _ HA1) (has_ty_dsubst1 _ _ _ _ _ Ht) H1) as [E1 | N];
      [left; now apply T_plam |].
    right; intros H; exact (N (proj2 (proj2 (plam_inv _ _ _ _ _ _ H)))).
  - destruct (entails_dec phi cbot) as [Hbot | Hc].
    + destruct (ct _ _ TBool HG' (W_bool _ _ HG')) as [Ht | N].
      * left; apply (has_ty_absurd _ _ _ (TPath TBool (tm_dsubst1 d0 t) (tm_dsubst1 d1 t)));
          [exact Hbot | | exact HA].
        apply T_plam; [exact Ht | |]; apply E_refl, has_ty_dsubst1, Ht.
      * right; intros (Y & (A' & b0 & b1 & _ & Ht & _) & _)%has_ty_inv.
        exact (N (has_ty_absurd _ _ _ _ _ (entails_cshift_bot _ Hbot) Ht (W_bool _ _ HG'))).
    + right; intros (Y & (A' & b0 & b1 & -> & _) & E)%has_ty_inv.
      destruct (eq_path_head _ _ _ _ _ _ Hc (TE_sym _ _ _ _ E)) as (A1 & c0 & c1 & E').
      exact (NP _ _ _ E').
Defined. (* computes: a decider, run by reduction *)

(** * Introductions checked *)

Definition check_lam t : checks t -> checks (lam t).
Proof.
  intros ct phi Gamma A HG HA.
  assert (Hpi : forall A1 B1, wf_ty phi Gamma (TPi A1 B1) -> checked phi Gamma (lam t) (TPi A1 B1)).
  { intros A1 B1 HAB; pose proof (proj1 (wf_pi_inv _ _ _ _ HAB)) as HA1.
    pose proof (proj2 (wf_pi_inv _ _ _ _ HAB)) as HB1.
    destruct (ct _ _ B1 (C_cons _ _ _ HG HA1) HB1) as [Ht | N]; [left; now apply T_lam |].
    right; intros H; exact (N (lam_inv _ _ _ _ _ H)). }
  destruct (pi_view A) as [(A1 & B1 & ->) | NP]; [exact (Hpi _ _ HA) |].
  destruct (entails_dec phi cbot) as [Hbot | Hc].
  - exact (checked_absurd _ _ _ _ _ Hbot (wf_pi_bool _ _ HG) HA (Hpi _ _ (wf_pi_bool _ _ HG))).
  - right; intros (Y & (A' & B' & -> & _) & E)%has_ty_inv.
    destruct (eq_pi_head _ _ _ _ _ Hc (TE_sym _ _ _ _ E)) as (A1 & B1 & E'); exact (NP _ _ E').
Defined. (* computes: a decider, run by reduction *)

Definition check_pair u v : checks u -> checks v -> checks (pair u v).
Proof.
  intros cu cv phi Gamma A HG HA.
  assert (Hsig : forall A1 B1, wf_ty phi Gamma (TSigma A1 B1) ->
            checked phi Gamma (pair u v) (TSigma A1 B1)).
  { intros A1 B1 HAB; pose proof (proj1 (wf_sigma_inv _ _ _ _ HAB)) as HA1.
    pose proof (proj2 (wf_sigma_inv _ _ _ _ HAB)) as HB1.
    destruct (cu _ _ A1 HG HA1) as [Hu | N];
      [| right; intros H; exact (N (proj1 (pair_inv _ _ _ _ _ _ H)))].
    destruct (cv _ _ (ty_subst1 u B1) HG (wf_ty_subst1 _ _ _ _ _ HG HB1 Hu)) as [Hv | N];
      [left; now apply T_pair | right; intros H; exact (N (proj2 (pair_inv _ _ _ _ _ _ H)))]. }
  destruct (sigma_view A) as [(A1 & B1 & ->) | NS]; [exact (Hsig _ _ HA) |].
  destruct (entails_dec phi cbot) as [Hbot | Hc].
  - exact (checked_absurd _ _ _ _ _ Hbot (wf_sigma_bool _ _ HG) HA
             (Hsig _ _ (wf_sigma_bool _ _ HG))).
  - right; intros (Y & (A' & B' & -> & _) & E)%has_ty_inv.
    destruct (eq_sigma_head _ _ _ _ _ Hc (TE_sym _ _ _ _ E)) as (A1 & B1 & E'); exact (NS _ _ E').
Defined. (* computes: a decider, run by reduction *)

Definition check_abort : checks abort.
Proof.
  intros phi Gamma A HG HA; destruct (entails_dec phi cbot) as [Hbot | Hc];
    [left; now apply T_abort |].
  right; intros (Y & [Hbot _] & _)%has_ty_inv; contradiction.
Defined. (* computes: a decider, run by reduction *)

Definition check_split a t b u : checks t -> checks u -> checks (tsplit a t b u).
Proof.
  intros ct cu phi Gamma A HG HA.
  destruct (entails_dec phi (cor a b)) as [Hab | N];
    [| right; intros H; apply split_inv in H; tauto].
  destruct (ct (a :: phi) Gamma A (wf_ctx_cof_weaken _ _ _ HG) (wf_ty_cof_cons _ _ _ _ HA))
    as [Ht | N]; [| right; intros H; apply split_inv in H; tauto].
  destruct (cu (b :: phi) Gamma A (wf_ctx_cof_weaken _ _ _ HG) (wf_ty_cof_cons _ _ _ _ HA))
    as [Hu | N]; [| right; intros H; apply split_inv in H; tauto].
  destruct (tm_eq_hyp_dec (b :: a :: phi) Gamma t u A
              (wf_ty_cof_cons _ _ _ _ (wf_ty_cof_cons _ _ _ _ HA)) (has_ty_cof_weaken _ _ _ _ _ Ht)
              (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hu _ (cof_le_mid _ _ _)))
    as [E | N]; [left; now apply T_split | right; intros H; apply split_inv in H; tauto].
Defined. (* computes: a decider, run by reduction *)
