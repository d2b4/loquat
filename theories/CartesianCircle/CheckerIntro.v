(** The cases of C3's type checker for path abstraction, and for the
    introductions that are only checked: [λ], pairs, [abort] and
    systems. A [λ], a pair or a path abstraction is checked at the
    head [whd] gives its type under the hypotheses; the inversions of
    their typing at a type of that head hold under any hypotheses,
    from the injectivity of HypInversion.v and PathInversion.v. Part
    (d8b) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's [CheckerIntro.v]
    (CartesianGlue), unchanged but for its header and imports, which
    is written here, following C1c's [CheckerRules.v]
    (CartesianPiSigma) and C2's [Inversion.v], whose inversions are
    stated under no hypotheses, for the rules of [Typing.v], which
    follow Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §§2.4–2.13. Departure from C1c: heads are read by [whd]
    under the hypotheses, and inferred types are plain.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.CheckerCases,
    CartesianCircle.PathInversion, CartesianCircle.TypingInversion,
    CartesianCircle.CofStability, CartesianCircle.Renaming,
    CartesianCircle.Plain, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianCircle Require Export CheckerCases.
From Loquat.CartesianCircle Require Import PathInversion TypingInversion CofStability Renaming
  Plain.
Import ListNotations.

(** * Introductions at a type of their head *)

Lemma lam_inv_hyp phi Gamma t A B :
  has_ty phi Gamma (lam t) (TPi A B) -> has_ty phi (A :: Gamma) t B.
Proof.
  intros H; pose proof (has_ty_wf_ty _ _ _ _ H) as [HA _]%wf_pi_inv.
  destruct (has_ty_inv _ _ _ _ H) as (X & (A' & B' & -> & HA' & Ht) & E).
  destruct (pi_inj_hyp _ _ _ _ _ _ E) as [EA EB].
  exact (has_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA (TE_sym _ _ _ _ EA) _ _
    (T_conv _ _ _ _ _ Ht EB)).
Qed.

Lemma pair_inv_hyp phi Gamma u v A B :
  has_ty phi Gamma (pair u v) (TSigma A B) ->
  has_ty phi Gamma u A /\ has_ty phi Gamma v (ty_subst1 u B).
Proof.
  intros H; destruct (has_ty_inv _ _ _ _ H) as (X & (A' & B' & -> & HA' & HB' & Hu & Hv) & E).
  destruct (sigma_inj_hyp _ _ _ _ _ _ E) as [EA EB]; split; [exact (T_conv _ _ _ _ _ Hu EA) |].
  exact (T_conv _ _ _ _ _ Hv (ty_eq_subst1 _ _ _ _ _ _ (wf_ty_wf_ctx _ _ _ HA') EB Hu)).
Qed.

Lemma plam_inv_hyp phi Gamma t A a0 a1 :
  has_ty phi Gamma (plam t) (TPath A a0 a1) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A /\
  tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) /\
  tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A).
Proof.
  intros H; destruct (has_ty_inv _ _ _ _ H) as (X & (A' & b0 & b1 & -> & Ht & E0 & E1) & E).
  destruct (ty_eq_wf_ty _ _ _ _ E) as [HP HQ].
  destruct (path_eq_inv_any _ _ _ _ _ _ _ _ HP HQ E) as (EA & F0 & F1).
  split; [exact (T_conv _ _ _ _ _ Ht EA) | split].
  - apply (E_conv _ _ _ _ (ty_dsubst1 d0 A')); [exact (E_trans _ _ _ _ _ _ E0 F0) |].
    now apply ty_eq_dsubst1.
  - apply (E_conv _ _ _ _ (ty_dsubst1 d1 A')); [exact (E_trans _ _ _ _ _ _ E1 F1) |].
    now apply ty_eq_dsubst1.
Qed.

(** * Path abstraction *)

Definition infer_plam phi t : plain_tm t -> infers (cshift_ctx phi) t -> infers phi (plam t).
Proof.
  intros Pt it Gamma HG PG.
  destruct (it _ (wf_ctx_dshift _ _ HG) (plain_ctx_dshift _ PG)) as [[A [HAp PA]] | N];
    [| right; intros X (Y & (A & a0 & a1 & _ & Ht & _) & _)%has_ty_inv; exact (N _ Ht)].
  pose proof (proj1 HAp) as HA; pose proof (proj2 HAp) as Hp.
  left; exists (TPath A (tm_dsubst1 d0 t) (tm_dsubst1 d1 t)); split; [split |].
  - apply T_plam; [exact HA | apply E_refl, has_ty_dsubst1, HA | apply E_refl, has_ty_dsubst1, HA].
  - intros X (Y & (A' & a0 & a1 & -> & Ht & E0 & E1) & E)%has_ty_inv.
    refine (TE_trans _ _ _ _ _ (TE_path _ _ _ _ _ _ _ _ (Hp _ Ht) _ _) E).
    + apply (E_conv _ _ _ _ (ty_dsubst1 d0 A')); [exact E0 |].
      apply ty_eq_dsubst1, TE_sym, Hp, Ht.
    + apply (E_conv _ _ _ _ (ty_dsubst1 d1 A')); [exact E1 |].
      apply ty_eq_dsubst1, TE_sym, Hp, Ht.
  - split; [exact PA | split; apply plain_tm_dsubst, Pt].
Defined. (* computes: a decider, run by reduction *)

Definition check_plam phi t : plain_tm t -> checks (cshift_ctx phi) t -> checks phi (plam t).
Proof.
  intros Pt ct Gamma A HG PG HA PA; pose proof (wf_ctx_dshift _ _ HG) as HG'.
  pose proof (plain_ctx_dshift _ PG) as PG'.
  destruct (whd_ok _ _ _ HA PA) as (HW & EW & PW).
  destruct (path_view (whd phi A)) as [(A1 & a0 & a1 & EV) | NP].
  - rewrite EV in HW, EW, PW; destruct PW as (PA1 & P0 & P1).
    destruct (wf_path_inv _ _ _ _ _ HW) as (HA1 & H0 & H1).
    destruct (ct _ A1 HG' PG' HA1 PA1) as [Ht | N];
      [| right; intros H; exact (N (proj1 (plam_inv_hyp _ _ _ _ _ _ (T_conv _ _ _ _ _ H EW))))].
    destruct (tm_eq_dec_cof phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A1) PG
                (plain_ty_dsubst _ _ PA1) (plain_tm_dsubst _ _ Pt) P0
                (wf_ty_dsubst1 _ _ _ _ HA1) (has_ty_dsubst1 _ _ _ _ _ Ht) H0) as [E0 | N];
      [| right; intros H;
         exact (N (proj1 (proj2 (plam_inv_hyp _ _ _ _ _ _ (T_conv _ _ _ _ _ H EW)))))].
    destruct (tm_eq_dec_cof phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A1) PG
                (plain_ty_dsubst _ _ PA1) (plain_tm_dsubst _ _ Pt) P1
                (wf_ty_dsubst1 _ _ _ _ HA1) (has_ty_dsubst1 _ _ _ _ _ Ht) H1) as [E1 | N].
    + left; exact (T_conv _ _ _ _ _ (T_plam _ _ _ _ _ _ Ht E0 E1) (TE_sym _ _ _ _ EW)).
    + right; intros H; exact (N (proj2 (proj2 (plam_inv_hyp _ _ _ _ _ _ (T_conv _ _ _ _ _ H EW))))).
  - destruct (entails_dec phi cbot) as [Hbot | Hc].
    + destruct (ct _ TBool HG' PG' (W_bool _ _ HG') I) as [Ht | N].
      * left; apply (has_ty_absurd _ _ _ (TPath TBool (tm_dsubst1 d0 t) (tm_dsubst1 d1 t)));
          [exact Hbot | | exact HA].
        apply T_plam; [exact Ht | |]; apply E_refl, has_ty_dsubst1, Ht.
      * right; intros (Y & (A' & b0 & b1 & _ & Ht & _) & _)%has_ty_inv.
        exact (N (has_ty_absurd _ _ _ _ _ (entails_cshift_bot _ Hbot) Ht (W_bool _ _ HG'))).
    + right; intros (Y & (A' & b0 & b1 & -> & _) & E)%has_ty_inv.
      destruct (path_head _ _ _ _ _ _ Hc (TE_sym _ _ _ _ E)) as (A1 & c0 & c1 & E').
      exact (NP _ _ _ E').
Defined. (* computes: a decider, run by reduction *)

(** * Introductions checked *)

Definition check_lam phi t : checks phi t -> checks phi (lam t).
Proof.
  intros ct Gamma A HG PG HA PA.
  assert (Hpi : forall A1 B1, wf_ty phi Gamma (TPi A1 B1) -> plain_ty (TPi A1 B1) ->
            checked phi Gamma (lam t) (TPi A1 B1)).
  { intros A1 B1 HAB [P1 P2]; destruct (wf_pi_inv _ _ _ _ HAB) as [HA1 HB1].
    destruct (ct _ B1 (C_cons _ _ _ HG HA1) (plain_ctx_cons _ _ P1 PG) HB1 P2) as [Ht | N];
      [left; now apply T_lam |].
    right; intros H; exact (N (lam_inv_hyp _ _ _ _ _ H)). }
  destruct (whd_ok _ _ _ HA PA) as (HW & EW & PW).
  destruct (pi_view (whd phi A)) as [(A1 & B1 & EV) | NP].
  - rewrite EV in HW, EW, PW; destruct (Hpi _ _ HW PW) as [H | N].
    + left; exact (T_conv _ _ _ _ _ H (TE_sym _ _ _ _ EW)).
    + right; intros H; exact (N (T_conv _ _ _ _ _ H EW)).
  - destruct (entails_dec phi cbot) as [Hbot | Hc].
    + exact (checked_absurd _ _ _ _ _ Hbot (wf_pi_bool _ _ HG) HA
               (Hpi _ _ (wf_pi_bool _ _ HG) (conj I I))).
    + right; intros (Y & (A' & B' & -> & _) & E)%has_ty_inv.
      destruct (pi_head _ _ _ _ _ Hc (TE_sym _ _ _ _ E)) as (A1 & B1 & E'); exact (NP _ _ E').
Defined. (* computes: a decider, run by reduction *)

Definition check_pair phi u v : plain_tm u -> checks phi u -> checks phi v -> checks phi (pair u v).
Proof.
  intros Pu cu cv Gamma A HG PG HA PA.
  assert (Hsig : forall A1 B1, wf_ty phi Gamma (TSigma A1 B1) -> plain_ty (TSigma A1 B1) ->
            checked phi Gamma (pair u v) (TSigma A1 B1)).
  { intros A1 B1 HAB [P1 P2]; destruct (wf_sigma_inv _ _ _ _ HAB) as [HA1 HB1].
    destruct (cu _ A1 HG PG HA1 P1) as [Hu | N];
      [| right; intros H; exact (N (proj1 (pair_inv_hyp _ _ _ _ _ _ H)))].
    destruct (cv _ (ty_subst1 u B1) HG PG (wf_ty_subst1 _ _ _ _ _ HG HB1 Hu)
      (plain_ty_subst1 _ _ Pu P2)) as [Hv | N];
      [left; now apply T_pair | right; intros H; exact (N (proj2 (pair_inv_hyp _ _ _ _ _ _ H)))]. }
  destruct (whd_ok _ _ _ HA PA) as (HW & EW & PW).
  destruct (sigma_view (whd phi A)) as [(A1 & B1 & EV) | NS].
  - rewrite EV in HW, EW, PW; destruct (Hsig _ _ HW PW) as [H | N].
    + left; exact (T_conv _ _ _ _ _ H (TE_sym _ _ _ _ EW)).
    + right; intros H; exact (N (T_conv _ _ _ _ _ H EW)).
  - destruct (entails_dec phi cbot) as [Hbot | Hc].
    + exact (checked_absurd _ _ _ _ _ Hbot (wf_sigma_bool _ _ HG) HA
               (Hsig _ _ (wf_sigma_bool _ _ HG) (conj I I))).
    + right; intros (Y & (A' & B' & -> & _) & E)%has_ty_inv.
      destruct (sigma_head _ _ _ _ _ Hc (TE_sym _ _ _ _ E)) as (A1 & B1 & E'); exact (NS _ _ E').
Defined. (* computes: a decider, run by reduction *)

Definition check_abort phi : checks phi abort.
Proof.
  intros Gamma A HG PG HA PA; destruct (entails_dec phi cbot) as [Hbot | Hc];
    [left; now apply T_abort |].
  right; intros (Y & [Hbot _] & _)%has_ty_inv; contradiction.
Defined. (* computes: a decider, run by reduction *)

Definition check_split phi a t b u :
  plain_tm t -> plain_tm u -> checks (a :: phi) t -> checks (b :: phi) u ->
  checks phi (tsplit a t b u).
Proof.
  intros Pt Pu ct cu Gamma A HG PG HA PA.
  destruct (entails_dec phi (cor a b)) as [Hab | N];
    [| right; intros H; apply split_inv in H; tauto].
  destruct (ct Gamma A (wf_ctx_cof_weaken _ _ _ HG) PG (wf_ty_cof_cons _ _ _ _ HA) PA)
    as [Ht | N]; [| right; intros H; apply split_inv in H; tauto].
  destruct (cu Gamma A (wf_ctx_cof_weaken _ _ _ HG) PG (wf_ty_cof_cons _ _ _ _ HA) PA)
    as [Hu | N]; [| right; intros H; apply split_inv in H; tauto].
  destruct (tm_eq_dec_cof (b :: a :: phi) Gamma t u A PG PA Pt Pu
              (wf_ty_cof_cons _ _ _ _ (wf_ty_cof_cons _ _ _ _ HA)) (has_ty_cof_weaken _ _ _ _ _ Ht)
              (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hu _ (cof_le_mid _ _ _)))
    as [E | N]; [left; now apply T_split | right; intros H; apply split_inv in H; tauto].
Defined. (* computes: a decider, run by reduction *)
