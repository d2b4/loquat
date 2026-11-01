(** The cases of C3's type checker for the eliminations ([app],
    [fst], [snd] and path application) and [com]. An elimination
    infers its head's type and reads its parts from the head [whd]
    gives it under the hypotheses, which is complete since a type
    equal to a binding or path type is read with that head under
    consistent hypotheses, and equal ones have equal parts
    (HypInversion.v, PathInversion.v). Part (d8b) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following C2's [CheckerRules.v]
    (CartesianGlue), unchanged but for its header and imports, which
    is written here, following C1c's [CheckerRules.v]
    (CartesianPiSigma), for the rules of [Typing.v], which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version,
    §§2.4–2.13. Departure from C1c: heads are read by [whd] under the
    hypotheses, and inferred types are plain.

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

(** * Eliminations *)

Definition infer_app phi t u : plain_tm u -> infers phi t -> checks phi u -> infers phi (app t u).
Proof.
  intros Pu it cu Gamma HG PG.
  destruct (it _ HG PG) as [[T [HTp PT]] | N];
    [| right; intros X (Y & (A & B & Ht & _) & _)%has_ty_inv; exact (N _ Ht)].
  pose proof (proj1 HTp) as HT; pose proof (proj2 HTp) as Hp.
  destruct (whd_ok _ _ _ (has_ty_wf_ty _ _ _ _ HT) PT) as (HW & EW & PW).
  destruct (pi_view (whd phi T)) as [(A & B & EV) | NP].
  - rewrite EV in HW, EW, PW; pose proof (proj1 (wf_pi_inv _ _ _ _ HW)) as HA.
    destruct (cu _ A HG PG HA (proj1 PW)) as [Hu | N].
    + left; exists (ty_subst1 u B); split; [split | exact (plain_ty_subst1 _ _ Pu (proj2 PW))].
      * exact (T_app _ _ _ _ _ _ (T_conv _ _ _ _ _ HT EW) Hu).
      * intros X (Y & (A' & B' & Ht & Hu' & ->) & E)%has_ty_inv.
        destruct (pi_inj_hyp _ _ _ _ _ _ (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EW) (Hp _ Ht)))
          as [EA EB].
        exact (TE_trans _ _ _ _ _ (ty_eq_subst1 _ _ _ _ _ _ HG EB Hu) E).
    + right; intros X (Y & (A' & B' & Ht & Hu' & _) & _)%has_ty_inv.
      destruct (pi_inj_hyp _ _ _ _ _ _ (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EW) (Hp _ Ht)))
        as [EA _].
      exact (N (T_conv _ _ _ _ _ Hu' (TE_sym _ _ _ _ EA))).
  - destruct (entails_dec phi cbot) as [Hbot | Hc].
    + destruct (cu _ TBool HG PG (W_bool _ _ HG) I) as [Hu | N].
      * left; exists TBool; split; [| exact I]; apply principal_absurd; [exact Hbot |].
        exact (T_app _ _ _ TBool _ _ (has_ty_absurd _ _ _ _ _ Hbot HT (wf_pi_bool _ _ HG)) Hu).
      * right; intros X (Y & (A' & B' & Ht & Hu' & _) & _)%has_ty_inv.
        exact (N (has_ty_absurd _ _ _ _ _ Hbot Hu' (W_bool _ _ HG))).
    + right; intros X (Y & (A' & B' & Ht & _) & _)%has_ty_inv.
      destruct (pi_head _ _ _ _ _ Hc (Hp _ Ht)) as (A1 & B1 & E); exact (NP _ _ E).
Defined. (* computes: a decider, run by reduction *)

Definition infer_fst phi t : infers phi t -> infers phi (fst t).
Proof.
  intros it Gamma HG PG.
  destruct (it _ HG PG) as [[T [HTp PT]] | N];
    [| right; intros X (Y & (B & Ht) & _)%has_ty_inv; exact (N _ Ht)].
  pose proof (proj1 HTp) as HT; pose proof (proj2 HTp) as Hp.
  destruct (whd_ok _ _ _ (has_ty_wf_ty _ _ _ _ HT) PT) as (HW & EW & PW).
  destruct (sigma_view (whd phi T)) as [(A & B & EV) | NS].
  - rewrite EV in HW, EW, PW; left; exists A; split; [split | exact (proj1 PW)].
    + exact (T_fst _ _ _ _ _ (T_conv _ _ _ _ _ HT EW)).
    + intros X (Y & (B' & Ht) & E)%has_ty_inv.
      refine (TE_trans _ _ _ _ _ (proj1 (sigma_inj_hyp _ _ _ _ _ _ _)) E).
      exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EW) (Hp _ Ht)).
  - destruct (entails_dec phi cbot) as [Hbot | Hc].
    + left; exists TBool; split; [| exact I]; apply principal_absurd; [exact Hbot |].
      exact (T_fst _ _ _ TBool _ (has_ty_absurd _ _ _ _ _ Hbot HT (wf_sigma_bool _ _ HG))).
    + right; intros X (Y & (B & Ht) & _)%has_ty_inv.
      destruct (sigma_head _ _ _ _ _ Hc (Hp _ Ht)) as (A1 & B1 & E); exact (NS _ _ E).
Defined. (* computes: a decider, run by reduction *)

Definition infer_snd phi t : plain_tm t -> infers phi t -> infers phi (snd t).
Proof.
  intros Pt it Gamma HG PG.
  destruct (it _ HG PG) as [[T [HTp PT]] | N];
    [| right; intros X (Y & (A & B & Ht & _) & _)%has_ty_inv; exact (N _ Ht)].
  pose proof (proj1 HTp) as HT; pose proof (proj2 HTp) as Hp.
  destruct (whd_ok _ _ _ (has_ty_wf_ty _ _ _ _ HT) PT) as (HW & EW & PW).
  destruct (sigma_view (whd phi T)) as [(A & B & EV) | NS].
  - rewrite EV in HW, EW, PW; pose proof (T_conv _ _ _ _ _ HT EW) as HT'.
    left; exists (ty_subst1 (fst t) B); split;
      [split | exact (plain_ty_subst1 (fst t) B Pt (proj2 PW))].
    + exact (T_snd _ _ _ _ _ HT').
    + intros X (Y & (A' & B' & Ht & ->) & E)%has_ty_inv.
      destruct (sigma_inj_hyp _ _ _ _ _ _ (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EW) (Hp _ Ht)))
        as [_ EB].
      exact (TE_trans _ _ _ _ _ (ty_eq_subst1 _ _ _ _ _ _ HG EB (T_fst _ _ _ _ _ HT')) E).
  - destruct (entails_dec phi cbot) as [Hbot | Hc].
    + left; exists TBool; split; [| exact I]; apply principal_absurd; [exact Hbot |].
      exact (T_snd _ _ TBool TBool _ (has_ty_absurd _ _ _ _ _ Hbot HT (wf_sigma_bool _ _ HG))).
    + right; intros X (Y & (A & B & Ht & _) & _)%has_ty_inv.
      destruct (sigma_head _ _ _ _ _ Hc (Hp _ Ht)) as (A1 & B1 & E); exact (NS _ _ E).
Defined. (* computes: a decider, run by reduction *)

Definition infer_papp phi t r : infers phi t -> infers phi (papp t r).
Proof.
  intros it Gamma HG PG.
  destruct (it _ HG PG) as [[T [HTp PT]] | N];
    [| right; intros X (Y & (A & a0 & a1 & Ht & _) & _)%has_ty_inv; exact (N _ Ht)].
  pose proof (proj1 HTp) as HT; pose proof (proj2 HTp) as Hp.
  destruct (whd_ok _ _ _ (has_ty_wf_ty _ _ _ _ HT) PT) as (HW & EW & PW).
  destruct (path_view (whd phi T)) as [(A & a0 & a1 & EV) | NP].
  - rewrite EV in HW, EW, PW; pose proof (T_conv _ _ _ _ _ HT EW) as HT'.
    left; exists (ty_dsubst1 r A); split; [split | exact (plain_ty_dsubst _ _ (proj1 PW))].
    + exact (T_papp _ _ _ _ _ _ _ HT').
    + intros X (Y & (A' & b0 & b1 & Ht & ->) & E)%has_ty_inv.
      refine (TE_trans _ _ _ _ _ _ E); apply ty_eq_dsubst1.
      apply (path_eq_inv_any _ _ _ _ _ _ _ _ HW (has_ty_wf_ty _ _ _ _ Ht)).
      exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EW) (Hp _ Ht)).
  - destruct (entails_dec phi cbot) as [Hbot | Hc].
    + left; exists TBool; split; [| exact I]; apply principal_absurd; [exact Hbot |].
      exact (T_papp _ _ TBool ttrue ttrue _ r
               (has_ty_absurd _ _ _ _ _ Hbot HT (wf_path_bool _ _ HG))).
    + right; intros X (Y & (A & a0 & a1 & Ht & _) & _)%has_ty_inv.
      destruct (path_head _ _ _ _ _ _ Hc (Hp _ Ht)) as (A1 & b0 & b1 & E); exact (NP _ _ _ E).
Defined. (* computes: a decider, run by reduction *)

(** * Composition *)

Definition infer_com phi A r r' a t b :
  plain_ty A -> plain_tm t -> plain_tm b ->
  forms (cshift_ctx phi) A -> checks (cshift a :: cshift_ctx phi) t -> checks phi b ->
  infers phi (com A r r' a t b).
Proof.
  intros PA Pt Pb fA ct cb Gamma HG PG; pose proof (wf_ctx_dshift _ _ HG) as HG'.
  pose proof (plain_ctx_dshift _ PG) as PG'.
  destruct (fA _ HG' PG') as [HA | N];
    [| right; intros X H; apply com_inv in H; destruct H as (? & ? & ? & ?); tauto].
  destruct (ct (dshift_ctx Gamma) A (wf_ctx_cof_weaken _ _ _ HG') PG'
              (wf_ty_cof_cons _ _ _ _ HA) PA) as [Ht | N];
    [| right; intros X H; apply com_inv in H; destruct H as (? & ? & ? & ?); tauto].
  destruct (cb _ (ty_dsubst1 r A) HG PG (wf_ty_dsubst1 _ _ _ r HA) (plain_ty_dsubst _ _ PA))
    as [Hb | N]; [| right; intros X H; apply com_inv in H; destruct H as (? & ? & ? & ?); tauto].
  destruct (tm_eq_dec_cof (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) PG
              (plain_ty_dsubst _ _ PA) (plain_tm_dsubst _ _ Pt) Pb
              (wf_ty_cof_cons _ _ _ _ (wf_ty_dsubst1 _ _ _ r HA))
              (has_ty_dsubst1 (a :: phi) _ _ _ r Ht) (has_ty_cof_weaken _ _ _ _ _ Hb))
    as [E | N]; [| right; intros X H; apply com_inv in H; destruct H as (? & ? & ? & ?); tauto].
  left; exists (ty_dsubst1 r' A); split; [split; [now apply T_com |] |].
  - intros X (Y & [_ ->] & E')%has_ty_inv; exact E'.
  - exact (plain_ty_dsubst _ _ PA).
Defined. (* computes: a decider, run by reduction *)
