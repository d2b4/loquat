(** Closed computability of C1c's [if], pairs and abstractions of a
    dimension, the rules of the fundamental lemma of closed terms whose
    proof is not one line: [if] at a computable boolean is computable,
    since its scrutinee equals a constant; a pair of computable
    components is computable; and an abstraction of a dimension whose
    body is computable at every instance is computable, its type too.

    Source: Written here, following C1b's Fundamental.v
    (CartesianPaths), whose [computable_if] this file restates for
    C1c's closed predicates (ClosedComputability.v, ClosedTypes.v), and
    C1c's OpenIntro.v, whose pairs and abstractions of a dimension it
    restates for closed terms; and through them Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, Lemma 4.10 (p. 19), for
    [if] as [natrec], and rules Si-C and Pa-C (§3, pp. 7–8). Since the
    terms are closed, no variable is reflected and [if] needs no
    normal form of its motive, unlike OpenIf.v.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.ClosedSubst,
    CartesianPiSigma.Injectivity, CartesianPiSigma.Functionality,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export ClosedSubst.
From Loquat.CartesianPiSigma Require Import Injectivity Functionality.
Import ListNotations.

(** * [if] *)

(** The paper's Lemma 4.10, for [if]: its scrutinee equals a constant,
    at which the motive is equal to the motive at the scrutinee. *)
Theorem ccomp_if C u v1 v2 :
  wf_ty [] [TBool] C -> ccompty (ty_subst1 u C) -> ccomp TBool u ->
  ccomp (ty_subst1 ttrue C) v1 -> ccomp (ty_subst1 tfalse C) v2 ->
  ccomp (ty_subst1 u C) (tif C u v1 v2).
Proof.
  intros HC HCu Hu H1 H2.
  pose proof (ccomp_typed _ _ Hu) as Hu'.
  pose proof (ccomp_typed _ _ H1) as H1'; pose proof (ccomp_typed _ _ H2) as H2'.
  assert (Hif : has_ty [] [] (tif C u v1 v2) (ty_subst1 u C)) by now apply T_if.
  apply ccomp_bool in Hu as [_ (c & Hc & Huc)].
  (* A branch, where the scrutinee is a constant [c]. *)
  assert (Hbranch : forall v, ccomp (ty_subst1 c C) v ->
    tm_eq [] [] (tif C c v1 v2) v (ty_subst1 c C) -> ccomp (ty_subst1 u C) (tif C u v1 v2)).
  { intros v Hv Hred.
    pose proof (ty_eq_subst1_arg _ _ _ _ _ _ (C_nil []) HC Hu' Huc) as Hty.
    apply ccomp_tm_eq with v; [exact HCu | exact (ccomp_conv _ _ _ (TE_sym _ _ _ _ Hty) Hv) | |
      exact Hif].
    apply E_sym, E_trans with (tif C c v1 v2).
    - apply E_if; [now apply TE_refl | exact Huc | now apply E_refl | now apply E_refl].
    - apply E_conv with (ty_subst1 c C); [exact Hred | apply TE_sym, Hty]. }
  destruct Hc as [-> | ->].
  - apply (Hbranch v1 H1), E_if_true, T_if;
      [exact HC | apply T_true, C_nil | exact H1' | exact H2'].
  - apply (Hbranch v2 H2), E_if_false, T_if;
      [exact HC | apply T_false, C_nil | exact H1' | exact H2'].
Qed.

(** * Pairs *)

Theorem ccomp_pair A B u v :
  ccompty (TSigma A B) -> ccomp A u -> ccomp (ty_subst1 u B) v ->
  ccomp (TSigma A B) (pair u v).
Proof.
  intros HT Hu Hv.
  pose proof (ccompty_wf _ HT) as Hw; apply wf_sigma_inv in Hw as [HA HB].
  apply ccomp_sigma; split;
    [exact (T_pair _ _ _ _ _ _ HA HB (ccomp_typed _ _ Hu) (ccomp_typed _ _ Hv)) |].
  intros rho; pose proof (ccompty_dsubst rho _ HT) as HT'; cbn [ty_dsubst] in HT'.
  pose proof (ccompty_wf _ HT') as Hw; apply wf_sigma_inv in Hw as [HA' HB'].
  apply ccompty_sigma in HT' as (_ & Hf).
  destruct (ccompfam_here _ _ Hf) as (HTA & HTB & _).
  pose proof (ccomp_dsubst rho _ _ Hu) as Hu'.
  pose proof (ccomp_dsubst rho _ _ Hv) as Hv'; rewrite ty_dsubst_subst1 in Hv'.
  pose proof (E_fst_beta _ _ _ _ _ _ HA' HB' (ccomp_typed _ _ Hu') (ccomp_typed _ _ Hv'))
    as Hfst.
  pose proof (E_snd_beta _ _ _ _ _ _ HA' HB' (ccomp_typed _ _ Hu') (ccomp_typed _ _ Hv'))
    as Hsnd.
  cbn [tm_dsubst]; split.
  - apply ccomp_tm_eq with (tm_dsubst rho u);
      [exact HTA | exact Hu' | apply E_sym, Hfst | exact (proj1 (tm_eq_has_ty _ _ _ _ _ Hfst))].
  - apply ccomp_conv with (ty_subst1 (tm_dsubst rho u) (ty_dsubst rho B)).
    + exact (ty_eq_subst1_arg _ _ _ _ _ _ (C_nil []) HB' (ccomp_typed _ _ Hu')
               (E_sym _ _ _ _ _ Hfst)).
    + apply ccomp_tm_eq with (tm_dsubst rho v);
        [exact (HTB _ Hu') | exact Hv' | apply E_sym, Hsnd |
         exact (proj1 (tm_eq_has_ty _ _ _ _ _ Hsnd))].
Qed.

(** * Abstractions of a dimension *)

Theorem ccomp_plam A a0 a1 t :
  has_ty [] [] (plam t) (TPath A a0 a1) ->
  (forall rho r,
     ccompty (ty_dsubst (dscons r rho) A) /\
     ccomp (ty_dsubst (dscons r rho) A) (tm_dsubst (dscons r rho) t)) ->
  ccompty (TPath A a0 a1) /\ ccomp (TPath A a0 a1) (plam t).
Proof.
  intros Hp Hb.
  assert (Hline : forall rho r,
    ccompty (ty_dsubst (dscons r rho) A) /\
    ccomp (ty_dsubst (dscons r rho) A) (papp (tm_dsubst rho (plam t)) r)).
  { intros rho r; destruct (Hb rho r) as [HT Hc]; split; [exact HT |].
    pose proof (has_ty_dsubst rho _ _ _ Hp) as Hp'; cbn [ty_dsubst tm_dsubst map] in Hp'.
    pose proof (E_path_beta _ _ _ _ _ _ r Hp') as Hbeta.
    rewrite ty_dsubst1_dup, tm_dsubst1_dup in Hbeta.
    cbn [tm_dsubst]; apply ccomp_tm_eq with (tm_dsubst (dscons r rho) t);
      [exact HT | exact Hc | apply E_sym, Hbeta | exact (proj1 (tm_eq_has_ty _ _ _ _ _ Hbeta))]. }
  assert (Hpc : ccomp (TPath A a0 a1) (plam t)).
  { apply ccomp_path; split; [exact Hp |]; intros rho r; exact (proj2 (Hline rho r)). }
  split; [| exact Hpc].
  pose proof (has_ty_wf_ty _ _ _ _ Hp) as Hw.
  pose proof (wf_path_inv _ _ _ _ _ Hw) as (_ & Ha0 & Ha1).
  apply ccompty_path; split; [exact Hw | split; [intros rho r; exact (proj1 (Hline rho r)) |]].
  destruct (Hline dvar d0) as [HT0 Hc0]; destruct (Hline dvar d1) as [HT1 Hc1].
  rewrite tm_dsubst_id in Hc0, Hc1; split.
  - apply ccomp_tm_eq with (papp (plam t) d0);
      [exact HT0 | exact Hc0 | exact (E_papp0 _ _ _ _ _ _ Hp) | exact Ha0].
  - apply ccomp_tm_eq with (papp (plam t) d1);
      [exact HT1 | exact Hc1 | exact (E_papp1 _ _ _ _ _ _ Hp) | exact Ha1].
Qed.
