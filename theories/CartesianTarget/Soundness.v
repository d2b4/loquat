(** Soundness of C5's normalization by evaluation at no cofibration
    hypotheses, from the fundamental lemma of the gluing family
    (GluingFundamental.v) at the glued substitution of a context's
    variables, each reflected at its type ([genv_vars]): a typed term is
    related by [nf_of] (NfOf.v) to its normalization, by reification
    ([gl_reify]), and a valid type by [nfty_of] to its, the reading its
    glued type holds ([tyof]). Terms or types related to one normal form are
    equal (NfOfUnique.v), so with completeness (NbeCompleteness.v) two terms
    of a type, or two types, are judgmentally equal exactly when they
    normalize alike. Part (n5e1) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's Soundness.v (CartesianUniverses),
    whose header gives the sources. A variable's gluing is
    GluingNatVar.v's [gl_var].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingFundamental GluingReflect GluingS1indCom GluingNatVar NbeSemNatrecNe.
From Loquat.CartesianTarget Require Import NbeSemComplete Presupposition NbeCompleteness NfOfUnique.
Import ListNotations.

(** * The glued substitution of a context's variables *)

(** A renaming of a context restricted to its tail. *)
Lemma ren_ok_tail xi A Gamma Delta : ren_ok xi (A :: Gamma) Delta -> ren_ok (fun k => xi (S k)) Gamma Delta.
Proof.
  intros H n B Hn; pose proof (H _ _ (in_there _ _ _ _ Hn)) as P.
  rewrite ty_ren_comp in P; exact P.
Qed.

(** The variables of a context, renamed into [Δ] and each reflected at its type,
    form a glued substitution. *)
Theorem genv_vars Gamma : wf_ctx [] Gamma -> forall xi Delta, ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  genv [] Gamma Delta (fun n => var (xi n)) (cenv_ctx Gamma xi) dvar.
Proof.
  induction Gamma as [| A Gamma IH]; intros HG xi Delta Hxi HD.
  - split; [apply csat_nil | split; [apply C_nil | split; [exact HD | split; [apply cereg_cenv_ctx | split; [exact I |]]]]].
    intros n A Hn; inversion Hn.
  - inversion HG as [| ? ? ? HG' HA]; subst.
    pose proof (IH HG' _ _ (ren_ok_tail _ _ _ _ Hxi) HD) as Hg.
    set (rho := cenv_ctx Gamma (fun k => xi (S k))) in Hg.
    assert (Gr : cereg rho) by apply cereg_cenv_ctx.
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ HA) Hg) as (k & C).
    pose proof (cper_creflect k A rho dvar (var (xi 0)) Gr (nterm_var _) C) as Px.
    pose proof (Hxi _ _ (in_here _ _)) as Hin.
    assert (ET : ty_subst (fun n => var (xi (S n))) (ty_dsubst dvar A) = ty_ren xi (ty_ren S A))
      by (rewrite ty_dsubst_id, ty_subst_var_ren, ty_ren_comp; reflexivity).
    pose proof (genv_ty_rel _ _ _ _ _ _ A HA Hg) as Hr; cbn beta in Hr; rewrite ET in Hr.
    pose proof (gtie_var _ _ _ A rho dvar Gr Hin Hr) as Hy.
    destruct (gsem_ty_of _ _ _ HA) as (l & IA).
    pose proof (IA _ _ _ _ Hg) as GT; cbn beta in GT; rewrite ET in GT.
    pose proof (gl_var _ _ _ _ _ _ _ Gr HD Hin GT Px) as Gx.
    rewrite <- ET in Hy, Gx.
    pose proof (genv_cons _ _ _ _ _ _ A _ _ _ Hg HA Px Hy Gx) as H.
    refine (genv_eenv _ _ _ _ (ccons (creflect A rho dvar (var (xi 0))) rho) _ dvar dvar
      (cereg_cenv_ctx _ _) _ (seq_refl _) _); [intros [| j] m s; apply req_refl |].
    destruct H as (Hs & HG2 & HD2 & Gc & Hp & H).
    split; [exact Hs | split; [exact HG2 | split; [exact HD2 | split; [exact Gc | split; [exact Hp |]]]]].
    intros n B Hn; destruct (H n B Hn) as (Hy' & Hl).
    assert (E : forall k, scons (var (xi 0)) (fun n => var (xi (S n))) k = var (xi k)) by (intros [| j]; reflexivity).
    rewrite (ty_subst_ext _ _ _ E), (E n) in Hy', Hl; exact (Logic.conj Hy' Hl).
Qed.

(** * Soundness *)

(** A typed term is related to its normalization. *)
Theorem nf_of_norm Gamma t A : has_ty [] Gamma t A -> exists v, (exists n, norm n Gamma A t = Some v) /\ nf_of Gamma A t v.
Proof.
  intros H.
  pose proof (genv_vars _ (has_ty_wf_ctx _ _ _ _ H) (fun k => k) _ (ren_ok_id _) (has_ty_wf_ctx _ _ _ _ H)) as Hg.
  set (rho := cenv_ctx Gamma (fun k => k)) in Hg.
  assert (Gr : cereg rho) by apply cereg_cenv_ctx.
  destruct (gsem_tm_inst _ _ _ _ (gsem_ty_of _ _ _ (has_ty_wf_ty _ _ _ _ H)) (gsem_tm_of _ _ _ _ H) _ _ _ _ Hg) as (l & G).
  pose proof (genv_tm_tie _ _ _ _ _ _ _ _ H Hg) as Hy.
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ H Hg) as Hc.
  rewrite ty_dsubst_id, ty_subst_id, tm_dsubst_id, tm_subst_id in G, Hy.
  destruct (nbe_norm _ _ _ H) as (v & n & Hn).
  exists v; split; [exists n; exact Hn |].
  exact (gl_reify _ _ _ _ _ _ _ _ _ Gr G Hy Hc (ex_intro _ n Hn)).
Qed.

(** A valid type is related to its normalization. *)
Theorem nfty_of_normty Gamma A : wf_ty [] Gamma A -> exists N, (exists n, normty n Gamma A = Some N) /\ nfty_of Gamma A N.
Proof.
  intros H.
  pose proof (genv_vars _ (wf_ty_wf_ctx _ _ _ H) (fun k => k) _ (ren_ok_id _) (wf_ty_wf_ctx _ _ _ H)) as Hg.
  set (rho := cenv_ctx Gamma (fun k => k)) in Hg.
  assert (Gr : cereg rho) by apply cereg_cenv_ctx.
  destruct (gsem_ty_of _ _ _ H) as (l & IA).
  pose proof (IA _ _ _ _ Hg) as G; rewrite ty_dsubst_id, ty_subst_id in G.
  destruct (gty_tyof _ _ _ _ _ _ Gr G) as (N & (n & Hn) & HN & _).
  exists N; split; [exists n; exact Hn | exact HN].
Qed.

(** * Equality is equality of normal forms *)

Theorem tm_eq_norm Gamma t u A : has_ty [] Gamma t A -> has_ty [] Gamma u A ->
  tm_eq [] Gamma t u A <-> exists v, (exists n, norm n Gamma A t = Some v) /\ (exists n, norm n Gamma A u = Some v).
Proof.
  intros Ht Hu; split; [apply nbe_complete |].
  intros (v & (n & Hn) & (m & Hm)).
  destruct (nf_of_norm _ _ _ Ht) as (v1 & (n1 & H1) & N1).
  destruct (nf_of_norm _ _ _ Hu) as (v2 & (n2 & H2) & N2).
  rewrite (norm_fuel_irrel _ _ _ _ _ _ _ H1 Hn) in N1.
  rewrite (norm_fuel_irrel _ _ _ _ _ _ _ H2 Hm) in N2.
  exact (nf_of_unique _ _ _ _ _ N1 N2).
Qed.

Theorem ty_eq_normty Gamma A B : wf_ty [] Gamma A -> wf_ty [] Gamma B ->
  ty_eq [] Gamma A B <-> exists N, (exists n, normty n Gamma A = Some N) /\ (exists n, normty n Gamma B = Some N).
Proof.
  intros HA HB; split; [apply nbe_complete_ty |].
  intros (N & (n & Hn) & (m & Hm)).
  destruct (nfty_of_normty _ _ HA) as (N1 & (n1 & H1) & N1').
  destruct (nfty_of_normty _ _ HB) as (N2 & (n2 & H2) & N2').
  rewrite (normty_fuel_irrel _ _ _ _ _ _ H1 Hn) in N1'.
  rewrite (normty_fuel_irrel _ _ _ _ _ _ H2 Hm) in N2'.
  exact (nfty_of_unique _ _ _ _ N1' N2').
Qed.

(** * Examples *)

(** A β-redex at a variable of the circle is related to its normalization. *)
Example norm_beta_s1 : exists v, (exists n, norm n [TS1] TS1 (app (lam (var 0)) (var 0)) = Some v) /\
  nf_of [TS1] TS1 (app (lam (var 0)) (var 0)) v.
Proof.
  assert (HG : wf_ctx [] [TS1]) by (apply C_cons; [apply C_nil | apply W_s1, C_nil]).
  apply (nf_of_norm _ _ (ty_subst1 (var 0) TS1)).
  apply (T_app _ _ TS1); [| apply T_var; [exact HG | apply in_here]].
  apply T_lam; [apply W_s1, HG | apply W_s1, C_cons; [exact HG | apply W_s1, HG] |].
  apply T_var; [apply C_cons; [exact HG | apply W_s1, HG] | apply in_here].
Qed.
