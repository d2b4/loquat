(** Splits in the guarded gluing judgments of C5 (GluingGuard.v), as
    GluingCof.v has them over every glued substitution ([gsem_T_split]):
    a guarded glued substitution's stage decides a side of a disjunction
    its hypotheses entail; any judgment under absurd hypotheses, and
    under each side of such a disjunction; a split's instance equal to
    either branch's where the hypotheses entail its cofibration; and the
    split rule. As GluingGuardPath.v's rules, the split's typing is asked
    at each guarded substitution's instance (GluingGuardPathParts.v's
    [ggtm_eq]), where its branches may agree only under the guard, and
    its model judgment by NbeSemGuardSplit.v's [cgsem_split]. Part
    (n5d5e4c3e) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingCof.v ([gsem_T_split])
    and NbeSemGuardSplit.v, restated over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingGuardPathParts NbeSemGuardSplit.
From Loquat.CartesianTarget Require Import Presupposition.
Import ListNotations.

(** * Disjunctions and absurd hypotheses *)

Section Split.

Variables (phi : list cof) (Gamma : list ty) (P : ty) (c : cof) (k : tm).

(** The stage of a guarded glued substitution decides a side of a
    disjunction its hypotheses entail. *)
Lemma ggenv_or a b Delta tau rho delta : entails phi (cor a b) ->
  ggenv phi Gamma P c k Delta tau rho delta ->
  ggenv (a :: phi) Gamma P c k Delta tau rho delta \/ ggenv (b :: phi) Gamma P c k Delta tau rho delta.
Proof.
  intros Hab Hg; pose proof Hg as ((Hs & _) & _).
  destruct (csat_split_stage _ _ _ _ Hs Hab) as [[Ea _] | [_ Hc]].
  - left; exact (ggenv_cof _ _ _ _ _ _ _ _ _ _ Hg Ea).
  - right; apply (ggenv_cof _ _ _ _ _ _ _ _ _ _ Hg).
    exact (CartesianInterval_Conj.Decision.decide_complete _ _
      (sat_entails_nil _ _ (Hc b (or_introl eq_refl)))).
Qed.

Lemma ggsem_tm_absurd t A : entails phi cbot -> ggsem_tm phi Gamma P c k t A.
Proof. intros H Delta tau rho delta ((Hs & _) & _); destruct (csat_absurd _ _ Hs H). Qed.

Lemma ggtm_eq_absurd t u A : entails phi cbot -> ggtm_eq phi Gamma P c k t u A.
Proof. intros H Delta tau rho delta ((Hs & _) & _); destruct (csat_absurd _ _ Hs H). Qed.

Lemma ggsem_tm_or a b t A : entails phi (cor a b) ->
  ggsem_tm (a :: phi) Gamma P c k t A -> ggsem_tm (b :: phi) Gamma P c k t A -> ggsem_tm phi Gamma P c k t A.
Proof.
  intros Hab Ia Ib Delta tau rho delta Hg.
  destruct (ggenv_or _ _ _ _ _ _ Hab Hg) as [H | H]; [exact (Ia _ _ _ _ H) | exact (Ib _ _ _ _ H)].
Qed.

Lemma ggtm_eq_or a b t u A : entails phi (cor a b) ->
  ggtm_eq (a :: phi) Gamma P c k t u A -> ggtm_eq (b :: phi) Gamma P c k t u A -> ggtm_eq phi Gamma P c k t u A.
Proof.
  intros Hab Ia Ib Delta tau rho delta Hg.
  destruct (ggenv_or _ _ _ _ _ _ Hab Hg) as [H | H]; [exact (Ia _ _ _ _ H) | exact (Ib _ _ _ _ H)].
Qed.

Variables (A : ty) (a : cof) (t : tm) (b : cof) (u : tm).

Local Notation S := (tsplit a t b u).

(** * Splits *)

Lemma ggtm_eq_split_l : ggtm_eq phi Gamma P c k S S A -> entails phi a -> ggtm_eq phi Gamma P c k S t A.
Proof.
  intros E Ha Delta tau rho delta Hg; pose proof Hg as ((Hs & _) & _).
  pose proof (proj1 (tm_eq_has_ty _ _ _ _ _ (E _ _ _ _ Hg))) as T; cbn [tm_dsubst tm_subst] in T |- *.
  exact (E_split_l _ _ _ _ _ _ _ T (sat_entails_nil _ _ (csat_entails _ _ _ Hs Ha))).
Qed.

Lemma ggtm_eq_split_r : ggtm_eq phi Gamma P c k S S A -> entails phi b -> ggtm_eq phi Gamma P c k S u A.
Proof.
  intros E Hb Delta tau rho delta Hg; pose proof Hg as ((Hs & _) & _).
  pose proof (proj1 (tm_eq_has_ty _ _ _ _ _ (E _ _ _ _ Hg))) as T; cbn [tm_dsubst tm_subst] in T |- *.
  exact (E_split_r _ _ _ _ _ _ _ T (sat_entails_nil _ _ (csat_entails _ _ _ Hs Hb))).
Qed.

Lemma ggsem_split_branch s w Delta tau rho delta :
  ggsem_ty phi Gamma P c k A -> ggsem_tm (w :: phi) Gamma P c k s A -> cgsem_tm_eq (w :: phi) Gamma P c k S s A ->
  ggenv phi Gamma P c k Delta tau rho delta -> decide [] (csubst delta w) = true ->
  tm_eq [] Delta (tm_subst tau (tm_dsubst delta S)) (tm_subst tau (tm_dsubst delta s)) (ty_subst tau (ty_dsubst delta A)) ->
  exists l T, gl l A rho delta Delta T (tm_subst tau (tm_dsubst delta S)) (ceval S rho delta).
Proof.
  intros IA Is Cs Hg Hd Ei; pose proof Hg as ((_ & _ & _ & Gr & _) & _).
  pose proof (ggenv_cof _ _ _ _ _ _ _ _ _ _ Hg Hd) as Hg'.
  destruct (Is _ _ _ _ Hg') as (l & T & G0).
  destruct IA as (la & IA).
  pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr (IA _ _ _ _ Hg) G0) as G.
  destruct (ggenv_cteq _ _ _ _ _ _ _ _ _ _ _ (proj1 Cs) Hg') as (k' & C).
  pose proof (cper_sym _ _ _ _ _ Gr (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ Cs Hg')) as Pp.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C Pp G) as G1.
  exists (max l k'), (ty_subst tau (ty_dsubst delta A)).
  exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gr G1 (tm_eq_ty_refl _ _ _ _ Ei) (E_sym _ _ _ _ _ Ei)).
Qed.

Theorem ggsem_T_split : entails phi (cor a b) -> cgsem_ty_eq phi Gamma P c k A A ->
  cgsem_tm_eq (a :: phi) Gamma P c k t t A -> cgsem_tm_eq (b :: phi) Gamma P c k u u A ->
  cgsem_tm_eq (b :: a :: phi) Gamma P c k t u A -> ggtm_eq phi Gamma P c k S S A ->
  ggsem_ty phi Gamma P c k A -> ggsem_tm (a :: phi) Gamma P c k t A -> ggsem_tm (b :: phi) Gamma P c k u A ->
  ggsem_tm phi Gamma P c k S A.
Proof.
  intros Hab HA Ct Cu Ctu E IA It Iu Delta tau rho delta Hg; pose proof Hg as ((Hs & _) & _).
  pose proof (cgsem_split _ _ _ _ _ _ _ _ _ _ Hab HA Ct Cu Ctu) as Cs.
  pose proof (proj1 (tm_eq_has_ty _ _ _ _ _ (E _ _ _ _ Hg))) as T; cbn [tm_dsubst tm_subst] in T.
  destruct (decide [] (csubst delta a)) eqn:Ea.
  - pose proof (cgsem_split_l _ _ _ _ _ _ _ _ _ _ (cgsem_tm_le _ _ _ _ _ _ _ _ _ (cof_le_tl _ _) Cs)
      (entails_head _ _)) as Cl.
    exact (ggsem_split_branch _ _ _ _ _ _ IA It Cl Hg Ea
      (E_split_l _ _ _ _ _ _ _ T (CartesianInterval_Conj.Decision.decide_sound _ _ Ea))).
  - destruct (csat_split_stage _ _ _ _ Hs Hab) as [[E' _] | [_ Hc]]; [congruence |].
    pose proof (sat_entails_nil _ _ (Hc b (or_introl eq_refl))) as Hb.
    pose proof (cgsem_split_r _ _ _ _ _ _ _ _ _ _ (cgsem_tm_le _ _ _ _ _ _ _ _ _ (cof_le_tl _ _) Cs)
      (cgsem_tm_le _ _ _ _ _ _ _ _ _ (cof_le_tl _ _) Cu)
      (cgsem_tm_le _ _ _ _ _ _ _ _ _ (cof_le_cons _ _ _ (cof_le_cons _ _ _ (cof_le_tl _ _))) Ctu)
      (entails_head _ _)) as Cr.
    exact (ggsem_split_branch _ _ _ _ _ _ IA Iu Cr Hg
      (CartesianInterval_Conj.Decision.decide_complete _ _ Hb) (E_split_r _ _ _ _ _ _ _ T Hb)).
Qed.

End Split.

(** * Examples *)

(** At [bool] guarded by [true] where [⊤] holds, the split of the head
    and [true] on [⊤] is judged, though its branches agree only where
    the guard holds. *)
Example ggsem_split_head : ggsem_tm [] [] TBool ctop ttrue (tsplit ctop (var 0) ctop ttrue) TBool.
Proof.
  assert (Ht : entails [] ctop) by apply Entailment.E_refl.
  pose proof (E_or_l _ _ ctop Ht) as Hab.
  pose proof (C_cons _ _ _ (C_nil []) (W_bool [] [] (C_nil []))) as W0.
  pose proof (wf_ctx_cof_weaken _ ctop _ W0) as W1.
  pose proof (wf_ctx_cof_weaken _ ctop _ W1) as W2.
  apply ggsem_T_split.
  - exact Hab.
  - apply cgsem_ty_of, csem_ty_eq_of, TE_refl, W_bool, W0.
  - exact (cgsem_tm_of _ _ _ _ _ _ _ _ (csem_var _ _ _ _ (csem_ctx_of _ _ W1) (in_here [] _))).
  - exact (cgsem_tm_of _ _ _ _ _ _ _ _ (csem_true _ _ (csem_ctx_of _ _ W1))).
  - exact (cgsem_head [ctop] [] TBool ctop ttrue (csem_ctx_of _ _ W2) (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ (W_bool _ _ (C_nil _))))).
  - intros Delta tau rho delta ((_ & _ & HD & _) & _ & Hh); unfold ghead in Hh; cbn in Hh |- *.
    pose proof (wf_ctx_cof_weaken _ ctop _ HD) as HD1.
    apply Typing.E_refl, T_split; [exact Hab | exact (W_bool _ _ HD) | exact (proj1 (tm_eq_has_ty _ _ _ _ _ Hh))
      | exact (T_true _ _ HD1) |].
    exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ Hh _ (cof_le_tl _ _)).
  - exact (ggsem_ty_of _ _ _ _ _ _ (gsem_W_bool _ _)).
  - exact (ggsem_tm_of _ _ _ _ _ _ _ (gsem_var _ _ _ _ (in_here [] _))).
  - exact (ggsem_tm_of _ _ _ _ _ _ _ (gsem_T_true _ _)).
Qed.
