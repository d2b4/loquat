(** Kan composition in the guarded judgments of C5's completeness model
    (NbeSemGuard.v): the typing rule [T_com], its congruence [E_com],
    and its boundary equations [E_com_refl] and [E_com_tube], with the
    tube and the base guarded. The line is Kan at guarded substitutions
    ([cgkan_line], NbeSemGuardLine.v), as [transport]'s in [idJ_pair], the motive's
    instance at a path that is only guarded; the rules at a line judged
    over every related substitution at the guarded context [P :: Γ], as
    [sgen_line]'s, follow. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemComPrem.v
    ([com_tube_rel], [com_adj_rel]) and NbeSemCom.v ([csem_com_prem],
    [csem_com_at] and the rules), restated over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeSemCom NbeSimClo SubstLaws NbeKanLineEq NbeSemEquiv.
From Loquat.CartesianTarget Require Export NbeSemGuardLine.

(** * The premises at guarded substitutions *)

Section Premises.

Variables (phi : list cof) (Gamma : list ty) (PT : ty) (cg : cof) (kg : tm).
Variables (r : dim) (a : cof) (t t' b : tm).
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : csat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : cgsub Gamma PT cg kg delta tau rho tau' rho') (HG : csem_ctx phi (PT :: Gamma)).

Lemma cgcom_tube_rel A :
  cgsem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg)
    (tm_dshift kg) t t' A ->
  forall sigma x, Semantics.sat (dcomp sigma delta) a ->
  cper (ty_subst (dlift tau) A) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ctube (tm_subst (dlift tau) t) rho delta sigma x) (ctube (tm_subst (dlift tau') t') rho' delta sigma x).
Proof.
  intros Ht sigma x Ha; unfold ctube.
  exact (proj2 Ht _ _ _ _ _ (csat_shift _ x (a :: phi) (com_cof_sat _ _ _ Hs sigma Ha))
    (cereg_shift _ _ G) (cereg_shift _ _ G')
    (cgsub_line _ _ _ _ _ _ _ _ _ _ HG Hs G G' E sigma x)).
Qed.

Lemma cgcom_adj_rel A :
  cgsem_tm_eq (a :: phi) Gamma PT cg kg (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  forall sigma, Semantics.sat (dcomp sigma delta) a ->
  cper (ty_subst (dlift tau) A) (cenv_shift sigma rho)
    (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
    (ctube (tm_subst (dlift tau) t) rho delta sigma (dsubst (dcomp sigma delta) r))
    (comp_shift sigma (ceval (tm_subst tau b) rho delta)).
Proof.
  intros Htb sigma Ha; pose proof (com_cof_sat _ _ _ Hs sigma Ha) as Hs1.
  pose proof (cereg_shift sigma _ G) as G1.
  pose proof (cgsub_shift _ _ _ _ _ _ _ _ _ _ sigma HG Hs G G' E) as E1.
  pose proof (cgsub_refl_l _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 Htb)) Hs1 G1 (cereg_shift sigma _ G') E1)
    as El.
  pose proof (cgper_dsubst1_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ Htb Hs1 G1 G1 El) as P.
  rewrite tm_subst_dsubst1 in P; unfold tm_dsubst1 in P; unfold ctube.
  refine (cper_ext _ _ _ _ _ _ _ G1
    (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (seq_dsubst1 _ r)))
    (comp_eq_sym _ _ (comp_eq_shift_eval sigma _ rho delta G))
    (creg_eval _ _ _ G1) (creg_shift _ _ (creg_eval _ _ _ G)) _).
  exact (cper_csim_r _ _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (creg_eval _ _ _ G1)
    (fun m => eval_dsubst_sim m _ _ _ _) (csim_refl _) P).
Qed.

End Premises.

(** * Compositions at one stage *)

(** Under the premises of [E_com], all guarded, the hypotheses of the
    Kan predicate hold at every pair of guarded substitutions. *)
Lemma cgsem_com_prem phi Gamma PT cg kg l A A' r r1 r' r1' a a' t t' b b' delta tau rho tau' rho' :
  cgline_lvl phi Gamma PT cg kg l A A' ->
  entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  cgsem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg)
    (tm_dshift kg) t t' A ->
  cgsem_tm_eq phi Gamma PT cg kg b b' (ty_dsubst1 r A) ->
  cgsem_tm_eq (a :: phi) Gamma PT cg kg (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  csat delta phi -> cereg rho -> cereg rho' -> cgsub Gamma PT cg kg delta tau rho tau' rho' ->
  ckan_prem l (ty_subst (dlift tau) A) (ty_subst (dlift tau') A') rho rho' delta r r1 r' r1' a a'
    (tm_subst (dlift tau) t) (tm_subst (dlift tau') t') (tm_subst tau b) (tm_subst tau' b').
Proof.
  intros HA Hr Hr' Ha Ha' Ht Hb Htb Hs G G' E.
  pose proof (proj1 (proj1 Hb)) as HG.
  pose proof (com_line_sat _ _ Hs) as Hl.
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - exact (csat_entails_eq _ _ _ _ Hs Hr).
  - exact (csat_entails_eq _ _ _ _ Hs Hr').
  - intros sigma; split; intros H;
      apply (csat_entails _ _ _ (csat_cons _ _ _ (csat_comp _ sigma _ Hs) H)); assumption.
  - intros sigma x; exact (HA _ _ _ _ _ (Hl sigma x) (cereg_shift _ _ G)
      (cereg_shift _ _ G') (cgsub_line _ _ _ _ _ _ _ _ _ _ HG Hs G G' E sigma x)).
  - exact (cgper_dsubst1_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb Hs G G' E).
  - exact (cgcom_tube_rel _ _ _ _ _ _ _ _ _ _ _ _ _ Hs G G' E HG A Ht).
  - exact (cgcom_adj_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs G G' E HG A Htb).
Qed.

(** Under the premises of [E_com], all guarded, the compositions are
    related at every pair of guarded substitutions, and the left one is
    related to the right tube where the cofibration holds and to the
    right base where the directions agree. *)
Lemma cgsem_com_at phi Gamma PT cg kg l A A' r r1 r' r1' a a' t t' b b' delta tau rho tau' rho' :
  cgline_lvl phi Gamma PT cg kg l A A' -> cgkan_line phi Gamma PT cg kg l A A' ->
  entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  cgsem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg)
    (tm_dshift kg) t t' A ->
  cgsem_tm_eq phi Gamma PT cg kg b b' (ty_dsubst1 r A) ->
  cgsem_tm_eq (a :: phi) Gamma PT cg kg (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  csat delta phi -> cereg rho -> cereg rho' -> cgsub Gamma PT cg kg delta tau rho tau' rho' ->
  let c := ceval (tm_subst tau (com A r r' a t b)) rho delta in
  cper (ty_subst tau (ty_dsubst1 r' A)) rho delta c
    (ceval (tm_subst tau' (com A' r1 r1' a' t' b')) rho' delta) /\
  (Semantics.sat delta a -> cper (ty_subst tau (ty_dsubst1 r' A)) rho delta c
     (ceval (tm_subst tau' (tm_dsubst1 r' t')) rho' delta)) /\
  (dsubst delta r = dsubst delta r' -> cper (ty_subst tau (ty_dsubst1 r' A)) rho delta c
     (ceval (tm_subst tau' b') rho' delta)).
Proof.
  intros HA K Hr Hr' Ha Ha' Ht Hb Htb Hs G G' E c; subst c; cbn [tm_subst].
  destruct (cgsem_com_prem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA Hr Hr' Ha Ha' Ht Hb Htb
    Hs G G' E) as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  destruct (K _ _ _ _ _ G G' (com_line_sat _ _ Hs)
    (cgsub_line _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 Hb)) Hs G G' E)
    _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (C1 & C2 & C3).
  pose proof (cper_line_dsubst1 r' A delta tau rho) as L.
  split; [| split]; [| intros H; specialize (C2 H) | intros H; exact (proj1 (L _ _ G) (C3 H))];
    apply (proj1 (L _ _ G)); [exact C1 |].
  rewrite tm_subst_dsubst1; unfold tm_dsubst1.
  destruct (cper_reg _ _ _ _ _ C2) as (R & R').
  refine (cper_csim _ _ _ _ _ _ _ G R (creg_eval _ _ _ G') (csim_refl _)
    (fun m => eval_dsubst_sim m _ _ _ _) _).
  exact (cper_ext _ _ _ _ _ _ _ G (comp_eq_refl _)
    (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_dsubst1 _ r')) R (creg_eval _ _ _ G') C2).
Qed.

(** * The rules *)

(** Congruence at a line Kan at guarded substitutions, as
    [transport]'s, the motive's instance at a guarded path. *)
Theorem cgsem_com_line phi Gamma PT cg kg l A A' r r1 r' r1' a a' t t' b b' :
  cgline_lvl phi Gamma PT cg kg l A A' -> cgkan_line phi Gamma PT cg kg l A A' ->
  cgsem_tm_eq (a :: phi) Gamma PT cg kg (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  cgsem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg)
    (tm_dshift kg) t t' A ->
  cgsem_tm_eq phi Gamma PT cg kg b b' (ty_dsubst1 r A) ->
  cgsem_tm_eq phi Gamma PT cg kg (com A r r' a t b) (com A' r1 r1' a' t' b') (ty_dsubst1 r' A).
Proof.
  intros HA K Htb Hr Hr' Ha Ha' Ht Hb.
  pose proof (cgline_dsubst1 _ _ _ _ _ _ _ _ r' (proj1 (proj1 Hb)) HA) as T.
  split; [exact (cgsem_ty_trans _ _ _ _ _ _ _ _ T (cgsem_ty_sym _ _ _ _ _ _ _ T)) |].
  intros delta tau rho tau' rho' Hs G G' E.
  exact (proj1 (cgsem_com_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA K
    Hr Hr' Ha Ha' Ht Hb Htb Hs G G' E)).
Qed.

(** Congruence at two lines judged at [P :: Γ], semantically equal and
    Kan against each other at every substitution of dimensions, as
    [sgen_line]'s. *)
Theorem cgsem_com_cong phi Gamma PT cg kg A A' r r1 r' r1' a a' t t' b b' :
  csv (cshift_ctx phi) (dshift_ctx (PT :: Gamma)) A A' ->
  ckanv (cshift_ctx phi) (dshift_ctx (PT :: Gamma)) A A' ->
  cgsem_tm_eq (a :: phi) Gamma PT cg kg (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  cgsem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg)
    (tm_dshift kg) t t' A ->
  cgsem_tm_eq phi Gamma PT cg kg b b' (ty_dsubst1 r A) ->
  cgsem_tm_eq phi Gamma PT cg kg (com A r r' a t b) (com A' r1 r1' a' t' b') (ty_dsubst1 r' A).
Proof.
  intros HA K; destruct (csv_id _ _ _ _ HA) as (_ & l & HAl).
  exact (cgsem_com_line _ _ _ _ _ l _ _ _ _ _ _ _ _ _ _ _ _ (cgline_lvl_of _ _ _ _ _ _ _ _ HAl)
    (cgkan_line_of _ _ _ _ _ _ _ _ (ckan_line_dvar _ _ _ _ _ (fun zeta => K zeta l)))).
Qed.

Theorem cgsem_com phi Gamma PT cg kg A r r' a t b :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx (PT :: Gamma)) A A ->
  cgsem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg)
    (tm_dshift kg) t t A ->
  cgsem_tm_eq phi Gamma PT cg kg b b (ty_dsubst1 r A) ->
  cgsem_tm_eq (a :: phi) Gamma PT cg kg (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  cgsem_tm_eq phi Gamma PT cg kg (com A r r' a t b) (com A r r' a t b) (ty_dsubst1 r' A).
Proof.
  intros HC K Ht Hb Htb; apply cgsem_com_cong; try assumption; try apply E_refl;
    [exact (ckv_csv _ _ _ _ K) | exact (ckanv_ckv _ _ _ _ HC K) | ..]; apply E_hyp; left; reflexivity.
Qed.

Theorem cgsem_com_refl phi Gamma PT cg kg A r r' a t b :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx (PT :: Gamma)) A A ->
  cgsem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg)
    (tm_dshift kg) t t A ->
  cgsem_tm_eq phi Gamma PT cg kg b b (ty_dsubst1 r A) ->
  cgsem_tm_eq (a :: phi) Gamma PT cg kg (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  entails phi (ceq r r') ->
  cgsem_tm_eq phi Gamma PT cg kg (com A r r' a t b) b (ty_dsubst1 r' A).
Proof.
  intros HC K Ht Hb Htb Hr; split; [exact (cgsem_ty_of _ _ _ _ _ _ _ (ckv_wf_dsubst1 _ _ _ _ r' K)) |].
  intros delta tau rho tau' rho' Hs G G' E; destruct (ckv_eq _ _ _ _ K) as (_ & l & HAl).
  assert (Ha : entails (a :: phi) a) by (apply E_hyp; left; reflexivity).
  refine (proj2 (proj2 (cgsem_com_at _ _ _ _ _ l _ _ r r r' r' a a _ _ _ _ _ _ _ _ _
    (cgline_lvl_of _ _ _ _ _ _ _ _ HAl) (cgkan_line_of _ _ _ _ _ _ _ _ (ckan_line_ckv HC _ _ _ l _ K))
    (E_refl _ _) (E_refl _ _) Ha Ha Ht Hb Htb Hs G G' E)) _).
  exact (csat_entails_eq _ _ _ _ Hs Hr).
Qed.

Theorem cgsem_com_tube phi Gamma PT cg kg A r r' a t b :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx (PT :: Gamma)) A A ->
  cgsem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg)
    (tm_dshift kg) t t A ->
  cgsem_tm_eq phi Gamma PT cg kg b b (ty_dsubst1 r A) ->
  cgsem_tm_eq (a :: phi) Gamma PT cg kg (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  entails phi a ->
  cgsem_tm_eq phi Gamma PT cg kg (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A).
Proof.
  intros HC K Ht Hb Htb Ha; split; [exact (cgsem_ty_of _ _ _ _ _ _ _ (ckv_wf_dsubst1 _ _ _ _ r' K)) |].
  intros delta tau rho tau' rho' Hs G G' E; destruct (ckv_eq _ _ _ _ K) as (_ & l & HAl).
  assert (Ha' : entails (a :: phi) a) by (apply E_hyp; left; reflexivity).
  refine (proj1 (proj2 (cgsem_com_at _ _ _ _ _ l _ _ r r r' r' a a _ _ _ _ _ _ _ _ _
    (cgline_lvl_of _ _ _ _ _ _ _ _ HAl) (cgkan_line_of _ _ _ _ _ _ _ _ (ckan_line_ckv HC _ _ _ l _ K))
    (E_refl _ _) (E_refl _ _) Ha' Ha' Ht Hb Htb Hs G G' E)) _).
  exact (csat_entails _ _ _ Hs Ha).
Qed.
